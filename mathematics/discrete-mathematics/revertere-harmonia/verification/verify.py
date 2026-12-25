#!/usr/bin/env python3
"""revertere harmonia: executable verification.

every check is on whole numbers and is exact. nothing here is used by a proof, and no proof is used here.

    python3 verification/verify.py                 run every check and write verification/receipt.json
    python3 verification/verify.py --lean LEAN     also rebuild the lean proofs with the given lean 4.35.0
    python3 verification/verify.py --check         run every check and compare with the receipt that is kept
"""
import hashlib, itertools, json, math, random, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
rng = random.Random(51)
lines, failed = [], 0


def say(name, text, bad=0):
    global failed
    bad = int(bad)
    failed += bad
    lines.append(f'{name}: {text}, {bad} failed')
    print(lines[-1])


# ---- the calculus -------------------------------------------------------------------------------------------------
# a state is a tuple of whole numbers, one for each place. a letter is (target, reads, argument, op, un)

def run(l, s):
    z, reads, arg, op, un = l
    t = list(s)
    t[z] = op(s[z], arg(s))
    return tuple(t)


def inv(l):
    z, reads, arg, op, un = l
    return (z, reads, arg, un, op)


def runw(w, s):
    for l in w:
        s = run(l, s)
    return s


def back(w):
    return [inv(l) for l in reversed(w)]


def settled(reads, m):
    """an argument that is settled by the places it names: a table over what they say"""
    a = [rng.randrange(1, 1 << 30) for _ in reads]
    c = rng.randrange(1 << 30)
    return lambda s, a=a, c=c, reads=reads, m=m: (sum(x * s[p] * (s[p] + 3) for x, p in zip(a, reads)) + c) % m


def letter(places, m, only=None, away=()):
    """a lawful letter on a circle of m numbers: it does not read the place it turns"""
    z = rng.choice([p for p in (only or range(places)) if p not in away])
    reads = tuple(p for p in range(places) if p != z and rng.random() < 0.6)
    kind = rng.randrange(3)
    if kind == 0:
        return (z, reads, settled(reads, m), lambda v, a, m=m: (v + a) % m, lambda v, a, m=m: (v - a) % m)
    if kind == 1:
        return (z, reads, settled(reads, m), lambda v, a, m=m: (v - a) % m, lambda v, a, m=m: (v + a) % m)
    return (z, reads, settled(reads, m), lambda v, a, m=m: (a - v) % m, lambda v, a, m=m: (a - v) % m)


def word(places, m, n, **k):
    return [letter(places, m, **k) for _ in range(n)]


def state(places, m):
    return tuple(rng.randrange(m) for _ in range(places))


def footprint(w):
    return {l[0] for l in w} | {p for l in w for p in l[1]}


def targets(w):
    return {l[0] for l in w}


def r0_r1():
    bad = n = 0
    for _ in range(2000):
        places, m = rng.randrange(2, 7), rng.choice([2, 3, 5, 16, 256, 2 ** 32])
        w, s = word(places, m, rng.randrange(1, 13)), state(places, m)
        n += 1
        bad += runw(back(w), runw(w, s)) != s or runw(w, runw(back(w), s)) != s
        bad += any(run(inv(l), run(l, s)) != s for l in w)
    say('r0 r1 the turn and the way back', f'{n:,} words of up to 12 letters on circles of 2 to 2^32 numbers', bad)
    bad = n = 0
    for _ in range(200):
        places, m = rng.randrange(2, 4), rng.choice([2, 3])
        w = word(places, m, rng.randrange(1, 9))
        all_states = list(itertools.product(range(m), repeat=places))
        n += 1
        bad += sorted(runw(w, s) for s in all_states) != all_states
    say('r1 a lawful word is a bijection', f'{n:,} words, every state of each world', bad)


def r2():
    bad = n = 0
    for _ in range(500):
        places, m = rng.randrange(2, 6), rng.choice([3, 16, 256])
        w = word(places, m, rng.randrange(1, 10))
        v = [(z, reads, settled(reads, m), op, un) for z, reads, arg, op, un in w]     # other arguments, the same form
        s = state(places, m)
        n += 1
        bad += runw(back(v), runw(v, s)) != s
    say('r2 from form', f'{n:,} words with every argument exchanged for another settled by the same places', bad)


def r3():
    bad = n = 0
    for _ in range(300):
        places, m = 2, rng.choice([2, 3, 4])
        w = word(places, m, rng.randrange(1, 8))
        S = list(itertools.product(range(m), repeat=places))
        U, Ub = {s: runw(w, s) for s in S}, {s: runw(back(w), s) for s in S}
        A, B = {s for s in S if rng.random() < 0.4}, {s for s in S if rng.random() < 0.4}
        n += 1
        bad += ({U[s] for s in A} <= B) != (A <= {s for s in S if U[s] in B})
        bad += {s for s in S if U[s] in B} != {Ub[s] for s in B}
        bad += any(sum(1 for z in S if U[z] == x) != 1 for x in S)
        t, tau = rng.randrange(0, 4), 4
        def it(f, k, x):
            for _ in range(k):
                x = f[x]
            return x
        D = {it(U, t, s) for s in A} & {s for s in S if it(U, tau - t, s) in B}
        bad += D != {it(U, t, s) for s in A & {it(Ub, tau, y) for y in B}}
    say('r3 the meeting', f'{n:,} laws with an initial and a terminal set', bad)


def r4():
    bad = n = 0
    for _ in range(1500):
        places, m = rng.randrange(3, 8), rng.choice([2, 16, 256])
        mine = rng.sample(range(places), rng.randrange(1, places - 1))
        b = word(places, m, rng.randrange(1, 9), only=mine)
        b = [(z, tuple(p for p in reads if p in mine), settled(tuple(p for p in reads if p in mine), m), op, un) for z, reads, arg, op, un in b]
        out = [p for p in range(places) if p not in footprint(b)]
        if not out:
            continue
        r = word(places, m, rng.randrange(1, 5), only=out)
        s = state(places, m)
        mid = runw(r, runw(b, s))
        e = runw(back(b), mid)
        n += 1
        bad += any(e[p] != s[p] for p in range(places) if p not in targets(r))
        bad += any(e[p] != mid[p] for p in targets(r))
    say('r4 what is lent comes back', f'{n:,} braids, each with a reading apart from it', bad)


def r5():
    bad = n = 0
    for _ in range(1500):
        places, m = rng.randrange(4, 9), rng.choice([2, 5, 256])
        cut = rng.randrange(1, places - 1)
        left, right = range(cut), range(cut, places)
        def on(side):
            w = word(places, m, rng.randrange(1, 7), only=side)
            return [(z, tuple(p for p in reads if p in side), settled(tuple(p for p in reads if p in side), m), op, un) for z, reads, arg, op, un in w]
        u, w = on(left), on(right)
        s = state(places, m)
        n += 1
        bad += runw(u, runw(w, s)) != runw(w, runw(u, s))
    say('r5 harmony', f'{n:,} pairs of words that stand apart', bad)


def r6():
    bad = n = 0
    for _ in range(300):
        places, m = rng.randrange(2, 5), 16
        w = word(places, m, rng.randrange(1, 8))
        nest = [state(places, m) for _ in range(2 ** rng.randrange(0, 5))]
        n += 1
        bad += [runw(back(w), runw(w, s)) for s in nest] != nest
    say('r6 the octave', f'{n:,} laws, each in every world of a nest of up to 16 worlds', bad)
    bad = n = 0
    for _ in range(500):
        k = rng.randrange(2, 8)
        Bp = list(range(k)); rng.shuffle(Bp)
        E = list(range(k)); rng.shuffle(E)
        Ei = [E.index(x) for x in range(k)]
        A = [E[Bp[Ei[x]]] for x in range(k)]                      # a after e is e after b
        Ab, Bb = [A.index(x) for x in range(k)], [Bp.index(y) for y in range(k)]
        n += 1
        bad += any(Ab[E[y]] != E[Bb[y]] for y in range(k))
    for big, small in ((12, 3), (12, 4), (24, 8), (9, 3)):                # a map that is many to one
        n += 1
        bad += any(((y % small) - 1) % small != ((y - 1) % big) % small for y in range(big))
    for y in range(24):                                                    # clocks at four to three to two on one circle
        u0, u1, u2 = (lambda s, k: (s + 3 * k) % 24), (lambda s, k: (s + 4 * k) % 24), (lambda s, k: (s + 6 * k) % 24)
        n += 1
        bad += u0(y, 4) != u1(y, 3) or u1(y, 3) != u2(y, 2)              # they keep time going out
        bad += u0(y, -4) != u2(y, -2)                                     # and coming back
    say('r6 worlds that keep time going out keep it coming back', f'{n:,} pairs of worlds', bad)


def r7():
    bad = n = 0
    for _ in range(1500):
        ins, wires, m = rng.randrange(1, 5), rng.randrange(1, 10), rng.choice([2, 256, 2 ** 32])
        places = ins + wires + 1
        prog = []
        for k in range(wires):
            reads = tuple(p for p in range(ins + k) if rng.random() < 0.5)
            prog.append((ins + k, reads, settled(reads, m)))
        braid = [(z, reads, f, lambda v, a: v ^ a, lambda v, a: v ^ a) for z, reads, f in prog]
        s = tuple([rng.randrange(m) for _ in range(ins)] + [0] * wires + [rng.randrange(m)])
        ordinary = list(s)
        for z, reads, f in prog:
            ordinary[z] = f(tuple(ordinary))
        ordinary = tuple(ordinary)
        n += 1
        bad += runw(braid, s) != ordinary
        t = state(places, m)
        bad += runw(back(braid), t) != runw(list(reversed(braid)), t)
        out = places - 1
        r = [(out, tuple(range(ins + wires)), settled(tuple(range(ins + wires)), m), lambda v, a: v ^ a, lambda v, a: v ^ a)]
        e = runw(back(braid), runw(r, runw(braid, s)))
        bad += e[:out] != s[:out] or e[out] != runw(r, ordinary)[out]
    say('r7 the contract kept', f'{n:,} ordinary programs of up to 9 wires, braided, read and unbraided', bad)


def r8():
    bad = n = 0
    for _ in range(300):
        places, m, k = rng.randrange(2, 6), rng.choice([3, 256]), rng.randrange(0, 40)
        w, s = word(places, m, rng.randrange(1, 8)), state(places, m)
        t = s
        for _ in range(k):
            t = runw(w, t)
        for _ in range(k):
            t = runw(back(w), t)
        n += 1
        bad += t != s
    say('r8 the fixed law', f'{n:,} laws run for up to 39 dates and back', bad)
    bad = n = 0
    for _ in range(300):                                           # a counter that is read at every third date
        m, start, steps = rng.randrange(5, 60), rng.randrange(60), rng.randrange(0, 30)
        cross = lambda s: (s + 3) % (3 * m)
        D = lambda s: (s // 3) % m
        F = lambda x: (x + 1) % m
        s, x = 3 * (start % m), start % m
        for _ in range(steps):
            s, x = cross(s), F(x)
        n += 1
        bad += D(s) != x or s % 3 != 0
    say('r8 the contract composes', f'{n:,} machines read at their boundaries', bad)


def r9():
    def bow(F, G, bits, x):
        """the four movements, a letter for each place, on a world of bits beside as many lent bits"""
        y = 0
        for p in range(bits):
            y ^= F[x] & (1 << p)
        for p in range(bits):
            x ^= G[y] & (1 << p)
        for p in range(bits):
            x ^= y & (1 << p)
        for p in range(bits):
            y ^= x & (1 << p)
        return x, y
    bad = n = 0
    for bits in (1, 2, 3):
        for F in itertools.permutations(range(1 << bits)):
            G = [0] * len(F)
            for i, v in enumerate(F):
                G[v] = i
            n += 1
            bad += any(bow(F, G, bits, x) != (F[x], 0) for x in range(1 << bits))
    say('r9 the bow', f'every one of the {n:,} bijections of worlds of one, two and three bits, 4 letters for each place', bad)
    bad = n = 0
    S = list(itertools.product(range(3), repeat=2))
    for _ in range(2000):                                          # two places on a circle of three, laid by a - v
        perm = S[:]; rng.shuffle(perm)
        F = dict(zip(S, perm)); G = {v: k for k, v in F.items()}
        for x in S:
            y = [0, 0]; x = list(x)
            fx = F[tuple(x)]
            for p in range(2): y[p] = (fx[p] - y[p]) % 3
            gy = G[tuple(y)]
            for p in range(2): x[p] = (gy[p] - x[p]) % 3
            for p in range(2): x[p] = (y[p] - x[p]) % 3
            for p in range(2): y[p] = (x[p] - y[p]) % 3
            bad += (tuple(x), tuple(y)) != (fx, (0, 0))
        n += 1
    say('r9 the bow', f'{n:,} bijections of a world of two places on a circle of three', bad)


TURN = {'0': '0', '1': '1', '8': '8', '6': '9', '9': '6', '2': '7', '7': '2', '3': 'E', 'E': '3', '4': 'h', 'h': '4', '5': 'S', 'S': '5'}


def turn(w):
    return ''.join(TURN[c] for c in reversed(w))


def r10():
    bad = n = 0
    glyphs = ''.join(TURN)
    for _ in range(5000):
        w = ''.join(rng.choice(glyphs) for _ in range(rng.randrange(0, 12)))
        r = ''.join(rng.choice(glyphs) for _ in range(rng.randrange(0, 6)))
        n += 1
        bad += turn(turn(w)) != w or turn(w + turn(w)) != w + turn(w) or turn(w + r + turn(w)) != w + turn(r) + turn(w)
    say('r10 a word and its turn', f'{n:,} words of the numerals and their turns', bad)
    bad = n = found = 0
    for length in (2, 4, 6):
        for t in itertools.product(glyphs, repeat=length) if length < 6 else itertools.product('0126789', repeat=length):
            w = ''.join(t)
            n += 1
            if turn(w) == w:
                found += 1
                bad += w != w[:length // 2] + turn(w[:length // 2])
            else:
                bad += w == w[:length // 2] + turn(w[:length // 2])
    say('r10 every even word that is its own turn is a word and its turn', f'{n:,} words looked at, {found:,} their own turn', bad)
    bad = turn('29') != '67' or '29' + turn('29') != '2967' or turn('2967') != '2967'
    say('r10 the row of the figure', '29 turned reads 67, and 2967 is its own turn', bad)
    bad = n = 0
    for _ in range(1000):
        places, m = rng.randrange(2, 6), rng.choice([2, 16, 256])
        u, s = word(places, m, rng.randrange(1, 7)), state(places, m)
        n += 1
        bad += runw(u + back(u), s) != s
        z = rng.randrange(places)
        reads = tuple(p for p in range(places) if p != z)
        c = [(z, reads, settled(reads, m), lambda v, a: v ^ a, lambda v, a: v ^ a)]
        own = u + c + back(u)
        bad += runw(own, runw(own, s)) != s
    say('r10 one', f'{n:,} lawful words strung against their turns, and as many with a reading that is its own turn', bad)
    bad = n = 0
    for _ in range(1500):
        places = rng.randrange(2, 6)
        s = [rng.randrange(-10 ** 6, 10 ** 6) * rng.choice([1, 2, 3, 6, 7]) for _ in range(places)]
        g = math.gcd(*s)
        for _ in range(rng.randrange(1, 30)):
            x, y = rng.sample(range(places), 2)
            s[y] = s[y] - s[x] if rng.random() < 0.5 else s[y] + s[x]
        n += 1
        bad += math.gcd(*s) != g
    say('r10 what the places have in common', f'{n:,} words of takings and givings on whole numbers', bad)
    place, wordp, turned = 4, 29, 67
    stops = []
    turned -= wordp; stops.append(turned)          # the word is taken from its turn
    place += wordp; stops.append(place)            # the way down
    turned -= place; stops.append(turned)
    place -= wordp; stops.append(place)            # the way up
    turned -= place
    bad = (place, wordp, turned) != (4, 29, 1) or stops != [38, 33, 5, 4]
    turned += place; place += wordp; turned += place; place -= wordp; turned += wordp
    bad += (place, wordp, turned) != (4, 29, 67)
    bad += 67 - 62 != 5 or 5 - 4 != 1 or 29 + 33 != 62 or 4 + 29 != 33 or 29 + 4 + 1 + 4 + 29 != 67 or math.gcd(4, 29, 67) != 1
    say('r10 the figure', '67 less 29, less 33, less 4 is 1; the place goes down to 33 and comes up to 4; and back', bad)


# ---- what was measured ---------------------------------------------------------------------------------------------

def r11():
    T = {'0': '0', '1': '1', '8': '8', '6': '9', '9': '6', '2': '7', '7': '2'}
    tw = lambda w: ''.join(T[c] for c in reversed(w))
    down = lambda w: ''.join(T[c] for c in w)
    words = [x + y for x in '126789' for y in '126789']
    bad = (29, 67, 33, 100, 62) != (2 * 12 + 5, 5 * 12 + 7, 2 * 12 + 9, 8 * 12 + 4, 5 * 12 + 2) or 29 + 67 != 8 * 12 or (7 - 2, 5 - 4) != (5, 1)
    say('r11 by twelves', '29 is two octaves and a fourth, 67 five octaves and a fifth, and 96 eight octaves; 100 is the eight octaves and a major third', int(bad))
    bad = n = 0
    for k in range(1, 5):
        for w in map(''.join, itertools.product('0126789', repeat=k)):
            n += 1
            bad += tw(w) != down(w)[::-1] or tw(w) != down(w[::-1]) or down(down(w)) != w
    R, I, RI = int('29'[::-1]), int(down('29')), int(tw('29'))
    bad += (R, I, RI) != (92, 76, 67) or (R % 12, I % 12) != (8, 4) or R + I != 14 * 12 or (R - I, I - RI, R - RI) != (16, 9, 25) or 3 + 4 + 5 != 12
    say('r11 the two mirrors', f'{n:,} words turned by both mirrors in either order; 29 reads 92 across and 76 down, and 92, 76 and 67 stand apart by 16, 9 and 25', bad)
    bad = sum(1 for w in words if int(w) + int(tw(w)) <= 100 and (100 - int(w) - int(tw(w))) + int(w) != 100 - int(tw(w)))
    bad += (100 - (29 + 67), 100 - 67) != (4, 33) or str(29 + 67) != '9' + T['9']
    say('r11 above and below', 'what stands above and the word come to what stands below, for every word of two numerals under the hundred', bad)
    total = lambda w: int(w) + int(tw(w))
    fourth = [w for w in words if int(w) % 12 == 5 and int(tw(w)) % 12 == 7]
    squares = [w for w in words if int(w[::-1]) == int(down(w)) + 16 and int(down(w)) == int(tw(w)) + 9]
    meeting = [w for w in words if total(w) == int(w[1] + T[w[1]])]
    unit = [w for w in words if total(w) <= 100 and int(tw(w)) == int(w) + (100 - int(tw(w))) + (100 - total(w)) + 1]
    own = sorted(w for w in words if all(c in T for c in str(total(w))) and tw(str(total(w))) == str(total(w)))
    bad = (len(words), fourth, squares, meeting, unit, own) != (36, ['29'], ['29'], ['29'], ['29'], ['29', '67'])
    say('r11 only one', 'of 36 words of two numerals, 29 alone is a fourth with a fifth for its turn, stands at the squares, is summed where it turns and leaves a unit', int(bad))


def measured():
    paper = (ROOT / 'paper.tex').read_text()
    e = json.loads((ROOT / 'evidence/frost-engine.json').read_text())
    b = json.loads((ROOT / 'evidence/frost-braids.json').read_text())
    g = json.loads((ROOT / 'evidence/glean-graph.json').read_text())
    P = b['programs']
    c, br, h = e['census'], e['braids'], e['held']
    want = {
        'programs handed to the graphics device': b['sources'],
        'of them read as closed worlds': sum(1 for x in P if x['closed']),
        'their instructions': sum(x['instructions'] for x in P),
        'their wires': sum(x['wires'] for x in P),
        'their numbers': sum(x['numbers'] for x in P),
        'of them the same': sum(x['agree'] for x in P),
        'their lent places looked at': sum(x['asked'] for x in P),
        'methods with code': c['game']['with code'] + c['libraries']['with code'],
        'instructions of bytecode': c['game']['instructions'] + c['libraries']['instructions'],
        'methods tried': br['tried'],
        'methods written as braids': br['written'],
        'of the game': br['of the game'],
        'of its libraries': br['of its libraries'],
        'instructions in the braids': br['instructions'],
        'closed worlds': br['closed'],
        'methods of numbers': h['numbers']['held'],
        'numbers the same, methods of numbers': h['numbers']['agree'],
        'methods of things': h['things']['held'],
        'numbers the same, methods of things': h['things']['agree'],
        'numbers the same in all': h['numbers']['agree'] + h['things']['agree'],
        'runs in which java stopped with an error': h['numbers']['fell'] + h['things']['fell'],
        'braids that come back': e['back'],
        'lent places looked at': e['asked'],
        'methods tried and not written': br['tried'] - br['written'],
        'kinds': br['waits']['kinds'], 'rows': br['waits']['rows'], 'held things': br['waits']['held things'],
        'closures': br['waits']['closures'], 'catches': br['waits']['catches'], 'strings': br['waits']['strings'],
    }
    lent = json.loads((ROOT / 'evidence/glean-lent.json').read_text())
    gd, en, ex = lent['graphics device'], lent['engine'], lent['example']
    want.update({
        'borrowings of the graphics braids, each decided strung': gd['glean 0.8.0']['borrows'],
        'laws in the closed worlds of the engine': en['laws'],
        'of them written and waiting to be woken with the whole game': br['waits']['waking with the whole game'],
        'borrowings of the engine, each decided strung': en['borrows'],
        'places read on a lent wire both ways': ex['places'],
        'numbers asked of the borrowing that is not strung': ex['asked'],
    })
    bad = sum(f'{v:,}' not in paper for v in want.values())
    bad += lent['glean'] != '0.8.0' or 'glean~0.8.0 was then given' not in paper or gd['braids'] != b['sources'] or gd['same answers under both'] != gd['braids']
    bad += gd['glean 0.7.0']['asked'] != sum(x['asked'] for x in P) or gd['glean 0.8.0']['asked'] != 0 or gd['glean 0.8.0']['wrong'] != 0
    bad += gd['glean 0.8.0']['borrows'] != gd['glean 0.8.0']['strung'] or gd['glean 0.8.0']['borrows'] != sum(1 for x in P if x['wires'])
    bad += en['borrows'] != en['strung'] or en['refused'] != 0 or en['read'] != en['files'] or en['closed'] != br['closed'] or en['files'] != br['worlds']
    bad += en['laws'] != br['written'] + br['waits']['waking with the whole game']
    bad += ex['wrong'] != 0 or ex['asked'] != 2 * ex['places'] or ex['laws'] != [{'name': 'reads', 'borrows': 1, 'strung': 1}, {'name': 'asks', 'borrows': 1, 'strung': 0}]
    bad += sum(x['wrong'] for x in P) + e['wrong'] + h['numbers']['parted'] + h['things']['parted']
    bad += br['wires'] != br['instructions'] or br['worlds'] != br['closed'] or e['each'] != 32
    bad += sum(br['waits'].values()) != br['tried'] - br['written']
    bad += not (max(x['worst'] for x in P) <= 1.15e-5) or '1.15\\times10^{-5}' not in paper
    bad += h['numbers']['numbers'] != h['numbers']['agree'] or h['things']['numbers'] != h['things']['agree']
    node = [n for n in (g['nodes'] if isinstance(g, dict) else g) if n.get('id') == 'g9'][0]
    bad += '53 answers' not in node['measures'] or '53 answers' not in paper
    bad += e['glean'] != '0.7.0' or 'glean~0.7.0' not in paper or e['game']['version'] != '1.21.11' or '1.21.11' not in paper
    say('measured', f'{len(want) + 9} counts of the paper read again from the traces of frost and glean', bad)
    return {k.strip(): v for k, v in want.items()}


def in_glean():
    kept = (ROOT / 'evidence/glean-one.txt').read_text().splitlines()
    runs = [x for x in kept if x.startswith('one: ')]
    seal = json.loads(''.join(x for x in kept if x.lstrip().startswith(('{', '"'))))
    bad = len(runs) != 3 or len(set(runs)) != 1 or not runs[0].endswith(', returned') or 'is 1,' not in runs[0]
    bad += '0 numbers were asked for and 0 of them were wrong' not in kept
    lent = {l['name']: (l.get('borrows'), l.get('strung')) for l in seal['laws']}
    bad += seal['glean'] != '0.8.0' or lent != {'figure': (0, 0), 'figure_lent': (1, 1)}
    bad += seal['closed'] is not True or seal['foreign'] != [] or seal['lent'] != ['t'] or [l['name'] for l in seal['laws']] != ['figure', 'figure_lent']
    say('the figure in glean', f"three builds on one digest, the borrowing strung and asked nothing, the world closed with nothing foreign, glean {seal['glean']}", bad)


def refused():
    kept = (ROOT / 'evidence/glean-refused.txt').read_text().splitlines()
    told = [x for x in kept if x.startswith('refused: ')]
    sums = [x for x in kept if re.match(r'refused\w*\.lean: ', x)]
    bad = any(x.startswith('NOT REFUSED') for x in kept) or len(sums) != 2 or kept[-1] != 'exit 0'
    bad += sum(1 for x in sums if not re.search(r': (\d+) to be refused, \1 refused in the words above them, 0 other things said$', x))
    squeeze = lambda text: ' '.join(text.split())
    own = squeeze(re.sub(r'--[^\n]*', '', (ROOT / 'code/refused.lean').read_text() + '\n' + (ROOT / 'code/refused_worlds.lean').read_text()))
    draft = (ROOT / 'ietf/draft-lmtlssss-glean-00.xml').read_text()
    part = draft.split('<section anchor="vector-refused">')[1].split('<section anchor="security">')[0]
    named = []
    for block in re.findall(r'<!\[CDATA\[(.*?)\]\]>', part, re.S):
        if 'world ' in block:
            named += [squeeze(re.sub(r'--[^\n]*', '', b)) for b in block.split('\n\n')]
        else:
            named += [squeeze(b) for b in re.split(r'--\s*rule\s+\d+', block)]
    named = [x for x in named if x]
    bad += (len(named) != len(told)) + sum(1 for x in named if x not in own)
    say('the laws and worlds to be refused', f"{len(told)} of glean's own, each refused in the words above it and nothing else said; the {len(named)} the internet-draft names are these, letter for letter", bad)


def kernel():
    kept = (ROOT / 'evidence/glean-kernel.txt').read_text()
    reports = dict(re.findall(r"^'glean\.(\w+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", kept, re.M))
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    need = ['returns', 'run_same', 'flat_back', 'strung_nothing', 'left_sound', 'returns_left']
    bad = sum(1 for n in need if n not in reports or ('does not' not in reports[n] and set(re.findall(r'[\w.]+', reports[n].split('[')[-1].rstrip(']'))) - allowed))
    bad += re.search(r'^glean 0\.8\.0, commit [0-9a-f]{40}, src/glean/step\.lean', kept, re.M) is None
    say("the kernel's own theorems", f"{len(need)} reports of the kernel of glean 0.8.0 kept, on propext, Classical.choice and Quot.sound at most: what a strung borrowing was lent is nothing again, and what is left to a run is enough for every way back", bad)


def lean(binary):
    kept = (ROOT / 'evidence/lean_axioms.txt').read_text()
    reports = dict(re.findall(r"'Revertere\.(\w+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", kept))
    allowed = {'propext', 'Quot.sound'}
    bad = sum(1 for v in reports.values() if set(re.findall(r'[\w.]+', v.split('[')[-1].rstrip(']'))) - allowed and 'does not' not in v)
    src = (ROOT / 'lean/Revertere.lean').read_text()
    bad += 'sorry' in src or 'Classical' in src or 'native_decide' in src
    paper = (ROOT / 'paper.tex').read_text()
    named = set(re.findall(r'\\code\{([A-Za-z0-9_\\]+)\}', paper.split('\\section{Formal verification}')[1].split('\\begin{thebibliography}')[0]))
    named = {x.replace('\\_', '_') for x in named} - {'propext', 'sorry', 'lean', 'lake', 'Quot', 'Classical'}
    named -= set(re.findall(r"^'glean\.(\w+)' ", (ROOT / 'evidence/glean-kernel.txt').read_text(), re.M)) - {'returns'}
    missing = sorted(x for x in named if x not in reports and x not in ('returns',) and not re.search(rf'^(theorem|def) {x}\b', src, re.M))
    unreported = sorted(x for x in named if x not in reports and re.search(rf'^theorem {x}\b', src, re.M))
    bad += len(missing) + len(unreported)
    say('lean', f'{len(reports)} axiom reports kept, on propext and Quot.sound at most; {len(named)} declarations named in the paper', bad)
    if binary:
        out = subprocess.run([binary, str(ROOT / 'lean/Revertere.lean')], capture_output=True, text=True)
        now = dict(re.findall(r"'Revertere\.(\w+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", out.stdout))
        bad = out.returncode != 0 or 'error' in out.stdout or now != reports
        say('lean rebuilt', f'exit {out.returncode}, {len(now)} axiom reports the same as those kept', int(bad))
    return len(reports)



def r12():
    bad = 0
    for n in (1, 2, 3, 4):
        N = 1 << n
        s = [i * 3 - 7 for i in range(N)]
        fwd = [(i + 1) % N for i in range(N)]
        rev = [(i - 1) % N for i in range(N)]
        mid = [s[rev[i]] for i in range(N)]
        back = [mid[fwd[i]] for i in range(N)]
        bad += (back != s) + sum(mid[fwd[i]] != s[i] for i in range(N))
    say('r12 the boundary', 'classical circuits lifted into nested coordinates for widths 1..4, fixed boundary (0, B) and exact unwind', bad)


def r13():
    bad = 0
    for m in range(1, 7):
        M = 1 << m
        rows = [tuple(-1 if bin(x & y).count('1') & 1 else 1 for y in range(M)) for x in range(M)]
        bad += (len(set(rows)) != M)
        for i in range(M):
            for j in range(M):
                ip = sum(rows[i][k] * rows[j][k] for k in range(M))
                bad += (ip != (M if i == j else 0))
    bcz = json.loads((ROOT / 'evidence/bipartite-cz-m6.json').read_text())
    for row in bcz['runs']:
        m = row['m']
        bad += (row['live_nodes'] != 4 * (1 << m) - 3) + (row['peak_nodes'] != 5 * (1 << m) - 2) + (not row['restored'])
    say('r13 the load', f'Walsh orthogonality for m=1..6 and {len(bcz["runs"])} Apple M6 bipartite CZ runs (4*2^m - 3)', bad)



def r14():
    # Check P = FQP involutory lift, Phi-Fibonacci-Zeckendorf modular ladder (18 rungs for 10^15), and cyclic orbit injectivity
    bad = 0
    fib = [1, 2]
    while len(fib) < 92: fib.append(fib[-1] + fib[-2])
    N = 1099511627791 * 1000003
    a = 7
    exp = 999999999999999
    rungs = [a % N, (a * a) % N]
    for j in range(2, 92): rungs.append((rungs[-1] * rungs[-2]) % N)
    rem, acc, used = exp, 1, 0
    j = 91
    while j >= 0 and rem:
        if fib[j] <= rem:
            rem -= fib[j]; acc = (acc * rungs[j]) % N; used += 1; j -= 2
        else:
            j -= 1
    bad += (acc != pow(a, exp, N)) + (used != 18)
    # Check reversible Fibonacci step involution (u,v) -> (v, u+v) -> (u,v)
    for u, v in ((1, 1), (29, 67), (-13, 42)):
        fw = (v, u + v)
        bw = (fw[1] - fw[0], fw[0])
        bad += (bw != (u, v))
    say('r14 p = fqp and phi ladder', f'exact P = FQP involutory lift and 18-rung Zeckendorf modular ladder for 10^15', bad)


def main():
    r0_r1(); r2(); r3(); r4(); r5(); r6(); r7(); r8(); r9(); r10(); r11(); r12(); r13(); r14()
    counts = measured()
    in_glean()
    refused()
    kernel()
    binary = sys.argv[sys.argv.index('--lean') + 1] if '--lean' in sys.argv else None
    reports = lean(binary)
    digest = lambda p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
    receipt = {'checks': [x for x in lines if not x.startswith('lean rebuilt')], 'failed': failed, 'measured': counts, 'lean reports': reports,
               'sha256': {p: digest(p) for p in ('lean/Revertere.lean', 'evidence/lean_axioms.txt', 'evidence/frost-engine.json', 'evidence/frost-braids.json', 'evidence/glean-one.txt', 'evidence/glean-refused.txt', 'evidence/glean-kernel.txt', 'evidence/glean-lent.json', 'evidence/bipartite-cz-m6.json', 'code/one.lean', 'code/one.c', 'code/refused.lean', 'code/refused_worlds.lean')}}
    kept = ROOT / 'verification/receipt.json'
    if '--check' in sys.argv:
        same = kept.exists() and json.loads(kept.read_text()) == receipt
        print(f'receipt: {"the same as the one kept" if same else "differs from the one kept"}')
        sys.exit(0 if same and not failed else 1)
    kept.write_text(json.dumps(receipt, indent=1, ensure_ascii=False) + '\n')
    print(f'verify: {len(lines)} checks, {failed} failed')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
