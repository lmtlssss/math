#!/usr/bin/env python3
"""Exact finite checks for hyper-organization via bijective abilitesophi.

Run python3 verify.py to print the receipt, or python3 verify.py --check to
compare it to the published receipt.json. No packages or random inputs.

Failure modes tested before accepting a run:
  * a layer uses the same wire twice, oversteps an endpoint or grows too slowly
  * a word collides, the inverse fails or the parity readout changes
  * a probability mass changes or any cell in any marginal has the wrong weight
  * the first visible deficit, its area or total correlation has the wrong value
  * a uniform input yields a spurious detection

Bit zero is the least significant bit. The ordered weights give mass per
input word for bit zero equal to zero and one respectively. At a fixed n,
divide these weights by (w0 + w1) * 2**(n-1) to obtain probabilities.
"""

import argparse
import json
from collections import Counter
from pathlib import Path


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def schedule(n, geometry):
    """Each pair (a, b) means wire a receives a xor b. Wire b stays fixed."""
    layers = []
    width = 1
    while width < n:
        if geometry == "endpoint":
            layer = [(width - 1, width)]
        else:
            layer = [(i, width + i) for i in range(min(width, n - width))]
        wires = [j for pair in layer for j in pair]
        require(len(set(wires)) == len(wires) and max(wires) < n, "wires", layer)
        layers.append(layer)
        width += len(layer)
    return layers


def apply(word, layer):
    for a, b in layer:
        word ^= ((word >> b) & 1) << a
    return word


def marginals(n, width, words, sizes, laws, counts):
    """Count every assignment on every subset, including zero-mass cells."""
    size = 1 << n
    support = (1 << width) - 1
    visible = [[0] * (n + 1) for _ in laws]
    for mask in range(size):
        k = sizes[mask]
        contains = mask & support == support
        # Count input words by their projected output and initial low bit.
        zeros, ones = [0] * size, [0] * size
        for x in range(0, size, 2):
            zeros[words[x] & mask] += 1
            ones[words[x + 1] & mask] += 1
        counts["subsets"] += 1
        counts["projected_cells"] += 1 << k
        for i, weights in enumerate(laws):
            total = sum(weights) << (n - 1)
            mass, biased = 0, False
            cell = mask
            while True:
                observed = weights[0] * zeros[cell] + weights[1] * ones[cell]
                if contains:
                    parity = sizes[cell & support] % 2
                    expected = weights[parity] << (n - k)
                else:
                    expected = total >> k
                require(observed == expected, "cell", n, width, mask, cell, weights)
                mass += observed
                biased |= (observed << k) != total
                if cell == 0:
                    break
                cell = (cell - 1) & mask
            require(mass == total, "mass", n, mask, weights)
            visible[i][k] += biased
    for weights, profile in zip(laws, visible):
        if weights[0] == weights[1]:
            require(not any(profile), "uniform control", profile)
            continue
        # Each biased marginal splits its cells equally into the two weights.
        # Its entropy deficit is exactly delta = 1 - h2(p). Hence D_k/delta
        # is the indicator that at least one k-subset has a biased marginal.
        require([k for k, v in enumerate(profile) if v] == list(range(width, n + 1)),
                "visibility", profile)
        require(profile[:-1].count(0) == width, "area", profile)
        # Total correlation = full deficit - sum of singleton deficits.
        tc_units = 1 - profile[1]
        require(tc_units == int(width > 1), "total correlation", tc_units)


def run():
    laws = [(1, 0), (3, 1), (1, 1)]
    counts, sample = Counter(), {}
    for n in range(1, 11):
        size = 1 << n
        sizes = [bin(x).count("1") for x in range(size)]
        for geometry in ("doubling", "endpoint"):
            layers = schedule(n, geometry)
            depth = len(layers)
            require(depth == ((n - 1).bit_length() if geometry == "doubling" else n - 1),
                    "depth", geometry, n)
            trajectory = layers + layers[::-1]
            words, widths = list(range(size)), []
            for t in range(len(trajectory) + 1):
                if t:
                    words = [apply(x, trajectory[t - 1]) for x in words]
                d = min(t, 2 * depth - t)
                width = min(n, 1 << d) if geometry == "doubling" else d + 1
                widths.append(width)
                require(sorted(words) == list(range(size)), "permutation", n, t)
                for x, y in enumerate(words):
                    require(sizes[y & ((1 << width) - 1)] % 2 == (x & 1), "parity", n, t, x)
                    z = y
                    for layer in reversed(layers[:d]):
                        z = apply(z, layer)
                    require(z == x, "inverse", geometry, n, t, x)
                marginals(n, width, words, sizes, laws, counts)
                counts["snapshots"] += 1
                counts["word_inverse_checks"] += size
            require(words == list(range(size)), "round trip", n, geometry)
            if n == 10:
                sample[geometry] = widths
    counts["weighted_cell_checks"] = len(laws) * counts["projected_cells"]
    counts["weighted_marginals"] = len(laws) * counts["subsets"]
    return {
        "schema": "abilitesophi.finite.v1",
        "n_inclusive": [1, 10],
        "weights_for_initial_bit": laws,
        "counts": counts,
        "n10_forward_and_reverse_support": sample,
        "result": "pass",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with receipt.json")
    args = parser.parse_args()
    report = json.dumps(run(), indent=2, sort_keys=True)
    if args.check:
        receipt = Path(__file__).with_name("receipt.json")
        require(json.loads(report) == json.loads(receipt.read_text()), "receipt mismatch")
    print(report)
