# mathematics

an archive of mathematics and Lean 4 proofs by **🜘lmtlssss🜐**.

[read the paper at aquarius lab](https://aquariuslab.org/#paper) · [glean](https://git.colony.technology/glean)


## [revertere harmonia](mathematics/discrete-mathematics/revertere-harmonia/)

harmonic programming linguistics for reversible state computation

26 December 2026 · version 1.4.3 · [DOI 10.5281/zenodo.25673336](https://doi.org/10.5281/zenodo.25673336) · [PDF](mathematics/discrete-mathematics/revertere-harmonia/paper.pdf)

BQP ⊆ FQP = P

one sentence of Heraclitus runs through the paper: what is at variance with itself agrees with itself, a back-turning harmony, as of the bow and the lyre. the paper sets out a language in which every sentence is strung that way. a place holds a number, a letter turns one place by what other places say, and a word is letters in order. a lawful word followed by its way back, the same word read backwards with every letter inverted, leaves every place as it was. the language is glean, the law language of softspace, and the fifteen theorems are its grammar. R14 compiles the question with the law and counts the work of a uniform implementation of the answer.

[theorems R0 to R14](mathematics/discrete-mathematics/revertere-harmonia/lean/Revertere.lean) · [verification](mathematics/discrete-mathematics/revertere-harmonia/VERIFICATION.md) · [internet-draft](https://datatracker.ietf.org/doc/draft-lmtlssss-glean/00/) · [4k plate](mathematics/discrete-mathematics/revertere-harmonia/figures/00-cover-4k.png) · [release](https://github.com/lmtlssss/math/releases/tag/revertere-harmonia-v1.4.3)

### the answer and the return

ask for one bit. two machines give the right answer every time. one gives back the wire it borrowed. the other turns it over. both actions have an inverse. the full action tells me the answer. even the exact probability of the answer leaves out which machine gave the wire back as it was.

[the companion proof](proofs/lean/question.lean) lifts the reading of any finite circuit in the model, including an acceptance probability. a threshold applied to that reading has the same result. the order compares what each record can tell you. R14(a) also asks for a uniform implementation of the answer within its step allowance. run `make Lean-revertere` with Lean 4.35.0.

## [ternary braiding of ordered dimensions](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/)

Lean proven solution to distinguishing classically indistinguishable quantum states

26 December 2026 · version 1.1.2 · [DOI 10.5281/zenodo.25673335](https://doi.org/10.5281/zenodo.25673335) · [PDF](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/paper.pdf)

give me any one of the threads. I can tell you which way I braided the entire thing from that one thread, give it back to you and you can hand me any other one and ask me again. if you had cut the very same thread out and given me all the rest of them I couldn’t have told you. I give the two preparations, the operation that puts the answer on a thread of your choice and the inverse that returns the preparation intact. I then use the same operation to bind an arbitrary number of walkers with a two-body interaction. leave any two or more of them, short of the whole group. given enough room, the probability of finding all the remaining walkers within any fixed distance of one another goes to zero. now let three threads run to infinity. I get the same answer and the same state back by reversing the phase at the first point of each thread and reversing the walk. I prove the agreement in Lean. where the threads take hold of the graph determines how well I can find a marked vertex.

[theorem 1](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/Distinguish.lean) · [the inverse](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/Reversal.lean) · [theorem 2](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/Brunnian.lean) · [theorem 3](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/ThreadTheorem.lean) · [theorem 4](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/Independent.lean) · [4k plate](mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/figures/00-cover-4k.png)

## [hyper-organization via bijective abilitesophi](mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/)

proof of the tight quantum query complexity of Shannon entropy estimation at fixed additive precision

26 December 2026 · version 1.2.2 · [DOI 10.5281/zenodo.25673334](https://doi.org/10.5281/zenodo.25673334) · [PDF](mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/paper.pdf)

I set one wire and toss a fair coin for each of the others. I can arrange the wires reversibly so that you can leave any one of them out and read independent fair coins on all the rest. one complete reading tells you which way I set the first wire. I ask how far a relation can travel in this sense, then how often I have to let you back into the machine to read a single number. for Shannon entropy I get two prices for the reading. one comes from a small share of the probability divided among many places. the other comes from moving the share itself. I get $\Theta(\sqrt{N/\varepsilon}+(\ln N)/\varepsilon)$ queries for an error of $\varepsilon$ bits on $N$ labels. the proof in Lean begins with a blank register and ends with the probability of reading the right interval.

[theorem 4](mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean/JointPrice.lean) gives the tight quantum query bound. for $N\ge 2$ and any fixed $0<\varepsilon\le 1/32$ bits, it reduces to $\Theta(\sqrt N)$. a query applies the purification unitary or its inverse. the estimate succeeds with probability at least $2/3$.

## aquarius♒︎lab

[Aquarius: Exact Reading and Writing in a Closed Circulation](https://aquariuslab.org/#paper)

26 December 2026 · version 2.2.4 · [DOI 10.5281/zenodo.25673333](https://doi.org/10.5281/zenodo.25673333) · [all versions](https://doi.org/10.5281/zenodo.24620018) · [paper and Lean source](https://github.com/aquariuslab/pulsar/tree/main/paper)

a closed circulation carries a computation through repeated returns. theorem A18(c) states when a change of medium preserves the computation. theorem A27 gives the work saved by a valid local collision certificate, proves momentum conservation for coupled pods, and separates the predictable trajectory from the new information that crosses the boundary.

the [pulsar 1.0.0 release](https://github.com/aquariuslab/pulsar/tree/0db53aebb83324ff31d85c77280a76dac56b9aee) records 659 theorem and lemma entries across 42 Lean 4.35.0 files in the combined aquarius and pulsar proof trees.

### earlier measurements and simulations

2 december 2026 · version 1.8.0 · concept doi: [10.5281/zenodo.24620018](https://doi.org/10.5281/zenodo.24620018) (v1.8.0: [10.5281/zenodo.24756098](https://doi.org/10.5281/zenodo.24756098))

version 1.8.0 unifies eleven papers from this archive into one boundary-locked reversible architecture (theorems a0 to a19, including `A19_nested_boundary_erasure`): nesting erasure-free reversible computers inside one fixed boundary locks mandatory landauer cost to the boundary cut while scaling interior computation across 15 orders of magnitude on stock gpus today (`4.76e10 TOPS/W` crt at flat `22.04 mJ` pass, `57.585` bits/particle, `405x` epfl `twenty`) and to `23,400 TOPS/W` gross int8 (`11.7M TOPS/W` gate-level, `6.7M x` tesla t4) in 300 k monocrystalline sapphire simulation. all 148 lean 4.35.0 declarations across 18 modules are machine-checked on standard axioms alone with zero sorry (proved).

## spectral twins contraction

[observation-relative contraction and constructive frontier solving for spectral exact-one twins](mathematics/discrete-mathematics/spectral-twins-contraction/)

1 december 2026 · version 1.1.1 · doi: [10.5281/zenodo.24728012](https://doi.org/10.5281/zenodo.24728012) (concept: [10.5281/zenodo.24724860](https://doi.org/10.5281/zenodo.24724860))

certifies Rooke Alan Poole's nullity-one spectral--Smith twins (`PST-009-U`, `PST-009-S`), explains the invariant collision structurally under observation-relative exact state contraction (`ᑕ._G`, *the unifier* T4/T6, *Aquarius* A10/A18(c)) via an explicit balanced-ternary witness in `{-1, 0, +1}^9`, and proves a constructive permutation-invariant trit-ceiling frontier automaton solving arbitrary rank and nullity alongside new nullity-two twins (`HNC-009-U`, `HNC-009-M`). all 25 Lean 4.35.0 declarations across theorems s1 to s8 are machine-checked on the standard axioms alone with zero sorry.

## winding and mirrored

[winding and mirrored: exact two-sheet geometry on the hilbert ring](mathematics/discrete-mathematics/winding-and-mirrored/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618375](https://doi.org/10.5281/zenodo.24618375)

the hilbert map and its mirror image join into one closed hamiltonian cycle of the periodic rectangle, which winds once around the periodic direction; the mirror carries it onto its reversal. on this ring a vector field splits into torsion, drive and a retained global component, and a pulse across the seam has divergence +q on one sheet and −q on the other. all eleven theorems are proved in lean 4.

## the unifier

[the unifier: exact state contraction on the hydrostatic inertia plane](mathematics/discrete-mathematics/unifier/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618372](https://doi.org/10.5281/zenodo.24618372)

every function factors through the exact contraction of its own observations, uniquely up to unique bijections, and its cost is the length of its trit key. every ordered decision retains one of three states. all thirty theorems are proved in lean 4.

## ᑕ. · exact state contraction (taa)

[definition, theorem, paper and exact verifier](mathematics/discrete-mathematics/exact-state-contraction/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618368](https://doi.org/10.5281/zenodo.24618368)

an observation-relative state quotient preserves finite traces. retained affine costs compose with their complete cross-terms. the paper proposes ᑕ. as a term for the exact contraction contract.

## algebra

[exact nonnegative rank of a twelve-state composition tensor](mathematics/algebra/twelve-state-composition-tensor/)  
26 october 2026 · version 1.0.0 · doi: [10.5281/zenodo.23678773](https://doi.org/10.5281/zenodo.23678773)

the nonnegative rank of a specified twelve-element monoid's composition tensor is 35. the paper gives the decomposition, matching lower bounds, and an exact verifier.

## discrete mathematics

[a three-bit boundary for cyclic boolean–modular inversion](mathematics/discrete-mathematics/three-bit-cyclic-inversion/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618370](https://doi.org/10.5281/zenodo.24618370)

three initial bits determine every preimage of a cyclic boolean–modular map. the complete inverse uses at most eight boundary assignments and 8w local bit updates. an explicit periodic family proves the eight-preimage bound sharp.

## twenty signed products

[twenty signed products for a twelve-state composition tensor](mathematics/algebra/twenty-signed-products/)  
28 november 2026 · version 1.1.0

an explicit twenty-term signed construction for the twelve-state tensor. the real rank lies between 18 and 20. the exact nonnegative tensor-power rank is 35^q, and the signed construction uses at most 20^q products. doi: [10.5281/zenodo.24618344](https://doi.org/10.5281/zenodo.24618344).

## exact counting

[exact counting for a boolean–modular equation with bounded tap span](mathematics/discrete-mathematics/bounded-tap-span-counting/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618362](https://doi.org/10.5281/zenodo.24618362)

a fixed tap span gives a finite nonlinear frontier for exact count-and-witness solving. the manuscript proves the state bound and cyclic closure, with a 256-bit example containing 5,784,112,988,160 solutions.

## affine inverse fibers

[affine fibers and a fibonacci bound for boolean–modular inversion](mathematics/discrete-mathematics/affine-carry-inversion/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618357](https://doi.org/10.5281/zenodo.24618357)

for any invertible binary-linear map, the complete boolean–modular inverse is a disjoint union of affine cells. two carry automata give a fibonacci signature bound and exact one-cell families.

## exact arithmetic states

[exact state complexity of two-stage addition](mathematics/discrete-mathematics/two-stage-addition/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618293](https://doi.org/10.5281/zenodo.24618293)

three fixed radix-b operands define exactly 5B-4 complete two-carry response functions. explicit normal forms attain the optimal fixed-length code, with a 35-bit code for 32-bit words and a distinct 42-bit independently queryable byte-stage contract.

## cascaded sum-and-carry functions

[exact counts of sum-and-carry functions for cascaded addition](mathematics/discrete-mathematics/cascaded-sum-carry/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618367](https://doi.org/10.5281/zenodo.24618367)

an exact all-stage, arbitrary-radix count and constructive minimum-length function code. three 32-bit additions retain every incoming-carry response in exactly 36 bits.

## matrix algebras

[two sparse binary operators with optimal generating length](mathematics/algebra/binary-operator-algebra/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618340](https://doi.org/10.5281/zenodo.24618340)

two sparse binary operators span the full 32-by-32 matrix algebra with products of length at most ten. ten is the minimum possible bound. a polynomial rank-one identity gives a second constructive proof.

## arithmetic automata

[ordered carry frontiers for parallel addition](mathematics/discrete-mathematics/shared-input-carry-frontiers/)  
28 november 2026 · version 1.1.0 · doi: [10.5281/zenodo.24618369](https://doi.org/10.5281/zenodo.24618369)

shared-input sums have a sharp ordered carry frontier of at most m+1 states. exact residual minimality and a linear-layer construction give an exact counter and least witness for arbitrary input and output bit masks.

## analysis

### cyclic-shift energies: minimal state and cyclotomic gaps

[paper and exact source](mathematics/analysis/cyclic-shift-energies/README.md) · [doi](https://doi.org/10.5281/zenodo.23897127) · [release](https://github.com/lmtlssss/math/releases/tag/cyclic-shift-energies-v1.0.0)

a cyclotomic divisibility criterion decides equality in an integer-occupancy spectral bound. at prime periods, algebraic norms yield a quantitative positive gap for nonflat spectra. the bound is attained at exactly five occupancies in a complete 210-state example. minimal linear state and retained-potential identities supply the representation framework.

### robust amplitude elimination and exact lattice-phase selection

[paper and exact source](mathematics/analysis/homogeneous-amplitude-elimination/README.md) · [doi](https://doi.org/10.5281/zenodo.24618350) · [original release 1.0.0](https://github.com/lmtlssss/math/releases/tag/homogeneous-amplitude-elimination-v1.0.0)

a complete exact selection law for a translating common lattice reduces finite robust designs to residue cells and affine envelopes. it gives rational selection probabilities, expected optima and boundary decisions. a four-design example separates the continuous winner from the phase-selection probabilities. a second theorem proves persistent reversal under arbitrarily fine lattice refinement.

### sharp observation bounds and minimal peak horizons for damped recurrences

[paper and exact source](mathematics/analysis/damped-recurrence-certificates/README.md) · [doi](https://doi.org/10.5281/zenodo.23900237) · [release](https://github.com/lmtlssss/math/releases/tag/damped-recurrence-certificates-v1.0.1)

exact coefficient inequalities classify the stable conjugate-root recurrences with minimal uniform peak horizon two or three. a symmetric observation hexagon supplies necessity and sufficiency. an explicit rational boundary example has shortest uniform horizon three. sharp observation constants, rational adaptive certificates and exact stein sums accompany the new coefficient-region result.

### Affine Cycles: Exact Cut Defects and Minimal Retained State

[paper and exact source](mathematics/analysis/affine-cycles/README.md) · [DOI](https://doi.org/10.5281/zenodo.25673332) · [original release 1.0.0](https://github.com/lmtlssss/math/releases/tag/affine-cycles-v1.0.0)

a transported cyclic cut changes the accumulated affine cost by the prefix-cost row applied to the full-cycle displacement. exact rank formulas give the minimum linear summaries for all cut defects and all transported cut totals. an affine consistency criterion includes cut-invariant cycles without fixed points. polynomial derivative coefficients extend the minimum-state result.

## download the original 4k mathematical figures

each file is the full **3840 × 2705** native png, also archived on zenodo.

- [observation-relative contraction for spectral exact-one twins / full 4k png](mathematics/discrete-mathematics/spectral-twins-contraction/figures/00-cover-4k.png) · [zenodo](https://doi.org/10.5281/zenodo.24728012)
- [cyclic-shift energies: minimal state and cyclotomic gaps / full 4k png](mathematics/analysis/cyclic-shift-energies/figures/00-cover-4k.png) · [zenodo](https://doi.org/10.5281/zenodo.23897127)
- [robust amplitude elimination and exact lattice-phase selection / full 4k png](mathematics/analysis/homogeneous-amplitude-elimination/figures/00-cover-4k.png) · [zenodo](https://doi.org/10.5281/zenodo.24618350)
- [sharp observation bounds and minimal peak horizons for damped recurrences / full 4k png](mathematics/analysis/damped-recurrence-certificates/figures/00-cover-4k.png) · [zenodo](https://doi.org/10.5281/zenodo.23900237)
- [Affine Cycles: Exact Cut Defects and Minimal Retained State / full 4k png](mathematics/analysis/affine-cycles/figures/00-cover-4k.png) · [Zenodo](https://doi.org/10.5281/zenodo.25673332)
