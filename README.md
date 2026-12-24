# A Lean proof of the B0 cut transition in the pinned m79 model

In the pinned m79 Pack/Cut formalization, for any Pack P and Cut c with P.r c = 0, there exists a Cut d with P.r d = 1 or P.r d = 2. This is a cut-existence theorem. It does not establish a cut-distance or exchange bound, B1, line colouring, the general order-15 case, or a solution to Erdős Problem #19.

`Challenge.lean` states the checked claim and its model entirely over Mathlib. A pack contains 13 distinct triples on `Fin 15`; distinct triples have at most one common point. A cut chooses a seven-point side A; W is its complement. `r` counts triples with two points in A and one in W. The proved declaration is `EFLF3.WeakCut.Pack.zeroToPositive_independentB0`. Its transitive Lean axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Build

```sh
lake exe cache get
lake --wfail build +EFLF3.WeakCut.B0IndependentFullAssembly
```

The Lean toolchain and Mathlib revision are pinned. The one intentional `sorry` in `Challenge.lean` is a statement placeholder for Comparator. The Solution is `EFLF3.WeakCut.B0IndependentFullAssembly` and does not import Challenge.

The analytic B0 context is in the v0.29 supplement to [Line Colouring of 15-Point Linear Spaces: Structural Reductions and Verified Cases](https://zenodo.org/records/25584985). The underlying Pack/Cut modules reused from the [public #19 source repository](https://github.com/nicogarrr/erdos-19-efl-n15/commit/51b8a92fb7cb4f6b4dd3b7f353f5cdb9c989c7dd) retain their MIT license. This project uses the MIT license. Lean and Mathlib keep their own licenses.
