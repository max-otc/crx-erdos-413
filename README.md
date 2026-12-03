# crx-erdos-413: Erdős Problem 413(ii) in Lean

Lean 4 proof of `erdos_413.parts.ii` from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/413.lean): there is `ε > 0` such that infinitely many `n` are `ε`-barriers for `ω`.

The theorem is C. F. Lau's: *On the Number of Prime Factors of Consecutive Integers*, [arXiv:2604.15042v2](https://arxiv.org/abs/2604.15042v2), Theorem 1.3. This repository formalises Lau's proof. It is not a new result. Part (i) of [Erdős Problem 413](https://www.erdosproblems.com/413) remains open.

Formalisation: Max Guillabert, Co-founder, [CRX](https://crxfx.com).

- `Proof.lean`: the whole development; it imports Mathlib only.
- `Challenge.lean`: the two statements, over Mathlib alone. `Solution.lean`: their proofs, from `Proof.lean`.
- `Erdos413.erdos_413.parts.ii`: the Formal Conjectures statement, with `IsBarrier` copied unchanged.
- `Erdos413.lau_theorem_1_3`: Lau's Theorem 1.3.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Lean v4.35.0, Mathlib `56a005855ea1`. Build: `lake exe cache get && lake build` (about 8 GB of memory).

## Repaired steps

Some printed steps of the paper do not hold as stated, including the step behind (6.9). Each is replaced by a correct argument. Every replacement carries "Repair" in its docstring.

## Credit

- C. F. Lau: the theorem and the method.
- Ibrahim Mian and Shayaan Siddique (Millennium Research), [ibrahimmian36/Signifer](https://github.com/ibrahimmian36/Signifer), `Reduction.lean` (Apache-2.0): the reduction from Lau's bound to the barrier statement, adapted as listed in the header of `Proof.lean`.
- The Formal Conjectures authors (Apache-2.0): `IsBarrier` and the statement.

## Use of AI

The repairs and the Lean formalisation were produced with AI models in a process run by [CRX](https://crxfx.com). The Lean kernel checks the proof. No human mathematician has yet checked the repairs.

Licence: Apache-2.0.
