/-
Copyright 2025 The Formal Conjectures Authors.
Modifications copyright 2026 Max Guillabert, Co-founder, CRX.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 413(ii) and Lau's Theorem 1.3

A natural number `n` is an `ε`-barrier for `ω`, the number of distinct prime divisors, if
`m + ε · ω(m) ≤ n` for all `m < n`. Part (ii) of Erdős Problem 413
(https://www.erdosproblems.com/413) asks whether some `ε > 0` has infinitely many `ε`-barriers.

`IsBarrier` and `erdos_413.parts.ii` are copied from google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/413.lean` (Apache-2.0). `lau_theorem_1_3` is Theorem 1.3 of
C. F. Lau, *On the Number of Prime Factors of Consecutive Integers*, arXiv:2604.15042v2 (2026).
-/

@[expose] public section

open ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Erdos413

/-- `IsBarrier f n` means `n` is a barrier for the real-valued function `f`,
i.e. `(m : ℝ) + f m ≤ (n : ℝ)` for all `m < n`. -/
def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, (m : ℝ) + f m ≤ n

/-- Erdős Problem 413(ii): there is some `ε > 0` with infinitely many `ε`-barriers for `ω`. -/
theorem erdos_413.parts.ii :
    ∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite := by
  sorry

/-- Lau, Theorem 1.3: for some `C > 0`, infinitely many `N > 0` satisfy
`ω(N - k) ≤ Ω(N - k) ≤ C log k` for every `1 < k < N`. -/
theorem lau_theorem_1_3 : ∃ C > (0:ℝ), {N : ℕ | 0 < N ∧ ∀ k : ℕ, 1 < k → k < N →
    (ω (N-k) : ℝ) ≤ Ω (N-k) ∧ (Ω (N-k):ℝ) ≤ C*Real.log k}.Infinite := by
  sorry

end Erdos413

end
