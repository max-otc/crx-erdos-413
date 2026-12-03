/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Millennium Research (Ibrahim Mian, Shayaan Siddique).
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
# Erdős Problem 413(ii) through Lau's Theorem 1.3

* Theorem and method: C. F. Lau, *On the Number of Prime Factors of Consecutive
  Integers*, arXiv:2604.15042v2 (2026), Theorem 1.3. This file follows Lau's sieve
  and repairs printed steps. Each repaired step is marked "Repair" in its docstring.
* `IsBarrier` and the statement of `erdos_413.parts.ii` are copied unchanged from
  google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/413.lean`
  (Apache-2.0). Change: the `sorry` is replaced by a proof.
* `LauBound`, `isBarrier_Omega_of_lauBound`, `isBarrier_omega_of_lauBound`,
  `infinite_image_pred` and `part_ii_of_lau` are adapted from ibrahimmian36/Signifer,
  `Reduction.lean` (Apache-2.0). Changes, 3 December 2026: `omega_le_Omega` is
  replaced by an inline proof, the `Set.diff` lemmas by `Set.sdiff` lemmas, and
  `bigOmega_variant_of_lau` is removed.
* The repairs and the Lean formalisation were produced with AI models in a process
  run by CRX.
-/


public section

namespace Erdos413.Lau.Repair

open Finset MeasureTheory

/-- Repair of (6.9). A support of size r has coefficient 1−r in the
normalized ordinary Euler factor. In particular, singleton terms vanish. -/
theorem ordinary_factor_expansion {ι : Type*} (s : Finset ι) (a h : ι → ℂ)
    (hh : ∀ i ∈ s, a i * (1 + h i) = h i) :
    (1 - ∑ i ∈ s, a i) * (∏ i ∈ s, (1 + h i)) =
      ∑ u ∈ s.powerset, (1 - (u.card : ℂ)) * ∏ i ∈ u, h i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hold := ih (fun j hj => hh j (mem_insert_of_mem hj))
    have hnew := hh i (mem_insert_self i s)
    let m := fun u : Finset ι => ∏ j ∈ u, h j
    have hins : (∑ u ∈ s.powerset, (1 - ((insert i u).card : ℂ)) * m (insert i u)) =
        h i * ((∑ u ∈ s.powerset, (1 - (u.card : ℂ)) * m u) - ∏ j ∈ s, (1 + h j)) := by
      rw [Finset.prod_one_add, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro u hu
      have hnot : i ∉ u := fun h => hi (mem_powerset.mp hu h)
      simp only [m, card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, prod_insert hnot]
      ring
    rw [sum_insert hi, prod_insert hi, sum_powerset_insert hi]
    change _ = _ + ∑ u ∈ s.powerset, (1 - ((insert i u).card : ℂ)) * m (insert i u)
    rw [hins]
    change _ = _ + h i * ((∑ u ∈ s.powerset, (1 - (u.card : ℂ)) * ∏ j ∈ u, h j) - _)
    rw [← hold]
    linear_combination -(∏ j ∈ s, (1+h j)) * hnew

/-- Repair of (6.9). Signed integration at untouched coordinates incurs
the absolute-integral loss only on the support of the perturbation. -/
theorem integral_supported_product_le
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, SigmaFinite (μ i)] (u : Finset ι) (g m : ι → X → ℂ) (A : ι → ℝ) (B : ℝ)
    (hg : ∀ i, Integrable (g i) (μ i))
    (hsigned : ∀ i, ‖∫ x, g i x ∂μ i‖ ≤ A i)
    (habs : ∀ i, (∫ x, ‖g i x‖ ∂μ i) ≤ B * A i)
    (hunit : ∀ i, i ∉ u → ∀ x, m i x = 1)
    (hbound : ∀ i ∈ u, ∀ x, ‖m i x‖ ≤ 1)
    (hm : ∀ i, AEStronglyMeasurable (m i) (μ i)) :
    ‖∫ x : ι → X, ∏ i, (g i (x i) * m i (x i)) ∂Measure.pi μ‖ ≤
      B ^ u.card * ∏ i, A i := by
  classical
  rw [integral_fintype_prod_eq_prod (fun i t => g i t * m i t), norm_prod]
  calc
    _ ≤ ∏ i, ((if i ∈ u then B else 1) * A i) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ u
      · rw [ite_eq_left hi]
        have hj : ∀ x, ‖g i x * m i x‖ ≤ ‖g i x‖ := fun x => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hbound i hi x)
        have hint := (hg i).norm.mono' ((hg i).aestronglyMeasurable.mul (hm i))
          (Filter.Eventually.of_forall hj)
        exact (norm_integral_le_integral_norm _).trans
          ((integral_mono hint.norm (hg i).norm hj).trans (habs i))
      · simpa [hi, hunit i hi] using hsigned i
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      simp

end Erdos413.Lau.Repair

open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Erdos413.Lau

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Under Lau's fourth-power congruence, subtracting a shift of valuation below four
preserves the shift's valuation. -/
theorem factorization_sub_eq {N k p : ℕ} (hk : 0 < k) (hkN : k < N)
    (hp : p.Prime) (hN : p ^ 4 ∣ N) (h : ¬ p ^ 4 ∣ k) :
    (N - k).factorization p = k.factorization p := by
  have hm : N - k ≠ 0 := by omega
  have hk4 : k.factorization p < 4 := by
    simpa only [hp.pow_dvd_iff_le_factorization hk.ne', not_le] using h
  have hiff (a : ℕ) (ha : a ≤ 4) :
      a ≤ (N - k).factorization p ↔ a ≤ k.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hm, ← hp.pow_dvd_iff_le_factorization hk.ne']
    exact Nat.dvd_sub_iff_right hkN.le ((pow_dvd_pow p ha).trans hN)
  have low := (hiff (k.factorization p) (by omega)).mpr le_rfl
  have high : ¬ k.factorization p + 1 ≤ (N - k).factorization p := fun ha =>
    Nat.not_succ_le_self _ ((hiff (k.factorization p + 1) (by omega)).mp ha)
  omega

/-- Number of distinct prime divisors in the half-open interval (u,v]. -/
noncomputable def distinctBetween (m : ℕ) (u v : ℝ) : ℕ :=
  ∑ p ∈ m.primeFactors, if u < (p : ℝ) ∧ (p : ℝ) ≤ v then 1 else 0

/-- Extra occurrences of these primes after their first occurrence. -/
noncomputable def repeatsBetween (m : ℕ) (u v : ℝ) : ℕ :=
  ∑ p ∈ m.primeFactors,
    if u < (p : ℝ) ∧ (p : ℝ) ≤ v then m.factorization p - 1 else 0

/-- Small-prime multiplicity in excess of the shift's multiplicity. -/
noncomputable def smallExcess (m k : ℕ) (w : ℝ) : ℕ :=
  ∑ p ∈ m.primeFactors,
    if (p : ℝ) ≤ w ∧ p ^ 4 ∣ k then m.factorization p - k.factorization p else 0

/-- Prime factors above the cut, counted with multiplicity. -/
noncomputable def largeMultiplicity (m : ℕ) (T : ℝ) : ℕ :=
  ∑ p ∈ m.primeFactors, if T < (p : ℝ) then m.factorization p else 0

private lemma sum_factorization_le_Omega (s : Finset ℕ) (k : ℕ) :
    ∑ p ∈ s, k.factorization p ≤ Ω k := by
  calc
    _ ≤ ∑ p ∈ s ∪ k.primeFactors, k.factorization p :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Ω k := by
      rw [cardFactors_eq_sum_factorization]
      exact (Finsupp.sum_of_support_subset k.factorization
        (s := s ∪ k.primeFactors) Finset.subset_union_right (fun _ v => v)
        (by simp)).symm

/-- Backward version of the prime-size split at Lau, lines 166–191.
The bounds also cover overlapping or empty cutoff intervals. -/
theorem cardFactors_sub_le_split {N k : ℕ} (hk : 0 < k) (hkN : k < N)
    (w R T : ℝ) (hW : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ w → p ^ 4 ∣ N) :
    Ω (N - k) ≤ Ω k + distinctBetween (N-k) w R + distinctBetween (N-k) R T
      + repeatsBetween (N-k) w T + smallExcess (N-k) k w + largeMultiplicity (N-k) T := by
  let m := N - k
  have perPrime (p : ℕ) (hp : p ∈ m.primeFactors) :
      m.factorization p ≤ k.factorization p +
        (if w < (p : ℝ) ∧ (p : ℝ) ≤ R then 1 else 0) +
        (if R < (p : ℝ) ∧ (p : ℝ) ≤ T then 1 else 0) +
        (if w < (p : ℝ) ∧ (p : ℝ) ≤ T then m.factorization p - 1 else 0) +
        (if (p : ℝ) ≤ w ∧ p ^ 4 ∣ k then m.factorization p - k.factorization p else 0) +
        (if T < (p : ℝ) then m.factorization p else 0) := by
    by_cases hs : (p : ℝ) ≤ w
    · by_cases h4 : p ^ 4 ∣ k
      · rw [ite_eq_left (And.intro hs h4)]
        omega
      · have hprime := Nat.prime_of_mem_primeFactors hp
        have he : m.factorization p = k.factorization p :=
          factorization_sub_eq hk hkN hprime (hW p hprime hs) h4
        omega
    · by_cases hl : T < (p : ℝ)
      · rw [ite_eq_left hl]
        omega
      · have hwt := And.intro (lt_of_not_ge hs) (le_of_not_gt hl)
        rw [ite_eq_left hwt]
        by_cases hr : (p : ℝ) ≤ R
        · rw [ite_eq_left (And.intro (lt_of_not_ge hs) hr)]
          omega
        · rw [ite_eq_left (And.intro (lt_of_not_ge hr) (le_of_not_gt hl))]
          omega
  have hsum := Finset.sum_le_sum perPrime
  simp only [Finset.sum_add_distrib] at hsum
  have hbase := sum_factorization_le_Omega m.primeFactors k
  change Ω m ≤ Ω k + distinctBetween m w R + distinctBetween m R T +
    repeatsBetween m w T + smallExcess m k w + largeMultiplicity m T
  rw [cardFactors_eq_sum_factorization (n := m)]
  simp only [Finsupp.sum, Nat.support_factorization, distinctBetween,
    repeatsBetween, smallExcess, largeMultiplicity]
  omega

/-- Each factor above T costs at least log T in the logarithm of the integer. -/
theorem largeMultiplicity_mul_log_le (m : ℕ) {T : ℝ} (hT : 0 < T) :
    (largeMultiplicity m T : ℝ) * Real.log T ≤ Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, largeMultiplicity, Nat.cast_sum, Finset.sum_mul]
  change (∑ p ∈ m.primeFactors, _) ≤ ∑ p ∈ m.primeFactors, _
  refine Finset.sum_le_sum fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_cases h : T < (p : ℝ)
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hT h.le) (by positivity)
  · rw [ite_eq_right h, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Real Filter MeasureTheory
open scoped Topology

/-- Sum of reciprocal primes in (a,b]. Reversing the endpoints gives an empty sum. -/
noncomputable def primeReciprocals (a b : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (p : ℝ)⁻¹ * (if p.Prime then 1 else 0)

private lemma prime_count_sum (n : ℕ) :
    (∑ i ∈ Finset.Icc 0 n, if i.Prime then (1 : ℝ) else 0) = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Nat.range_succ_eq_Icc_zero, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rfl

/-- The upper estimate needed in Lau, lines 192–201, follows from Chebyshev
by partial summation. The endpoints satisfy a ≤ b in this formula. -/
theorem primeReciprocals_le_of_pi {a b D : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hπ : ∀ t ∈ Set.Icc a b, (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ D * t / log t) :
    primeReciprocals a b ≤
      D / log b + D * (log (log b) - log (log a)) := by
  let c : ℕ → ℝ := fun i => if i.Prime then 1 else 0
  have hb : 1 < b := ha.trans_le hab
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans_le hab
  have point {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) := by
    intro t ht
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity [point ht]))
  have abel := sum_mul_eq_sub_sub_integral_mul c (f := fun t : ℝ => t⁻¹) ha0.le hab
    (fun t ht => differentiableAt_inv (point ht).ne') (by
      rw [deriv_inv']
      exact hc.neg.integrableOn_Icc)
  change (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)⁻¹ * c n) ≤ _
  rw [abel, ← intervalIntegral.integral_of_le hab, deriv_inv']
  have hneg : (∫ t in a..b, -(t ^ 2)⁻¹ * ∑ i ∈ Icc 0 ⌊t⌋₊, c i) =
      -(∫ t in a..b, (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ)) := by
    simp_rw [neg_mul, show ∀ n : ℕ, ∑ i ∈ Icc 0 n, c i = (Nat.primeCounting n : ℝ)
      from prime_count_sum]
    exact intervalIntegral.integral_neg
  rw [hneg, sub_neg_eq_add]
  simp only [show ∀ n : ℕ, ∑ i ∈ Icc 0 n, c i = (Nat.primeCounting n : ℝ)
    from prime_count_sum]
  have ib : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ))
      volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    simpa only [show ∀ n : ℕ, ∑ i ∈ Icc 0 n, c i = (Nat.primeCounting n : ℝ)
      from prime_count_sum] using
      (integrableOn_mul_sum_Icc (m := 0) c ha0.le hc.integrableOn_Icc)
  have hlog : ∀ t ∈ Set.Icc a b, 0 < log t := fun t ht => log_pos (ha.trans_le ht.1)
  have ig : IntervalIntegrable (fun t : ℝ => D * (t⁻¹ / log t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 := (point ht).ne'
    have htL := (hlog t ht).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hI : (∫ t in a..b, (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ)) ≤
      ∫ t in a..b, D * (t⁻¹ / log t) := by
    refine intervalIntegral.integral_mono_on hab ib ig fun t ht => ?_
    calc
      _ ≤ (t ^ 2)⁻¹ * (D * t / log t) :=
        mul_le_mul_of_nonneg_left (hπ t ht) (by positivity)
      _ = _ := by field_simp [(point ht).ne', (hlog t ht).ne']
  rw [intervalIntegral.integral_const_mul, integral_inv_div_log ha hb] at hI
  have hb' : b⁻¹ * (Nat.primeCounting ⌊b⌋₊ : ℝ) ≤ D / log b := calc
    _ ≤ b⁻¹ * (D * b / log b) := mul_le_mul_of_nonneg_left (hπ b ⟨hab, le_rfl⟩) (by positivity)
    _ = _ := by field_simp [hb0.ne', (log_pos hb).ne']
  have ha' : 0 ≤ a⁻¹ * (Nat.primeCounting ⌊a⌋₊ : ℝ) := by positivity
  linarith

/-- Uniform reciprocal-prime estimate for all sufficiently large lower cutoffs. -/
theorem eventually_primeReciprocals_le :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, primeReciprocals a b ≤
      (log 4 + 1) / log b + (log 4 + 1) * (log (log b) - log (log a)) := by
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le
    (ε := 1) (by norm_num))
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (1 : ℝ)] with a ha ha1 b hab
  exact primeReciprocals_le_of_pi ha1 hab (fun t ht => hA _ (ha.trans ht.1))

end Erdos413.Lau
namespace FourthTail

open Finset

/-- Weight of an event on a finite set. -/
noncomputable def event (S : Finset ℕ) (weight : ℕ → ℝ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ n ∈ S, if P n then weight n else 0

private theorem allocate {ι : Type*} (I : Finset ι) (g : ι → ℕ) {m : ℕ}
    (hm : m ≤ ∑ i ∈ I, g i) :
    ∃ h : ι → ℕ, (∀ i, h i ≤ g i) ∧ (∑ i ∈ I, h i) = m := by
  classical
  induction I using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m = 0 := by simpa using hm
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [hm0]⟩
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha] at hm
    let j := min m (g a)
    have hrem : m - j ≤ ∑ i ∈ I, g i := by dsimp [j]; omega
    obtain ⟨v, hv, hsum⟩ := ih hrem
    refine ⟨Function.update v a j, ?_, ?_⟩
    · intro i
      by_cases hi : i = a
      · subst i
        simp [j]
      · simpa [Function.update_of_ne hi] using hv i
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : (∑ i ∈ I, Function.update v a j i) = ∑ i ∈ I, v i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := by rintro rfl; exact ha hi
        exact Function.update_of_ne hia j v
      rw [hs, hsum]
      dsimp [j]
      omega

/-- Weak compositions with fixed total, each coordinate bounded by that total. -/
noncomputable def shells (ι : Type*) [Fintype ι] (m : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : ι => Finset.range (m + 1))).filter fun h =>
    (∑ i, h i) = m

theorem shell_mem {ι : Type*} [Fintype ι] {h : ι → ℕ} {m : ℕ}
    (e : (∑ i, h i) = m) : h ∈ shells ι m := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), e⟩
  have hi : h i ≤ ∑ j, h j := Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) (Finset.mem_univ i)
  omega

theorem shell_total {ι : Type*} [Fintype ι] {h : ι → ℕ} {m : ℕ}
    (hh : h ∈ shells ι m) : (∑ i, h i) = m := by
  classical
  exact (Finset.mem_filter.mp hh).2

private theorem shell_weight (ι : Type*) [Fintype ι] (m : ℕ) :
    ((shells ι m).card : ℝ) * (3 / 4 : ℝ) ^ m ≤ 4 ^ Fintype.card ι := by
  classical
  let box := Fintype.piFinset (fun _ : ι => Finset.range (m + 1))
  have hsub : shells ι m ⊆ box := Finset.filter_subset _ _
  have geom : ∑ j ∈ Finset.range (m + 1), (3 / 4 : ℝ) ^ j ≤ 4 := by
    have hs := (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum
      (Finset.range (m + 1)) (fun i _ => pow_nonneg (by norm_num) i)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
    norm_num at hs ⊢
    exact hs
  calc
    ((shells ι m).card : ℝ) * (3 / 4 : ℝ) ^ m =
        ∑ h ∈ shells ι m, (3 / 4 : ℝ) ^ m := by simp [nsmul_eq_mul]
    _ = ∑ h ∈ shells ι m, (3 / 4 : ℝ) ^ (∑ i, h i) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [shell_total hh]
    _ ≤ ∑ h ∈ box, (3 / 4 : ℝ) ^ (∑ i, h i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ h ∈ box, ∏ i, (3 / 4 : ℝ) ^ h i := by
      refine Finset.sum_congr rfl fun h _ => ?_
      exact (Finset.prod_pow_eq_pow_sum Finset.univ h _).symm
    _ = ∏ _ : ι, ∑ j ∈ Finset.range (m + 1), (3 / 4 : ℝ) ^ j :=
      Finset.sum_prod_piFinset _ (fun (_ : ι) j => (3 / 4 : ℝ) ^ j)
    _ = (∑ j ∈ Finset.range (m + 1), (3 / 4 : ℝ) ^ j) ^ Fintype.card ι := by simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) geom _

private theorem shell_card (ι : Type*) [Fintype ι] {q : ℕ} (hr : Fintype.card ι ≤ q) :
    ((shells ι (24 * q)).card : ℝ) ≤ 4096 ^ q := by
  apply (mul_le_mul_iff_left₀ (show 0 < (3 / 4 : ℝ) ^ (24 * q) by positivity)).mp
  calc
    _ ≤ 4 ^ Fintype.card ι := shell_weight ι _
    _ ≤ (4 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ (4096 : ℝ) ^ q * (3 / 4 : ℝ) ^ (24 * q) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- A finite witness union turns the joint bounds into a bound on the sum. -/
theorem shell_cover {ι : Type*} [Fintype ι] (S : Finset ℕ) (weight : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ weight n) (X : ℕ → ι → ℕ) (m : ℕ) :
    event S weight (fun n => m ≤ ∑ i, X n i) ≤
      ∑ h ∈ shells ι m, event S weight (fun n => ∀ i, h i ≤ X n i) := by
  classical
  unfold event
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases hm : m ≤ ∑ i, X n i
  · rw [ite_eq_left hm]
    obtain ⟨v, hv, hs⟩ := allocate Finset.univ (X n) hm
    simpa only [ite_eq_left hv] using Finset.single_le_sum
      (f := fun h : ι → ℕ => @ite ℝ (∀ i, h i ≤ X n i) (Classical.propDecidable _) (weight n) 0)
      (fun h _ => by split_ifs <;> simp_all) (shell_mem hs)
  · rw [ite_eq_right hm]
    exact Finset.sum_nonneg fun h _ => by split_ifs <;> simp_all

/-- From the joint geometric bound in Lau (5.10), instantiated on the small primes.
Take q to be the integer part of log base two of k. -/
theorem small_prime_tail {ι : Type*} [Fintype ι] (S : Finset ℕ) (weight : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ weight n) (X : ℕ → ι → ℕ) {q k : ℕ} {δ : ℝ}
    (hq : 1 ≤ q) (hk : 0 < k) (hkq : (k : ℝ) ≤ 4 ^ q) (hr : Fintype.card ι ≤ q)
    (hδ : δ ≤ (1 / 2 : ℝ) ^ (24 * q))
    (hjoint : ∀ h : ι → ℕ, event S weight (fun n => ∀ i, h i ≤ X n i) ≤
      2 * ((1 / 2 : ℝ) ^ (∑ i, h i) + δ)) :
    event S weight (fun n => 24 * q ≤ ∑ i, X n i) ≤ 1 / (64 * (k : ℝ)^2) := by
  classical
  calc
    _ ≤ ∑ h ∈ shells ι (24 * q), event S weight (fun n => ∀ i, h i ≤ X n i) :=
      shell_cover S weight hw X _
    _ ≤ ∑ _h ∈ shells ι (24 * q), 4 * (1 / 2 : ℝ) ^ (24 * q) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have h1 := hjoint h
      rw [shell_total hh] at h1
      linarith
    _ = ((shells ι (24 * q)).card : ℝ) * (4 * (1 / 2 : ℝ) ^ (24 * q)) := by
      simp [nsmul_eq_mul]
    _ ≤ (4096 : ℝ)^q * (4 * (1 / 2 : ℝ) ^ (24 * q)) :=
      mul_le_mul_of_nonneg_right (shell_card ι hr) (by positivity)
    _ = 4 * (1 / 4096 : ℝ)^q := by
      rw [pow_mul]
      calc
        _ = 4 * ((4096 : ℝ)^q * ((1 / 2 : ℝ)^24)^q) := by ring
        _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
      apply (le_div_iff₀ (show 0 < 64 * (k : ℝ)^2 by positivity)).2
      calc
        (4 * (1 / 4096 : ℝ)^q) * (64 * (k : ℝ)^2) ≤
            (4 * (1 / 4096 : ℝ)^q) * (64 * (4^q)^2) := by gcongr
        _ = 256 * (1 / 256 : ℝ)^q := by
          have hpow : ((4 : ℝ)^q)^2 = ((4 : ℝ)^2)^q := by
            rw [← pow_mul, Nat.mul_comm, pow_mul]
          rw [hpow]
          calc
            _ = 256 * ((1 / 4096 : ℝ)^q * ((4 : ℝ)^2)^q) := by ring
            _ = _ := by rw [← mul_pow]; norm_num
        _ ≤ 1 := by
          have h := pow_le_pow_of_le_one (show 0 ≤ (1 / 256 : ℝ) by norm_num)
            (by norm_num) hq
          norm_num at h
          linarith

end FourthTail

namespace Erdos413.Lau

/-- The small primes which can have positive excess. -/
noncomputable def excessPrimes (k : ℕ) (w : ℝ) : Finset ℕ :=
  k.primeFactors.filter fun p => (p : ℝ) ≤ w ∧ p ^ 4 ∣ k

private theorem smallExcess_le_sum {k : ℕ} (hk : k ≠ 0) (m : ℕ) (w : ℝ) :
    smallExcess m k w ≤
      ∑ p : excessPrimes k w, (m.factorization p.val - k.factorization p.val) := by
  classical
  rw [smallExcess, ← Finset.sum_filter, Finset.sum_coe_sort (excessPrimes k w)
    (fun p => m.factorization p - k.factorization p)]
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hpm, hPw⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨(Nat.prime_of_mem_primeFactors hpm).mem_primeFactors
    ((dvd_pow_self p (by decide : 4 ≠ 0)).trans hPw.2) hk, hPw⟩

/-- Equation (5.10) gives the fourth tail for the backward shift. The joint
hypothesis uses zero to omit a prime, so it covers every subset in one formula. -/
theorem smallExcess_tail (S : Finset ℕ) (weight : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ weight n)
    {k : ℕ} (hk : 2 ≤ k) (w x : ℝ) (hkx : (k : ℝ)^100 ≤ x)
    (hjoint : ∀ h : excessPrimes k w → ℕ,
      FourthTail.event S weight (fun n => ∀ p, h p ≤ (n-k).factorization p.val - k.factorization p.val) ≤
        2 * ((∏ p, (1 / (p.val : ℝ)) ^ h p) + x ^ (-(3 / 10 : ℝ)))) :
    FourthTail.event S weight (fun n => 48 * Real.log k ≤ (smallExcess (n-k) k w : ℝ)) ≤
      1 / (64 * (k : ℝ)^2) := by
  classical
  let q := Nat.log 2 k
  have hk0 : k ≠ 0 := by omega
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq : 1 ≤ q := Nat.log_pos (by decide) hk
  have hlow : (2 : ℝ)^q ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 hk0
  have hupp : (k : ℝ) ≤ 4^q := by
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) k
    have hn : k ≤ 4^q := calc
      _ ≤ 2^(q + 1) := hlt.le
      _ ≤ 2^(2*q) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
    exact_mod_cast hn
  have hr : Fintype.card (excessPrimes k w) ≤ q := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    apply (Nat.le_log_iff_pow_le (by decide) hk0).mpr
    calc
      2 ^ k.primeFactors.card = ∏ _ ∈ k.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ k.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ k := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  have hδ : x ^ (-(3 / 10 : ℝ)) ≤ (1 / 2 : ℝ)^(24*q) := by
    calc
      _ ≤ ((k : ℝ)^100) ^ (-(3 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hkx (by norm_num)
      _ = (k : ℝ)^(-(30 : ℝ)) := by
        rw [← Real.rpow_natCast_mul hkpos.le]
        norm_num
      _ = 1 / (k : ℝ)^30 := by
        rw [Real.rpow_neg hkpos.le]
        norm_num [one_div]
      _ ≤ 1 / ((2 : ℝ)^q)^30 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlow 30)
      _ = (1 / 2 : ℝ)^(30*q) := by rw [one_div_pow, ← pow_mul, Nat.mul_comm q 30]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hscale : ((24 * q : ℕ) : ℝ) ≤ 48 * Real.log k := by
    have hlo := Real.log_le_log (show 0 < (2 : ℝ)^q by positivity) hlow
    rw [Real.log_pow] at hlo
    have hhalf := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hhalf
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) by positivity)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  refine le_trans ?_ (FourthTail.small_prime_tail S weight hw
    (fun n (p : excessPrimes k w) => (n-k).factorization p.val - k.factorization p.val)
    hq (by omega) hupp hr hδ ?_)
  · unfold FourthTail.event
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases he : 48 * Real.log k ≤ (smallExcess (n-k) k w : ℝ)
    · have hnat : 24 * q ≤ smallExcess (n-k) k w := by exact_mod_cast hscale.trans he
      rw [ite_eq_left he, ite_eq_left (hnat.trans (smallExcess_le_sum hk0 _ _))]
    · rw [ite_eq_right he]
      split_ifs <;> simp_all
  · intro h
    refine (hjoint h).trans ?_
    have hprod : (∏ p : excessPrimes k w, (1 / (p.val : ℝ)) ^ h p) ≤
        (1 / 2 : ℝ)^(∑ p, h p) := by
      rw [← Finset.prod_pow_eq_pow_sum Finset.univ h]
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        apply pow_le_pow_left₀ (by positivity)
        exact one_div_le_one_div_of_le (by norm_num) (by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp i.property).1).two_le)
    linarith

end Erdos413.Lau
namespace Erdos413.Lau

open ArithmeticFunction Finset
open FourthTail (event)

/-- Lau's parameters along the cofinal integer scales x = b^100. -/
def scale (b : ℕ) : ℕ := b ^ 100

noncomputable def wCut (b : ℕ) : ℝ := (3 / 20 : ℝ) * Real.log (scale b)

noncomputable def rCut (b k : ℕ) : ℝ :=
  if (k : ℝ) ≤ (Real.log (scale b)) ^ (1 / 1000 : ℝ) then
    Real.exp (Real.log (scale b) / (100 * (k : ℝ)^50)) else wCut b

noncomputable def tCut (A : ℝ) (b k : ℕ) : ℝ :=
  Real.exp (Real.log (scale b) / (10 * A * Real.log k))

theorem cardFactors_mul_log_two_le (m : ℕ) :
    (Ω m : ℝ) * Real.log 2 ≤ Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, cardFactors_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
      (by positivity)

theorem scale_le {b : ℕ} : b ≤ scale b := by
  exact Nat.le_pow (by decide)

private theorem log_scale (b : ℕ) : Real.log (scale b) = 100 * Real.log b := by
  simp [scale, Real.log_pow]

private theorem log_sub_le {b N k : ℕ} (hb : 2 ≤ b) (hN : N ≤ 2 * scale b) (hk : k < N) :
    Real.log (N - k : ℕ) ≤ 101 * Real.log b := by
  have hb' : 0 < (b : ℝ) := by positivity
  have hx : 0 < (scale b : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < b) 100
  have h := Real.log_le_log (by exact_mod_cast (Nat.sub_pos_of_lt hk))
    (show (↑(N - k) : ℝ) ≤ 2 * (scale b : ℝ) by exact_mod_cast ((Nat.sub_le N k).trans hN))
  rw [Real.log_mul (by norm_num) hx.ne', log_scale] at h
  have h2 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  linarith

/-- The whole complementary range b<k<N follows from 2^Ω(m)≤m. -/
theorem long_shift {b N k : ℕ} (hb : 2 ≤ b) (hN : N ≤ 2 * scale b) (hbk : b < k)
    (hkN : k < N) : (Ω (N - k) : ℝ) ≤ (101 / Real.log 2) * Real.log k := by
  have h := (cardFactors_mul_log_two_le (N-k)).trans (log_sub_le hb hN hkN)
  have hl := Real.log_le_log (show 0 < (b:ℝ) by positivity)
    (show (b:ℝ) ≤ k by exact_mod_cast hbk.le)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith

/-- The large-prime loss is uniform for positive and negative shifts in this interval
whenever the shifted integer lies between 1 and 2x. -/
theorem large_range {b N k : ℕ} {A : ℝ} (hb : 2 ≤ b) (hA : 0 < A)
    (hN : N ≤ 2 * scale b) (hk : 1 < k) (hkN : k < N) :
    (largeMultiplicity (N-k) (tCut A b k) : ℝ) ≤ 11 * A * Real.log k := by
  have hb' : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hk' : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have h := (largeMultiplicity_mul_log_le (N-k) (T := tCut A b k) (Real.exp_pos _)).trans (log_sub_le hb hN hkN)
  change _ * Real.log (Real.exp _) ≤ _ at h
  rw [Real.log_exp, log_scale, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  apply (mul_le_mul_iff_left₀ hb').mp
  nlinarith [mul_nonneg (le_of_lt hb') (mul_nonneg hA.le hk'.le)]

/-- A moment estimate at a single order gives the required tail. -/
theorem event_of_moment {S : Finset ℕ} {f X : ℕ → ℝ} {a B : ℝ} {s : ℕ}
    (hf : ∀ n ∈ S, 0 ≤ f n) (hX : ∀ n ∈ S, 0 ≤ X n)
    (ha : 0 < a) (hm : ∑ n ∈ S, f n * (X n)^s ≤ B * a^s) :
    event S f (fun n => a ≤ X n) ≤ B := by
  classical
  apply (mul_le_mul_iff_left₀ (pow_pos ha s)).mp
  unfold event
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) hm
  by_cases h : a ≤ X n
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h s) (hf _ hn)
  · rw [ite_eq_right h, zero_mul]
    exact mul_nonneg (hf _ hn) (pow_nonneg (hX _ hn) _)

/-- A finite form of the union bound. -/
theorem event_exists {S I : Finset ℕ} (f : ℕ → ℝ) (E : ℕ → ℕ → Prop)
    (hf : ∀ n ∈ S, 0 ≤ f n) (hm : (∑ n ∈ S, f n) = 1)
    (hs : (∑ k ∈ I, event S f (E k)) < 1) :
    ∃ n ∈ S, ∀ k ∈ I, ¬ E k n := by
  classical
  by_contra! hc
  have hle : ∑ n ∈ S, f n ≤ ∑ k ∈ I, event S f (E k) := by
    unfold event
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨k, hk, he⟩ := hc n hn
    calc
      f n = (if E k n then f n else 0) := (ite_eq_left he).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => if E j n then f n else 0)
        (fun j _ => by split_ifs <;> simp_all) hk
  linarith

/-- The telescoping majorant 1/(j+1)−1/(j+2) sums to less than one. -/
private lemma inv_square_sum (b : ℕ) :
    (∑ j ∈ Finset.range b, 1 / ((j : ℝ) + 2)^2) ≤ 1 - 1 / ((b : ℝ) + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hb : 0 ≤ (b : ℝ) := by positivity
    have hstep : 1 / ((b : ℝ) + 2)^2 ≤ 1 / ((b : ℝ) + 1) - 1 / ((b : ℝ) + 2) := by
      field_simp
      nlinarith
    rw [show (b:ℝ)+1+1 = b+2 by ring]
    linarith

/-- The short-shift probability bound produces a single good integer for every large b. -/
theorem good_on_scale {S : Finset ℕ} {b : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n ∈ S, 0 ≤ f n) (hm : (∑ n ∈ S, f n) = 1)
    (ht : ∀ k : ℕ, 2 ≤ k → k ≤ b →
      event S f (fun n => C * Real.log k < (Ω (n-k) : ℝ)) ≤ 1 / (k : ℝ)^2) :
    ∃ n ∈ S, ∀ k : ℕ, 2 ≤ k → k ≤ b → (Ω (n-k) : ℝ) ≤ C * Real.log k := by
  classical
  let E (j n : ℕ) := j + 2 ≤ b ∧ C * Real.log (j + 2 : ℕ) < (Ω (n-(j+2)) : ℝ)
  have he (j : ℕ) :
      event S f (E j) ≤ 1 / ((j : ℝ) + 2)^2 := by
    by_cases hj : j+2 ≤ b
    · simpa [E, hj, Nat.cast_add] using ht (j+2) (by omega) hj
    · simp [event, E, hj]
      positivity
  have hs := (Finset.sum_le_sum (s := Finset.range b) (fun j _ => he j)).trans (inv_square_sum b)
  have hs' : (∑ j ∈ Finset.range b, event S f (E j)) < 1 :=
    lt_of_le_of_lt hs (sub_lt_self _ (by positivity))
  obtain ⟨n, hn, hg⟩ := event_exists f E hf hm hs'
  refine ⟨n, hn, fun k hk hkb => le_of_not_gt fun h => ?_⟩
  have heq : k - 2 + 2 = k := by omega
  exact hg (k-2) (Finset.mem_range.mpr (by omega)) (by unfold E; rw [heq]; exact ⟨hkb, h⟩)

end Erdos413.Lau
namespace Erdos413.Lau

open Real Filter

private lemma small_cut_ge {L u q : ℝ} (hu : 1 ≤ u) (hq : 0 < q)
    (hL : (100 * u)^2 ≤ L) (hs : q ≤ L ^ (1 / 1000 : ℝ)) :
    u ≤ exp (L / (100 * q^50)) := by
  have hL1 : 1 ≤ L := by nlinarith [sq_nonneg (u - 1)]
  have hq50 : q ^ 50 ≤ sqrt L := calc
    _ ≤ (L ^ (1 / 1000 : ℝ)) ^ 50 := pow_le_pow_left₀ hq.le hs _
    _ = L ^ ((1 / 1000 : ℝ) * (50 : ℕ)) := by
      rw [Real.rpow_mul (by linarith : 0 ≤ L), Real.rpow_natCast]
    _ ≤ sqrt L := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsu := Real.le_sqrt_of_sq_le hL
  have hin : u ≤ L / (100 * q ^ 50) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (100 * u) * q^50 := by ring
      _ ≤ sqrt L * sqrt L :=
        mul_le_mul hsu hq50 (by positivity) (Real.sqrt_nonneg _)
      _ = L := Real.mul_self_sqrt (by linarith)
  linarith [Real.add_one_le_exp (L / (100 * q^50))]

private lemma log_cut_ratio {A L q : ℝ} (hA : 1 ≤ A) (hL : 0 < L)
    (hq : 2 ≤ q) (Hq : (1/2 : ℝ) ≤ log q)
    (r : ℝ) (hr : 1 ≤ log r)
    (hrdef : r = if q ≤ L^(1/1000 : ℝ) then exp (L / (100*q^50))
      else (3/20 : ℝ)*L) :
    log (L / (10*A*log q)) - log (log r) ≤ 1000*log q := by
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < log q := by linarith
  have hA0 : 0 < A := by linarith
  have hden : 5 ≤ 10*A*log q := calc
    _ ≤ 10 * 1 * log q := by linarith
    _ ≤ _ := by gcongr
  have hrp : 0 < log r := by linarith
  have hnum : 0 < L/(10*A*log q) := by positivity
  rw [← log_div hnum.ne' hrp.ne']
  by_cases hs : q ≤ L^(1/1000 : ℝ)
  · rw [ite_eq_left hs] at hrdef
    rw [hrdef, log_exp]
    have hid : L / (10*A*log q) / (L / (100*q^50)) = 100*q^50 / (10*A*log q) := by
      field_simp [hA0.ne', hlogq.ne', hL.ne', hq0.ne']
    rw [hid]
    have hrat : 100*q^50 / (10*A*log q) ≤ 20*q^50 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ = (20*q^50)*5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
    have h20 : log 20 ≤ 5*log q := calc
      _ ≤ log (q^5) := log_le_log (by norm_num) (calc
        (20:ℝ) ≤ 2^5 := by norm_num
        _ ≤ q^5 := pow_le_pow_left₀ (by norm_num) hq _)
      _ = _ := by rw [log_pow]; norm_num
    calc
      _ ≤ log (20*q^50) := log_le_log (by positivity) hrat
      _ ≤ _ := by rw [log_mul (by norm_num) (by positivity), log_pow]; norm_num; linarith
  · have hrat : L / (10*A*log q) / log r ≤ L :=
      (div_le_self hnum.le hr).trans (div_le_self hL.le (by linarith))
    have hscale := log_le_log (rpow_pos_of_pos hL _) (le_of_not_ge hs)
    rw [log_rpow hL] at hscale
    calc
      _ ≤ log L := log_le_log (by positivity) hrat
      _ ≤ _ := by linarith

/-- The reciprocal mean in the middle range is bounded by a constant times log k,
uniformly in the shift. This includes the empty interval when T ≤ R. -/
theorem middle_primeReciprocals (A : ℝ) (hA : 1 ≤ A) :
    ∃ H > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      primeReciprocals (rCut b k) (tCut A b k) ≤ H * log k := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp eventually_primeReciprocals_le
  let U : ℝ := max 1 (max M (exp 1))
  have hu : 1 ≤ U := le_max_left _ _
  have hMe : M ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hue : exp 1 ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hlim : Tendsto (fun b : ℕ => log (scale b)) atTop atTop := by
    have hl : Tendsto (fun b : ℕ => log (b : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [scale, Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ) < 100)
  have hd : 0 < log 4 + 1 := by have := log_pos (by norm_num : (1 : ℝ) < 4); linarith
  refine ⟨(log 4 + 1) * 1002, by positivity, ?_⟩
  filter_upwards [hlim.eventually_ge_atTop ((100*U)^2)] with b hL k hk _hkb
  let L := log (scale b)
  change (100*U)^2 ≤ L at hL
  have hL0 : 0 < L := by nlinarith [sq_nonneg (U-1)]
  have hkR : (2 : ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hlk : (1/2 : ℝ) ≤ log k := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have := log_le_log (by norm_num : (0:ℝ)<2) hkR
    norm_num at h
    linarith
  have hr : U ≤ rCut b k := by
    unfold rCut
    split_ifs with hs
    · exact small_cut_ge hu (by positivity) hL hs
    · change U ≤ (3 / 20 : ℝ) * L
      nlinarith [sq_nonneg (U-1)]
  have hrlog : 1 ≤ log (rCut b k) := by
    simpa only [log_exp] using log_le_log (exp_pos 1) (hue.trans hr)
  by_cases hrt : rCut b k ≤ tCut A b k
  · have H := hM (rCut b k) (hMe.trans hr) (tCut A b k) hrt
    have htlog : 1 ≤ log (tCut A b k) :=
      hrlog.trans (log_le_log ((exp_pos 1).trans_le (hue.trans hr)) hrt)
    have hdiff := log_cut_ratio hA hL0 hkR hlk (rCut b k) hrlog rfl
    change _ ≤ (log 4 + 1) / log (tCut A b k) + _ at H
    have ht : log (tCut A b k) = L / (10*A*log k) := log_exp _
    rw [← ht] at hdiff
    calc
      _ ≤ _ := H
      _ ≤ (log 4 + 1) + (log 4 + 1)*(1000*log k) :=
        add_le_add (div_le_self hd.le htlog) (mul_le_mul_of_nonneg_left hdiff hd.le)
      _ ≤ _ := by nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ 2 * log k - 1)]
  · have hfloor := Nat.floor_le_floor (le_of_not_ge hrt)
    simp [primeReciprocals, Finset.Ioc_eq_empty_of_le hfloor]
    positivity

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Filter
open FourthTail (event)

/-- A fixed even bump of support [-1/2,1/2]. Its normalized autocorrelation gives
the even, positive-definite cutoff used in the sieve. -/
noncomputable def bump (u : ℝ) : ℝ :=
  if |u| < 1/2 then Real.exp (-1 / (1 - 4*u^2)) else 0

noncomputable def cutoff (u : ℝ) : ℝ :=
  Real.exp (-u) * (∫ t : ℝ, bump t * bump (t+u)) / (∫ t : ℝ, (bump t)^2)

noncomputable def smallPrimes (b : ℕ) : Finset ℕ := (⌊wCut b⌋₊+1).primesBelow

noncomputable def support (b : ℕ) : Finset ℕ :=
  (Finset.Icc (scale b) (2 * scale b)).filter (fun n => ∀ p ∈ smallPrimes b, p^4 ∣ n)

/-- The backward-shift weight from Lau, lines 575–585 and 90–92. -/
noncomputable def rawWeight (b n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 ⌊(Real.log (scale b)) ^ (1 / 1000 : ℝ)⌋₊,
    (∑ d ∈ (n-j).divisors, if d.Coprime ((smallPrimes b).prod id)
       then (ArithmeticFunction.moebius d : ℝ) * cutoff (Real.log d / Real.log (rCut b j))
       else 0)^2

noncomputable def total (b : ℕ) : ℝ := ∑ n ∈ support b, rawWeight b n

noncomputable def weight (b n : ℕ) : ℝ := rawWeight b n / total b

lemma weight_nonneg (b n : ℕ) : 0 ≤ weight b n := by
  have h (i : ℕ) : 0 ≤ rawWeight b i := Finset.prod_nonneg fun _ _ => sq_nonneg _
  exact div_nonneg (h n) (Finset.sum_nonneg fun i _ => h i)

lemma weights_sum {b : ℕ} (ht : 0 < total b) : (∑ n ∈ support b, weight b n) = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self ht.ne'

lemma support_bounds {b n : ℕ} (hn : n ∈ support b) :
    scale b ≤ n ∧ n ≤ 2 * scale b := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1

lemma support_dvd {b n : ℕ} (hn : n ∈ support b) {p : ℕ} (hp : p.Prime) (hw : (p : ℝ) ≤ wCut b) :
    p^4 ∣ n := by
  apply (Finset.mem_filter.mp hn).2
  exact Nat.mem_primesBelow.mpr ⟨by have := Nat.le_floor hw; omega, hp⟩

/-- One moment order works for every shift, independently of the final constant. -/
def order (k : ℕ) : ℕ := 8 + 2 * Nat.log 2 k

lemma order_scale {k : ℕ} (hk : 2 ≤ k) :
    Real.log k ≤ (order k : ℝ) ∧ (order k : ℝ) ≤ 20 * Real.log k := by
  let q := Nat.log 2 k
  have hk0 : 0 < (k : ℝ) := by positivity
  have hlow := Real.log_le_log (show (0 : ℝ) < 2 ^ q by positivity)
    (show (2 : ℝ)^q ≤ k by exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have hhigh := Real.log_le_log hk0 (show (k : ℝ) ≤ 2 ^ (q+1) by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) k).le)
  rw [Real.log_pow] at hlow hhigh
  have half := Real.log_le_sub_one_of_pos (x := (1/2:ℝ)) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at half
  have h2 := Real.log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)
  have hl := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ k by exact_mod_cast hk)
  change Real.log k ≤ ((8 + 2*q : ℕ) : ℝ) ∧ ((8 + 2*q : ℕ) : ℝ) ≤ _
  push_cast at *
  constructor <;>
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) by positivity)
      (show 0 ≤ Real.log 2 - 1/2 by linarith),
      mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (show 0 ≤ 1 - Real.log 2 by linarith)]

lemma order_budget {k : ℕ} (hk : 2 ≤ k) : 64 * (k : ℝ)^2 ≤ 2 ^ order k := by
  let q := Nat.log 2 k
  have hk' : (k : ℝ) ≤ 2^(q+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) k).le
  calc
    _ ≤ 64 * ((2 : ℝ)^(q+1))^2 := by gcongr
    _ = 2 ^ order k := by simp [order, q, pow_add, pow_mul, mul_comm 2 (Nat.log 2 k)]; ring

noncomputable def innerCount (b k n : ℕ) : ℝ := distinctBetween (n-k) (wCut b) (rCut b k)
noncomputable def middleCount (b k n : ℕ) : ℝ := distinctBetween (n-k) (rCut b k) (tCut 128 b k)
noncomputable def repeatCount (b k n : ℕ) : ℝ := repeatsBetween (n-k) (wCut b) (tCut 128 b k)

def TailBound (X : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ H > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
    event (support b) (weight b) (fun n => H * Real.log k ≤ X b k n) ≤ 1 / (64 * (k : ℝ)^2)

theorem half_pow_ten_log_le {k : ℕ} (hk : 2 ≤ k) :
    (1/2 : ℝ)^(10 * Nat.log 2 k) ≤ 1 / (64 * (k : ℝ)^2) := by
  have hq := Nat.log_pos (b := 2) (by decide) hk
  calc
    _ ≤ (1/2 : ℝ)^(order k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold order; omega)
    _ ≤ _ := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (order_budget hk)

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Real

/-- Chebyshev's explicit upper bound suffices for W≤x in the primorial support. -/
theorem fourth_primorial_le_scale {b : ℕ} (hb : 2 ≤ b) :
    (primorial ⌊wCut b⌋₊)^4 ≤ scale b := by
  have hx : 0 < (scale b : ℝ) := by
    change 0 < ((b ^ 100 : ℕ) : ℝ)
    positivity
  have hL : 0 ≤ log (scale b : ℝ) := Real.log_natCast_nonneg _
  have hw : 0 ≤ wCut b := by unfold wCut; positivity
  have hθ := Chebyshev.theta_le_log4_mul_x hw
  rw [Chebyshev.theta_eq_log_primorial, wCut] at hθ
  have h4 : log 4 ≤ 3/2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hc := mul_le_mul_of_nonneg_right h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/20) hL)
  have hp := primorial_pos ⌊wCut b⌋₊
  have hpR : 0 < (primorial ⌊wCut b⌋₊ : ℝ) := by exact_mod_cast hp
  have hf : (primorial ⌊wCut b⌋₊ : ℝ)^4 ≤ (scale b : ℝ) := by
    apply (log_le_log_iff (pow_pos hpR _) hx).mp
    rw [Real.log_pow]
    change _ ≤ _ at hθ
    dsimp only [wCut] at *
    norm_num at *
    nlinarith
  exact_mod_cast hf

/-- The first strict multiple of W above x is at most 2x. -/
theorem support_nonempty {b : ℕ} (hb : 2 ≤ b) : (support b).Nonempty := by
  let W := (primorial ⌊wCut b⌋₊)^4
  have hW : 0 < W := pow_pos (primorial_pos _) _
  have hWx : W ≤ scale b := fourth_primorial_le_scale hb
  have hdiv := Nat.mod_add_div (scale b) W
  have hmod := Nat.mod_lt (scale b) hW
  refine ⟨W * (scale b / W + 1), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩⟩
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro p hp
    have hd := Nat.mem_primesBelow.mp (show p ∈ (⌊wCut b⌋₊ + 1).primesBelow from hp)
    have hpW : p^4 ∣ W := pow_dvd_pow_of_dvd (hd.2.dvd_primorial_iff.mpr (by omega)) _
    exact hpW.trans (dvd_mul_right _ _)

private lemma sum_inv_pow50 (m : ℕ) :
    (∑ j ∈ Icc 1 m, ((j:ℝ)^50)⁻¹) ≤ 2 := by
  have H (a : ℕ) :
      (∑ j ∈ Icc 1 (a+1), ((j:ℝ)^50)⁻¹) ≤ 2 - 1 / (a+1:ℝ) := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hp : 0 < (a:ℝ)+1 := by positivity
      have hs : 0 < (a:ℝ)+1+1 := by positivity
      have hpow : ((a:ℝ)+1+1)^2 ≤ ((a:ℝ)+1+1)^50 :=
        pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (a:ℝ)+1+1) (by decide)
      have htel : 1/(((a:ℝ)+1+1)^2) ≤ 1/((a:ℝ)+1) - 1/((a:ℝ)+1+1) := by
        field_simp
        nlinarith
      have hle := one_div_le_one_div_of_le (pow_pos hs 2) hpow
      rw [← one_div]
      linarith
  cases m with
  | zero => norm_num
  | succ m => exact (H m).trans (sub_le_self _ (by positivity))

/-- The square of the product of all sieve levels is at most x^(1/25).
This also bounds the number of divisor pairs in the expanded sieve weight. -/
theorem sieveLevels_sq_le (b : ℕ) (hb : 2 ≤ b) :
    (∏ j ∈ Finset.Icc 1 ⌊(log (scale b)) ^ (1/1000:ℝ)⌋₊, (rCut b j)^2) ≤
      (scale b:ℝ)^(1/25:ℝ) := by
  let L := log (scale b)
  let K := ⌊L^(1/1000:ℝ)⌋₊
  have hx : 0 < (scale b : ℝ) := by change 0 < ((b^100:ℕ):ℝ); positivity
  have hL : 0 ≤ L := log_natCast_nonneg _
  have hs (j : ℕ) (hj : j ∈ Finset.Icc 1 K) : rCut b j = exp (L / (100*(j:ℝ)^50)) := by
    apply ite_eq_left
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans
      (Nat.floor_le (rpow_nonneg hL _))
  calc
    _ = exp (∑ j ∈ Finset.Icc 1 K, 2*(L/(100*(j:ℝ)^50))) := by
      rw [exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hs j hj, ← exp_nat_mul]
      norm_num
    _ ≤ exp (L*(1/25)) := by
      apply exp_le_exp.mpr
      simp_rw [show ∀ j : ℕ, 2*(L/(100*(j:ℝ)^50)) = (L/50)*((j:ℝ)^50)⁻¹
        from fun j => by ring]
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_inv_pow50 K) (by positivity : 0 ≤ L/50)
      linarith
    _ = _ := (rpow_def_of_pos hx _).symm

end Erdos413.Lau

namespace Erdos413.Lau

open Real MeasureTheory

private theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  unfold bump
  split_ifs <;> positivity

/-- For nonnegative arguments the damped autocorrelation lies in [0,1]. -/
theorem cutoff_mem_unit {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cutoff u ∧ cutoff u ≤ 1 := by
  let f : ℝ → ℝ := fun t => (bump t)^2
  let g : ℝ → ℝ := fun t => bump t * bump (t+u)
  have hf0 : 0 ≤ ∫ t : ℝ, f t := integral_nonneg fun _ => sq_nonneg _
  have hg0 : 0 ≤ ∫ t : ℝ, g t := integral_nonneg fun _ => mul_nonneg (bump_nonneg _) (bump_nonneg _)
  change 0 ≤ exp (-u) * (∫ t : ℝ, g t) / (∫ t : ℝ, f t) ∧ _ ≤ 1
  refine ⟨div_nonneg (mul_nonneg (exp_pos _).le hg0) hf0, ?_⟩
  change exp (-u) * (∫ t : ℝ, g t) / (∫ t : ℝ, f t) ≤ 1
  rcases hf0.eq_or_lt with hz | hz
  · simp [hz.symm]
  by_cases hg : Integrable g
  · have hf : Integrable f := by_contra fun h => hz.ne' (integral_undef h)
    have ht : Integrable (fun t : ℝ => f (t+u)) := hf.comp_add_right u
    have hmono := integral_mono (hg.const_mul 2) (hf.add ht)
      (show ∀ t, 2*g t ≤ f t + f (t+u) from fun t => by
        dsimp [f,g]; nlinarith [sq_nonneg (bump t - bump (t+u))])
    change (∫ t : ℝ, 2*g t) ≤ ∫ t : ℝ, f t + f (t+u) at hmono
    rw [integral_const_mul, integral_add hf ht, integral_add_right_eq_self] at hmono
    apply (div_le_one hz).mpr
    calc
      _ ≤ 1 * ∫ t : ℝ, g t := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) hg0
      _ ≤ _ := by linarith
  · simp [integral_undef hg]

/-- The divisor expansion truncates exactly at d≤R. -/
theorem cutoff_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : cutoff u = 0 := by
  have h (t : ℝ) : bump t * bump (t+u) = 0 := by
    unfold bump
    split_ifs with h₁ h₂ <;> try simp
    rw [abs_lt] at h₁ h₂
    linarith
  simp [cutoff, h]

end Erdos413.Lau
namespace Erdos413.Lau

open MeasureTheory Set

private theorem bump_measurable : Measurable bump := by
  unfold bump
  exact Measurable.ite ((isOpen_lt continuous_abs continuous_const).measurableSet)
    (by fun_prop) measurable_const

/-- The autocorrelation denominator is the squared integral norm of a bounded,
compactly supported function. -/
theorem bump_sq_integrable : Integrable (fun t : ℝ => (bump t)^2) := by
  let I := Set.Icc (-(1:ℝ)) 1
  have hi : Integrable (I.indicator (fun _ => (1:ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const (by simp [Real.volume_Icc])
  apply hi.mono' (bump_measurable.pow_const 2).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases ht : |t| < 1/2
  · have hh := abs_lt.mp ht
    have him : t ∈ I := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [Set.indicator_of_mem him, bump, ite_eq_left ht]
    have hd : 0 < 1-4*t^2 := by
      nlinarith [mul_pos (show 0 < t + 1/2 by linarith [hh.1])
        (show 0 < 1/2 - t by linarith [hh.2])]
    have he : Real.exp (-1/(1-4*t^2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le)
    simpa using pow_le_pow_left₀ (Real.exp_pos _).le he 2
  · rw [bump, ite_eq_right ht]
    by_cases hI : t ∈ I <;> simp [hI]

theorem bump_sq_integral_pos : 0 < ∫ t : ℝ, (bump t)^2 := by
  apply (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg (bump t)) bump_sq_integrable).2
  have hsub : Set.Ioo (-(1/2:ℝ)) (1/2) ⊆ Function.support (fun t => (bump t)^2) := by
    intro t ht
    change (bump t)^2 ≠ 0
    rw [bump, ite_eq_left (abs_lt.mpr ht)]
    positivity
  have hvol : (0:ENNReal) < volume (Set.Ioo (-(1/2:ℝ)) (1/2)) := by
    norm_num [Real.volume_Ioo]
  exact hvol.trans_le (measure_mono hsub)

/-- Normalization of the particular Gevrey cutoff in the sieve weight. -/
theorem cutoff_at_zero : cutoff 0 = 1 := by
  simpa only [cutoff, neg_zero, Real.exp_zero, one_mul, add_zero, ← sq] using
    div_self (ne_of_gt bump_sq_integral_pos)

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Filter

private def embeddingsIn {ι : Type*} (D : Finset ι) (r : ℕ) :
    {f : Fin r ↪ ι // ∀ i, f i ∈ D} ≃ (Fin r ↪ ↥D) where
  toFun f := ⟨fun i => ⟨f.1 i, f.2 i⟩, fun _ _ h => f.1.injective (congrArg Subtype.val h)⟩
  invFun f := ⟨f.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => (f i).2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- An ordered tuple of distinct hits contributes once to the falling factorial.
This is the factorial-moment version of Lau, lines 323–332. -/
theorem sum_descFactorial_eq_correlations {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (weight : ℕ → ℝ) (hits : ℕ → Finset ι) (r : ℕ) :
    (∑ n ∈ S, (((hits n).card.descFactorial r : ℕ) : ℝ) * weight n) =
      ∑ f : Fin r ↪ ι, FourthTail.event S weight (fun n => ∀ i, f i ∈ hits n) := by
  classical
  unfold FourthTail.event
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n _ => ?_
  let Good := fun f : Fin r ↪ ι => ∀ i, f i ∈ hits n
  have hcount : (univ.filter Good).card = (hits n).card.descFactorial r := by
    rw [← Fintype.card_subtype]
    have e := Fintype.card_congr (embeddingsIn (hits n) r)
    simpa [Good] using e
  calc
    _ = ∑ f ∈ univ.filter Good, weight n := by simp [nsmul_eq_mul, hcount]
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : ∀ i, f i ∈ hits n <;> simp [h]

/-- A falling-factorial Markov bound. The right side is exponential in the
order of the correlation. All weights may be unnormalised. -/
theorem tail_of_sum_correlations {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (weight : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ weight n) (hits : ℕ → Finset ι)
    (r : ℕ) {b : ℝ} (hb : 0 < b)
    (hj : (∑ f : Fin r ↪ ι, FourthTail.event S weight (fun n => ∀ i, f i ∈ hits n)) ≤ b ^ r) :
    FourthTail.event S weight (fun n => 2*b + r ≤ ((hits n).card : ℝ)) ≤ (1/2 : ℝ)^r := by
  classical
  have hf := (sum_descFactorial_eq_correlations S weight hits r).le.trans hj
  have h : (2*b)^r * FourthTail.event S weight (fun n => 2*b + r ≤ ((hits n).card : ℝ)) ≤ b^r := by
    unfold FourthTail.event
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) hf
    by_cases he : 2*b + r ≤ ((hits n).card : ℝ)
    · rw [ite_eq_left he]
      apply mul_le_mul_of_nonneg_right _ (hw n hn)
      have hr : r ≤ (hits n).card := by exact_mod_cast (show (r : ℝ) ≤ (hits n).card by linarith)
      have hs : 2*b ≤ (((hits n).card+1-r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ (hits n).card + 1)]
        push_cast
        linarith
      calc
        _ ≤ ((((hits n).card+1-r : ℕ) : ℝ))^r := pow_le_pow_left₀ (by positivity) hs r
        _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial (hits n).card r
    · rw [ite_eq_right he, mul_zero]
      exact mul_nonneg (by positivity) (hw n hn)
  apply (mul_le_mul_iff_right₀ (show 0 < (2*b)^r by positivity)).mp
  calc
    _ ≤ b^r := h
    _ = (2*b)^r * (1/2 : ℝ)^r := by rw [← mul_pow]; ring_nf

/-- A tuple bound of the form in Proposition 5.5(B), extended to all tuples
by positivity, gives the summed hypothesis in the preceding theorem. -/
theorem correlation_sum_le_of_joint {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (weight : ℕ → ℝ) (r : ℕ) (test : (Fin r ↪ ι) → ℕ → Prop) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    {D : ℝ} (hD : 0 ≤ D)
    (hj : ∀ f : Fin r ↪ ι, FourthTail.event S weight (test f) ≤
        D^r * ∏ i, u (f i)) :
    (∑ f : Fin r ↪ ι, FourthTail.event S weight (test f)) ≤
      (D * ∑ i, u i)^r := by
  classical
  let e : (Fin r ↪ ι) ↪ (Fin r → ι) := ⟨fun f => f, fun _ _ h => DFunLike.ext' h⟩
  calc
    _ ≤ ∑ f : Fin r ↪ ι, D^r * ∏ i, u (f i) := sum_le_sum fun f _ => hj f
    _ = D^r * (∑ f ∈ univ.map e, ∏ i, u (f i)) := by
      rw [Finset.sum_map, Finset.mul_sum]; rfl
    _ ≤ D^r * (∑ f : Fin r → ι, ∏ i, u (f i)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun f _ _ => Finset.prod_nonneg fun i _ => hu (f i))
    _ = _ := by rw [← Fintype.sum_pow, mul_pow]

noncomputable def primeBand (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

private noncomputable def bandHits (a b : ℝ) (m : ℕ) : Finset (primeBand a b) :=
  m.primeFactors.subtype (fun p => p ∈ primeBand a b)

private lemma bandHits_card (a b : ℝ) (m : ℕ) :
    (bandHits a b m).card = distinctBetween m a b := by
  classical
  have he : m.primeFactors.filter (fun p => p ∈ primeBand a b) =
      m.primeFactors.filter (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ b) := by
    apply Finset.filter_congr
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    simp [primeBand, hp', Nat.floor_lt' hp'.ne_zero, Nat.le_floor_iff' hp'.ne_zero]
  rw [bandHits, Finset.card_subtype, he, distinctBetween, ← Finset.sum_filter]
  simp

private lemma sum_inv_primeBand (a b : ℝ) :
    (∑ p : primeBand a b, (p.val : ℝ)⁻¹) = primeReciprocals a b := by
  classical
  rw [Finset.sum_coe_sort (primeBand a b) (fun p : ℕ => (p : ℝ)⁻¹), primeBand, Finset.sum_filter, primeReciprocals]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp_all

private lemma band_event_mono (S : Finset ℕ) (v : ℕ → ℝ) (hv : ∀ n ∈ S, 0 ≤ v n)
    {P Q : ℕ → Prop} (h : ∀ n ∈ S, P n → Q n) :
    FourthTail.event S v P ≤ FourthTail.event S v Q := by
  classical
  unfold FourthTail.event
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases hp : P n
  · rw [ite_eq_left hp, ite_eq_left (h n hn hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> simp_all

private theorem primeBand_tail (S : Finset ℕ) (v : ℕ → ℝ) (hv : ∀ n ∈ S, 0 ≤ v n)
    {k : ℕ} (hk : 2 ≤ k) (a b : ℝ) {B L : ℝ} (hB : 0 < B) (hL : 2*B + order k ≤ L)
    (hj : (∑ f : Fin (order k) ↪ primeBand a b,
        FourthTail.event S v (fun n => ∀ i, (f i).val ∣ n-k)) ≤ B^(order k)) :
    FourthTail.event S v (fun n => L ≤ (distinctBetween (n-k) a b : ℝ)) ≤
        1/(64*(k:ℝ)^2) := by
  classical
  let hits := fun n : ℕ => bandHits a b (n-k)
  calc
    _ ≤ FourthTail.event S v (fun n => 2*B + order k ≤ ((hits n).card : ℝ)) := by
      apply band_event_mono S v hv
      intro n _ h
      simpa [hits, bandHits_card] using hL.trans h
    _ ≤ (1/2 : ℝ)^(order k) := by
      apply tail_of_sum_correlations S v hv hits (order k) hB
      refine le_trans (Finset.sum_le_sum fun f _ => ?_) hj
      apply band_event_mono S v hv
      intro n _ h i
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.mp (h i))
    _ ≤ _ := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (order_budget hk)


end Erdos413.Lau
namespace Erdos413.Lau

open Finset Filter

/-- The squarefree correlation bound in (6.2) and Proposition 5.5(B).
Zero exponents omit coordinates. The elementary local bound is needed also
for w < p ≤ R in the prime-power argument. -/
def WideSquarefree : Prop :=
  ∃ G : ℝ, 2 ≤ G ∧ ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
    ∀ (I : Type) [Fintype I] (p : I ↪ ℕ) (a : I → ℕ), (∑ i, a i) ≤ 10 * Nat.log 2 k →
      (∀ i, p i ∈ primeBand (rCut b k) (tCut 128 b k) ∨
        ((p i).Prime ∧ wCut b < (p i : ℝ) ∧ (p i : ℝ) ≤ tCut 128 b k)) →
      FourthTail.event (support b) (weight b) (fun n => ∀ i, a i ≠ 0 → p i ∣ n-k) ≤
        G^(∑ i, a i) * ∏ i, (if a i = 0 then 1 else (p i : ℝ)⁻¹)

theorem middle_of_wideSquarefree (H : WideSquarefree) :
    ∃ D > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      ∀ f : Fin (order k) ↪ primeBand (rCut b k) (tCut 128 b k),
        FourthTail.event (support b) (weight b) (fun n => ∀ i, (f i).val ∣ n-k) ≤
          D^(order k) * ∏ i, ((f i).val : ℝ)⁻¹ := by
  obtain ⟨G,hG,h⟩ := H
  refine ⟨G, by linarith, ?_⟩
  filter_upwards [h] with b hb k hk hkb f
  let e := f.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hs : order k ≤ 10 * Nat.log 2 k := by
    have hq := Nat.log_pos (b := 2) (by decide) hk
    unfold order
    omega
  have hh := hb k hk hkb (Fin (order k)) e (fun _ => 1) (by simpa using hs)
    (fun i => Or.inl (f i).property)
  simpa [e] using hh

end Erdos413.Lau

namespace Erdos413.Lau

open Finset

private def encodePowers (P : Finset ℕ) (h : P → ℕ) : ℕ :=
  ∏ p, p.val ^ h p

private lemma decodePowers {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (h : P → ℕ) (p : P) : (encodePowers P h).factorization p.val = h p := by
  classical
  rw [encodePowers, Nat.factorization_prod_apply
    (fun i _ => pow_ne_zero _ (hP _ i.property).ne_zero)]
  rw [Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (hP _ p.property)
  · intro i _ hip
    have hi : i.val ≠ p.val := fun he => hip (Subtype.ext he)
    simp [(hP _ i.property).factorization_pow, hi]
  · simp

private lemma repeatWitnessCount {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {t : ℕ} (ht : ∀ p ∈ P, p ≤ t) (s : ℕ) :
    (FourthTail.shells P s).card ≤ t ^ s := by
  classical
  have hc : (FourthTail.shells P s).card ≤ (Finset.Icc 1 (t ^ s)).card := by
    apply Finset.card_le_card_of_injOn (encodePowers P)
    · intro h hh
      apply Finset.mem_Icc.mpr
      refine ⟨Finset.prod_pos (fun i _ => pow_pos (hP _ i.property).pos _), ?_⟩
      calc
        _ ≤ ∏ i : P, t ^ h i :=
          Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left (ht _ i.property) _
        _ = t ^ s := by rw [Finset.prod_pow_eq_pow_sum, FourthTail.shell_total hh]
    · intro h _ j _ he
      funext p
      simpa [decodePowers hP] using congrArg (fun d : ℕ => d.factorization p.val) he
  simpa using hc

/-- Local reciprocal mass for a prime with exponent at least two in N-k.
Its argument is the excess exponent, one less than the full exponent. -/
noncomputable def repeatLocal (p : ℕ) (a : ℕ) : ℝ :=
  if a = 0 then 1 else (1 / (p : ℝ)) ^ (a+1)

private lemma localWeight (p : ℕ) (s : ℕ) {z : ℝ} (hz : 0 < z)
    (hp : 2*z ≤ (p : ℝ)) :
    ∑ j ∈ range (s+1), z^j * repeatLocal p j ≤ 1 + 2*z/(p:ℝ)^2 := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hr : z/(p:ℝ) ≤ 1/2 := (div_le_iff₀ hp0).2 (by linarith)
  rw [Finset.sum_range_succ']
  simp only [pow_zero, repeatLocal, Nat.succ_ne_zero, ite_false, ite_true, mul_one]
  have point (j : ℕ) :
      z ^ (j+1) * (1/(p:ℝ)) ^ (j+1+1) =
        z/(p:ℝ)^2 * (z/(p:ℝ))^j := by
    rw [pow_succ, pow_succ, pow_succ, div_pow, div_pow, one_pow]
    field_simp
  have hs : ∑ j ∈ range s, z ^ (j+1) * (1/(p:ℝ)) ^ (j+1+1) ≤
      z/(p:ℝ)^2 * 2 := by
    simp_rw [point]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by positivity) hr i)).trans
      (sum_geometric_two_le s)
  calc
    _ ≤ z/(p:ℝ)^2 * 2 + 1 := add_le_add hs le_rfl
    _ = _ := by ring

private lemma invSquareWindow (P : Finset ℕ) {m t : ℕ}
    (hm : 0 < m) (hlo : ∀ p ∈ P, m < p) (hhi : ∀ p ∈ P, p ≤ t) :
    ∑ p ∈ P, 1/(p:ℝ)^2 ≤ 1/(m:ℝ) := by
  let f : ℕ → ℝ := fun j => 1 / ((max m (j-1) : ℕ) : ℝ)
  have hmono : Antitone f := by
    intro i j hij
    apply one_div_le_one_div_of_le
    · exact_mod_cast hm.trans_le (le_max_left _ _)
    · exact_mod_cast max_le_max_left m (Nat.sub_le_sub_right hij 1)
  have hpoint (p : ℕ) (hp : p ∈ P) : 1/(p:ℝ)^2 ≤ f p - f (p+1) := by
    have hmp := hlo p hp
    have hp2 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    simp only [f, Nat.add_sub_cancel, max_eq_right (show m ≤ p-1 by omega),
      max_eq_right hmp.le, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    field_simp
    nlinarith
  calc
    _ ≤ ∑ p ∈ P, (f p - f (p+1)) := Finset.sum_le_sum hpoint
    _ ≤ ∑ p ∈ range (t+1), (f p - f (p+1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_range.mpr (by have := hhi p hp; omega))
        (fun i _ _ => sub_nonneg.mpr (hmono (Nat.le_succ i)))
    _ = f 0 - f (t+1) := Finset.sum_range_sub' _ _
    _ ≤ _ := by
      have : 0 ≤ f (t+1) := by unfold f; positivity
      simp [f]

set_option maxHeartbeats 650000 in
private lemma repeatEuler {P : Finset ℕ} {m t : ℕ} (s : ℕ)
    {z : ℝ} (hz : 0 < z) (hm : 2*z ≤ (m : ℝ)) (hlo : ∀ p ∈ P, m < p)
    (hhi : ∀ p ∈ P, p ≤ t) :
    ∑ h ∈ FourthTail.shells P s, z^s * ∏ p : P, repeatLocal p.val (h p) ≤ 3 := by
  classical
  have hm0 : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by linarith)
  let box := Fintype.piFinset (fun _ : P => range (s+1))
  have sub : FourthTail.shells P s ⊆ box := by
    intro h hh
    simp only [FourthTail.shells, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hh
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hh.1 i)
  have hsum : ∑ p : P, 2*z/(p.val : ℝ)^2 ≤ 1 := by
    rw [Finset.sum_coe_sort P (fun p => 2*z/(p:ℝ)^2)]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    have he := invSquareWindow P hm0 hlo hhi
    simp only [one_div] at he
    have hc := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*z by positivity)
    calc
      _ ≤ _ := hc
      _ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 hm
  calc
    _ = ∑ h ∈ FourthTail.shells P s, ∏ p : P, (z^(h p) * repeatLocal p.val (h p)) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, FourthTail.shell_total hh]
    _ ≤ ∑ h ∈ box, ∏ p : P, (z^(h p) * repeatLocal p.val (h p)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun h _ _ => Finset.prod_nonneg
        fun i _ => mul_nonneg (pow_nonneg hz.le _) (by unfold repeatLocal; split_ifs <;> positivity))
    _ = ∏ p : P, ∑ j ∈ range (s+1), z^j * repeatLocal p.val j :=
      Finset.sum_prod_piFinset (range (s+1)) (fun (p : P) (j : ℕ) => z^j * repeatLocal p.val j)
    _ ≤ ∏ p : P, (1+2*z/(p.val : ℝ)^2) := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hz.le _)
          (by unfold repeatLocal; split_ifs <;> positivity)
      · intro p _
        exact localWeight _ _ hz (hm.trans (by exact_mod_cast (hlo _ p.property).le))
    _ ≤ Real.exp (∑ p : P, 2*z/(p.val : ℝ)^2) :=
      Real.prod_one_add_le_exp_sum Finset.univ (fun _ => by positivity)
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum
    _ ≤ 3 := Real.exp_one_lt_three.le

/-- Divisor witnesses for (5.4), with one additive correlation error per integer
e = ∏ p^h. All divisibility events concern e times the product of its distinct primes. -/
theorem repeatWitness_tail {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {m t : ℕ} {G δ : ℝ} (hG : 0 < G) (hm : 8*G ≤ (m : ℝ))
    (hlo : ∀ p ∈ P, m < p) (hhi : ∀ p ∈ P, p ≤ t)
    (S : Finset ℕ) (weight : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ weight n)
    (X : ℕ → P → ℕ) (s : ℕ) (hδ : 0 ≤ δ)
    (hjoint : ∀ h : P → ℕ, (∑ i, h i) = s →
      FourthTail.event S weight (fun n => ∀ i, h i ≤ X n i) ≤
        G^s * (∏ p, repeatLocal p.val (h p)) + δ) :
    FourthTail.event S weight (fun n => s ≤ ∑ i, X n i) ≤
      3 * (1/4 : ℝ)^s + (t : ℝ)^s * δ := by
  classical
  have hEU := repeatEuler (P := P) s (z := 4*G) (by positivity) (by linarith) hlo hhi
  have hmain : (∑ h ∈ FourthTail.shells P s, G^s * ∏ p : P, repeatLocal p.val (h p)) ≤
      3*(1/4 : ℝ)^s := by
    have heq : G^s = (1/4 : ℝ)^s * (4*G)^s := by rw [← mul_pow]; ring_nf
    rw [heq]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left hEU (by positivity)
  calc
    _ ≤ ∑ h ∈ FourthTail.shells P s, FourthTail.event S weight (fun n => ∀ i, h i ≤ X n i) :=
      FourthTail.shell_cover S weight hw X s
    _ ≤ ∑ h ∈ FourthTail.shells P s, (G^s * (∏ p, repeatLocal p.val (h p)) + δ) :=
      Finset.sum_le_sum fun h hh => hjoint h (FourthTail.shell_total hh)
    _ = (∑ h ∈ FourthTail.shells P s, G^s * ∏ p, repeatLocal p.val (h p)) +
        ((FourthTail.shells P s).card : ℝ) * δ := by rw [Finset.sum_add_distrib]; simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add hmain (mul_le_mul_of_nonneg_right
      (by exact_mod_cast repeatWitnessCount hP hhi s) hδ)

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Filter

/-- The primes in Lau's third range, w < p ≤ T. -/
noncomputable def repeatPrimes (b k : ℕ) : Finset ℕ :=
  (⌊tCut 128 b k⌋₊+1).primesBelow.filter fun p => wCut b < (p : ℝ)

/-- The prime-power joint estimate needed from the backward sieve. For h>0,
the corresponding local condition is p^(h+1) ∣ n-k. -/
def RepeatJointBound : Prop :=
  ∃ G > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
    ∀ h : repeatPrimes b k → ℕ, (∑ i, h i) = 10 * Nat.log 2 k →
      FourthTail.event (support b) (weight b)
        (fun n => ∀ p, h p ≤ (n-k).factorization p.val - 1) ≤
      G^(10 * Nat.log 2 k) * (∏ p, repeatLocal p.val (h p)) +
        G * (scale b : ℝ) ^ (-(1/10 : ℝ))

private lemma ten_log_scale {k : ℕ} (hk : 2 ≤ k) :
    ((10 * Nat.log 2 k : ℕ) : ℝ) ≤ 20 * Real.log k := by
  have hk0 : (2:ℝ)^(Nat.log 2 k) ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have h := Real.log_le_log (by positivity) hk0
  rw [Real.log_pow] at h
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (Nat.log 2 k : ℝ) by positivity)
    (show 0 ≤ Real.log 2 - 1/2 by linarith)]

private lemma repeat_error {b k : ℕ} (hb : 4 ≤ b) (hk : 2 ≤ k) (hkb : k ≤ b)
    {G : ℝ} (hG : 0 < G) (hGb : G ≤ b) :
    (⌊tCut 128 b k⌋₊ : ℝ) ^ (10 * Nat.log 2 k) * (G * (scale b : ℝ) ^ (-(1/10 : ℝ))) ≤
      1/(128*(k:ℝ)^2) := by
  let s := 10 * Nat.log 2 k
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0:ℝ) < b := by positivity
  have hk0 : (0:ℝ) < k := by positivity
  have hbl := Real.log_nonneg hb'
  have hkl : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hp : (tCut 128 b k)^s ≤ (b:ℝ)^2 := by
    apply (Real.log_le_log_iff (pow_pos (Real.exp_pos _) _) (by positivity)).mp
    simp only [Real.log_pow, Real.log_exp, scale, Nat.cast_pow]
    norm_num
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (ten_log_scale hk) hbl
    change (s : ℝ) * Real.log b ≤ _ at hh
    nlinarith [mul_nonneg hkl.le hbl]
  have hfp : (⌊tCut 128 b k⌋₊ : ℝ)^s ≤ (b:ℝ)^2 :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.exp_pos _).le) _).trans hp
  have hδ : (scale b : ℝ) ^ (-(1/10 : ℝ)) = 1/(b:ℝ)^10 := by
    rw [scale, Nat.cast_pow, ← Real.rpow_natCast_mul hb0.le]
    norm_num [Real.rpow_neg hb0.le, one_div]
  rw [hδ]
  calc
    _ ≤ (b:ℝ)^2 * ((b:ℝ) * (1/(b:ℝ)^10)) :=
      mul_le_mul hfp (mul_le_mul_of_nonneg_right hGb (by positivity)) (by positivity) (by positivity)
    _ = 1/(b:ℝ)^7 := by field_simp
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      have hk' : (k:ℝ) ≤ b := by exact_mod_cast hkb
      have hab : (128 : ℝ) ≤ (b : ℝ)^5 := by
        calc
          (128 : ℝ) ≤ (4:ℝ)^5 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _
      calc
        _ ≤ (b:ℝ)^5 * (b:ℝ)^2 := mul_le_mul hab (pow_le_pow_left₀ hk0.le hk' _) (by positivity) (by positivity)
        _ = _ := by ring

private lemma repeatsBetween_le_sum (b k n : ℕ) :
    repeatsBetween (n-k) (wCut b) (tCut 128 b k) ≤
      ∑ p : repeatPrimes b k, ((n-k).factorization p.val - 1) := by
  classical
  rw [repeatsBetween, ← Finset.sum_filter,
    Finset.sum_coe_sort (repeatPrimes b k) (fun p => (n-k).factorization p - 1)]
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hpm, hw, hT⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr
    ⟨by have := Nat.le_floor hT; omega, Nat.prime_of_mem_primeFactors hpm⟩, hw⟩

/-- The prime-power joint bound suffices for the third simultaneous tail.
The contribution of the additive correlation error is summed once per integer. -/
theorem repeat_tail_of_joint (h : RepeatJointBound) : TailBound repeatCount := by
  classical
  obtain ⟨G, hG, h⟩ := h
  let m := ⌈8*G⌉₊
  have hm : 8*G ≤ (m:ℝ) := Nat.le_ceil _
  have hlim : Tendsto wCut atTop atTop := by
    have hl : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hx : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
      simpa [scale, Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ) < 100)
    exact hx.const_mul_atTop (by norm_num : (0:ℝ)<3/20)
  refine ⟨20, by norm_num, ?_⟩
  filter_upwards [h, hlim.eventually_ge_atTop (m:ℝ), eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop G] with b hj hwb hb hGb k hk hkb
  let P := repeatPrimes b k
  let s := 10 * Nat.log 2 k
  let X (n : ℕ) (p : P) := (n-k).factorization p.val - 1
  have hP (p : ℕ) (hp : p ∈ P) := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
  have hlo (p : ℕ) (hp : p ∈ P) : m < p := by
    exact_mod_cast hwb.trans_lt (Finset.mem_filter.mp hp).2
  have htail := repeatWitness_tail (P := P) (fun p hp => (hP p hp).2) hG hm hlo
    (fun p hp => Nat.lt_succ_iff.mp (hP p hp).1) (support b) (weight b)
    (fun n _ => weight_nonneg b n) X s (show 0 ≤ G * (scale b : ℝ)^(-(1/10 : ℝ)) by positivity) (hj k hk hkb)
  have hcover : FourthTail.event (support b) (weight b) (fun n => 20*Real.log k ≤ repeatCount b k n) ≤
      FourthTail.event (support b) (weight b) (fun n => s ≤ ∑ i, X n i) := by
    unfold FourthTail.event
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hg : 20*Real.log k ≤ repeatCount b k n
    · have hg' : s ≤ repeatsBetween (n-k) (wCut b) (tCut 128 b k) := by
        have hc := (ten_log_scale hk).trans hg
        change (s : ℝ) ≤ (repeatsBetween (n-k) (wCut b) (tCut 128 b k) : ℝ) at hc
        exact_mod_cast hc
      rw [ite_eq_left hg, ite_eq_left (hg'.trans (repeatsBetween_le_sum b k n))]
    · rw [ite_eq_right hg]
      split_ifs <;> simp [weight_nonneg]
  have hs : 3 ≤ s := by have := Nat.log_pos (b := 2) (by decide) hk; dsimp [s]; omega
  have hmain : 3 * (1/4 : ℝ)^s ≤ 1/(128 * (k:ℝ)^2) := by
    have ht := pow_le_pow_of_le_one (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num) hs
    norm_num at ht
    have he : (1/4 : ℝ)^s = (1/2 : ℝ)^s * (1/2 : ℝ)^s := by rw [← mul_pow]; norm_num
    rw [he]
    have hx := mul_le_mul_of_nonneg_right (show 3 * (1/2:ℝ)^s ≤ 1/2 by linarith)
      (show 0 ≤ (1/2:ℝ)^s by positivity)
    have ht' := half_pow_ten_log_le hk
    change (1/2:ℝ)^s ≤ _ at ht'
    have hk0 : (0:ℝ)<k := by positivity
    calc
      _ ≤ (1/2:ℝ) * (1/2:ℝ)^s := by linarith only [hx]
      _ ≤ (1/2:ℝ) * (1/(64*(k:ℝ)^2)) := mul_le_mul_of_nonneg_left ht' (by norm_num)
      _ = _ := by ring
  refine hcover.trans (htail.trans ?_)
  calc
    _ ≤ 1/(128*(k:ℝ)^2) + 1/(128*(k:ℝ)^2) := add_le_add hmain (repeat_error hb hk hkb hG hGb)
    _ = _ := by ring

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

/-- Number of entries of one residue class in a half-open interval. -/
def classCount (lo hi modulus residue : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter (fun n => n ≡ residue [MOD modulus])).card

/-- A residue class in an interval differs from its length divided by its
modulus by at most one. The residue may exceed either endpoint. -/
theorem classCount_error (lo hi q a : ℕ) (hab : lo ≤ hi) (hq : 0 < q) :
    |(classCount lo hi q a : ℝ) - ((hi:ℝ)-lo)/q| ≤ 1 := by
  let bot : ℚ := ((lo : ℚ) - a)/q
  let top : ℚ := ((hi : ℚ) - a)/q
  have hbt : bot ≤ top := div_le_div_of_nonneg_right
    (sub_le_sub_right (show (lo : ℚ) ≤ hi by exact_mod_cast hab) _) (by positivity)
  have hc : ((classCount lo hi q a : ℕ) : ℤ) = ⌈top⌉ - ⌈bot⌉ := by
    unfold classCount
    rw [Nat.Ico_filter_modEq_card lo hi hq a]
    exact max_eq_left (sub_nonneg.mpr <| Int.ceil_mono hbt)
  have hc' : (classCount lo hi q a : ℚ) = (⌈top⌉ : ℚ) - (⌈bot⌉ : ℚ) := by exact_mod_cast hc
  have ht : ((hi:ℚ)-lo)/q = top-bot := by dsimp [top, bot]; ring
  have hh : |(classCount lo hi q a : ℚ) - ((hi:ℚ)-lo)/q| ≤ 1 := by
    rw [hc', ht, abs_le]
    constructor <;> linarith [Int.le_ceil top, Int.le_ceil bot,
      Int.ceil_lt_add_one top, Int.ceil_lt_add_one bot]
  have hr := (Rat.cast_le (K := ℝ)).2 hh
  push_cast at hr
  exact hr

/-- When CRT refines a modulus from q to qD, the refined count is the base
count divided by D, up to two endpoints. This bound is uniform in the residues. -/
theorem classCount_refine_error (lo hi q D a v : ℕ) (hab : lo ≤ hi)
    (hq : 0 < q) (hD : 0 < D) :
    |(classCount lo hi (q*D) v : ℝ) - (classCount lo hi q a : ℝ)/D| ≤ 2 := by
  let span := (hi:ℝ)-lo
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hbase := classCount_error lo hi q a hab hq
  have href := classCount_error lo hi (q*D) v hab (Nat.mul_pos hq hD)
  let base := (classCount lo hi q a : ℝ)
  let refined := (classCount lo hi (q*D) v : ℝ)
  change |base - span/q| ≤ 1 at hbase
  push_cast at href
  change |refined - span/((q:ℝ)*D)| ≤ 1 at href
  change |refined - base/D| ≤ 2
  have he : refined - base/D =
      (refined - span/((q:ℝ)*D)) - (base - span/q)/D := by
    rw [← div_div, sub_div]
    ring
  rw [he]
  calc
    _ ≤ |refined - span/((q:ℝ)*D)| + |(base - span/q)/D| := abs_sub _ _
    _ ≤ 1 + 1/(D:ℝ) := by
      rw [abs_div, abs_of_pos hd]
      exact add_le_add href (div_le_div_of_nonneg_right hbase hd.le)
    _ ≤ 2 := by
      have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (show (1:ℝ) ≤ D by exact_mod_cast hD)
      rw [one_div_one] at hu
      linarith

/-- The endpoint error after summing the CRT counts in Lau, lines 941–971.
The coefficients in a squared Möbius sieve expansion can have either sign.
Apply this to its compatible tuples, with D equal to the common modulus ratio. -/
theorem signed_classCount_refinement {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (q a v : ι → ℕ) (lo hi D : ℕ) (hab : lo ≤ hi)
    (hq : ∀ i ∈ I, 0 < q i) (hD : 0 < D) :
    |(∑ i ∈ I, c i * classCount lo hi (q i * D) (v i)) -
      (∑ i ∈ I, c i * classCount lo hi (q i) (a i)) / D| ≤ 2 * ∑ i ∈ I, |c i| := by
  calc
    _ = |∑ i ∈ I, c i * ((classCount lo hi (q i * D) (v i) : ℝ) -
        (classCount lo hi (q i) (a i) : ℝ)/D)| := by
      congr 1
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ I, |c i * ((classCount lo hi (q i * D) (v i) : ℝ) -
        (classCount lo hi (q i) (a i) : ℝ)/D)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, 2 * |c i| := by
      refine Finset.sum_le_sum fun i hi' => ?_
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (classCount_refine_error lo hi (q i) D (a i) (v i)
        hab (hq i hi') hD) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

noncomputable def sieveShifts (b : ℕ) : Finset ℕ :=
  Finset.Icc 1 ⌊(Real.log (scale b)) ^ (1 / 1000 : ℝ)⌋₊

noncomputable def sieveDivisors (b j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊rCut b j⌋₊).filter fun d => d.Coprime ((smallPrimes b).prod id)

noncomputable def sieveCoefficient (b j d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * cutoff (Real.log d / Real.log (rCut b j))

noncomputable def sieveChoices (b : ℕ) : Finset (sieveShifts b → ℕ) :=
  Fintype.piFinset fun j => sieveDivisors b j.val

noncomputable def tupleCoefficient (b : ℕ) (f : sieveShifts b → ℕ) : ℝ :=
  ∏ j, sieveCoefficient b j.val (f j)

def tupleCongruence (b n : ℕ) (f : sieveShifts b → ℕ) : Prop :=
  ∀ j, n ≡ j.val [MOD f j]

noncomputable instance (b n : ℕ) (f : sieveShifts b → ℕ) : Decidable (tupleCongruence b n f) :=
  Classical.propDecidable _

/-- Common support for a backwards-shift divisor sum. -/
private theorem expand_row {b j n : ℕ} (hjn : j < n)
    (hcut : ∀ d : ℕ, rCut b j < d → sieveCoefficient b j d = 0) :
    (∑ d ∈ (n-j).divisors, if d.Coprime ((smallPrimes b).prod id)
        then sieveCoefficient b j d else 0) =
      ∑ d ∈ sieveDivisors b j, if n ≡ j [MOD d] then sieveCoefficient b j d else 0 := by
  classical
  have hm : n-j ≠ 0 := by omega
  apply Finset.sum_congr_of_eq_on_inter
  · intro d hd hn
    by_cases hc : d.Coprime ((smallPrimes b).prod id)
    · rw [ite_eq_left hc]
      apply hcut
      by_contra! h
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hdpos : 1 ≤ d := by
        by_contra! hneg
        have hd0 : d = 0 := by omega
        simp [hd0, hm] at hdvd
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, Nat.le_floor h⟩, hc⟩)
    · exact ite_eq_right hc
  · intro d _ hd
    apply ite_eq_right
    intro h
    exact hd (Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hjn.le).mp h.symm, hm⟩)
  · intro d hd hD
    have hcong := ((Nat.modEq_iff_dvd' hjn.le).mpr (Nat.mem_divisors.mp hd).1).symm
    rw [ite_eq_left (Finset.mem_filter.mp hD).2, ite_eq_left hcong]

private theorem tuple_sum (b n : ℕ) :
    (∏ j : sieveShifts b, ∑ d ∈ sieveDivisors b j.val,
        if n ≡ j.val [MOD d] then sieveCoefficient b j.val d else 0) =
      ∑ f ∈ sieveChoices b, if tupleCongruence b n f then tupleCoefficient b f else 0 := by
  classical
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : tupleCongruence b n f
  · rw [ite_eq_left hf]
    exact Finset.prod_congr rfl fun j _ => ite_eq_left (hf j)
  · rw [ite_eq_right hf]
    obtain ⟨j, hj⟩ := not_forall.mp hf
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- The unrestricted signed expansion in Lau, lines 941–951, with the required
individual shift in each congruence. -/
theorem rawWeight_expansion {b n : ℕ} (hn : ∀ j ∈ sieveShifts b, j < n)
    (hcut : ∀ j ∈ sieveShifts b, ∀ d : ℕ, rCut b j < d → sieveCoefficient b j d = 0) :
    rawWeight b n = ∑ f ∈ sieveChoices b, ∑ g ∈ sieveChoices b,
      if tupleCongruence b n f ∧ tupleCongruence b n g
        then tupleCoefficient b f * tupleCoefficient b g else 0 := by
  classical
  let row := fun j : ℕ => ∑ d ∈ (n-j).divisors,
    if d.Coprime ((smallPrimes b).prod id) then sieveCoefficient b j d else 0
  change (∏ j ∈ sieveShifts b, row j ^ 2) = _
  rw [Finset.prod_pow, ← Finset.prod_coe_sort (sieveShifts b) row]
  have hrows : (∏ j : sieveShifts b, row j.val) =
      ∏ j : sieveShifts b, ∑ d ∈ sieveDivisors b j.val,
        if n ≡ j.val [MOD d] then sieveCoefficient b j.val d else 0 :=
    Finset.prod_congr rfl fun j _ => expand_row (hn j.val j.property) (hcut j.val j.property)
  rw [hrows, tuple_sum, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hf : tupleCongruence b n f <;> by_cases hg : tupleCongruence b n g <;> simp [hf, hg]

/-- Sums of the actual weight over finite events are signed linear combinations
of counts of simultaneous congruences. -/
theorem rawWeight_sum_expansion (b : ℕ) (A : Finset ℕ)
    (hn : ∀ n ∈ A, ∀ j ∈ sieveShifts b, j < n)
    (hcut : ∀ j ∈ sieveShifts b, ∀ d : ℕ, rCut b j < d → sieveCoefficient b j d = 0) :
    (∑ n ∈ A, rawWeight b n) = ∑ f ∈ sieveChoices b, ∑ g ∈ sieveChoices b,
      (tupleCoefficient b f * tupleCoefficient b g) *
      ((A.filter (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ A, ∑ f ∈ sieveChoices b, ∑ g ∈ sieveChoices b,
        if tupleCongruence b n f ∧ tupleCongruence b n g
          then tupleCoefficient b f * tupleCoefficient b g else 0 :=
      Finset.sum_congr rfl fun n h => rawWeight_expansion (hn n h) hcut
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_filter (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)
        (fun _ => tupleCoefficient b f * tupleCoefficient b g)]
      simp [nsmul_eq_mul, mul_comm]

/-- Least period for all of a pair of divisor tuples. -/
noncomputable def tupleMod (b : ℕ) (f g : sieveShifts b → ℕ) : ℕ :=
  Finset.univ.lcm fun j => Nat.lcm (f j) (g j)

private lemma modEq_lcm_iff {ι : Type*} (I : Finset ι) (d : ι → ℕ) {x y : ℕ} :
    x ≡ y [MOD I.lcm d] ↔ ∀ i ∈ I, x ≡ y [MOD d i] := by
  classical
  constructor
  · intro h i hi
    exact h.of_dvd (Finset.dvd_lcm hi)
  · induction I using Finset.induction_on with
    | empty => intro _; simpa using (Nat.modEq_one : x ≡ y [MOD 1])
    | @insert i I _ ih =>
      intro h
      rw [Finset.lcm_insert]
      exact Nat.mod_lcm (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma tuple_pair_iff {b c n : ℕ} {f g : sieveShifts b → ℕ}
    (hf : tupleCongruence b c f) (hg : tupleCongruence b c g) :
    tupleCongruence b n f ∧ tupleCongruence b n g ↔ n ≡ c [MOD tupleMod b f g] := by
  rw [tupleMod, modEq_lcm_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ j _
    exact Nat.mod_lcm ((h₁ j).trans (hf j).symm) ((h₂ j).trans (hg j).symm)
  · intro h
    constructor
    · intro j
      exact ((h j (Finset.mem_univ j)).of_dvd (Nat.dvd_lcm_left _ _)).trans (hf j)
    · intro j
      exact ((h j (Finset.mem_univ j)).of_dvd (Nat.dvd_lcm_right _ _)).trans (hg j)

private lemma tupleMod_dvd {b : ℕ} (f g : sieveShifts b → ℕ) :
    tupleMod b f g ∣ ∏ j, (f j * g j) := by
  apply Finset.lcm_dvd
  intro j _
  exact (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)).trans
    (Finset.dvd_prod_of_mem (f := fun i => f i*g i) (Finset.mem_univ j))

private lemma tupleMod_info {b : ℕ} {f g : sieveShifts b → ℕ}
    (hf : f ∈ sieveChoices b) (hg : g ∈ sieveChoices b) :
    0 < tupleMod b f g ∧ (tupleMod b f g).Coprime ((smallPrimes b).prod id) := by
  classical
  have hF := Fintype.mem_piFinset.mp hf
  have hG := Fintype.mem_piFinset.mp hg
  constructor
  · apply Nat.pos_of_ne_zero
    intro h
    have hd := tupleMod_dvd f g
    rw [h, zero_dvd_iff] at hd
    have hpos : 0 < ∏ j, f j * g j := Finset.prod_pos fun j _ => Nat.mul_pos
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp (hF j)).1).1)
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp (hG j)).1).1)
    omega
  · apply Nat.Coprime.of_dvd_left (tupleMod_dvd f g)
    exact Nat.coprime_prod_left_iff.mpr fun j _ =>
      (Finset.mem_filter.mp (hF j)).2.mul_left (Finset.mem_filter.mp (hG j)).2

/-- A single congruence inside a half-open interval. -/
def congrInterval (lo hi W r : ℕ) : Finset ℕ :=
  (Finset.Ico lo hi).filter fun n => n ≡ r [MOD W]

private theorem count_tuple_class {b lo hi W r c : ℕ} {f g : sieveShifts b → ℕ}
    (hf : tupleCongruence b c f) (hg : tupleCongruence b c g)
    (hc : W.Coprime (tupleMod b f g)) :
    ((congrInterval lo hi W r).filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g).card =
      classCount lo hi (W * tupleMod b f g) (Nat.chineseRemainder hc r c) := by
  unfold classCount
  congr 1
  ext n
  simp only [congrInterval, Finset.mem_filter, tuple_pair_iff hf hg]
  constructor
  · rintro ⟨⟨hI,hW⟩,hM⟩
    exact ⟨hI, Nat.chineseRemainder_modEq_unique hc hW hM⟩
  · rintro ⟨hI,hC⟩
    exact ⟨⟨hI,(hC.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder hc r c).property.1⟩,
      (hC.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder hc r c).property.2⟩

/-- The common modulus ratio for two tiny-prime residue classes is D for
every compatible pair of sieve tuples. The empty intersections contribute zero. -/
theorem count_tuple_refine {b lo hi W D r v : ℕ} {f g : sieveShifts b → ℕ}
    (hf : f ∈ sieveChoices b) (hg : g ∈ sieveChoices b) (hab : lo ≤ hi)
    (hW : 0 < W) (hD : 0 < D)
    (hcop : ∀ t : ℕ, t.Coprime ((smallPrimes b).prod id) → t.Coprime (W*D)) :
    |(((congrInterval lo hi (W*D) v).filter
          (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ) -
      (((congrInterval lo hi W r).filter
          (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ)/D| ≤ 2 := by
  classical
  by_cases hex : ∃ c, tupleCongruence b c f ∧ tupleCongruence b c g
  · obtain ⟨c,hcf,hcg⟩ := hex
    obtain ⟨hL,hLP⟩ := tupleMod_info hf hg
    have hc := (hcop _ hLP).symm
    have hc' := hc.of_dvd_left (dvd_mul_right W D)
    rw [count_tuple_class hcf hcg hc, count_tuple_class hcf hcg hc']
    rw [show W * D * tupleMod b f g = (W * tupleMod b f g) * D by ring]
    exact classCount_refine_error _ _ _ _ _ _ hab (Nat.mul_pos hW hL) hD
  · have hzero (A : Finset ℕ) :
        (A.filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n _ h
      exact hex ⟨n,h⟩
    simp [hzero]

/-- Exact signed-expansion comparison for an extra small-prime congruence.
The numerator and denominator use the same backwards Selberg weight. -/
theorem rawWeight_class_refine (b lo hi W D r v : ℕ) (hab : lo ≤ hi)
    (hW : 0 < W) (hD : 0 < D)
    (hcop : ∀ t : ℕ, t.Coprime ((smallPrimes b).prod id) → t.Coprime (W*D))
    (hshift : ∀ j ∈ sieveShifts b, j < lo)
    (hcut : ∀ j ∈ sieveShifts b, ∀ d : ℕ, rCut b j < d → sieveCoefficient b j d = 0) :
    |(∑ n ∈ congrInterval lo hi (W*D) v, rawWeight b n) -
      (∑ n ∈ congrInterval lo hi W r, rawWeight b n) / D| ≤
      2 * (∑ f ∈ sieveChoices b, |tupleCoefficient b f|)^2 := by
  classical
  let F := sieveChoices b
  let c := tupleCoefficient b
  let ct := fun (q a : ℕ) (f g : sieveShifts b → ℕ) =>
    (((congrInterval lo hi q a).filter
      (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ)
  have hx (q a : ℕ) : (∑ n ∈ congrInterval lo hi q a, rawWeight b n) =
      ∑ f ∈ F, ∑ g ∈ F, (c f*c g) * ct q a f g := by
    apply rawWeight_sum_expansion b _ _ hcut
    intro n hn j hj
    exact (hshift j hj).trans_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  rw [hx, hx]
  let err := fun f g => ct (W*D) v f g - ct W r f g / D
  have hscale : ∀ f ∈ F, ∀ g ∈ F, |err f g| ≤ 2 :=
    fun _ hf _ hg => count_tuple_refine hf hg hab hW hD hcop
  calc
    _ = |∑ f ∈ F, ∑ g ∈ F, (c f*c g) * err f g| := by
      congr 1
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by dsimp [err]; ring
    _ ≤ ∑ f ∈ F, |∑ g ∈ F, (c f*c g) * err f g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ F, ∑ g ∈ F, 2 * (|c f| * |c g|) := by
      refine Finset.sum_le_sum fun f hf => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun g hg => ?_
      rw [abs_mul, abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (hscale _ hf _ hg) (by positivity)
    _ = _ := by
      change (∑ f ∈ F, ∑ g ∈ F, 2 * (|c f| * |c g|)) = 2 * (∑ f ∈ F, |c f|)^2
      simp only [← Finset.mul_sum, pow_two, ← Finset.sum_mul]

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Real

private lemma log_scale_one_le {b : ℕ} (hb : 2 ≤ b) : 1 ≤ log (scale b) := by
  have h := one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  have h2 := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ b by exact_mod_cast hb)
  simp [scale, log_pow]
  norm_num at h
  linarith

theorem sieveShift_lt_scale {b j : ℕ} (hb : 2 ≤ b) (hj : j ∈ sieveShifts b) : j < scale b := by
  have hL := log_scale_one_le hb
  have hs := Finset.mem_Icc.mp (show j ∈ Finset.Icc 1 _ from hj)
  have hcut : (j : ℝ) ≤ (log (scale b)) ^ (1/1000:ℝ) :=
    (Nat.cast_le.mpr hs.2).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  have hl : log (scale b) ^ (1/1000 : ℝ) ≤ log (scale b) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (1/1000:ℝ) ≤ 1 by norm_num)
  have hx : 0 < (scale b : ℝ) := by change 0 < ((b^100:ℕ):ℝ); positivity
  have hlog := log_le_sub_one_of_pos hx
  exact_mod_cast (show (j:ℝ) < scale b by linarith [hcut.trans hl])

private lemma one_lt_rCut {b j : ℕ} (hb : 2 ≤ b) (hj : j ∈ sieveShifts b) : 1 < rCut b j := by
  have hL := log_scale_one_le hb
  have hs := Finset.mem_Icc.mp (show j ∈ Finset.Icc 1 _ from hj)
  have hcut : (j : ℝ) ≤ (log (scale b)) ^ (1/1000:ℝ) :=
    (Nat.cast_le.mpr hs.2).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  rw [rCut, ite_eq_left hcut, Real.one_lt_exp_iff]
  have hjpos : 0 < (j:ℝ) := by exact_mod_cast hs.1
  exact div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hjpos _))

theorem sieveCoefficient_zero {b j : ℕ} (hb : 2 ≤ b) (hj : j ∈ sieveShifts b)
    (d : ℕ) (hd : rCut b j < d) : sieveCoefficient b j d = 0 := by
  have hr := one_lt_rCut hb hj
  have hl : log (rCut b j) ≤ log d := log_le_log (by linarith) hd.le
  rw [sieveCoefficient, cutoff_zero_of_one_le ((le_div_iff₀ (log_pos hr)).mpr (by linarith)),
    mul_zero]

private lemma abs_sieveCoefficient_le {b j : ℕ} (hb : 2 ≤ b) (hj : j ∈ sieveShifts b)
    (d : ℕ) : |sieveCoefficient b j d| ≤ 1 := by
  have h := cutoff_mem_unit (div_nonneg (log_natCast_nonneg d) (log_pos (one_lt_rCut hb hj)).le)
  have hM : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [sieveCoefficient, abs_mul, abs_of_nonneg h.1]
  exact (mul_le_mul_of_nonneg_right hM h.1).trans (by simpa using h.2)

theorem sieveCoefficient_mass {b : ℕ} (hb : 2 ≤ b) :
    (∑ f ∈ sieveChoices b, |tupleCoefficient b f|)^2 ≤ (scale b:ℝ)^(1/25:ℝ) := by
  classical
  have hcard (j : sieveShifts b) : ((sieveDivisors b j.val).card : ℝ) ≤ rCut b j.val := by
    have H : (sieveDivisors b j.val).card ≤ (Finset.Icc 1 ⌊rCut b j.val⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have H' : (sieveDivisors b j.val).card ≤ ⌊rCut b j.val⌋₊ := by simpa using H
    exact (Nat.cast_le.mpr H').trans (Nat.floor_le (by linarith [one_lt_rCut hb j.property]))
  have hsum : ∑ f ∈ sieveChoices b, |tupleCoefficient b f| ≤
      ∏ j ∈ sieveShifts b, rCut b j := calc
    _ ≤ ∑ _f ∈ sieveChoices b, (1:ℝ) := by
      refine Finset.sum_le_sum fun f _ => ?_
      rw [tupleCoefficient, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
        (fun j _ => abs_sieveCoefficient_le hb j.property _)
    _ = ∏ j : sieveShifts b, ((sieveDivisors b j.val).card : ℝ) := by
      simp [sieveChoices]
    _ ≤ ∏ j : sieveShifts b, rCut b j.val :=
      Finset.prod_le_prod₀ (by intros; positivity) (fun j _ => hcard j)
    _ = _ := Finset.prod_coe_sort _ _
  exact (pow_le_pow_left₀ (by positivity) hsum 2).trans (by
    rw [← Finset.prod_pow]
    exact sieveLevels_sq_le b hb)

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

/-- A prime-power modulus specified by its exponents on a finite prime set. -/
def primeMod (P : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ P, p^(e p)

private lemma primeMod_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (e : ℕ → ℕ) :
    0 < primeMod P e := Finset.prod_pos fun p h => pow_pos (hp p h).pos _

lemma primeMod_val {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (e : ℕ → ℕ) (p : ℕ) :
    (primeMod P e).factorization p = if p ∈ P then e p else 0 := by
  classical
  rw [primeMod, Nat.factorization_prod_apply (fun i hi => pow_ne_zero _ (hP i hi).ne_zero)]
  by_cases hp : p ∈ P
  · rw [ite_eq_left hp, Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self (hP p hp)
    · intro j hj hjp
      simp [(hP _ hj).factorization_pow, hjp]
    · simp [hp]
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun i hi => by
      have hne : i ≠ p := fun he => hp (he ▸ hi)
      simp [(hP i hi).factorization_pow, hne]

lemma primeMod_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (e : ℕ → ℕ)
    {n : ℕ} (hn : n ≠ 0) :
    primeMod P e ∣ n ↔ ∀ p ∈ P, e p ≤ n.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (primeMod_pos hP e).ne' hn]
  constructor
  · intro h p hp
    simpa [primeMod_val hP, hp] using h p
  · intro h p
    rw [primeMod_val hP]
    split_ifs with hp
    · exact h p hp
    · exact Nat.zero_le _

/-- Adding the tiny-prime congruences to the modulus W multiplies it by D.
The common factors at each prime stop at the fourth power. -/
theorem tiny_lcm {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (e : ℕ → ℕ) :
    (primeMod P (fun _ => 4)).lcm (primeMod P e) =
      primeMod P (fun _ => 4) * primeMod P (fun p => e p - 4) := by
  have hW := (primeMod_pos hP (fun _ => 4)).ne'
  have hU := (primeMod_pos hP e).ne'
  have hD := (primeMod_pos hP (fun p => e p - 4)).ne'
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hW hU) (mul_ne_zero hW hD)
  intro p
  rw [Nat.factorization_lcm hW hU, Nat.factorization_mul hW hD]
  simp only [Finsupp.sup_apply, Finsupp.add_apply, primeMod_val hP]
  split_ifs <;> omega

/-- The detectable excess is zero at primes outside the active subset. -/
noncomputable def extra (k : ℕ) (w : ℝ) (h : excessPrimes k w → ℕ) (p : ℕ) : ℕ :=
  if hp : p ∈ excessPrimes k w then h ⟨p,hp⟩ else 0

noncomputable def needed (k : ℕ) (w : ℝ) (h : excessPrimes k w → ℕ) (p : ℕ) : ℕ :=
  if extra k w h p = 0 then 0 else k.factorization p + extra k w h p

lemma smallPrimes_prime {b p : ℕ} (hp : p ∈ smallPrimes b) : p.Prime :=
  (Nat.mem_primesBelow.mp hp).2

private lemma excess_in_small (b k : ℕ) : excessPrimes k (wCut b) ⊆ smallPrimes b := by
  intro p hp
  obtain ⟨hpk,hw,_⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primesBelow.mpr ⟨by have := Nat.le_floor hw; omega, Nat.prime_of_mem_primeFactors hpk⟩

lemma tiny_event_iff {b k n : ℕ} (hkn : k < n) (h : excessPrimes k (wCut b) → ℕ) :
    (∀ p, h p ≤ (n-k).factorization p.val - k.factorization p.val) ↔
      n ≡ k [MOD primeMod (smallPrimes b) (needed k (wCut b) h)] := by
  rw [show (n ≡ k [MOD primeMod (smallPrimes b) (needed k (wCut b) h)]) ↔
      (k ≡ n [MOD primeMod (smallPrimes b) (needed k (wCut b) h)]) from ⟨Eq.symm, Eq.symm⟩,
    Nat.modEq_iff_dvd' hkn.le,
    primeMod_dvd_iff (fun _ => smallPrimes_prime) _ (by omega)]
  constructor
  · intro he p _
    by_cases hp : p ∈ excessPrimes k (wCut b)
    · have hh := he ⟨p,hp⟩
      simp only [needed, extra, dite_eq_left hp]
      split_ifs <;> dsimp at hh <;> omega
    · simp [needed, extra, hp]
  · intro he p
    have hh := he p.val (excess_in_small b k p.property)
    simp only [needed, extra, dite_eq_left p.property, Subtype.coe_eta] at hh
    split_ifs at hh <;> omega

lemma tiny_gcd_compatible {b k : ℕ} (hk : k ≠ 0) (h : excessPrimes k (wCut b) → ℕ) :
    (primeMod (smallPrimes b) (fun _ => 4)).gcd (primeMod (smallPrimes b) (needed k (wCut b) h)) ∣ k := by
  have hh := fun (p : ℕ) (hp : p ∈ smallPrimes b) => smallPrimes_prime hp
  have hW := (primeMod_pos hh (fun _ => 4)).ne'
  have hU := (primeMod_pos hh (needed k (wCut b) h)).ne'
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hW) hk).mp
  intro p
  rw [Nat.factorization_gcd hW hU]
  simp only [Finsupp.inf_apply, primeMod_val hh]
  by_cases hact : p ∈ excessPrimes k (wCut b)
  · have hp := excess_in_small b k hact
    have hv := ((smallPrimes_prime hp).pow_dvd_iff_le_factorization hk).mp
      (Finset.mem_filter.mp hact).2.2
    simp [hp]; omega
  · simp [needed, extra, hact]

lemma tiny_ratio_le {b k : ℕ} (hk : k ≠ 0) (h : excessPrimes k (wCut b) → ℕ) :
    (∏ p, (p.val : ℕ)^(h p)) ≤ primeMod (smallPrimes b) (fun p => needed k (wCut b) h p - 4) := by
  classical
  have hx : (∏ p : excessPrimes k (wCut b), (p.val : ℕ)^(h p)) =
      ∏ p ∈ excessPrimes k (wCut b), p^(extra k (wCut b) h p) := by
    rw [← Finset.prod_coe_sort (excessPrimes k (wCut b)) (fun p : ℕ => p^(extra k (wCut b) h p))]
    exact Finset.prod_congr rfl fun p _ => by simp [extra, p.property]
  rw [hx]
  calc
    _ ≤ ∏ p ∈ excessPrimes k (wCut b), p^(needed k (wCut b) h p - 4) := by
      apply Finset.prod_le_prod
      intro p hp
      have hprime := smallPrimes_prime (excess_in_small b k hp)
      have hv := (hprime.pow_dvd_iff_le_factorization hk).mp (Finset.mem_filter.mp hp).2.2
      apply Nat.pow_le_pow_right hprime.pos
      unfold needed
      split_ifs <;> omega
    _ = _ := by
      unfold primeMod
      apply Finset.prod_subset (excess_in_small b k)
      intro p _ hnot
      simp [needed, extra, hnot]

noncomputable def fourthMod (b : ℕ) : ℕ := primeMod (smallPrimes b) (fun _ => 4)

noncomputable def extraMod (b k : ℕ) (h : excessPrimes k (wCut b) → ℕ) : ℕ :=
  primeMod (smallPrimes b) (fun p => needed k (wCut b) h p - 4)

lemma support_iff_class {b n : ℕ} (hn : n ≠ 0) :
    n ∈ support b ↔ n ∈ Finset.Ico (scale b) (2*scale b + 1) ∧ n ≡ 0 [MOD fourthMod b] := by
  rw [support, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.modEq_zero_iff_dvd,
    fourthMod, primeMod_dvd_iff (fun _ => smallPrimes_prime) _ hn]
  simp only [Nat.lt_succ_iff]
  apply and_congr_right
  intro _
  exact forall_congr' fun p => forall_congr' fun hp =>
    (smallPrimes_prime hp).pow_dvd_iff_le_factorization hn

lemma coprime_primeMod {P : Finset ℕ} {d : ℕ} (hd : d.Coprime (P.prod id)) (e : ℕ → ℕ) :
    d.Coprime (primeMod P e) := Nat.coprime_prod_right_iff.mpr fun p hp =>
  (Nat.coprime_prod_right_iff.mp hd p hp).pow_right (e p)

/-- The joint small-prime event selects one refinement of the original class. -/
theorem tiny_class {b k : ℕ} (hk : k ≠ 0) (h : excessPrimes k (wCut b) → ℕ) :
    ∃ v : ℕ, ∀ n > k, ((n ≡ 0 [MOD fourthMod b]) ∧
        ∀ p, h p ≤ (n-k).factorization p.val - k.factorization p.val) ↔
        n ≡ v [MOD fourthMod b * extraMod b k h] := by
  let W := fourthMod b
  let U := primeMod (smallPrimes b) (needed k (wCut b) h)
  have hcompat : 0 ≡ k [MOD W.gcd U] := (Nat.modEq_zero_iff_dvd.mpr (tiny_gcd_compatible hk h)).symm
  let v := Nat.chineseRemainder' hcompat
  have hL : W.lcm U = fourthMod b * extraMod b k h :=
    tiny_lcm (fun _ => smallPrimes_prime) _
  refine ⟨v, fun n hn => ?_⟩
  rw [tiny_event_iff hn, ← hL]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Nat.mod_lcm (h₁.trans v.property.1.symm) (h₂.trans v.property.2.symm)
  · intro he
    exact ⟨(he.of_dvd (Nat.dvd_lcm_left _ _)).trans v.property.1,
      (he.of_dvd (Nat.dvd_lcm_right _ _)).trans v.property.2⟩

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

/-- Normalizing a raw sieve sum divides every event by the same total. -/
lemma normalized_event (b : ℕ) (E : ℕ → Prop) :
    FourthTail.event (support b) (weight b) E =
      FourthTail.event (support b) (rawWeight b) E / total b := by
  classical
  unfold FourthTail.event
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : E n <;> simp [hn, weight]

/-- The signed endpoint error is paid before normalization. The powers
1/25 and 7/20 leave 31/100 of saving in the normalized error. -/
theorem tiny_probability_of_raw {b k : ℕ} (hk : k ≠ 0)
    (hx : 1 ≤ (scale b : ℝ)) (hden : (scale b : ℝ)^(7/20 : ℝ) ≤ total b)
    (h : excessPrimes k (wCut b) → ℕ)
    (hraw : FourthTail.event (support b) (rawWeight b) (fun n => ∀ p,
      h p ≤ (n-k).factorization p.val - k.factorization p.val) ≤
      total b / (primeMod (smallPrimes b) (fun p => needed k (wCut b) h p - 4) : ℝ) +
        2 * (scale b : ℝ)^(1/25 : ℝ)) :
    FourthTail.event (support b) (weight b) (fun n => ∀ p,
      h p ≤ (n-k).factorization p.val - k.factorization p.val) ≤
      2 * ((∏ p, (1/(p.val : ℝ)) ^ h p) + (scale b : ℝ)^(-(3/10 : ℝ))) := by
  let x := (scale b : ℝ)
  let D := primeMod (smallPrimes b) (fun p => needed k (wCut b) h p - 4)
  let g := ∏ p : excessPrimes k (wCut b), (1/(p.val : ℝ)) ^ h p
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ht : 0 < total b := (Real.rpow_pos_of_pos hx0 _).trans_le hden
  have hp (p : excessPrimes k (wCut b)) : 0 < p.val :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.property).1).pos
  have hinv : 1/(D:ℝ) ≤ g := by
    have hs : 0 < ∏ p : excessPrimes k (wCut b), p.val ^ h p :=
      Finset.prod_pos fun p _ => pow_pos (hp p) _
    calc
      _ ≤ 1/((∏ p : excessPrimes k (wCut b), p.val ^ h p : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast hs) (by exact_mod_cast tiny_ratio_le hk h)
      _ = _ := by simp [g, one_div, Nat.cast_prod, Nat.cast_pow, inv_pow]
  have hcost : x^(1/25 : ℝ) ≤ x^(-(3/10 : ℝ)) * total b := calc
    _ ≤ x^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = x^(-(3/10 : ℝ)) * x^(7/20 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hx0.le _)
  have hmain : total b / (D:ℝ) ≤ g * total b := by
    calc
      _ = (1/(D:ℝ)) * total b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv ht.le
  rw [normalized_event]
  apply (div_le_iff₀ ht).mpr
  apply hraw.trans
  change total b / (D:ℝ) + 2*x^(1/25 : ℝ) ≤ 2*(g+x^(-(3/10 : ℝ)))*total b
  have hg : 0 ≤ g := Finset.prod_nonneg fun p _ => by positivity
  nlinarith only [hcost, hmain, mul_nonneg hg ht.le]

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

private theorem crt_pair_iff {n q d a k : ℕ} (h : a ≡ k [MOD q.gcd d]) :
    n ≡ a [MOD q] ∧ n ≡ k [MOD d] ↔ n ≡ (Nat.chineseRemainder' h : ℕ) [MOD q.lcm d] := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder' h).property
  exact ⟨fun ⟨ha,hk⟩ => Nat.mod_lcm (ha.trans h₁.symm) (hk.trans h₂.symm),
    fun hn => ⟨(hn.of_dvd (Nat.dvd_lcm_left _ _)).trans h₁,
      (hn.of_dvd (Nat.dvd_lcm_right _ _)).trans h₂⟩⟩

private lemma constrained_count (lo hi q d a k : ℕ) (h : a ≡ k [MOD q.gcd d]) :
    ((congrInterval lo hi q a).filter fun n => n ≡ k [MOD d]).card =
      classCount lo hi (q.lcm d) (Nat.chineseRemainder' h) := by
  unfold classCount
  congr 1
  ext n
  simp only [congrInterval, Finset.mem_filter, and_assoc, crt_pair_iff h]

private lemma constrained_empty (lo hi q d a k : ℕ) (h : ¬ a ≡ k [MOD q.gcd d]) :
    ((congrInterval lo hi q a).filter fun n => n ≡ k [MOD d]) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro n hn hnk
  apply h
  have hna := (Finset.mem_filter.mp hn).2
  exact (hna.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hnk.of_dvd (Nat.gcd_dvd_right _ _))

/-- Raising a forced modulus from d to d*e preserves compatibility whenever
its gcd with the existing progression stays fixed. This is the endpoint step
in Proposition 5.5(D), including the incompatible progressions. -/
theorem lift_count_same_gcd (lo hi q d e a k : ℕ) (hab : lo ≤ hi)
    (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hg : q.gcd (d*e) = q.gcd d) :
    |(((congrInterval lo hi q a).filter (fun n => n ≡ k [MOD d*e])).card : ℝ) -
      (((congrInterval lo hi q a).filter (fun n => n ≡ k [MOD d])).card : ℝ)/e| ≤ 2 := by
  by_cases hv : a ≡ k [MOD q.gcd d]
  · have hv' : a ≡ k [MOD q.gcd (d*e)] := hg.symm ▸ hv
    have hL : q.lcm (d*e) = (q.lcm d)*e := by
      apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left _ hq : 0 < q.gcd d)
      calc
        q.gcd d * q.lcm (d*e) = q * (d*e) := by rw [← hg, Nat.gcd_mul_lcm]
        _ = (q*d)*e := by ring
        _ = _ := by rw [← Nat.gcd_mul_lcm q d]; ring
    rw [constrained_count _ _ _ _ _ _ hv', constrained_count _ _ _ _ _ _ hv, hL]
    exact classCount_refine_error _ _ _ _ _ _ hab (Nat.lcm_pos hq hd) he
  · have hv' : ¬ a ≡ k [MOD q.gcd (d*e)] := by simpa [hg] using hv
    simp [constrained_empty _ _ _ _ _ _ hv, constrained_empty _ _ _ _ _ _ hv']

noncomputable def forcedInterval (lo hi W k d : ℕ) : Finset ℕ :=
  (congrInterval lo hi W 0).filter fun n => n ≡ k [MOD d]

private theorem mixedTuple_class {b lo hi W k d c : ℕ} {f g : sieveShifts b → ℕ}
    (hf : tupleCongruence b c f) (hg : tupleCongruence b c g) (hc : W.Coprime (tupleMod b f g)) :
    ((forcedInterval lo hi W k d).filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g) =
      (congrInterval lo hi (W*tupleMod b f g) (Nat.chineseRemainder hc 0 c)).filter
        fun n => n ≡ k [MOD d] := by
  ext n
  simp only [forcedInterval, congrInterval, Finset.mem_filter, tuple_pair_iff hf hg]
  constructor
  · rintro ⟨⟨⟨hI,hW⟩,hd⟩,hL⟩
    exact ⟨⟨hI,Nat.chineseRemainder_modEq_unique hc hW hL⟩,hd⟩
  · rintro ⟨⟨hI,hn⟩,hd⟩
    exact ⟨⟨⟨hI,(hn.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder hc 0 c).property.1⟩,
      hd⟩,(hn.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder hc 0 c).property.2⟩

private theorem mixedTuple_error {b lo hi W d e k : ℕ} {f g : sieveShifts b → ℕ}
    (hf : f ∈ sieveChoices b) (hg' : g ∈ sieveChoices b) (hab : lo ≤ hi)
    (hW : 0 < W) (hd : 0 < d) (he : 0 < e)
    (hco : ∀ t : ℕ, t.Coprime ((smallPrimes b).prod id) → t.Coprime W)
    (hg : (W * tupleMod b f g).gcd (d*e) = (W * tupleMod b f g).gcd d) :
    |(((forcedInterval lo hi W k (d*e)).filter
          (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ) -
      (((forcedInterval lo hi W k d).filter
          (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ)/e| ≤ 2 := by
  classical
  by_cases hX : ∃ c, tupleCongruence b c f ∧ tupleCongruence b c g
  · obtain ⟨c,hf',hg''⟩ := hX
    obtain ⟨hL,hLP⟩ := tupleMod_info hf hg'
    have hc := (hco _ hLP).symm
    rw [mixedTuple_class hf' hg'' hc, mixedTuple_class hf' hg'' hc]
    exact lift_count_same_gcd _ _ _ _ _ _ _ hab (Nat.mul_pos hW hL) hd he hg
  · have hzero (A : Finset ℕ) :
        (A.filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun {_} _ h => hX ⟨_,h⟩
    simp [hzero]

/-- Lifting a forced divisor to prime powers on the actual Selberg weight.
Only nonzero Möbius tuples require the common gcd condition. -/
theorem rawWeight_same_gcd_refine (b lo hi W d e k : ℕ) (hab : lo ≤ hi)
    (hW : 0 < W) (hd : 0 < d) (he : 0 < e)
    (hcop : ∀ t : ℕ, t.Coprime ((smallPrimes b).prod id) → t.Coprime W)
    (hgcd : ∀ f ∈ sieveChoices b, ∀ g ∈ sieveChoices b,
      tupleCoefficient b f * tupleCoefficient b g ≠ 0 →
      (W * tupleMod b f g).gcd (d*e) = (W * tupleMod b f g).gcd d)
    (hshift : ∀ j ∈ sieveShifts b, j < lo)
    (hcut : ∀ j ∈ sieveShifts b, ∀ d : ℕ, rCut b j < d → sieveCoefficient b j d = 0) :
    |(∑ n ∈ forcedInterval lo hi W k (d*e), rawWeight b n) -
      (∑ n ∈ forcedInterval lo hi W k d, rawWeight b n) / e| ≤
      2 * (∑ f ∈ sieveChoices b, |tupleCoefficient b f|)^2 := by
  classical
  let F := sieveChoices b
  let c := tupleCoefficient b
  let ct := fun (q : ℕ) (f g : sieveShifts b → ℕ) =>
    (((forcedInterval lo hi W k q).filter
      (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ)
  have hx (q : ℕ) : (∑ n ∈ forcedInterval lo hi W k q, rawWeight b n) =
      ∑ f ∈ F, ∑ g ∈ F, (c f*c g) * ct q f g := by
    apply rawWeight_sum_expansion b _ _ hcut
    intro n hn j hj
    exact (hshift j hj).trans_le (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  rw [hx, hx]
  let err := fun f g => ct (d*e) f g - ct d f g / e
  have hscale : ∀ f ∈ F, ∀ g ∈ F, c f*c g ≠ 0 → |err f g| ≤ 2 :=
    fun _ hf _ hg h0 => mixedTuple_error hf hg hab hW hd he hcop (hgcd _ hf _ hg h0)
  calc
    _ = |∑ f ∈ F, ∑ g ∈ F, (c f*c g) * err f g| := by
      congr 1
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by dsimp [err]; ring
    _ ≤ ∑ f ∈ F, |∑ g ∈ F, (c f*c g) * err f g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ F, ∑ g ∈ F, 2 * (|c f| * |c g|) := by
      refine Finset.sum_le_sum fun f hf => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun g hg => ?_
      by_cases h0 : c f*c g = 0
      · rw [h0, zero_mul, abs_zero]
        positivity
      · rw [abs_mul, abs_mul, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (hscale _ hf _ hg h0) (by positivity)
    _ = _ := by
      change (∑ f ∈ F, ∑ g ∈ F, 2 * (|c f| * |c g|)) = 2 * (∑ f ∈ F, |c f|)^2
      simp only [← Finset.mul_sum, pow_two, ← Finset.sum_mul]

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

/-- A nonzero Möbius coefficient forces all chosen divisors to be squarefree. -/
private lemma choice_squarefree {b : ℕ} {f : sieveShifts b → ℕ}
    (hf : tupleCoefficient b f ≠ 0) (j : sieveShifts b) : Squarefree (f j) := by
  by_contra h
  apply hf
  unfold tupleCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [sieveCoefficient, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private lemma squarefree_lcm_pair {a d : ℕ} (ha : Squarefree a) (hd : Squarefree d) :
    Squarefree (Nat.lcm a d) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hd.ne_zero)
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hd.ne_zero]
  exact max_le (ha.natFactorization_le_one p) (hd.natFactorization_le_one p)

theorem tupleMod_squarefree {b : ℕ} {f g : sieveShifts b → ℕ}
    (hc : tupleCoefficient b f * tupleCoefficient b g ≠ 0) : Squarefree (tupleMod b f g) := by
  classical
  have hf : tupleCoefficient b f ≠ 0 := left_ne_zero_of_mul hc
  have hg : tupleCoefficient b g ≠ 0 := right_ne_zero_of_mul hc
  have hs (s : Finset (sieveShifts b)) :
      Squarefree (s.lcm fun j => Nat.lcm (f j) (g j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s _ ih =>
      rw [Finset.lcm_insert]
      exact squarefree_lcm_pair (squarefree_lcm_pair (choice_squarefree hf j)
        (choice_squarefree hg j)) ih
  exact hs Finset.univ

/-- Raising exponents at existing primes leaves the overlap with the squarefree
sieve period unchanged. The part W of the period is coprime to the extra primes. -/
theorem gcd_lift_tuple {b W d e : ℕ} {f g : sieveShifts b → ℕ}
    (hc : tupleCoefficient b f * tupleCoefficient b g ≠ 0)
    (hW : W.Coprime (d*e)) (he : e ≠ 0) (hsub : e.primeFactors ⊆ d.primeFactors) :
    (W * tupleMod b f g).gcd (d*e) = (W * tupleMod b f g).gcd d := by
  let q := tupleMod b f g
  have hq : Squarefree q := tupleMod_squarefree hc
  have hWd := hW.of_dvd_right (dvd_mul_right d e)
  change (W*q).gcd (d*e) = (W*q).gcd d
  rw [hW.gcd_mul_left_cancel q, hWd.gcd_mul_left_cancel q]
  apply (Nat.Squarefree.ext_iff (hq.squarefree_of_dvd (Nat.gcd_dvd_left q (d*e)))
    (hq.squarefree_of_dvd (Nat.gcd_dvd_left q d))).mpr
  intro p hp
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hpq,hpde⟩
    refine ⟨hpq, ?_⟩
    rcases hp.dvd_mul.mp hpde with hpd | hpe
    · exact hpd
    · exact (Nat.mem_primeFactors.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp,hpe,he⟩))).2.1
  · exact fun ⟨hpq,hpd⟩ => ⟨hpq, hpd.trans (dvd_mul_right d e)⟩

end Erdos413.Lau
namespace Erdos413.Lau.Repair

open Nat Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction

/-- The periodic floor sum in the factorial bound for the small-prime modulus. -/
private def floorKernel (n : ℕ) : ℤ :=
  ((n/1 : ℕ) : ℤ) - ((n/2 : ℕ) : ℤ) - ((n/3 : ℕ) : ℤ) - ((n/5 : ℕ) : ℤ) + ((n/6 : ℕ) : ℤ) - ((n/7 : ℕ) : ℤ) + ((n/10 : ℕ) : ℤ) - ((n/12 : ℕ) : ℤ) + ((n/14 : ℕ) : ℤ) - ((n/20 : ℕ) : ℤ) - ((n/30 : ℕ) : ℤ) + ((n/35 : ℕ) : ℤ) - ((n/42 : ℕ) : ℤ) + ((n/60 : ℕ) : ℤ) - 2 * ((n/70 : ℕ) : ℤ) + ((n/84 : ℕ) : ℤ) - ((n/105 : ℕ) : ℤ) + ((n/140 : ℕ) : ℤ) + 2 * ((n/210 : ℕ) : ℤ) - 3 * ((n/420 : ℕ) : ℤ)

private theorem floorKernel_period (n : ℕ) : floorKernel (420+n) = floorKernel n := by
  have shift (d q : ℕ) (he : 420 = d*q) (hd : 0 < d) : (420+n)/d = q + n/d := by
    rw [he, Nat.mul_add_div hd]
  unfold floorKernel
  rw [shift 1 420 (by decide) (by decide),
      shift 2 210 (by decide) (by decide),
      shift 3 140 (by decide) (by decide),
      shift 5 84 (by decide) (by decide),
      shift 6 70 (by decide) (by decide),
      shift 7 60 (by decide) (by decide),
      shift 10 42 (by decide) (by decide),
      shift 12 35 (by decide) (by decide),
      shift 14 30 (by decide) (by decide),
      shift 20 21 (by decide) (by decide),
      shift 30 14 (by decide) (by decide),
      shift 35 12 (by decide) (by decide),
      shift 42 10 (by decide) (by decide),
      shift 60 7 (by decide) (by decide),
      shift 70 6 (by decide) (by decide),
      shift 84 5 (by decide) (by decide),
      shift 105 4 (by decide) (by decide),
      shift 140 3 (by decide) (by decide),
      shift 210 2 (by decide) (by decide),
      shift 420 1 (by decide) (by decide)]
  push_cast
  ring

private theorem floorKernel_mod (n : ℕ) : floorKernel n = floorKernel (n%420) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 420
    · rw [Nat.mod_eq_of_lt hn]
    · have he : n = 420 + (n-420) := by omega
      conv_lhs => rw [he, floorKernel_period, ih (n-420) (by omega)]
      exact congrArg floorKernel (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem floorKernel_table :
    ∀ i : Fin 420, (if 0 < i.val ∧ i.val < 80 then (1 : ℤ) else 0) ≤ floorKernel i := by
  decide +kernel

private theorem floorKernel_nonneg (n : ℕ) : 0 ≤ floorKernel n := by
  rw [floorKernel_mod]
  have h := floorKernel_table ⟨n%420,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  split_ifs at h <;> omega

private theorem floorKernel_cover {n : ℕ} (h : 0 < n) (h' : n < 80) :
    1 ≤ floorKernel n := by
  simpa [h, h'] using floorKernel_table ⟨n,by omega⟩

/-- Complete von Mangoldt expansion of a factorial, with a common upper endpoint. -/
private theorem mangoldt_floor_sum (N M : ℕ) (hNM : N ≤ M) :
    (∑ m ∈ range (M+1), Λ m * ((N/m : ℕ) : ℝ)) = Real.log (N.factorial) := by
  rw [← Real.sum_log_add_one_eq_log_factorial]
  calc
    _ = ∑ m ∈ range (M+1), ∑ j ∈ range N, (if m ∣ j+1 then Λ m else 0) := by
      apply sum_congr rfl
      intro m _
      rw [← sum_filter]
      simp [Nat.card_multiples, mul_comm]
    _ = ∑ j ∈ range N, ∑ m ∈ (j+1).divisors, Λ m := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      congr 1
      ext m
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · rintro ⟨hd,_⟩
        have := Nat.le_of_dvd (by omega : 0 < j+1) hd
        have := mem_range.mp hj
        exact ⟨by omega, hd⟩
    _ = _ := by simp [vonMangoldt_sum]

private theorem theta_cover (n : ℕ) :
    Chebyshev.theta n ≤ Chebyshev.theta (n/80 : ℕ) +
      ∑ m ∈ range (n+1), Λ m * (floorKernel (n/m) : ℝ) := by
  have repr (k : ℕ) (hk : k ≤ n) :
      Chebyshev.theta k = ∑ m ∈ range (n+1), if m.Prime ∧ m ≤ k then Λ m else 0 := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_filter]
    have he : (range (n+1)).filter (fun m => m.Prime ∧ m ≤ k) = k.primesLE := by
      ext m
      simp only [mem_filter, mem_range, Nat.mem_primesLE]
      grind
    rw [he]
    exact sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2).symm
  rw [repr n le_rfl, repr (n/80) (Nat.div_le_self ..), ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hm := mem_range.mp hp
  have h0 : 0 ≤ Λ p * (floorKernel (n/p) : ℝ) :=
    mul_nonneg vonMangoldt_nonneg (by exact_mod_cast floorKernel_nonneg _)
  by_cases h : p.Prime
  · by_cases hsmall : p ≤ n/80
    · simp [h, show p ≤ n by omega, hsmall, h0]
    · have lo := Nat.div_pos (show p ≤ n by omega) h.pos
      have hi : n/p < 80 := (Nat.div_lt_iff_lt_mul h.pos).mpr (by
        have h' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 80)).mp (lt_of_not_ge hsmall)
        simpa [Nat.mul_comm] using h')
      have ha : (1:ℝ) ≤ floorKernel (n/p) := by exact_mod_cast floorKernel_cover lo hi
      simpa [h, show p ≤ n by omega, hsmall] using
        (le_mul_of_one_le_right (vonMangoldt_nonneg (n := p)) ha)
  · simp [h, h0]


private theorem weighted_factorial_identity (n : ℕ) :
    (∑ m ∈ range (n+1), Λ m * (floorKernel (n/m) : ℝ)) =
      Real.log (n/1).factorial - Real.log (n/2).factorial - Real.log (n/3).factorial - Real.log (n/5).factorial + Real.log (n/6).factorial - Real.log (n/7).factorial + Real.log (n/10).factorial - Real.log (n/12).factorial + Real.log (n/14).factorial - Real.log (n/20).factorial - Real.log (n/30).factorial + Real.log (n/35).factorial - Real.log (n/42).factorial + Real.log (n/60).factorial - Real.log (n/70).factorial - Real.log (n/70).factorial + Real.log (n/84).factorial - Real.log (n/105).factorial + Real.log (n/140).factorial + Real.log (n/210).factorial + Real.log (n/210).factorial - Real.log (n/420).factorial - Real.log (n/420).factorial - Real.log (n/420).factorial := by
  simp_rw [← mangoldt_floor_sum _ n (Nat.div_le_self ..)]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold floorKernel
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.div_one]
  ring

private theorem factorial_band {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    |Real.log (n/d).factorial - (n:ℝ)/d*(Real.log n - Real.log d - 1)| ≤ Real.log n+1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
  have hx : (1:ℝ) ≤ (n:ℝ)/d := (one_le_div hd').mpr (by exact_mod_cast hn)
  have hlo := Real.le_sum_log hx
  have hhi := Real.sum_log_le hx
  rw [Nat.floor_div_natCast, Nat.floor_natCast, Real.sum_log_eq_log_factorial,
    Real.log_div hn'.ne' hd'.ne'] at hlo hhi
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem factorial_cover_bound {n : ℕ} (hn : 420 ≤ n) :
    (∑ m ∈ range (n+1), Λ m * (floorKernel (n/m) : ℝ)) ≤
      (n:ℝ)/420*(188*Real.log 2 + 120*Real.log 3 + 70*Real.log 5 + 35*Real.log 7) +
      24*(Real.log n + 1) := by
  rw [weighted_factorial_identity]
  have b1 := (abs_le.mp (factorial_band (d := 1) (by decide) (by omega : 1 ≤ n))).2
  have b2 := (abs_le.mp (factorial_band (d := 2) (by decide) (by omega : 2 ≤ n))).1
  have b3 := (abs_le.mp (factorial_band (d := 3) (by decide) (by omega : 3 ≤ n))).1
  have b5 := (abs_le.mp (factorial_band (d := 5) (by decide) (by omega : 5 ≤ n))).1
  have b6 := (abs_le.mp (factorial_band (d := 6) (by decide) (by omega : 6 ≤ n))).2
  have b7 := (abs_le.mp (factorial_band (d := 7) (by decide) (by omega : 7 ≤ n))).1
  have b10 := (abs_le.mp (factorial_band (d := 10) (by decide) (by omega : 10 ≤ n))).2
  have b12 := (abs_le.mp (factorial_band (d := 12) (by decide) (by omega : 12 ≤ n))).1
  have b14 := (abs_le.mp (factorial_band (d := 14) (by decide) (by omega : 14 ≤ n))).2
  have b20 := (abs_le.mp (factorial_band (d := 20) (by decide) (by omega : 20 ≤ n))).1
  have b30 := (abs_le.mp (factorial_band (d := 30) (by decide) (by omega : 30 ≤ n))).1
  have b35 := (abs_le.mp (factorial_band (d := 35) (by decide) (by omega : 35 ≤ n))).2
  have b42 := (abs_le.mp (factorial_band (d := 42) (by decide) (by omega : 42 ≤ n))).1
  have b60 := (abs_le.mp (factorial_band (d := 60) (by decide) (by omega : 60 ≤ n))).2
  have b70 := (abs_le.mp (factorial_band (d := 70) (by decide) (by omega : 70 ≤ n))).1
  have b84 := (abs_le.mp (factorial_band (d := 84) (by decide) (by omega : 84 ≤ n))).2
  have b105 := (abs_le.mp (factorial_band (d := 105) (by decide) (by omega : 105 ≤ n))).1
  have b140 := (abs_le.mp (factorial_band (d := 140) (by decide) (by omega : 140 ≤ n))).2
  have b210 := (abs_le.mp (factorial_band (d := 210) (by decide) (by omega : 210 ≤ n))).2
  have b420 := (abs_le.mp (factorial_band (d := 420) (by decide) (by omega : 420 ≤ n))).1
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2 * 5 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l12 : Real.log 12 = Real.log 2 + Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2 * 2 * 3 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [show (14:ℝ) = 2 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l20 : Real.log 20 = Real.log 2 + Real.log 2 + Real.log 5 := by
    rw [show (20:ℝ) = 2 * 2 * 5 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2 * 3 * 5 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l35 : Real.log 35 = Real.log 5 + Real.log 7 := by
    rw [show (35:ℝ) = 5 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (42:ℝ) = 2 * 3 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l60 : Real.log 60 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (60:ℝ) = 2 * 2 * 3 * 5 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
    rw [show (70:ℝ) = 2 * 5 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l84 : Real.log 84 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (84:ℝ) = 2 * 2 * 3 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (105:ℝ) = 3 * 5 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l140 : Real.log 140 = Real.log 2 + Real.log 2 + Real.log 5 + Real.log 7 := by
    rw [show (140:ℝ) = 2 * 2 * 5 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (210:ℝ) = 2 * 3 * 5 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  have l420 : Real.log 420 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (420:ℝ) = 2 * 2 * 3 * 5 * 7 by norm_num]
    repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  norm_num at b1
  norm_num at b2
  norm_num at b3
  norm_num at b5
  norm_num [l6] at b6
  norm_num at b7
  norm_num [l10] at b10
  norm_num [l12] at b12
  norm_num [l14] at b14
  norm_num [l20] at b20
  norm_num [l30] at b30
  norm_num [l35] at b35
  norm_num [l42] at b42
  norm_num [l60] at b60
  norm_num [l70] at b70
  norm_num [l84] at b84
  norm_num [l105] at b105
  norm_num [l140] at b140
  norm_num [l210] at b210
  norm_num [l420] at b420
  simp only [Nat.div_one]
  linarith only [b1, b2, b3, b5, b6, b7, b10, b12, b14, b20, b30, b35, b42, b60, b70, b84, b105, b140, b210, b420]


private theorem log_coefficient :
    (188*Real.log 2 + 120*Real.log 3 + 70*Real.log 5 + 35*Real.log 7)/420
      + Real.log 4/80 < 1073/1000 := by
  have b2 : Real.log 2 < 0.694 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 0.694) (by norm_num) 11)
  have b3 : Real.log 3 < 1.099 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 1.099) (by norm_num) 11)
  have b5 : Real.log 5 < 1.610 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 1.610) (by norm_num) 11)
  have b7 : Real.log 7 < 1.947 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 1.947) (by norm_num) 11)
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

/-- A factorial-ratio cover gives the small-prime bound needed for the mass. -/
theorem eventual_theta_upper : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ 43/40*x := by
  have hlog := (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/50000 by norm_num))
  filter_upwards [hlog, eventually_ge_atTop (100000:ℝ)] with x hx hlarge
  have hxpos : 0 ≤ x := by linarith
  simp [Real.norm_eq_abs, abs_of_nonneg hxpos, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ x))] at hx
  let n := ⌊x⌋₊
  have hn : 420 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hnx : (n:ℝ) ≤ x := Nat.floor_le hxpos
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlo := Real.log_le_log hnpos hnx
  have hdiv : ((n/80:ℕ):ℝ) ≤ (n:ℝ)/80 := Nat.cast_div_le
  have h1 := Chebyshev.theta_le_log4_mul_x (x := (n/80:ℕ)) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hdiv (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  have h3 := mul_le_mul_of_nonneg_right log_coefficient.le hnpos.le
  have h4 := (theta_cover n).trans (add_le_add h1 (factorial_cover_bound hn))
  rw [Chebyshev.theta_eq_theta_coe_floor]
  change Chebyshev.theta n ≤ _
  linarith

end Erdos413.Lau.Repair

namespace Erdos413.Lau

open Filter

/-- Repair of the small-prime estimate for normalization. The fourth-power
modulus has exponent at most (3/20)·4·(43/40) = 129/200. -/
theorem fourthMod_eventual_upper :
    ∀ᶠ b : ℕ in atTop, (fourthMod b : ℝ) ≤ (scale b : ℝ) ^ (129/200 : ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto wCut atTop atTop := by
    have hx : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
      simpa [scale, Real.log_pow] using hlog.const_mul_atTop (by norm_num : (0:ℝ) < 100)
    exact hx.const_mul_atTop (by norm_num : (0:ℝ) < 3/20)
  filter_upwards [hw.eventually Repair.eventual_theta_upper, eventually_ge_atTop 2] with b hb hb2
  have hx : (0:ℝ) < scale b := by unfold scale; positivity
  have hW : fourthMod b = (primorial ⌊wCut b⌋₊)^4 := by
    rw [fourthMod, primeMod, Finset.prod_pow]
    rfl
  rw [hW, Nat.cast_pow]
  apply (Real.log_le_log_iff (pow_pos (by exact_mod_cast primorial_pos _) 4)
    (Real.rpow_pos_of_pos hx _)).mp
  rw [Real.log_pow, ← Chebyshev.theta_eq_log_primorial, Real.log_rpow hx]
  change Chebyshev.theta (wCut b) ≤ 43/40*(3/20*Real.log (scale b)) at hb
  linarith

end Erdos413.Lau

namespace Erdos413.Lau

open Finset

/-- CRT density of a compatible pair of divisor tuples in the free residue. -/
noncomputable def tupleDensity (b : ℕ) (f g : sieveShifts b → ℕ) : ℝ := by
  classical
  exact if ∃ c, tupleCongruence b c f ∧ tupleCongruence b c g
    then (tupleMod b f g : ℝ)⁻¹ else 0

/-- The complete-period mean in the normalization repair. -/
noncomputable def completeMean (b : ℕ) : ℝ :=
  ∑ f ∈ sieveChoices b, ∑ g ∈ sieveChoices b,
    (tupleCoefficient b f * tupleCoefficient b g) * tupleDensity b f g

/-- Repair of the signed CRT step in (6.9) for the actual backward weight. -/
theorem total_completeMean_error {b : ℕ} (hb : 2 ≤ b) :
    |total b - ((scale b : ℝ) + 1) / fourthMod b * completeMean b| ≤
      (scale b : ℝ) ^ (1/25 : ℝ) := by
  classical
  let x := scale b
  let W := fourthMod b
  let F := sieveChoices b
  let c := tupleCoefficient b
  let ct := fun (f g : sieveShifts b → ℕ) =>
    (((support b).filter (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card : ℝ)
  have hx : 0 < x := by dsimp [x,scale]; positivity
  have hW : 0 < W := primeMod_pos (fun _ => smallPrimes_prime) _
  have hs : support b = congrInterval x (2*x+1) W 0 := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp [support, congrInterval, x, show ¬ scale b ≤ 0 by omega]
    · rw [congrInterval, Finset.mem_filter]
      exact support_iff_class hn
  have hct (f : sieveShifts b → ℕ) (hf : f ∈ F) (g : sieveShifts b → ℕ) (hg : g ∈ F) :
      |ct f g - ((x : ℝ) + 1) / W * tupleDensity b f g| ≤ 1 := by
    by_cases hex : ∃ c, tupleCongruence b c f ∧ tupleCongruence b c g
    · obtain ⟨r, hrf, hrg⟩ := hex
      obtain ⟨hm, hco⟩ := tupleMod_info hf hg
      have hC := (coprime_primeMod hco (fun _ => 4)).symm
      change W.Coprime (tupleMod b f g) at hC
      dsimp only [ct, tupleDensity]
      rw [ite_eq_left ⟨r, hrf, hrg⟩, hs, count_tuple_class hrf hrg hC]
      have h := classCount_error x (2*x+1) (W * tupleMod b f g)
        (Nat.chineseRemainder hC 0 r) (by omega) (Nat.mul_pos hW hm)
      push_cast at h
      convert h using 2; ring
    · have hzero : ((support b).filter (fun n => tupleCongruence b n f ∧
          tupleCongruence b n g)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun {n} _ hh => hex ⟨n,hh⟩
      simp [ct, tupleDensity, hex, hzero]
  have hexpand : total b = ∑ f ∈ F, ∑ g ∈ F, (c f * c g) * ct f g :=
    rawWeight_sum_expansion b _ (fun _ hn _ hj =>
      (sieveShift_lt_scale hb hj).trans_le (support_bounds hn).1)
      (fun _ hj _ => sieveCoefficient_zero hb hj _)
  rw [hexpand]
  let err := fun f g => ct f g - ((x : ℝ)+1)/W * tupleDensity b f g
  have he : (∑ f ∈ F, ∑ g ∈ F, (c f*c g) * ct f g) -
      ((x:ℝ)+1)/W * completeMean b = ∑ f ∈ F, ∑ g ∈ F, (c f*c g) * err f g := by
    unfold completeMean
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by dsimp [err,c]; ring
  apply le_trans _ (sieveCoefficient_mass hb)
  rw [he]
  calc
    _ ≤ ∑ f ∈ F, |∑ g ∈ F, (c f*c g) * err f g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ F, ∑ g ∈ F, |c f| * |c g| := by
      refine Finset.sum_le_sum fun f hf => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun g hg => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (hct f hf g hg)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl


/-- The square of the truncated divisor sum makes sense on every residue. -/
noncomputable def periodWeight (b n : ℕ) : ℝ :=
  (∑ f ∈ sieveChoices b, if tupleCongruence b n f then tupleCoefficient b f else 0)^2

private lemma period_classCount (q a Q : ℕ) (hq : 0 < q) (hQ : q ∣ Q) :
    (classCount 0 Q q a : ℝ) = (Q : ℝ) / q := by
  obtain ⟨u,rfl⟩ := hQ
  have hN : (classCount 0 (q*u) q a : ℤ) = u := by
    unfold classCount
    rw [Nat.Ico_filter_modEq_card _ _ hq]
    push_cast
    have hident : ((q : ℚ)*u - a) / q = -(a:ℚ)/q + u := by
      field_simp; ring
    rw [hident,Int.ceil_add_natCast]
    simp
  have hR : (classCount 0 (q*u) q a : ℝ) = u := by exact_mod_cast hN
  rw [hR]
  push_cast
  field_simp

/-- Repair of (6.9). In a complete period the CRT main term is a sum of squares. -/
theorem completeMean_sum_period (b Q : ℕ)
    (hdiv : ∀ f ∈ sieveChoices b, ∀ g ∈ sieveChoices b,
      tupleCoefficient b f * tupleCoefficient b g ≠ 0 → tupleMod b f g ∣ Q) :
    (∑ n ∈ Finset.range Q, periodWeight b n) = (Q : ℝ) * completeMean b := by
  classical
  let F := sieveChoices b
  let c := tupleCoefficient b
  have hx (n : ℕ) : periodWeight b n = ∑ f ∈ F, ∑ g ∈ F,
      if tupleCongruence b n f ∧ tupleCongruence b n g then c f*c g else 0 := by
    rw [periodWeight,sq,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    split_ifs <;> simp_all [c]
  simp_rw [hx]
  rw [Finset.sum_comm]
  unfold completeMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  change (∑ n ∈ Finset.range Q, if tupleCongruence b n f ∧ tupleCongruence b n g
      then c f * c g else 0) = (Q:ℝ) * ((c f * c g) * tupleDensity b f g)
  by_cases hn : c f * c g = 0
  · simp [hn]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases he : ∃ n, tupleCongruence b n f ∧ tupleCongruence b n g
  · obtain ⟨r,hr,hg'⟩ := he
    have heq : ((Finset.range Q).filter (fun n => tupleCongruence b n f ∧
        tupleCongruence b n g)).card = classCount 0 Q (tupleMod b f g) r := by
      simp only [classCount,Nat.Ico_zero_eq_range,tuple_pair_iff hr hg']
    rw [heq,period_classCount _ _ _ (tupleMod_info hf hg).1 (hdiv _ hf _ hg hn),
      tupleDensity,ite_eq_left ⟨r,hr,hg'⟩]
    ring
  · have hz : ((Finset.range Q).filter fun n => tupleCongruence b n f ∧
        tupleCongruence b n g) = ∅ := Finset.filter_eq_empty_iff.mpr fun {n} _ h => he ⟨n,h⟩
    simp [tupleDensity,he,hz]


/-- Every eligible prime factor of a divisor tuple lies above w and at most b. -/
private lemma sieveDivisor_primes {b j d p : ℕ} (hb : 2 ≤ b) (hj : j ∈ sieveShifts b)
    (hd : d ∈ sieveDivisors b j) (hp : p ∈ d.primeFactors) : p ∈ primeBand (wCut b) b := by
  obtain ⟨hsize,hcop⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdpos,hdR⟩ := Finset.mem_Icc.mp hsize
  obtain ⟨hp', hpd, -⟩ := Nat.mem_primeFactors.mp hp
  have hsmall : p ∉ smallPrimes b := by
    intro hm
    exact (hp'.coprime_iff_not_dvd.mp (hcop.of_dvd_left hpd)) (Finset.dvd_prod_of_mem id hm)
  have hwp : ⌊wCut b⌋₊ < p := by
    by_contra! h
    exact hsmall (Nat.mem_primesBelow.mpr ⟨by omega, hp'⟩)
  have hjj := Finset.mem_Icc.mp (show j ∈ Finset.Icc 1 _ from hj)
  have hLpos := Real.log_natCast_nonneg b
  have hcut : (j : ℝ) ≤ (Real.log (scale b))^(1/1000:ℝ) :=
    (Nat.cast_le.mpr hjj.2).trans (Nat.floor_le (by positivity))
  have hjpos : 1 ≤ (j:ℝ)^50 := one_le_pow₀ (by exact_mod_cast hjj.1)
  have hr : rCut b j ≤ (b:ℝ) := by
    rw [rCut,ite_eq_left hcut,log_scale, ← Real.exp_log (show 0 < (b:ℝ) by positivity)]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity : 0 < 100*(j:ℝ)^50)]
    rw [Real.log_exp]
    nlinarith [mul_le_mul_of_nonneg_left hjpos hLpos]
  have hdle : d ≤ b := by simpa using hdR.trans (Nat.floor_le_floor hr)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hwp, by simpa using
    ((Nat.le_of_dvd (by omega) hpd).trans hdle)⟩,hp'⟩

private lemma tupleMod_dvd_largePeriod {b : ℕ} (hb : 2 ≤ b) {f g : sieveShifts b → ℕ}
    (hf : f ∈ sieveChoices b) (hg : g ∈ sieveChoices b)
    (hc : tupleCoefficient b f * tupleCoefficient b g ≠ 0) :
    tupleMod b f g ∣ (primeBand (wCut b) b).prod id := by
  have ht {t : sieveShifts b → ℕ} (ht : t ∈ sieveChoices b)
      (hc : tupleCoefficient b t ≠ 0) (j : sieveShifts b) :
      t j ∣ (primeBand (wCut b) b).prod id := by
    have hd := Fintype.mem_piFinset.mp ht j
    rw [← Nat.prod_primeFactors_of_squarefree (choice_squarefree hc j)]
    apply Finset.prod_dvd_prod_of_subset
    exact fun p hp => sieveDivisor_primes hb j.property hd hp
  exact Finset.lcm_dvd fun j _ => Nat.lcm_dvd (ht hf (left_ne_zero_of_mul hc) j)
    (ht hg (right_ne_zero_of_mul hc) j)

/-- A residue that avoids every large-prime shift has period weight one. -/
private lemma periodWeight_rough {b n : ℕ} (hb : 2 ≤ b)
    (hrough : ∀ p ∈ primeBand (wCut b) b, ∀ j ∈ sieveShifts b, ¬ n ≡ j [MOD p]) :
    periodWeight b n = 1 := by
  classical
  have h1 (j : sieveShifts b) : 1 ∈ sieveDivisors b j.val := by
    simp [sieveDivisors, (one_lt_rCut hb j.property).le]
  have hmem : (fun _ : sieveShifts b => 1) ∈ sieveChoices b := Fintype.mem_piFinset.mpr h1
  rw [periodWeight, Finset.sum_eq_single (fun _ => 1)]
  · simp [tupleCongruence, Nat.ModEq, Nat.mod_one, tupleCoefficient, sieveCoefficient, cutoff_at_zero]
  · intro f hf hn
    rw [ite_eq_right]
    intro hc
    apply hn
    funext j
    by_contra hj
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hj
    have hd := Fintype.mem_piFinset.mp hf j
    have h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hpB := sieveDivisor_primes hb j.property hd (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)
    exact hrough p hpB j j.property ((hc j).of_dvd hpd)
  · exact fun h => (h hmem).elim


/-- The complete mean dominates the density of residues above the shifts
at every eligible prime. The estimate is uniform in the number of shifts. -/
theorem completeMean_ge_rough_product {b : ℕ} (hb : 2 ≤ b) :
    let P := primeBand (wCut b) b
    let H := ⌊(Real.log (scale b)) ^ (1/1000:ℝ)⌋₊ + 1
    (∏ p ∈ P, ((p - H : ℕ) : ℝ) / p) ≤ completeMean b := by
  classical
  intro P H
  let Q := P.prod id
  let V := (p : P) → Fin (p.val - H)
  let a := fun (v : V) (p : P) => H + (v p).val
  let moduli := fun p : P => p.val
  have hp (p : P) : p.val.Prime := (Finset.mem_filter.mp p.property).2
  have hpos (p : P) (_ : p ∈ (Finset.univ : Finset P)) : moduli p ≠ 0 := (hp p).ne_zero
  have hco : Set.Pairwise ((Finset.univ : Finset P) : Set P) (fun p q => (moduli p).Coprime (moduli q)) := by
    intro p _ q _ h
    exact (Nat.coprime_primes (hp p) (hp q)).mpr (fun he => h (Subtype.ext he))
  let r := fun v : V => Nat.chineseRemainderOfFinset (a v) moduli Finset.univ hpos hco
  have hrlt (v : V) : (r v).val < Q := by
    exact (Nat.chineseRemainderOfFinset_lt_prod (a v) moduli hpos hco).trans_eq
      (Finset.prod_coe_sort P id)
  have halt (v : V) (p : P) : a v p < p.val := by
    have := (v p).isLt
    dsimp only [a]
    omega
  have hinj : Function.Injective (fun v : V => (r v).val) := by
    intro v v' heq
    funext p
    have hc := ((r v).property p (Finset.mem_univ p)).symm
    change (r v).val = (r v').val at heq
    rw [heq] at hc
    have hh : a v p ≡ a v' p [MOD p.val] := hc.trans ((r v').property p (Finset.mem_univ p))
    change a v p % p.val = a v' p % p.val at hh
    rw [Nat.mod_eq_of_lt (halt _ _), Nat.mod_eq_of_lt (halt _ _)] at hh
    exact Fin.ext (Nat.add_left_cancel hh)
  let e : V ↪ ℕ := ⟨_,hinj⟩
  have hrw (v : V) : periodWeight b (e v) = 1 := by
    apply periodWeight_rough hb
    intro p hpB j hj hc
    let p' : P := ⟨p,hpB⟩
    have hh : a v p' ≡ j [MOD p] :=
      ((r v).property p' (Finset.mem_univ p')).symm.trans hc
    have ha := halt v p'
    have hjK : j < H := Nat.lt_succ_of_le (Finset.mem_Icc.mp (show j ∈ Finset.Icc 1 _ from hj)).2
    have hja : j < a v p' := hjK.trans_le (Nat.le_add_right H _)
    change a v p' % p = j % p at hh
    rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt (hja.trans ha)] at hh
    exact hja.ne hh.symm
  have hcast : ((∏ p ∈ P, (p-H) : ℕ) : ℝ) = ∏ p ∈ P, ((p-H : ℕ):ℝ) := Nat.cast_prod (R := ℝ) (fun p : ℕ => p-H) P
  have hsum : ((∏ p ∈ P, (p-H) : ℕ) : ℝ) ≤ ∑ n ∈ Finset.range Q, periodWeight b n := calc
    _ = ∑ v : V, (1:ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      congr 1
      rw [show Fintype.card V = ∏ p : P, (p.val-H) by simp [V, Fintype.card_pi]]
      exact (Finset.prod_coe_sort P (fun p => p-H)).symm
    _ = ∑ n ∈ Finset.univ.map e, periodWeight b n := by simp [Finset.sum_map,hrw]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hn
      exact Finset.mem_range.mpr (hrlt v)) (fun n _ _ => sq_nonneg _)
  rw [completeMean_sum_period b Q (fun _ hf _ hg hc =>
      tupleMod_dvd_largePeriod hb hf hg hc)] at hsum
  rw [Finset.prod_div_distrib,div_le_iff₀]
  · rw [hcast] at hsum
    simpa [Q,Nat.cast_prod,mul_comm] using hsum
  · exact Finset.prod_pos fun p hpB => by
      exact_mod_cast (Finset.mem_filter.mp hpB).2.pos



open Real Filter in
/-- The normalization repair needs only a complete-mean lower bound and a
primorial upper bound. This lemma accounts for the signed interval endpoints. -/
theorem normalization_of_completeMean
    (hW : ∀ᶠ b : ℕ in atTop, (fourthMod b:ℝ) ≤ (scale b:ℝ)^(129/200:ℝ))
    (hM : ∀ᶠ b : ℕ in atTop, (scale b:ℝ)^(-1/1000:ℝ) ≤ completeMean b) :
    ∀ᶠ b : ℕ in atTop, (scale b:ℝ)^(7/20:ℝ) ≤ total b := by
  filter_upwards [hW,hM,eventually_ge_atTop (2^250 : ℕ)] with b hw hm hb
  have hb' : 2 ≤ b := le_trans (by norm_num : 2 ≤ (2:ℕ)^250) hb
  let x : ℝ := scale b
  have hx : (2:ℝ)^250 ≤ x := by dsimp only [x]; exact_mod_cast hb.trans scale_le
  have hx1 : 1 ≤ x := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hw0 : 0 < (fourthMod b:ℝ) := by exact_mod_cast (show 0 < fourthMod b from primeMod_pos (fun _ => smallPrimes_prime) _)
  have he : (2:ℝ) ≤ x^(1/250:ℝ) := calc
    _ = ((2:ℝ)^250)^(1/250:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have herr : x^(1/25:ℝ) ≤ x^(7/20:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlead : x^(7/20:ℝ) + x^(1/25:ℝ) ≤ ((x+1)/fourthMod b) * completeMean b := calc
    _ ≤ 2*x^(7/20:ℝ) := by linarith
    _ ≤ x^(1/250:ℝ)*x^(7/20:ℝ) := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx0.le _)
    _ = (x/x^(129/200:ℝ))*x^(-1/1000:ℝ) := by
      conv_rhs => lhs; lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul _ hm (Real.rpow_nonneg hx0.le _) (by positivity)
      exact (div_le_div_of_nonneg_left hx0.le hw0 hw).trans
        (div_le_div_of_nonneg_right (by linarith) hw0.le)
  have hbound := (abs_le.mp (total_completeMean_error hb')).1
  change -(x^(1/25:ℝ)) ≤ total b - (x+1)/fourthMod b * completeMean b at hbound
  change x^(7/20:ℝ) ≤ total b
  linarith

end Erdos413.Lau

namespace Erdos413.Lau
open Finset Filter Real

/-- The rough-residue density costs less than one thousandth of the exponent.
Only the elementary upper bound for the sum of reciprocal primes is used. -/
theorem eventually_rough_product_lower :
    ∀ᶠ b : ℕ in atTop, let H := ⌊(Real.log (scale b)) ^ (1/1000:ℝ)⌋₊ + 1
      (scale b : ℝ)^(-1/1000:ℝ) ≤ ∏ p ∈ primeBand (wCut b) b, ((p-H : ℕ):ℝ)/p := by
  have hLtop : Tendsto (fun b : ℕ => log (scale b)) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [scale,Real.log_pow] using h.const_mul_atTop (by norm_num : (0:ℝ)<100)
  have hwtop : Tendsto wCut atTop atTop := hLtop.const_mul_atTop (by norm_num : (0:ℝ)<3/20)
  have hYtop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hLtop
  filter_upwards [eventually_ge_atTop 2,hYtop.eventually_ge_atTop 1000,
    hLtop.eventually_ge_atTop 100, hwtop.eventually_ge_atTop (exp 1),
    hwtop.eventually eventually_primeReciprocals_le] with b hb hY hL hw hrec
  let L := log (scale b)
  let Y := L^(1/4:ℝ)
  let H := ⌊L^(1/1000:ℝ)⌋₊ + 1
  let P := primeBand (wCut b) b
  change 1000 ≤ Y at hY
  change 100 ≤ L at hL
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := by linarith
  have hY4 : Y^4=L := by
    dsimp only [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  have hHR : (H:ℝ) ≤ 2*Y := by
    dsimp [H]
    push_cast
    have h := Nat.floor_le (Real.rpow_nonneg hLpos.le (1/1000:ℝ))
    have hh : L^(1/1000:ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hYsq : (1000:ℝ)^2 ≤ Y^2 := pow_le_pow_left₀ (by norm_num) hY 2
  have hYcub : (1000:ℝ)^3 ≤ Y^3 := pow_le_pow_left₀ (by norm_num) hY 3
  have hsize : 2*(H:ℝ) ≤ wCut b := by
    change _ ≤ 3/20*L
    nlinarith [mul_le_mul_of_nonneg_right hYcub hYpos.le]
  have hprime (p : ℕ) (hp : p ∈ P) : wCut b < (p:ℝ) := by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (Nat.floor_lt' (Finset.mem_filter.mp hp).2.ne_zero).mp this
  have hpp (p : ℕ) (hp : p ∈ P) : 0 < (p:ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hsub (p : ℕ) (hp : p ∈ P) : H < p := by
    have := hsize.trans_lt (hprime _ hp)
    exact_mod_cast (show (H:ℝ) < p by linarith [show 0 ≤ (H:ℝ) by positivity])
  have hfac (p : ℕ) (hp : p ∈ P) : 0 < ((p-H : ℕ):ℝ)/p :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt (hsub _ hp)) (hpp _ hp)
  have hexp (p : ℕ) (hp : p ∈ P) :
      -(2*(H:ℝ)) * (p:ℝ)⁻¹ ≤ log (((p-H:ℕ):ℝ)/p) := by
    let u := (H:ℝ)/p
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu2 : u ≤ 1/2 := (div_le_iff₀ (hpp _ hp)).mpr (by linarith [hsize.trans_lt (hprime _ hp)])
    have hu : 0 < 1-u := by linarith
    have heq : ((p-H:ℕ):ℝ)/p = 1-u := by
      rw [Nat.cast_sub (hsub _ hp).le,sub_div, div_self (hpp _ hp).ne']
    rw [heq]
    have hinv : (1-u)⁻¹ ≤ 1+2*u := by
      rw [← one_div, div_le_iff₀ hu]
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu2)]
    have hlog := Real.one_sub_inv_le_log_of_pos hu
    have he : -(2*(H:ℝ)) * (p:ℝ)⁻¹ = -2*u := by dsimp [u]; ring
    rw [he]
    linarith
  have hS : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 20*Y := by
    by_cases hwb : wCut b ≤ (b:ℝ)
    · have hbL : 1 ≤ log b := by have := log_scale b; dsimp [L] at hL; linarith
      have hwL : 1 ≤ log (wCut b) := by simpa using Real.log_le_log (Real.exp_pos _) hw
      have hLL : log (log b) ≤ 4*Y := calc
        _ ≤ log L := Real.log_le_log (by linarith) (by dsimp [L]; rw [log_scale]; linarith)
        _ = 4*log Y := by rw [← hY4, log_pow]; norm_num
        _ ≤ _ := by linarith [Real.log_le_self hYpos.le]
      have hD : 0 ≤ log 4 + 1 := by positivity
      have hD' : log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
      have hrec' := hrec _ hwb
      have hsum : (∑ p ∈ P, (p:ℝ)⁻¹) = primeReciprocals (wCut b) b := by
        rw [← Finset.sum_coe_sort P (fun p : ℕ => (p:ℝ)⁻¹)]
        exact sum_inv_primeBand _ _
      rw [hsum]
      refine hrec'.trans ?_
      have ha := Real.log_nonneg hwL
      have hc := div_le_self hD hbL
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : log (log b) - log (wCut b) ≤ 4*Y) hD,
        mul_le_mul_of_nonneg_right hD' hYpos.le]
    · have hem : P = ∅ := by
        change (Finset.Ioc ⌊wCut b⌋₊ ⌊(b:ℝ)⌋₊).filter Nat.Prime = ∅
        rw [Finset.Ioc_eq_empty_of_le (Nat.floor_le_floor (not_le.mp hwb).le)]
        rfl
      simp [hem,hYpos.le]
  have hx : 0 < (scale b:ℝ) := by dsimp [scale]; positivity
  change (scale b:ℝ)^(-1/1000:ℝ) ≤ ∏ p ∈ P, ((p-H:ℕ):ℝ)/p
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (Finset.prod_pos hfac)).mp
  rw [Real.log_rpow hx,Real.log_prod (fun p hp => (hfac p hp).ne')]
  refine le_trans ?_ (Finset.sum_le_sum hexp)
  rw [← Finset.mul_sum]
  change -1/1000*L ≤ _
  have hLH : 2*(H:ℝ) * (∑ p ∈ P, (p:ℝ)⁻¹) ≤ (4*Y)*(20*Y) :=
    mul_le_mul (by linarith) hS (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hYsq (sq_nonneg Y)]

end Erdos413.Lau

namespace Erdos413.Lau
open Filter

/-- Normalization of the backward Selberg weight. Lau (6.9), lines 740–745 and 790–797,
Repair via the complete-period rough-residue lower bound. -/
lemma normalization_input : ∀ᶠ b : ℕ in atTop, (scale b : ℝ)^(7/20 : ℝ) ≤ total b := by
  apply normalization_of_completeMean fourthMod_eventual_upper
  filter_upwards [eventually_rough_product_lower, eventually_ge_atTop 2] with b h hb
  exact h.trans (completeMean_ge_rough_product hb)

theorem normalization_pos : ∀ᶠ b : ℕ in atTop, 0 < total b := by
  filter_upwards [normalization_input, eventually_ge_atTop 2] with b h hb
  exact (Real.rpow_pos_of_pos (by change 0 < ((b^100:ℕ):ℝ); positivity) _).trans_le h

end Erdos413.Lau
namespace Erdos413.Lau

open Filter Finset
open FourthTail (event)
/-- Joint small-prime valuation tails. Backward version of (5.10) and
Lemma 6.5, lines 234–237 and 929–971. -/
lemma joint_input :
    ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b → ∀ h : excessPrimes k (wCut b) → ℕ,
      event (support b) (weight b) (fun n => ∀ p, h p ≤
        (n-k).factorization p.val - k.factorization p.val) ≤
      2 * ((∏ p, (1 / (p.val : ℝ)) ^ h p) + (scale b : ℝ) ^ (-(3/10 : ℝ))) := by
  classical
  filter_upwards [normalization_input, eventually_ge_atTop 2] with b hden hb k hk hkb h
  let x := scale b
  let W := fourthMod b
  let D := extraMod b k h
  let I := Finset.Ico x (2*x+1)
  let E (n : ℕ) := ∀ p, h p ≤ (n-k).factorization p.val - k.factorization p.val
  have hxb : b < x := by
    simpa only [x, scale, pow_one] using (Nat.pow_lt_pow_right (by omega : 1 < b) (by decide : 1 < 100))
  have hink {n : ℕ} (hn : n ∈ I) : k < n :=
    (hkb.trans_lt hxb).trans_le (Finset.mem_Ico.mp hn).1
  have hW : 0 < W := primeMod_pos (fun _ => smallPrimes_prime) _
  have hD : 0 < D := primeMod_pos (fun _ => smallPrimes_prime) _
  have hs : support b = congrInterval x (2*x+1) W 0 := by
    ext n
    by_cases hn : n = 0
    · subst n
      have hx0 : 0 < scale b := by omega
      simp [support, congrInterval, x, hx0.not_ge]
    · rw [congrInterval, Finset.mem_filter]
      exact support_iff_class (b := b) hn
  obtain ⟨v,hv⟩ := tiny_class (b := b) (by omega : k ≠ 0) h
  have heq : (support b).filter E = congrInterval x (2*x+1) (W*D) v := by
    rw [hs]
    ext n
    change ((n ∈ (I.filter (fun n => n ≡ 0 [MOD W])).filter E) ↔
      n ∈ I.filter (fun n => n ≡ v [MOD W*D]))
    simp only [Finset.mem_filter]
    by_cases hn : n ∈ I
    · simpa only [hn, true_and] using hv n (hink hn)
    · simp [hn]
  apply tiny_probability_of_raw (by omega : k ≠ 0) (by exact_mod_cast (show 1 ≤ scale b by omega)) hden
  have hcmp := rawWeight_class_refine b x (2*x+1) W D 0 v (by omega) hW hD
    (fun t ht => Nat.Coprime.mul_right (coprime_primeMod ht _) (coprime_primeMod ht _))
    (fun j hj => sieveShift_lt_scale hb hj) (fun j hj d hd => sieveCoefficient_zero hb hj d hd)
  have hupper := (le_abs_self _).trans hcmp
  have h' := mul_le_mul_of_nonneg_left (sieveCoefficient_mass hb) (by norm_num : (0:ℝ) ≤ 2)
  have hm : total b = ∑ n ∈ congrInterval x (2*x+1) W 0, rawWeight b n := by rw [total, hs]
  change event (support b) (rawWeight b) E ≤ total b / (D : ℝ) + _
  unfold event
  have hsum : (∑ n ∈ support b, if E n then rawWeight b n else 0) =
      ∑ n ∈ (support b).filter E, rawWeight b n := (Finset.sum_filter _ _).symm
  convert (show (∑ n ∈ (support b).filter E, rawWeight b n) ≤ total b / (D:ℝ) +
      2*(scale b : ℝ)^(1/25:ℝ) by rw [heq, hm]; linarith) using 1
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) hsum
  by_cases he : E n <;> simp [he]

end Erdos413.Lau
namespace Erdos413.Lau

open Finset
open FourthTail (event)

/-- The signed CRT comparison proves prime-power lifting after normalization. -/
theorem normalized_lift {b k d e : ℕ} (hb : 2 ≤ b) (hkb : k ≤ b)
    (hd : 0 < d) (he : 0 < e) (hW : (fourthMod b).Coprime (d*e))
    (hsub : e.primeFactors ⊆ d.primeFactors) (hden : (scale b : ℝ)^(7/20 : ℝ) ≤ total b) :
    event (support b) (weight b) (fun n => d*e ∣ n-k) ≤
      event (support b) (weight b) (fun n => d ∣ n-k) / e +
      2 * (scale b : ℝ)^(-(1/10 : ℝ)) := by
  classical
  let W := fourthMod b
  let x := scale b
  have hb' : b < x := by
    simpa only [x, scale, pow_one] using (Nat.pow_lt_pow_right (by omega : 1 < b) (by decide : 1 < 100))
  have hW' : 0 < W := primeMod_pos (fun _ => smallPrimes_prime) _
  have hcmp := rawWeight_same_gcd_refine b x (2*x+1) W d e k (by omega) hW' hd he
    (fun _ hc => coprime_primeMod hc _) (fun _ _ _ _ hfg => gcd_lift_tuple hfg hW he.ne' hsub)
    (fun _ hj => sieveShift_lt_scale hb hj) (fun _ hj _ hd' => sieveCoefficient_zero hb hj _ hd')
  have hco (a : ℕ) : event (support b) (rawWeight b) (fun n => a ∣ n-k) =
      ∑ n ∈ forcedInterval x (2*x+1) W k a, rawWeight b n := by
    have hS : (support b).filter (fun n => a ∣ n-k) = forcedInterval x (2*x+1) W k a := by
      ext n
      simp only [forcedInterval, congrInterval, Finset.mem_filter]
      by_cases hI : n ∈ Ico x (2*x+1)
      · have hkn := (hkb.trans_lt hb').trans_le (Finset.mem_Ico.mp hI).1
        rw [support_iff_class (by omega : n ≠ 0)]
        have iffmod : a ∣ n - k ↔ n ≡ k [MOD a] :=
          (Nat.modEq_iff_dvd' hkn.le).symm.trans ⟨Eq.symm, Eq.symm⟩
        simp only [iffmod, x, W]
      · have hn : n ∉ support b := fun hm => hI (Finset.mem_Ico.mpr
          ⟨(support_bounds hm).1, Nat.lt_succ_of_le (support_bounds hm).2⟩)
        simp [hn,hI]
    rw [← hS, Finset.sum_filter]
    unfold event
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : a ∣ n-k <;> simp [hn]
  rw [← hco, ← hco] at hcmp
  have hmass := sieveCoefficient_mass hb
  have hraw := (le_abs_self _).trans hcmp
  have hx : 1 ≤ (scale b : ℝ) := by exact_mod_cast (show 1 ≤ scale b by omega)
  have hx0 : 0 < (scale b : ℝ) := zero_lt_one.trans_le hx
  have ht := (Real.rpow_pos_of_pos hx0 _).trans_le hden
  have hcost : (scale b : ℝ)^(1/25 : ℝ) ≤ (scale b : ℝ)^(-(1/10 : ℝ)) * total b := calc
    _ ≤ (scale b : ℝ)^(-(1/10 : ℝ) + 7/20) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ ≤ _ := by rw [Real.rpow_add hx0]; exact mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hx0.le _)
  rw [normalized_event, normalized_event, div_le_iff₀ ht]
  have heR : (0:ℝ) < e := by exact_mod_cast he
  field_simp [ht.ne', heR.ne'] at hraw ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hcost) heR.le,
    mul_nonneg (sub_nonneg.mpr hmass) heR.le]

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Filter

/-- Proposition 5.5(D) after dividing both of the CRT counts by the total weight. -/
def RepeatLiftBound : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
    ∀ h : repeatPrimes b k → ℕ, (∑ i, h i) = 10 * Nat.log 2 k →
      FourthTail.event (support b) (weight b)
        (fun n => ∀ p, h p ≤ (n-k).factorization p.val - 1) ≤
      FourthTail.event (support b) (weight b) (fun n => ∀ p, h p ≠ 0 → p.val ∣ n-k) /
        ((∏ p, p.val ^ h p : ℕ) : ℝ) + 2 * (scale b : ℝ) ^ (-(1/10 : ℝ))

theorem repeatJoint_of_squarefree_lift (H : WideSquarefree) (L : RepeatLiftBound) :
    RepeatJointBound := by
  classical
  obtain ⟨G,hG,h⟩ := H
  refine ⟨G,by linarith, ?_⟩
  filter_upwards [h,L] with b hb hL k hk hkb a ha
  let P := repeatPrimes b k
  let e : P ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hrad := hb k hk hkb P e a ha.le (fun i => Or.inr (by
    obtain ⟨hprime, hlo⟩ := Finset.mem_filter.mp i.property
    obtain ⟨hhi,hp⟩ := Nat.mem_primesBelow.mp hprime
    exact ⟨hp,hlo,(Nat.le_floor_iff (Real.exp_pos _).le).mp (Nat.lt_succ_iff.mp hhi)⟩))
  have hid : (∏ p : P, (if a p = 0 then (1 : ℝ) else (p.val : ℝ)⁻¹)) /
      ((∏ p : P, p.val ^ a p : ℕ) : ℝ) = ∏ p : P, repeatLocal p.val (a p) := by
    simp only [Nat.cast_prod, Nat.cast_pow]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : a p = 0 <;> simp [repeatLocal, hp, pow_succ, div_eq_mul_inv, inv_pow, mul_comm]
  refine (hL k hk hkb a ha).trans ?_
  calc
    _ ≤ (G^(∑ i, a i) * (∏ p : P, if a p = 0 then (1:ℝ) else (p.val : ℝ)⁻¹)) /
          ((∏ p : P, p.val ^ a p : ℕ) : ℝ) + G*(scale b : ℝ)^(-(1/10 : ℝ)) :=
      add_le_add (div_le_div_of_nonneg_right hrad (by positivity))
        (mul_le_mul_of_nonneg_right hG (by positivity))
    _ = _ := by rw [mul_div_assoc, hid, ha]

end Erdos413.Lau
namespace Erdos413.Lau

open Finset

/-- The squarefree part and the remaining prime powers in a repetition witness. -/
noncomputable def repeatRad (b k : ℕ) (h : repeatPrimes b k → ℕ) : ℕ :=
  ∏ p, if h p = 0 then 1 else p.val

noncomputable def repeatMultiplier (b k : ℕ) (h : repeatPrimes b k → ℕ) : ℕ :=
  ∏ p, p.val ^ h p

private lemma repeatPrime {b k : ℕ} (i : repeatPrimes b k) : Nat.Prime i.val :=
  (Nat.mem_primesBelow.mp (Finset.mem_filter.mp i.property).1).2

theorem repeatMul_ne_zero (b k : ℕ) (h : repeatPrimes b k → ℕ) : repeatMultiplier b k h ≠ 0 :=
  (Finset.prod_pos fun i _ => pow_pos (repeatPrime i).pos (h i)).ne'

theorem repeatRad_ne_zero (b k : ℕ) (h : repeatPrimes b k → ℕ) : repeatRad b k h ≠ 0 := by
  apply Nat.pos_iff_ne_zero.mp
  unfold repeatRad
  exact Finset.prod_pos fun i _ => by split_ifs <;> first | exact Nat.zero_lt_one | exact (repeatPrime i).pos

theorem repeatMul_support (b k : ℕ) (h : repeatPrimes b k → ℕ) :
    (repeatMultiplier b k h).primeFactors ⊆ (repeatRad b k h).primeFactors := by
  intro q hq
  obtain ⟨hp,he,_⟩ := Nat.mem_primeFactors.mp hq
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, repeatRad_ne_zero b k h⟩
  unfold repeatMultiplier at he
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp he
  have hn : h i ≠ 0 := by
    intro hn
    rw [hn, pow_zero, Nat.dvd_one] at hi
    exact hp.ne_one hi
  have hl := Finset.dvd_prod_of_mem (f := fun j : repeatPrimes b k => if h j = 0 then 1 else j.val)
    (Finset.mem_univ i)
  rw [ite_eq_right hn] at hl
  exact (hp.dvd_of_dvd_pow hi).trans hl

theorem fourthMod_coprime_repeat (b k : ℕ) (h : repeatPrimes b k → ℕ) :
    (fourthMod b).Coprime (repeatRad b k h * repeatMultiplier b k h) := by
  unfold fourthMod primeMod
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  apply Nat.Coprime.pow_left
  have hs := Nat.mem_primesBelow.mp (show q ∈ (⌊wCut b⌋₊+1).primesBelow from hq)
  have hw : (0:ℝ) ≤ wCut b := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hqw : (q:ℝ) ≤ wCut b := (Nat.cast_le.mpr (show q ≤ ⌊wCut b⌋₊ by omega)).trans
    (Nat.floor_le hw)
  have H (i : repeatPrimes b k) : q.Coprime i.val := by
    apply hs.2.coprime_iff_not_dvd.mpr
    intro hi
    have eq := (Nat.prime_dvd_prime_iff_eq hs.2 (repeatPrime i)).mp hi
    have hwi := (Finset.mem_filter.mp i.property).2
    rw [← eq] at hwi
    exact hwi.not_ge hqw
  apply Nat.Coprime.mul_right
  · unfold repeatRad
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    split_ifs with hi
    · exact Nat.coprime_one_right _
    · exact H i
  · unfold repeatMultiplier
    exact Nat.coprime_prod_right_iff.mpr (fun i _ => (H i).pow_right _)

end Erdos413.Lau
namespace Erdos413.Lau

open Finset Filter

private lemma typed_prod_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (x : P → ℕ) {n : ℕ} (hn : n ≠ 0) (h : ∀ p : P, x p ≤ n.factorization p.val) :
    (∏ p : P, p.val ^ x p) ∣ n := by
  classical
  let e := fun p : ℕ => if hp : p ∈ P then x ⟨p,hp⟩ else 0
  have hprod : (∏ p : P, p.val ^ x p) = primeMod P e := calc
    _ = ∏ p : P, p.val ^ e p.val := Finset.prod_congr rfl fun p _ => by simp [e,p.property]
    _ = _ := Finset.prod_coe_sort P (fun p : ℕ => p ^ e p)
  rw [hprod, primeMod_dvd_iff hP _ hn]
  intro p hp
  simpa [e,hp] using h ⟨p,hp⟩

theorem repeatLift_of_normalization : RepeatLiftBound := by
  classical
  filter_upwards [normalization_input, eventually_ge_atTop 2] with b hden hb k hk hkb h _hs
  let P := repeatPrimes b k
  let d := repeatRad b k h
  let e := repeatMultiplier b k h
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p :=
    (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
  have hpos : 0 < d := Nat.pos_of_ne_zero (repeatRad_ne_zero b k h)
  have hN : ∀ n ∈ support b, k < n := by
    intro n hn
    have hb' : b < b^100 := by
      simpa only [pow_one] using
        (Nat.pow_lt_pow_right (by omega : 1 < b) (by decide : 1 < 100))
    exact (hkb.trans_lt hb').trans_le (support_bounds hn).1
  have he : 0 < e := Nat.pos_of_ne_zero (repeatMul_ne_zero b k h)
  have hlift := normalized_lift hb hkb hpos he (fourthMod_coprime_repeat b k h)
    (repeatMul_support b k h) hden
  calc
    _ ≤ FourthTail.event (support b) (weight b) (fun n => d*e ∣ n-k) := by
      refine band_event_mono _ _ (fun n _ => weight_nonneg b n) ?_
      intro n hn hv
      let t := fun p : P => if h p = 0 then 0 else h p+1
      have hde : d*e = ∏ p : P, p.val^t p := by
        change (∏ p : P, if h p = 0 then 1 else p.val)*(∏ p : P, p.val^(h p)) = _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => by by_cases hh : h p=0 <;> simp [t,hh,pow_succ,mul_comm]
      rw [hde]
      apply typed_prod_dvd hP t ((Nat.sub_pos_of_lt (hN n hn)).ne')
      intro p
      have hp := hv p
      dsimp [t]
      split_ifs <;> omega
    _ ≤ _ := hlift.trans (add_le_add_left (div_le_div_of_nonneg_right (by
      refine band_event_mono _ _ (fun n _ => weight_nonneg b n) ?_
      intro n _ hn p hp
      have hpd : (if h p = 0 then 1 else p.val) ∣ d :=
        Finset.dvd_prod_of_mem (f := fun t : P => if h t = 0 then 1 else t.val) (Finset.mem_univ p)
      exact (by simpa [hp] using hpd : p.val ∣ d).trans hn) (by positivity)) _)

end Erdos413.Lau
namespace Erdos413.Lau.Audit

open MeasureTheory Complex
open scoped Topology

/-- The two-variable complex kernel in Lau's proof of (6.9). -/
noncomputable def kernel (t u : ℝ) : ℂ :=
  (1 + I * t) * (1 + I * u) / (2 + I * (t+u))

private lemma kernel_den_ne (t u : ℝ) : (2 + I * (t+u) : ℂ) ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re] at hr

lemma kernel_diagonal (t : ℝ) : kernel t t = (1 + I * t) / 2 := by
  unfold kernel
  apply (div_eq_iff (kernel_den_ne t t)).mpr
  ring

noncomputable def weightedKernel (v : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (v p.1 * v p.2 : ℝ) * kernel p.1 p.2

/-- The absolute integral at Lau, line 773, strictly exceeds its signed real part.
Continuity and a nonzero Fourier weight at the origin suffice. -/
theorem real_integral_lt_absolute (v : ℝ → ℝ) (hv : Continuous v) (hv0 : v 0 ≠ 0)
    (hi : Integrable (weightedKernel v)) :
    (∫ p : ℝ × ℝ, (weightedKernel v p).re) < ∫ p : ℝ × ℝ, ‖weightedKernel v p‖ := by
  have hc : Continuous (weightedKernel v) := by
    unfold weightedKernel kernel
    apply Continuous.mul (by fun_prop)
    exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun p => kernel_den_ne p.1 p.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hv continuous_const) 0 hv0
  let t : ℝ := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hvt : v t ≠ 0 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith)
  have him : (weightedKernel v (t,t)).im ≠ 0 := by
    simp [weightedKernel, kernel_diagonal, Complex.mul_im, ht.ne', hvt]
  let g := fun p : ℝ × ℝ => ‖weightedKernel v p‖ - (weightedKernel v p).re
  have hpos : 0 < g (t,t) :=
    sub_pos.mpr ((le_abs_self _).trans_lt (Complex.abs_re_lt_norm.mpr him))
  have hg : 0 < ∫ p, g p :=
    integral_pos_of_integrable_nonneg_nonzero (hc.norm.sub (Complex.continuous_re.comp hc))
      (hi.norm.sub hi.re) (fun p => sub_nonneg.mpr (Complex.re_le_norm _)) hpos.ne'
  change 0 < ∫ p : ℝ × ℝ, ‖weightedKernel v p‖ - (weightedKernel v p).re at hg
  rw [integral_sub] at hg
  · exact sub_pos.mp hg
  · exact hi.norm
  · exact hi.re

/-- A fixed strict loss in one coordinate gives an unbounded ratio in K coordinates. -/
theorem unbounded_product_loss {c J : ℝ} (hc : 0 < c) (hJ : c < J) (D : ℝ) :
    ∃ K : ℕ, D * c^K < J^K := by
  obtain ⟨K, hK⟩ := Filter.Eventually.exists <|
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc).mpr hJ)).eventually_gt_atTop D
  rw [div_pow, lt_div_iff₀ (pow_pos hc _)] at hK
  exact ⟨K, hK⟩

end Erdos413.Lau.Audit
namespace Erdos413.Lau

open Finset Filter
open FourthTail (event)

private theorem four_events {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ n ∈ S, 0 ≤ f n)
    (bad a b c d : ℕ → Prop)
    (cover : ∀ n ∈ S, bad n → a n ∨ b n ∨ c n ∨ d n) :
    event S f bad ≤ event S f a + event S f b + event S f c + event S f d := by
  classical
  unfold event
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  specialize cover n hn
  specialize hf n hn
  split_ifs <;> simp_all <;> linarith

theorem short_shift_tail (h₁ : TailBound innerCount) (h₂ : TailBound middleCount)
    (h₃ : TailBound repeatCount)
    (h₄ : ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      event (support b) (weight b) (fun n => 48 * Real.log k ≤
        (smallExcess (n-k) k (wCut b) : ℝ)) ≤ 1 / (64 * (k : ℝ)^2)) :
    ∃ C > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      event (support b) (weight b) (fun n => C * Real.log k < (Ω (n-k) : ℝ)) ≤
      1 / (k : ℝ)^2 := by
  obtain ⟨B₁,hp₁,h₁⟩ := h₁
  obtain ⟨B₂,hp₂,h₂⟩ := h₂
  obtain ⟨B₃,hp₃,h₃⟩ := h₃
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 1 / Real.log 2 + B₁ + B₂ + B₃ + 48 + 11 * 128
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,eventually_ge_atTop 2] with b hb₁ hb₂ hb₃ hb₄ hb k hk hkb
  let a (n : ℕ) := B₁ * Real.log k ≤ innerCount b k n
  let e (n : ℕ) := B₂ * Real.log k ≤ middleCount b k n
  let c (n : ℕ) := B₃ * Real.log k ≤ repeatCount b k n
  let d (n : ℕ) := 48 * Real.log k ≤ (smallExcess (n-k) k (wCut b) : ℝ)
  have hcover (n : ℕ) (hn : n ∈ support b) (hbad : C * Real.log k < (Ω (n-k) : ℝ)) :
      a n ∨ e n ∨ c n ∨ d n := by
    by_contra! hnone
    obtain ⟨hna,hne,hnc,hnd⟩ := hnone
    have hn' := support_bounds hn
    have hkn : k < n := by
      have hbb : b^1 < b^100 := Nat.pow_lt_pow_right (by omega) (by decide)
      simp only [pow_one] at hbb
      exact hkb.trans_lt (hbb.trans_le hn'.1)
    have hg := large_range hb (A := 128) (by norm_num) hn'.2 hk hkn
    have hsplit := cardFactors_sub_le_split (by omega : 0 < k) hkn (wCut b) (rCut b k)
      (tCut 128 b k) (fun _ hp hw => support_dvd hn hp hw)
    have hcast : (Ω (n-k) : ℝ) ≤ (Ω k : ℝ) + innerCount b k n + middleCount b k n +
        repeatCount b k n + (smallExcess (n-k) k (wCut b) : ℝ) +
        (largeMultiplicity (n-k) (tCut 128 b k) : ℝ) := by
      unfold innerCount middleCount repeatCount
      exact_mod_cast hsplit
    have ho : (Ω k : ℝ) ≤ 1 / Real.log 2 * Real.log k := by
      rw [one_div_mul_eq_div, le_div_iff₀ h2]
      exact cardFactors_mul_log_two_le k
    change ¬ _ ≤ _ at hna hne hnc hnd
    dsimp only [C] at hbad
    nlinarith
  have h := four_events _ (fun n _ => weight_nonneg b n) _ a e c d hcover
  have h' := add_le_add (add_le_add (add_le_add (hb₁ k hk hkb) (hb₂ k hk hkb))
    (hb₃ k hk hkb)) (hb₄ k hk hkb)
  refine (h.trans h').trans ?_
  have hk' : (0:ℝ) < k := by positivity
  field_simp
  norm_num

theorem infinite_of_scale_tails
    (hnorm : ∀ᶠ b : ℕ in atTop, 0 < total b)
    (h : ∃ C > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      event (support b) (weight b) (fun n => C * Real.log k < (Ω (n-k) : ℝ)) ≤ 1 / (k : ℝ)^2) :
    ∃ C > (0 : ℝ), {N : ℕ | ∀ k : ℕ, 1 < k → k < N →
      (Ω (N-k) : ℝ) ≤ C * Real.log k}.Infinite := by
  obtain ⟨C,hC,ht⟩ := h
  let D := max C (101 / Real.log 2)
  refine ⟨D, hC.trans_le (le_max_left _ _), Set.infinite_of_forall_exists_gt ?_⟩
  intro M
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (hnorm.and ht)
  let b := max (max 2 (M+1)) B
  have hb : 2 ≤ b := (le_max_left 2 (M+1)).trans (le_max_left _ _)
  obtain ⟨hnorm',ht'⟩ := hB b (le_max_right _ _)
  obtain ⟨n,hn,hgood⟩ := good_on_scale (fun n _ => weight_nonneg b n) (weights_sum hnorm') ht'
  have hbound := support_bounds hn
  refine ⟨n, ?_, ?_⟩
  · intro k hk hkn
    have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk.le)
    by_cases hkb : k ≤ b
    · exact (hgood k hk hkb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
    · exact (long_shift hb hbound.2 (by omega) hkn).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
  · have hMb : M+1 ≤ b := (le_max_right 2 (M+1)).trans (le_max_left _ _)
    exact lt_of_lt_of_le (by omega : M < b) (scale_le.trans hbound.1)

end Erdos413.Lau


namespace Erdos413.Lau.Repair

open MeasureTheory Set

/-- The physical-space operator contributed by all marked primes at one shift. -/
def markedDifferences (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [] => f
  | v :: vs => fun u => markedDifferences f vs u - markedDifferences f vs (u + v)

/-- Repair of (B). A nonnegative translation loses only the initial segment of the
positive half-line. Each finite difference therefore costs at most four in squared norm. -/
theorem markedDifferences_energy (f : ℝ → ℝ) (hf : MemLp f 2 volume) (vs : List ℝ) :
    (∀ v ∈ vs, 0 ≤ v) → MemLp (markedDifferences f vs) 2 volume ∧
    (∫ u in Ioi 0, (markedDifferences f vs u)^2) ≤
      4^vs.length * ∫ u in Ioi 0, (f u)^2 := by
  induction vs with
  | nil => exact fun _ => ⟨hf, by simp [markedDifferences]⟩
  | cons v vs ih =>
    intro hvs
    obtain ⟨hg, he⟩ := ih (fun y hy => hvs y (List.mem_cons_of_mem _ hy))
    let g := markedDifferences f vs
    have hv : 0 ≤ v := hvs v (by simp)
    have ht : MemLp (fun u => g (u+v)) 2 volume :=
      hg.comp_measurePreserving (measurePreserving_add_right volume v)
    have hd : MemLp (fun u => g u - g (u+v)) 2 volume := hg.sub ht
    refine ⟨hd, ?_⟩
    have himg : (fun u : ℝ => u+v) '' Ioi 0 ⊆ Ioi 0 := by
      rintro _ ⟨u, hu, rfl⟩
      exact add_pos_of_pos_of_nonneg hu hv
    have hshift : (∫ u in Ioi 0, (g (u+v))^2) ≤ ∫ u in Ioi 0, (g u)^2 := by
      rw [← (measurePreserving_add_right volume v).setIntegral_image_emb
        (MeasurableEquiv.addRight v).measurableEmbedding (fun u => (g u)^2) (Ioi 0)]
      exact setIntegral_mono_set hg.integrable_sq.integrableOn
        (Filter.Eventually.of_forall fun u => sq_nonneg (g u)) himg.eventuallySubset
    have hgi : IntegrableOn (fun u => 2*(g u)^2) (Ioi 0) :=
      hg.integrable_sq.integrableOn.const_mul 2
    have hti : IntegrableOn (fun u => 2*(g (u+v))^2) (Ioi 0) :=
      ht.integrable_sq.integrableOn.const_mul 2
    calc
      _ ≤ ∫ u in Ioi 0, 2*(g u)^2 + 2*(g (u+v))^2 := by
        apply integral_mono hd.integrable_sq.integrableOn (hgi.add hti)
        intro u
        change (g u - g (u+v))^2 ≤ 2*(g u)^2 + 2*(g (u+v))^2
        nlinarith only [sq_nonneg (g u + g (u+v))]
      _ ≤ 4 * (∫ u in Ioi 0, (g u)^2) := by
        rw [integral_add hgi hti, integral_const_mul, integral_const_mul]
        linarith
      _ ≤ _ := by
        calc
          _ ≤ 4 * (4^vs.length * ∫ u in Ioi 0, (f u)^2) := mul_le_mul_of_nonneg_left he (by norm_num)
          _ = _ := by rw [List.length_cons, pow_succ]; ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter Asymptotics
open scoped Topology

/-- The uniform single-shift zeta approximation from repair (2).
The same radius and constant apply to both complex frequencies. -/
theorem zeta_ratio_near_pole :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z v : ℂ,
      max ‖z‖ ‖v‖ < r → z ≠ 0 → v ≠ 0 → z + v ≠ 0 →
      ∃ e : ℂ, ‖e‖ ≤ C * max ‖z‖ ‖v‖ ∧
        riemannZeta (1+(z+v)) / (riemannZeta (1+z) * riemannZeta (1+v)) =
          z*v/(z+v)*(1+e) := by
  let g (x : ℂ × ℂ) := riemannZeta₁ (1 + (x.1 + x.2)) /
    (riemannZeta₁ (1 + x.1) * riemannZeta₁ (1 + x.2))
  have hg : DifferentiableAt ℂ g 0 := by
    dsimp [g]
    fun_prop (disch := simp)
  have hg0 : g 0 = 1 := by simp [g]
  obtain ⟨C, hC, hb⟩ := hg.isBigO_sub.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb.bound
  refine ⟨C, hC, r, hr, ?_⟩
  intro z v hmax hz hv hsum
  refine ⟨g (z,v) - 1, ?_, ?_⟩
  · have h := hball (show (z,v) ∈ Metric.ball (0 : ℂ × ℂ) r by
      simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def] using hmax)
    simpa [hg0, Prod.norm_def] using h
  · rw [riemannZeta_eq_inv_sub_mul (show 1 + (z+v) ≠ 1 by simpa using hsum),
        riemannZeta_eq_inv_sub_mul (show 1 + z ≠ 1 by simpa using hz),
        riemannZeta_eq_inv_sub_mul (show 1 + v ≠ 1 by simpa using hv)]
    simp only [add_sub_cancel_left, add_sub_cancel, g]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

/-- Inverse Euler factors of the single-shift zeta quotient. -/
noncomputable def zetaLocal (t u v : ℂ) : ℂ :=
  (1-t*u)*(1-t*v)/(1-t*u*v)

/-- Repair (2). The ordinary quotient has a quadratic error in the prime reciprocal.
The omitted small prime has an error divisible by both frequency increments. -/
theorem zetaLocal_quotients (t u v : ℂ) (hu : 1-t*u ≠ 0) (hv : 1-t*v ≠ 0) :
    1-(1-t*(u+v-u*v))/zetaLocal t u v =
      t^2*u*v*(1-u)*(1-v)/((1-t*u)*(1-t*v)) ∧
    1-(1-t)/zetaLocal t u v = t*(1-u)*(1-v)/((1-t*u)*(1-t*v)) := by
  constructor <;> unfold zetaLocal <;> field_simp <;> ring

/-- Absolute bounds for the two local quotient errors, uniform for all complex
powers of modulus at most one and every prime reciprocal at most one half. -/
theorem zetaLocal_quotient_bounds (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖1-(1-(t:ℂ)*(u+v-u*v))/zetaLocal t u v‖ ≤ 16*t^2 ∧
    ‖1-(1-(t:ℂ))/zetaLocal t u v‖ ≤ 4*t*‖1-u‖*‖1-v‖ := by
  have hlo (x : ℂ) (hx : ‖x‖ ≤ 1) : (1/2:ℝ) ≤ ‖1-(t:ℂ)*x‖ := by
    have htx : ‖(t:ℂ)*x‖ ≤ t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht hx
    have h := norm_sub_norm_le (1:ℂ) ((t:ℂ)*x)
    simp only [norm_one] at h
    linarith
  have h1 := hlo u hu
  have h2 := hlo v hv
  have hq := zetaLocal_quotients (t:ℂ) u v
    (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
  have hden : (1/4:ℝ) ≤ ‖1-(t:ℂ)*u‖ * ‖1-(t:ℂ)*v‖ := by
    calc
      _ = (1/2:ℝ)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
  have hpos : 0 < ‖1-(t:ℂ)*u‖ * ‖1-(t:ℂ)*v‖ := by linarith
  have hsub (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖1-x‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 2 := by simpa using (show 1 + ‖x‖ ≤ 2 by linarith)
  rw [hq.1, hq.2]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht]
  constructor
  · apply (div_le_iff₀ hpos).2
    calc
      _ ≤ t^2 * 1 * 1 * 2 * 2 := by gcongr <;> apply hsub <;> assumption
      _ = (16*t^2)*(1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  · apply (div_le_iff₀ hpos).2
    calc
      _ = (4*t*‖1-u‖*‖1-v‖)*(1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The one-prime phase in Lau's factorization, with a positive real prime base. -/
noncomputable def primePhase (p : Nat.Primes) (z : ℂ) : ℂ := (p:ℂ)^(-z)

private theorem primePhase_norm_le (p : Nat.Primes) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖primePhase p z‖ ≤ 1 := by
  rw [primePhase, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast p.property.one_le
  · linarith

private theorem primePhase_near_one (p : Nat.Primes) (z : ℂ)
    (h : Real.log (p:ℝ)*‖z‖ ≤ 1) :
    ‖1-primePhase p z‖ ≤ 2*Real.log (p:ℝ)*‖z‖ := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hlog : ‖Complex.log (p:ℂ)‖ = Real.log (p:ℝ) := by
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast p.property.one_le
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1)]
  rw [primePhase, Complex.cpow_def_of_ne_zero hp, norm_sub_rev]
  have hf := Complex.norm_exp_sub_one_le
    (x := Complex.log (p:ℂ)*(-z)) (by simpa [norm_mul,hlog] using h)
  simpa [norm_mul,hlog,mul_assoc] using hf

/-- The comparison factors converge to the actual Riemann zeta quotient. -/
theorem zetaLocal_hasProd {z v : ℂ} (hz : 0 < z.re) (hv : 0 < v.re) :
    HasProd (fun p : Nat.Primes => zetaLocal (p:ℂ)⁻¹ (primePhase p z) (primePhase p v))
      (riemannZeta (1+(z+v)) / (riemannZeta (1+z)*riemannZeta (1+v))) := by
  have hr (y : ℂ) (h : 0 < y.re) : 1 < (1+y).re := by simpa
  have h := (riemannZeta_eulerProduct_hasProd (hr (z+v) (by simpa using add_pos hz hv))).div₀
    ((riemannZeta_eulerProduct_hasProd (hr _ hz)).mul
     (riemannZeta_eulerProduct_hasProd (hr _ hv)))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_le_re (hr _ hz).le)
      (riemannZeta_ne_zero_of_one_le_re (hr _ hv).le))
  refine h.congr fun s => Finset.prod_congr rfl fun p _ => ?_
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hsplit (a b : ℂ) : (p:ℂ)^(-(a+b)) = (p:ℂ)^(-a)*(p:ℂ)^(-b) := by
    rw [neg_add, Complex.cpow_add _ _ hp]
  simp only [hsplit, Complex.cpow_neg_one, primePhase, zetaLocal, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

/-- Reciprocal-square tail on an arbitrary finite set; this supplies the ordinary
Euler-factor error independently of the number of primes in the truncation. -/
theorem reciprocal_square_tail (w : ℕ) (hw : 1 ≤ w) (s : Finset ℕ)
    (hs : ∀ n ∈ s, w < n) : ∑ n ∈ s, ((n:ℝ)⁻¹)^2 ≤ (w:ℝ)⁻¹ := by
  let m := max w (s.sup id)
  have hm : w ≤ m := le_max_left _ _
  have hS : s ⊆ Finset.Ioc w m := by
    intro n hn
    exact Finset.mem_Ioc.mpr ⟨hs n hn, (Finset.le_sup (f := id) hn).trans (le_max_right _ _)⟩
  have htel (l : ℕ) (hl : w ≤ l) :
      ∑ n ∈ Finset.Ioc w l, ((n:ℝ)⁻¹)^2 ≤ (w:ℝ)⁻¹-(l:ℝ)⁻¹ := by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn, Nat.cast_succ]
      have hpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
      have hstep : (((n:ℝ)+1)⁻¹)^2 ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ := by
        field_simp
        nlinarith
      linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    ((htel m hm).trans (sub_le_self _ (by positivity)))

/-- The scaled single-prime factor. Below the cutoff the scale equals φ(W)/W
after multiplication. Above the cutoff this is the actual ordinary sieve factor. -/
noncomputable def scaledSingleFactor (w : ℕ) (p : Nat.Primes) (z v : ℂ) : ℂ :=
  if (p:ℕ) ≤ w then 1 - (p:ℂ)⁻¹ else
    1 - (p:ℂ)⁻¹*(primePhase p z + primePhase p v - primePhase p z * primePhase p v)

private noncomputable def localRatio (w : ℕ) (p : Nat.Primes) (z v : ℂ) : ℂ :=
  scaledSingleFactor w p z v / zetaLocal (p:ℂ)⁻¹ (primePhase p z) (primePhase p v)

/-- Sum of the pointwise relative errors over any finite set of primes. -/
private theorem localRatio_budget (w : ℕ) (hw : 1 ≤ w) (s : Finset Nat.Primes)
    {z v : ℂ} {δ : ℝ} (hz : 0 ≤ z.re) (hv : 0 ≤ v.re)
    (hzδ : ‖z‖ ≤ δ) (hvδ : ‖v‖ ≤ δ) (hδ : Real.log w * δ ≤ 1) :
    ∑ p ∈ s, ‖localRatio w p z v-1‖ ≤
      (16*Real.log w^2*δ^2)*(1+Real.log w) + 16*(w:ℝ)⁻¹ := by
  classical
  let A := s.filter fun p : Nat.Primes => (p:ℕ) ≤ w
  let B := s.filter fun p : Nat.Primes => ¬ (p:ℕ) ≤ w
  let f := fun p : Nat.Primes => ‖localRatio w p z v-1‖
  let c := 16 * Real.log w^2 * δ^2
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hzδ
  have hw0 : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht (p : Nat.Primes) : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.property.two_le)
  have her (p : Nat.Primes) := zetaLocal_quotient_bounds (p:ℝ)⁻¹ (by positivity) (ht p)
    (primePhase p z) (primePhase p v) (primePhase_norm_le p hz) (primePhase_norm_le p hv)
  have ha (p : Nat.Primes) (hp : p ∈ A) : f p ≤ c*(p:ℝ)⁻¹ := by
    have hpw := (Finset.mem_filter.mp hp).2
    have hpl : Real.log (p:ℝ) ≤ Real.log w := Real.log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hpw)
    have hpl0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
    have hph (a : ℂ) (haδ : ‖a‖ ≤ δ) : ‖1-primePhase p a‖ ≤ 2*Real.log w*δ := by
      have he : Real.log (p:ℝ)*‖a‖ ≤ Real.log w*δ := mul_le_mul hpl haδ (norm_nonneg _) hw0
      exact (primePhase_near_one p a (he.trans hδ)).trans (by nlinarith)
    have hh := (her p).2
    dsimp [f, localRatio, scaledSingleFactor]
    rw [ite_eq_left hpw, norm_sub_rev]
    push_cast at hh
    calc
      _ ≤ _ := hh
      _ ≤ 4*(p:ℝ)⁻¹*(2*Real.log w*δ)*(2*Real.log w*δ) := by
        gcongr <;> apply hph <;> assumption
      _ = _ := by dsimp [c]; ring
  have hb (p : Nat.Primes) (hp : p ∈ B) : f p ≤ 16*((p:ℝ)⁻¹)^2 := by
    dsimp [f, localRatio, scaledSingleFactor]
    rw [ite_eq_right (Finset.mem_filter.mp hp).2, norm_sub_rev]
    simpa using (her p).1
  let emb : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hA : A.map emb ⊆ Finset.Icc 1 w := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Icc.mpr ⟨p.property.one_le,(Finset.mem_filter.mp hp).2⟩
  have hB : ∀ n ∈ B.map emb, w < n := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hn
    exact lt_of_not_ge (Finset.mem_filter.mp hp).2
  have hA' : ∑ p ∈ A, (p:ℝ)⁻¹ ≤ 1 + Real.log w := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹)
      hA (fun _ _ _ => by positivity)
    simp only [Finset.sum_map, emb] at H
    refine H.trans ?_
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log w
  have hB' : ∑ p ∈ B, ((p:ℝ)⁻¹)^2 ≤ (w:ℝ)⁻¹ := by
    have H := reciprocal_square_tail w hw (B.map emb) hB
    rw [Finset.sum_map] at H
    exact H
  change ∑ p ∈ s, f p ≤ _
  calc
    _ = ∑ p ∈ A, f p + ∑ p ∈ B, f p :=
      (Finset.sum_filter_add_sum_filter_not s (fun p : Nat.Primes => (p:ℕ) ≤ w) f).symm
    _ ≤ ∑ p ∈ A, c*(p:ℝ)⁻¹ + ∑ p ∈ B, 16*((p:ℝ)⁻¹)^2 :=
      add_le_add (Finset.sum_le_sum ha) (Finset.sum_le_sum hb)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hA' hc) (mul_le_mul_of_nonneg_left hB' (by norm_num))

/-- The exact zeta quotient times a controlled Euler error, for the full infinite
single-coordinate product, uniform in both frequencies. -/
theorem scaledSingleFactor_hasProd (w : ℕ) (hw : 1 ≤ w) {z v : ℂ} {δ : ℝ}
    (hz : 0 < z.re) (hv : 0 < v.re) (hzδ : ‖z‖ ≤ δ) (hvδ : ‖v‖ ≤ δ)
    (hδ : Real.log w * δ ≤ 1) :
    ∃ e : ℂ, ‖e‖ ≤ Real.exp ((16*Real.log w^2*δ^2)*(1+Real.log w) + 16*(w:ℝ)⁻¹)-1 ∧
      HasProd (fun p : Nat.Primes => scaledSingleFactor w p z v)
        ((riemannZeta (1+(z+v)) / (riemannZeta (1+z)*riemannZeta (1+v)))*(1+e)) := by
  let ρ := fun p : Nat.Primes => localRatio w p z v
  let m := (16*Real.log w^2*δ^2)*(1+Real.log w) + 16*(w:ℝ)⁻¹
  have hbudget (s : Finset Nat.Primes) : ∑ p ∈ s, ‖ρ p - 1‖ ≤ m :=
    localRatio_budget w hw s hz.le hv.le hzδ hvδ hδ
  have hsum : Summable fun p => ‖ρ p-1‖ := summable_of_sum_le (fun _ => norm_nonneg _) hbudget
  have hmult : Multipliable ρ := by
    simpa using Complex.multipliable_one_add_of_summable hsum.of_norm
  let E := ∏' p, ρ p
  have hρ : HasProd ρ E := hmult.hasProd
  refine ⟨E-1, ?_, ?_⟩
  · change ‖E-1‖ ≤ Real.exp m-1
    apply le_of_tendsto (hρ.sub_const 1).norm
    apply Filter.Eventually.of_forall
    intro s
    calc
      _ ≤ Real.exp (∑ p ∈ s, ‖ρ p-1‖)-1 := by
        simpa using s.norm_prod_one_add_sub_one_le (fun p => ρ p-1)
      _ ≤ _ := sub_le_sub_right (Real.exp_le_exp.mpr (hbudget s)) 1
  · rw [add_sub_cancel]
    have H := (zetaLocal_hasProd hz hv).mul hρ
    refine H.congr fun s => Finset.prod_congr rfl fun p _ => ?_
    have hp1 : (1:ℝ)<p := by exact_mod_cast p.property.one_lt
    have ht : ‖(p:ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ hp1
    have nz (x : ℂ) (hx : ‖x‖ ≤ 1) : 1-(p:ℂ)⁻¹*x ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have he' : ‖(p:ℂ)⁻¹*x‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt ht
      simp [← he] at he'
    have hu := primePhase_norm_le p hz.le
    have hv' := primePhase_norm_le p hv.le
    have huv : ‖primePhase p z * primePhase p v‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv').trans hu
    have hne : zetaLocal (p:ℂ)⁻¹ (primePhase p z) (primePhase p v) ≠ 0 :=
      div_ne_zero (mul_ne_zero (nz _ hu) (nz _ hv')) (by rw [mul_assoc]; exact nz _ huv)
    change _ * (scaledSingleFactor w p z v / _) = _
    rw [mul_comm, div_mul_cancel₀ _ hne]

/-- Repair (2) in relative-error form. The product includes the finite scale
∏_{p≤w}(1−1/p); the remaining main term is the rational Fourier kernel. -/
theorem single_shift_estimate :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ (w:ℕ) (δ:ℝ) (z v:ℂ),
      1 ≤ w → 0 < z.re → 0 < v.re → ‖z‖ ≤ δ → ‖v‖ ≤ δ → δ < r →
      Real.log w * δ ≤ 1 →
      ∃ e : ℂ, ‖e‖ ≤ (1+C*δ)*Real.exp ((16*Real.log w^2*δ^2)*(1+Real.log w)
          + 16*(w:ℝ)⁻¹)-1 ∧
        HasProd (fun p : Nat.Primes => scaledSingleFactor w p z v)
          (z*v/(z+v)*(1+e)) := by
  obtain ⟨C,hC,r,hr,h⟩ := zeta_ratio_near_pole
  refine ⟨C,hC,r,hr,?_⟩
  intro w δ z v hw hz hv hzδ hvδ hδr hδ
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  have hsum : z+v ≠ 0 := by
    intro he
    have : 0 < (z+v).re := add_pos hz hv
    simp [he] at this
  have hmax := max_le hzδ hvδ
  obtain ⟨u,hu,hu'⟩ := h z v (hmax.trans_lt hδr) hz0 hv0 hsum
  obtain ⟨q,hq,hq'⟩ := scaledSingleFactor_hasProd w hw hz hv hzδ hvδ hδ
  refine ⟨u + q + u*q, ?_, ?_⟩
  · let m := (16*Real.log w^2*δ^2)*(1+Real.log w)+16*(w:ℝ)⁻¹
    have hq0 : 0 ≤ Real.exp m - 1 := (norm_nonneg _).trans hq
    have hu0 : ‖u‖ ≤ C*δ := hu.trans (mul_le_mul_of_nonneg_left hmax hC.le)
    have hδ0 := (norm_nonneg z).trans hzδ
    change _ ≤ (1+C*δ)*Real.exp m-1
    calc
      _ ≤ ‖u‖+‖q‖+‖u‖*‖q‖ := by grw [norm_add_le, norm_add_le, norm_mul]
      _ ≤ C*δ + (Real.exp m-1) + (C*δ)*(Real.exp m-1) := by gcongr
      _ = _ := by ring
  · rw [hu'] at hq'
    convert! hq' using 1
    ring

end Erdos413.Lau.Repair


namespace Erdos413.Lau.Repair

open MeasureTheory Complex Set

/-- The exponent in Lau's Fourier inversion after damping by `exp (-u)`. -/
noncomputable def laplaceExponent (t : ℝ) : ℂ := 1 + Complex.I * t

/-- Repair of (6.9). Integrating the signed two-frequency kernel gives the
square of the one-frequency transform integrated on the positive half-line. -/
theorem laplace_square_integral (a : ℝ → ℂ) (ha : Continuous a) (hi : Integrable a) :
    (∫ p : ℝ × ℝ, a p.1 * a p.2 / (laplaceExponent p.1 + laplaceExponent p.2)
      ∂volume.prod volume) =
    ∫ u in Ioi (0:ℝ), (∫ t : ℝ, a t * Complex.exp (-laplaceExponent t * u))^2 := by
  let F (p : ℝ × ℝ) (u : ℝ) := a p.1 * a p.2 *
    Complex.exp (-(laplaceExponent p.1 + laplaceExponent p.2) * u)
  have hF : Integrable (Function.uncurry F)
      ((volume.prod volume).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have hi' := (hi.norm.mul_prod hi.norm).mul_prod
      (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0)
    apply hi'.mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [Function.uncurry, F, laplaceExponent]
      fun_prop
    · apply Filter.Eventually.of_forall
      rintro ⟨⟨t,s⟩,u⟩
      simp [Function.uncurry, F, laplaceExponent, Complex.norm_exp, Complex.mul_re]
      ring_nf
      rfl
  calc
    _ = ∫ p : ℝ × ℝ, (∫ u in Ioi (0:ℝ), F p u) ∂volume.prod volume := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have hneg : (-(laplaceExponent p.1 + laplaceExponent p.2)).re < 0 := by
        norm_num [laplaceExponent, Complex.mul_re]
      rw [show (fun u => F p u) = (fun u : ℝ => (a p.1 * a p.2) *
        Complex.exp (-(laplaceExponent p.1 + laplaceExponent p.2) * u)) from rfl,
        integral_const_mul, integral_exp_mul_complex_Ioi hneg 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
    _ = ∫ u in Ioi (0:ℝ), ∫ p : ℝ × ℝ, F p u ∂volume.prod volume :=
      integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      rw [pow_two, ← integral_prod_mul]
      apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp [F]
      rw [neg_add, add_mul, Complex.exp_add]
      ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Complex Set

/-- Fourier amplitude at a shift carrying the indicated logarithmic prime shifts. -/
noncomputable def markedAmplitude (a : ℝ → ℂ) : List ℝ → ℝ → ℂ
  | [] => a
  | v :: vs => fun t => markedAmplitude a vs t * (1 - Complex.exp (-laplaceExponent t * v))

private lemma integrable_damped {a : ℝ → ℂ} (hi : Integrable a) (u : ℝ) :
    Integrable (fun t => a t * Complex.exp (-laplaceExponent t * u)) := by
  apply (hi.norm.mul_const (Real.exp (-u))).mono'
  · exact hi.aestronglyMeasurable.mul (show Continuous (fun t : ℝ =>
      Complex.exp (-laplaceExponent t * u)) by unfold laplaceExponent; fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      simp [laplaceExponent, Complex.norm_exp, Complex.mul_re]

/-- Inserting the same marked primes into both Fourier variables gives exactly
the squared physical-space differences. -/
theorem markedAmplitude_energy_eq (a : ℝ → ℂ) (g : ℝ → ℝ) (ha : Continuous a) (hi : Integrable a)
    (hrep : ∀ u : ℝ, (∫ t : ℝ, a t * Complex.exp (-laplaceExponent t * u)) = g u)
    (vs : List ℝ) :
    (∫ p : ℝ × ℝ, markedAmplitude a vs p.1 * markedAmplitude a vs p.2 /
      (laplaceExponent p.1 + laplaceExponent p.2) ∂volume.prod volume) =
    ((∫ u in Ioi 0, (markedDifferences g vs u)^2) : ℝ) := by
  have step (l : List ℝ) : Continuous (markedAmplitude a l) ∧ Integrable (markedAmplitude a l) ∧
      ∀ u : ℝ, (∫ t : ℝ, markedAmplitude a l t * Complex.exp (-laplaceExponent t * u)) =
        markedDifferences g l u := by
    induction l with
    | nil => exact ⟨ha, hi, hrep⟩
    | cons v l ih =>
      obtain ⟨hc, hi', hr⟩ := ih
      let b := markedAmplitude a l
      have his := integrable_damped hi' v
      refine ⟨?_, ?_, ?_⟩
      · change Continuous (fun t => b t * (1 - Complex.exp (-laplaceExponent t * v)))
        apply hc.mul
        unfold laplaceExponent
        fun_prop
      · change Integrable (fun t => b t * (1 - Complex.exp (-laplaceExponent t * v)))
        simp only [mul_sub, mul_one]
        exact hi'.sub his
      · intro u
        change (∫ t : ℝ, (b t * (1 - Complex.exp (-laplaceExponent t * v))) *
          Complex.exp (-laplaceExponent t * u)) = ↑(markedDifferences g l u - markedDifferences g l (u+v))
        rw [Complex.ofReal_sub, ← hr, ← hr, ← integral_sub (integrable_damped hi' u)
          (integrable_damped hi' (u+v))]
        apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
        dsimp [b]
        ring
  obtain ⟨hc, hi', hr⟩ := step vs
  rw [laplace_square_integral _ hc hi']
  simp_rw [hr, ← Complex.ofReal_pow]
  exact integral_complex_ofReal

end Erdos413.Lau.Repair



namespace Erdos413.Lau.Repair

open MeasureTheory Finset

/-- Repair of (6.9). A finite family of Euler corrections is integrated term
by term. A complex absolute-integral loss is charged only to the coordinates
in a nonconstant monomial. The product on the right includes the empty term. -/
theorem integrated_corrections
    {I P X : Type*} [Fintype I] [Fintype P] [MeasurableSpace X]
    {T : P → Type*} [∀ p, Fintype (T p)]
    (μ : I → Measure X) [∀ i, SigmaFinite (μ i)] (g : I → X → ℂ)
    (A : I → ℝ) (B : ℝ) (hB : 1 ≤ B) (hA : ∀ i, 0 ≤ A i)
    (hg : ∀ i, Integrable (g i) (μ i))
    (hsigned : ∀ i, ‖∫ x, g i x ∂μ i‖ ≤ A i)
    (habs : ∀ i, (∫ x, ‖g i x‖ ∂μ i) ≤ B * A i)
    (S : (p : P) → T p → Finset I) (z : (p : P) → T p)
    (c : (p : P) → T p → ℂ) (h : (p : P) → T p → I → X → ℂ)
    (hz : ∀ p, S p (z p) = ∅) (hc : ∀ p, c p (z p) = 1)
    (hs : ∀ p t i, i ∉ S p t → ∀ x, h p t i x = 1)
    (hh : ∀ p t i x, ‖h p t i x‖ ≤ 1)
    (hm : ∀ p t i, AEStronglyMeasurable (h p t i) (μ i)) :
    ‖(∫ x : I → X, (∏ i, g i (x i)) *
        ∏ p, ∑ t, c p t * ∏ i, h p t i (x i) ∂Measure.pi μ) -
        ∏ i, ∫ x, g i x ∂μ i‖ ≤
      (∏ i, A i) * ((∏ p, ∑ t, ‖c p t‖ * B ^ (S p t).card) - 1) := by
  classical
  let m (f : ∀ p, T p) (i : I) (x : X) := ∏ p, h p (f p) i x
  let coeff (f : ∀ p, T p) := ∏ p, c p (f p)
  let term (f : ∀ p, T p) (x : I → X) :=
    coeff f * ∏ i, (g i (x i) * m f i (x i))
  let w (f : ∀ p, T p) := ∏ p, (‖c p (f p)‖ * B^(S p (f p)).card)
  have hme f i : AEStronglyMeasurable (m f i) (μ i) :=
    Finset.aestronglyMeasurable_fun_prod _ fun p _ => hm p (f p) i
  have hm1 f i x : ‖m f i x‖ ≤ 1 := by
    dsimp [m]
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hh p (f p) i x)
  have hI f i : Integrable (fun x => g i x * m f i x) (μ i) := by
    apply (hg i).norm.mono' ((hg i).aestronglyMeasurable.mul (hme f i))
    exact Filter.Eventually.of_forall fun x => by
      change ‖g i x * m f i x‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hm1 _ _ _)
  have ht f : Integrable (term f) (Measure.pi μ) :=
    (Integrable.fintype_prod (hI f)).const_mul (coeff f)
  have hmain x : (∏ i, g i (x i)) * ∏ p, ∑ t, c p t * ∏ i, h p t i (x i) =
      ∑ f, term f x := by
    rw [Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro f _
    dsimp [term, coeff, m]
    rw [prod_mul_distrib, prod_mul_distrib, prod_comm (f := fun p i => h p (f p) i (x i))]
    ring
  have hbase : (∫ x, term z x ∂Measure.pi μ) = ∏ i, ∫ x, g i x ∂μ i := by
    have h1 p i x : h p (z p) i x = 1 := hs p _ i (by simp [hz]) x
    simp [term, coeff, m, hc, h1, integral_fintype_prod_eq_prod (μ := μ) g]
  have hterm f : ‖∫ x, term f x ∂Measure.pi μ‖ ≤ (∏ i, A i) * w f := by
    let U := univ.biUnion fun p => S p (f p)
    have hu i (hi : i ∉ U) x : m f i x = 1 := by
      apply prod_eq_one
      intro p _
      apply hs
      intro hp
      exact hi (mem_biUnion.mpr ⟨p,mem_univ _,hp⟩)
    have bound := integral_supported_product_le μ U g (m f) A B hg hsigned habs
      hu (fun i _ => hm1 f i) (hme f)
    have hp : B ^ U.card ≤ ∏ p, B ^ (S p (f p)).card := by
      rw [prod_pow_eq_pow_sum]
      apply pow_le_pow_right₀ hB
      exact card_biUnion_le
    change ‖∫ x, coeff f * _ ∂Measure.pi μ‖ ≤ _
    rw [integral_const_mul, norm_mul]
    calc
      _ ≤ ‖coeff f‖ * ((∏ p, B ^ (S p (f p)).card) * ∏ i, A i) :=
        mul_le_mul_of_nonneg_left
          (bound.trans (mul_le_mul_of_nonneg_right hp (prod_nonneg fun i _ => hA i)))
          (norm_nonneg _)
      _ = _ := by simp only [w, coeff, norm_prod, prod_mul_distrib]; ring
  have hwz : w z = 1 := by simp [w, hc, hz]
  simp_rw [hmain]
  rw [integral_finsetSum univ (fun f _ => ht f), ← hbase,
      ← sum_erase_eq_sub (s := univ) (a := z) (mem_univ z)]
  calc
    _ ≤ ∑ f ∈ univ.erase z, ‖∫ x, term f x ∂Measure.pi μ‖ := norm_sum_le _ _
    _ ≤ ∑ f ∈ univ.erase z, (∏ i, A i) * w f := sum_le_sum fun f _ => hterm f
    _ = _ := by
      rw [← mul_sum, sum_erase_eq_sub (mem_univ z), hwz, Fintype.prod_sum]
end Erdos413.Lau.Repair

namespace Erdos413.Lau

open Finset

/-- Density of a divisor-pair progression with one further marked residue. -/
noncomputable def forcedTupleDensity (b k d : ℕ) (f g : sieveShifts b → ℕ) : ℝ := by
  classical
  exact if ∃ r, tupleCongruence b r f ∧ tupleCongruence b r g ∧ r ≡ k [MOD d]
    then ((tupleMod b f g).lcm d : ℝ)⁻¹ else 0

noncomputable def forcedCompleteMean (b k d : ℕ) : ℝ :=
  ∑ f ∈ sieveChoices b, ∑ g ∈ sieveChoices b, (tupleCoefficient b f * tupleCoefficient b g) *
    forcedTupleDensity b k d f g

private theorem marked_pair_iff {b k d r n : ℕ} {f g : sieveShifts b → ℕ}
    (hf : tupleCongruence b r f) (hg : tupleCongruence b r g) (hd : r ≡ k [MOD d]) :
    (n ≡ k [MOD d] ∧ tupleCongruence b n f ∧ tupleCongruence b n g) ↔
      n ≡ r [MOD (tupleMod b f g).lcm d] := by
  rw [tuple_pair_iff hf hg]
  exact ⟨fun ⟨hn,hm⟩ => Nat.mod_lcm hm (hn.trans hd.symm),
    fun hn => ⟨(hn.of_dvd (Nat.dvd_lcm_right _ _)).trans hd, hn.of_dvd (Nat.dvd_lcm_left _ _)⟩⟩

/-- Repair of the marked CRT step in (B). The endpoint error is uniform in
every marked modulus coprime to W, including moduli meeting sieve primes. -/
theorem forced_completeMean_error {b k d : ℕ} (hb : 2 ≤ b) (hk : k ≤ b) (hd : 0 < d)
    (hWd : (fourthMod b).Coprime d) :
    |FourthTail.event (support b) (rawWeight b) (fun n => d ∣ n-k) -
      ((scale b : ℝ)+1)/fourthMod b * forcedCompleteMean b k d| ≤ (scale b : ℝ)^(1/25:ℝ) := by
  classical
  let x := scale b
  let W := fourthMod b
  let F := sieveChoices b
  let c := tupleCoefficient b
  let A := (support b).filter fun n => d ∣ n-k
  let I := Finset.Ico x (2*x+1)
  let ct := fun (f g : sieveShifts b → ℕ) =>
    ((A.filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g).card : ℝ)
  have hx : 0 < x := by dsimp [x,scale]; positivity
  have hW : 0 < W := primeMod_pos (fun _ => smallPrimes_prime) _
  have hAI {n : ℕ} : n ∈ A ↔ n ∈ I ∧ n ≡ 0 [MOD W] ∧ n ≡ k [MOD d] := by
    by_cases hi : n ∈ I
    · have hn : x ≤ n := (Finset.mem_Ico.mp hi).1
      have hkn : k ≤ n := hk.trans (scale_le.trans hn)
      have hm : d ∣ n-k ↔ n ≡ k [MOD d] :=
        (Nat.modEq_iff_dvd' hkn).symm.trans ⟨Eq.symm,Eq.symm⟩
      simp only [A,Finset.mem_filter,support_iff_class (hx.trans_le hn).ne',hm,and_assoc,I,W,x]
    · have hns : n ∉ support b := fun hs => hi (Finset.mem_Ico.mpr
        ⟨(support_bounds hs).1,Nat.lt_succ_of_le (support_bounds hs).2⟩)
      simp [A,hi,hns]
  have hct (f : sieveShifts b → ℕ) (hf : f ∈ F) (g : sieveShifts b → ℕ) (hg : g ∈ F) :
      |ct f g - ((x:ℝ)+1)/W * forcedTupleDensity b k d f g| ≤ 1 := by
    by_cases hex : ∃ r, tupleCongruence b r f ∧ tupleCongruence b r g ∧ r ≡ k [MOD d]
    · obtain ⟨r,hr,hg',hrd⟩ := hex
      let D := (tupleMod b f g).lcm d
      have ht := tupleMod_info hf hg
      have hD : 0 < D := Nat.lcm_pos ht.1 hd
      have hwt : W.Coprime (tupleMod b f g) := (coprime_primeMod ht.2 _).symm
      have hco : W.Coprime D := (hwt.mul_right hWd).of_dvd_right
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      let z := Nat.chineseRemainder hco 0 r
      have hsc : ct f g = classCount x (2*x+1) (W*D) z := by
        dsimp only [ct,classCount]
        congr 2
        ext n
        simp only [Finset.mem_filter,hAI,I,and_assoc,marked_pair_iff hr hg' hrd]
        apply and_congr_right
        intro _
        exact ⟨fun ⟨h1,h2⟩ => Nat.chineseRemainder_modEq_unique hco h1 h2,
          fun h => ⟨(h.of_dvd (dvd_mul_right W D)).trans z.property.1,
            (h.of_dvd (dvd_mul_left D W)).trans z.property.2⟩⟩
      rw [hsc, forcedTupleDensity, ite_eq_left ⟨r,hr,hg',hrd⟩]
      have h := classCount_error x (2*x+1) (W*D) z (by omega) (Nat.mul_pos hW hD)
      push_cast at h
      change |↑(classCount x (2*x+1) (W*D) z) - ((x:ℝ)+1)/W * (D:ℝ)⁻¹| ≤ 1
      convert h using 2; ring
    · have hz : (A.filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun {n} hA h => hex ⟨n,h.1,h.2,(hAI.mp hA).2.2⟩
      simp [ct, hz, forcedTupleDensity, hex]
  have hevent : FourthTail.event (support b) (rawWeight b) (fun n => d ∣ n-k) =
      ∑ f ∈ F, ∑ g ∈ F, c f*c g * ct f g := by
    have hA : FourthTail.event (support b) (rawWeight b) (fun n => d ∣ n-k) =
        ∑ n ∈ A, rawWeight b n := by
      dsimp only [A]
      rw [Finset.sum_filter]
      unfold FourthTail.event
      exact Finset.sum_congr rfl fun n _ => by by_cases h : d ∣ n-k <;> simp [h]
    rw [hA]
    exact rawWeight_sum_expansion b A (fun _ hn _ hj => (sieveShift_lt_scale hb hj).trans_le
      (support_bounds (Finset.mem_filter.mp hn).1).1) (fun _ hj _ => sieveCoefficient_zero hb hj _)
  rw [hevent]
  let err := fun f g => ct f g - ((x:ℝ)+1)/W * forcedTupleDensity b k d f g
  have he : (∑ f ∈ F, ∑ g ∈ F, (c f*c g) * ct f g) -
      ((x:ℝ)+1)/W * forcedCompleteMean b k d = ∑ f ∈ F, ∑ g ∈ F, (c f*c g) * err f g := by
    unfold forcedCompleteMean
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by dsimp [err,c]; ring
  apply le_trans _ (sieveCoefficient_mass hb)
  rw [he]
  calc
    _ ≤ ∑ f ∈ F, |∑ g ∈ F, (c f*c g) * err f g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ F, ∑ g ∈ F, |c f| * |c g| := by
      refine Finset.sum_le_sum fun f hf => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun g hg => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (hct f hf g hg)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl


/-- The marked density is the exact complete-period average of the square on
the required residue class. -/
theorem forcedCompleteMean_sum_period_of_dvd {b k d Q : ℕ} (hd : 0 < d) (hQ : d ∣ Q)
    (hperiod : (primeBand (wCut b) b).prod id ∣ Q) (hb : 2 ≤ b) :
    (∑ n ∈ (Finset.range Q).filter (fun n => n ≡ k [MOD d]), periodWeight b n) =
      (Q:ℝ) * forcedCompleteMean b k d := by
  classical
  let F := sieveChoices b
  let c := tupleCoefficient b
  let A := (Finset.range Q).filter (fun n => n ≡ k [MOD d])
  have hx (n : ℕ) : periodWeight b n = ∑ f ∈ F, ∑ g ∈ F,
      if tupleCongruence b n f ∧ tupleCongruence b n g then c f*c g else 0 := by
    rw [periodWeight,sq,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp_all [c]
  simp_rw [hx]
  rw [Finset.sum_comm]
  unfold forcedCompleteMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  change (∑ n ∈ A, if tupleCongruence b n f ∧ tupleCongruence b n g
      then c f * c g else 0) = (Q:ℝ) * ((c f * c g) * forcedTupleDensity b k d f g)
  by_cases hn : c f * c g = 0
  · simp [hn]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases he : ∃ r, tupleCongruence b r f ∧ tupleCongruence b r g ∧ r ≡ k [MOD d]
  · obtain ⟨r,hr,hg',hrd⟩ := he
    let D := (tupleMod b f g).lcm d
    have hD := Nat.lcm_pos (tupleMod_info hf hg).1 hd
    have hdiv : D ∣ Q := Nat.lcm_dvd ((tupleMod_dvd_largePeriod hb hf hg hn).trans hperiod) hQ
    have heq : (A.filter (fun n => tupleCongruence b n f ∧ tupleCongruence b n g)).card =
        classCount 0 Q D r := by
      unfold A classCount
      rw [Nat.Ico_zero_eq_range]
      congr 1
      ext n
      simp only [Finset.mem_filter,and_assoc,marked_pair_iff hr hg' hrd,D]
    rw [heq,period_classCount _ _ _ hD hdiv,forcedTupleDensity,ite_eq_left ⟨r,hr,hg',hrd⟩]
    ring
  · have hz : (A.filter fun n => tupleCongruence b n f ∧ tupleCongruence b n g) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun {n} hA h => he ⟨n,h.1,h.2,(Finset.mem_filter.mp hA).2⟩
    simp [forcedTupleDensity,he,hz]

/-- The product of the marked modulus and the large-prime primorial is one admissible period. -/
theorem forcedCompleteMean_sum_period {b k d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) :
    let Q := d*(primeBand (wCut b) b).prod id
    (∑ n ∈ (Finset.range Q).filter (fun n => n ≡ k [MOD d]), periodWeight b n) =
      (Q:ℝ) * forcedCompleteMean b k d :=
  forcedCompleteMean_sum_period_of_dvd hd (dvd_mul_right _ _) (dvd_mul_left _ _) hb

end Erdos413.Lau

namespace Erdos413.Lau.Repair

open Filter
open scoped Topology

/-- Repair (2) on Lau's scale. Writing L = Y^100 makes the exponent
comparison an integer-power estimate. The constants are uniform in both frequencies. -/
private theorem scaledSingleFactor_box_powers :
    ∀ᶠ Y : ℝ in atTop, ∀ (w : ℕ) (z v : ℂ), Y^100/10 ≤ w → (w:ℝ) ≤ Y^100 →
      0 < z.re → 0 < v.re → ‖z‖ ≤ 200/Y^75 → ‖v‖ ≤ 200/Y^75 →
      ∃ e : ℂ, ‖e‖ ≤ 1/Y^69 ∧ HasProd (fun p => scaledSingleFactor w p z v)
        (z*v/(z+v)*(1+e)) := by
  obtain ⟨C,hC,r,hr,h⟩ := single_shift_estimate
  let A : ℝ := 16*100^2*200^2*101+160
  let J : ℝ := 600*C+2*A
  filter_upwards [eventually_ge_atTop (max (max (max 20001 (201/r)) A) J)] with Y hY
  have hy20 : 20001 ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hY))
  have hYr : 201/r ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hY))
  have hYA : A ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hYJ : J ≤ Y := (le_max_right _ _).trans hY
  have hy : 1 ≤ Y := by linarith
  have hy0 : 0 < Y := by linarith
  have hp (a b : ℕ) (hab : a ≤ b) : Y^a ≤ Y^b := pow_le_pow_right₀ hy hab
  have hy_le (n : ℕ) (hn : 1 ≤ n) : Y ≤ Y^n := by simpa using hp 1 n hn
  intro w z v hwlo hwhi hz hv hzδ hvδ
  have hwR : (1:ℝ) ≤ w := by linarith [hy_le 100 (by decide)]
  have hw : 1 ≤ w := by exact_mod_cast hwR
  let δ := 200/Y^75
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδr : δ < r := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<Y^75)).2
    have hb := (div_le_iff₀ hr).mp hYr
    linarith [mul_le_mul_of_nonneg_left (hy_le 75 (by decide)) hr.le]
  have hwlog : 0 ≤ Real.log w := Real.log_nonneg hwR
  have hwlog' : Real.log w ≤ 100*Y := by
    calc
      _ ≤ Real.log (Y^100) := Real.log_le_log (by positivity) hwhi
      _ = 100 * Real.log Y := by simp [Real.log_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self hy0.le) (by norm_num)
  have hδw : Real.log w * δ ≤ 1 := by
    calc
      _ ≤ (100*Y)*(200/Y^75) := mul_le_mul_of_nonneg_right hwlog' hδ0
      _ ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]
        calc
          _ ≤ Y^2 := by nlinarith
          _ ≤ _ := hp 2 75 (by decide)
  obtain ⟨e,he,he'⟩ := h w δ z v hw hz hv hzδ hvδ hδr hδw
  refine ⟨e, he.trans ?_, he'⟩
  let m := (16*Real.log w^2*δ^2)*(1+Real.log w)+16*(w:ℝ)⁻¹
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hwr : (w:ℝ)⁻¹ ≤ 10/Y^100 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hml : m ≤ A/Y^100 := by
    have hplus : 1+Real.log w ≤ 101*Y := by linarith
    have hfirst : (16*Real.log w^2*δ^2)*(1+Real.log w) ≤
          (16*100^2*200^2*101)/Y^100 := by
      calc
        _ ≤ (16*(100*Y)^2*(200/Y^75)^2)*(101*Y) := by dsimp [δ]; gcongr
        _ = (16*100^2*200^2*101)/Y^147 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (hp 100 147 (by decide))
    calc
      _ ≤ (16*100^2*200^2*101)/Y^100+16*(10/Y^100) := by dsimp [m]; gcongr
      _ = _ := by dsimp [A]; ring
  have hm1 : m ≤ 1 := hml.trans ((div_le_one (by positivity)).mpr (hYA.trans (hy_le 100 (by decide))))
  have hexp : Real.exp m - 1 ≤ 2*m := by
    have hd := Real.abs_exp_sub_one_le (x := m) (by rwa [abs_of_nonneg hm0])
    rw [abs_of_nonneg hm0] at hd
    exact (le_abs_self _).trans hd
  have hE3 : Real.exp m ≤ 3 := by linarith
  have hJ : J ≤ Y^6 := hYJ.trans (hy_le 6 (by decide))
  change (1+C*δ)*Real.exp m - 1 ≤ 1/Y^69
  calc
    _ = C*δ*Real.exp m + (Real.exp m-1) := by ring
    _ ≤ C*δ*3 + 2*(A/Y^100) := by gcongr; linarith
    _ ≤ C*(200/Y^75)*3 + 2*(A/Y^75) := by
      gcongr
      decide
    _ = J / Y^75 := by dsimp [J]; ring
    _ ≤ (Y^6) / Y^75 := div_le_div_of_nonneg_right hJ (by positivity)
    _ = _ := by field_simp

/-- The frequency (1+it)/log R_i in the box of the repaired Euler integral. -/
noncomputable def lauFrequency (L : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  (1+Complex.I*(t:ℂ)) / ((L/(100*(i:ℝ)^50):ℝ):ℂ)

/-- Repair (2) with Lau's exact w, log R_i, Fourier box and exponent 0.69.
The threshold for L is shared by all shifts in the growing block. -/
theorem lau_single_shift_box :
    ∀ᶠ L : ℝ in atTop, ∀ (i : ℕ) (t u : ℝ), 1 ≤ i →
      (i:ℝ) ≤ L^(1/1000:ℝ) → |t| ≤ L^(1/5:ℝ) → |u| ≤ L^(1/5:ℝ) →
      let z := lauFrequency L i t
      let v := lauFrequency L i u
      ∃ e : ℂ, ‖e‖ ≤ L^(-(69/100):ℝ) ∧
        HasProd (fun p => scaledSingleFactor ⌊(3/20:ℝ)*L⌋₊ p z v) (z*v/(z+v)*(1+e)) := by
  have hyinf := tendsto_rpow_atTop (by norm_num : 0<(1/100:ℝ))
  filter_upwards [hyinf.eventually scaledSingleFactor_box_powers,eventually_ge_atTop (20:ℝ)]
    with L hbox hL i t u hi hiK ht hu
  let Y := L^(1/100:ℝ)
  have hL0 : 0<L := by linarith
  have hy0 : 0<Y := by dsimp [Y]; positivity
  have hy1 : 1≤Y := Real.one_le_rpow (by linarith) (by norm_num)
  have hp (q : ℝ) (n : ℕ) : (L^q)^n = L^(q*(n:ℝ)) := (Real.rpow_mul_natCast hL0.le q n).symm
  have h100 : Y^100 = L := by
    dsimp [Y]
    rw [hp]; norm_num
  have h20 : L^(1/5:ℝ) = Y^20 := by
    dsimp [Y]; rw [hp]; norm_num
  have h69 : L^(-(69/100):ℝ) = 1/Y^69 := by
    rw [Real.rpow_neg hL0.le, one_div]
    congr 1
    dsimp [Y]; rw [hp]; norm_num
  have h50 : (i:ℝ)^50 ≤ Y^5 := by
    calc
      _ ≤ (L^(1/1000:ℝ))^50 := pow_le_pow_left₀ (by positivity) hiK 50
      _ = _ := by dsimp [Y]; rw [hp,hp]; norm_num
  have hiR : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  let w := ⌊(3/20:ℝ)*L⌋₊
  have hlo : Y^100/10 ≤ w := by
    have h := Nat.lt_floor_add_one ((3/20:ℝ)*L)
    rw [h100]
    dsimp [w]; linarith
  have hhi : (w:ℝ) ≤ Y^100 := by
    have h := Nat.floor_le (show 0 ≤ (3/20:ℝ)*L by positivity)
    rw [h100]
    dsimp [w]; linarith
  have hpos (v : ℝ) : 0 < (lauFrequency L i v).re := by
    rw [lauFrequency,Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    positivity
  have hbound (v : ℝ) (hv : |v| ≤ L^(1/5:ℝ)) :
      ‖lauFrequency L i v‖ ≤ 200/Y^75 := by
    have hvY : |v| ≤ Y^20 := h20 ▸ hv
    have hnum : ‖1+Complex.I*(v:ℂ)‖ ≤ 2*Y^20 := by
      calc
        _ ≤ 1+|v| := by simpa [norm_mul] using norm_add_le (1:ℂ) (Complex.I*(v:ℂ))
        _ ≤ _ := by linarith [one_le_pow₀ hy1 (n:=20)]
    have hd := div_pos hL0 (show 0<100*(i:ℝ)^50 by positivity)
    rw [lauFrequency, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      div_div_eq_mul_div]
    calc
      _ ≤ (2*Y^20)*(100*Y^5)/L := by gcongr
      _ = _ := by rw [← h100]; field_simp; norm_num
  dsimp only
  rw [h69]
  exact hbox w (lauFrequency L i t) (lauFrequency L i u) hlo hhi (hpos t) (hpos u)
    (hbound t ht) (hbound u hu)

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Set MeasureTheory FourierTransform
open scoped SchwartzMap Convolution ContDiff

/-- The undamped, normalized autocorrelation of the bump in the actual sieve. -/
noncomputable def sieveEta (u : ℝ) : ℝ :=
  (∫ t : ℝ, bump t * bump (t+u)) / ∫ t : ℝ, (bump t)^2

private lemma smooth_bump : ContDiff ℝ ∞ bump := by
  have eq : bump = fun t : ℝ => expNegInvGlue (1-4*t^2) := by
    ext t
    have pos : |t| < 1/2 ↔ 0 < 1-4*t^2 := by
      rw [abs_lt]
      constructor
      · rintro ⟨h,h'⟩
        nlinarith [mul_pos (show 0 < t+1/2 by linarith) (show 0 < 1/2-t by linarith)]
      · intro h
        constructor <;> nlinarith [sq_nonneg (t+1/2), sq_nonneg (t-1/2)]
    by_cases h : |t| < 1/2
    · rw [bump, ite_eq_left h, expNegInvGlue, ite_eq_right (not_le.mpr (pos.mp h))]
      simp [div_eq_mul_inv]
    · rw [bump,ite_eq_right h,expNegInvGlue,ite_eq_left (le_of_not_gt (fun h' => h (pos.mpr h')))]
  rw [eq]
  exact expNegInvGlue.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 1-4*t^2) by fun_prop)

private lemma compact_bump : HasCompactSupport bump := by
  apply HasCompactSupport.intro' (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)) isClosed_Icc
  intro t ht
  have h : ¬ |t| < 1/2 := fun h => ht (by have ht := abs_lt.mp h; constructor <;> linarith [ht.1,ht.2])
  rw [bump,ite_eq_right h]

private lemma corr_convolution (u : ℝ) : (∫ t : ℝ, bump t * bump (t+u)) = (bump ⋆ bump) u := by
  change _ = ∫ t : ℝ, bump t * bump (u-t)
  rw [← integral_neg_eq_self (fun t : ℝ => bump t * bump (t+u))]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [show bump (-t) = bump t by simp [bump]]
  rw [show -t+u = u-t by ring]

private lemma smooth_eta : ContDiff ℝ ∞ sieveEta := by
  have h := compact_bump.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) smooth_bump.continuous.locallyIntegrable smooth_bump
  change ContDiff ℝ ∞ (fun u => (∫ t : ℝ, bump t * bump (t+u)) / ∫ t : ℝ, (bump t)^2)
  simp_rw [corr_convolution]
  exact h.div_const _

private lemma eta_zero {u : ℝ} (hu : 1 ≤ |u|) : sieveEta u = 0 := by
  have zero : ∀ t, bump t*bump (t+u) = 0 := by
    intro t
    by_cases h : |t| < 1/2
    · have hh : ¬ |t+u| < 1/2 := by
        intro ht
        have h₁ := abs_lt.mp h
        have h₂ := abs_lt.mp ht
        exact (not_lt.mpr hu) (abs_lt.mpr (by constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]))
      rw [show bump (t+u)=0 by rw [bump,ite_eq_right hh],mul_zero]
    · rw [show bump t=0 by rw [bump,ite_eq_right h],zero_mul]
  simp [sieveEta,zero]

/-- Dilation converts mathlib's cycle frequency to the angular frequency used by Lau. -/
noncomputable def angularCutoff : 𝓢(ℝ,ℂ) := by
  let g := fun x : ℝ => ((sieveEta (2*Real.pi*x) : ℝ) : ℂ)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro' (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)) isClosed_Icc
    intro x hx
    have h : 1 ≤ |x| := le_of_not_gt (fun h => hx (by have h' := abs_lt.mp h; exact ⟨h'.1.le,h'.2.le⟩))
    have hπ := Real.pi_gt_three
    have h' : 1 ≤ |2*Real.pi*x| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi by positivity)]
    simp [g,eta_zero h']
  exact hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (smooth_eta.comp (by fun_prop)))

/-- The actual angular Fourier amplitude for the fixed sieve cutoff. -/
noncomputable def angularSpectrum : 𝓢(ℝ,ℂ) := 𝓕⁻ angularCutoff

theorem angular_inversion (u : ℝ) :
    (∫ t : ℝ, Complex.exp (-(Complex.I*t)*u) * angularSpectrum t) = sieveEta u := by
  let x := u/(2*Real.pi)
  have h := congrArg (fun (f : 𝓢(ℝ,ℂ)) => f x) (show (𝓕 (𝓕⁻ angularCutoff : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ))=angularCutoff by simp)
  change (𝓕 angularSpectrum) x = _ at h
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h
  have hux : 2*Real.pi*x=u := by dsimp [x]; field_simp
  change _ = ((sieveEta (2*Real.pi*x) : ℝ) : ℂ) at h
  rw [hux] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  rw [← hux]
  push_cast
  ring

/-- Fourier inversion with the real exponential damping appearing in every divisor weight. -/
theorem cutoff_inverse_spectrum (u : ℝ) :
    (∫ t : ℝ, angularSpectrum t * Complex.exp (-(1 + Complex.I*t)*u)) = cutoff u := by
  rw [show (cutoff u : ℂ) = (Real.exp (-u) : ℝ) * (sieveEta u : ℂ) by
    push_cast [sieveEta,cutoff]; ring, ← angular_inversion, ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [Complex.ofReal_exp]
  rw [show -(1 + Complex.I*(t:ℂ))*(u:ℂ) = ((-u:ℝ):ℂ) + -(Complex.I*t)*(u:ℂ) by push_cast; ring, Complex.exp_add]
  ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Set Complex Filter
open scoped ContDiff Topology

/-- Frequency numerator in the signed one-shift integral for the actual bump. -/
noncomputable def cutoffAmplitude (t : ℝ) : ℂ := laplaceExponent t * angularSpectrum t

lemma cutoffAmplitude_continuous : Continuous cutoffAmplitude := by
  unfold cutoffAmplitude laplaceExponent
  fun_prop

lemma cutoffAmplitude_integrable : Integrable cutoffAmplitude := by
  have h := angularSpectrum.integrable.norm.add (angularSpectrum.integrable_pow_mul volume 1)
  apply h.mono' cutoffAmplitude_continuous.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖(1 + Complex.I * (t : ℂ))*angularSpectrum t‖ ≤ _
  have ht := norm_add_le (1:ℂ) (Complex.I*t)
  simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at ht
  simp only [Pi.add_apply, pow_one, norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (angularSpectrum t))]

private lemma smooth_cutoff : ContDiff ℝ ∞ cutoff := by
  have eq : cutoff = fun u => Real.exp (-u) * sieveEta u := by ext u; simp [cutoff,sieveEta]; ring
  rw [eq]
  exact (show ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-u)) by fun_prop).mul smooth_eta

/-- Differentiating the actual cutoff inversion supplies the real function in the
Laplace-square identity. -/
theorem cutoffAmplitude_rep (u : ℝ) :
    (∫ t : ℝ, cutoffAmplitude t * cexp (-laplaceExponent t * u)) = (-deriv cutoff u : ℝ) := by
  let F (x t : ℝ) := angularSpectrum t * cexp (-laplaceExponent t * x)
  let D (x t : ℝ) := -(cutoffAmplitude t * cexp (-laplaceExponent t * x))
  let B (t : ℝ) := ‖cutoffAmplitude t‖ * Real.exp (1-u)
  have hF (x : ℝ) : Continuous (F x) := by dsimp [F,laplaceExponent]; fun_prop
  have hD (x : ℝ) : Continuous (D x) := by dsimp [D,cutoffAmplitude,laplaceExponent]; fun_prop
  have hFi : Integrable (F u) := by
    apply (angularSpectrum.integrable.norm.mul_const (Real.exp (-u))).mono' (hF u).aestronglyMeasurable
    exact Eventually.of_forall (fun t => by simp [F,laplaceExponent,Complex.norm_exp,Complex.mul_re])
  have hBd : ∀ᵐ t ∂volume, ∀ x ∈ Ioo (u-1) (u+1), ‖D x t‖ ≤ B t := by
    apply Eventually.of_forall
    intro t x hx
    simp only [D,B,norm_neg,norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    simp [laplaceExponent,Complex.mul_re]
    linarith [hx.1]
  have hDiff : ∀ᵐ t ∂volume, ∀ x ∈ Ioo (u-1) (u+1), HasDerivAt (F · t) (D x t) x := by
    apply Eventually.of_forall
    intro t x _
    have h := (((hasDerivAt_id x).ofReal_comp.const_mul (-laplaceExponent t)).cexp).const_mul (angularSpectrum t)
    convert h using 1
    · rfl
    · dsimp [D,cutoffAmplitude]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : u-1<u) (by linarith : u<u+1))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) hFi (hD u).aestronglyMeasurable hBd
    (cutoffAmplitude_integrable.norm.mul_const _) hDiff).2
  have hf : (fun x => ∫ t, F x t) = fun x : ℝ => ((cutoff x : ℝ) : ℂ) :=
    funext cutoff_inverse_spectrum
  rw [hf] at hd
  have he := hd.unique ((smooth_cutoff.differentiable (by simp)).differentiableAt.hasDerivAt.ofReal_comp)
  change (∫ t : ℝ, -(cutoffAmplitude t * cexp (-laplaceExponent t * u))) = ((deriv cutoff u : ℝ):ℂ) at he
  rw [integral_neg] at he
  rw [Complex.ofReal_neg]
  exact neg_eq_iff_eq_neg.mp he

/-- Marked Fourier integrals of the fixed cutoff are positive energies. -/
theorem cutoff_marked_energy (vs : List ℝ) :
    (∫ p : ℝ × ℝ, markedAmplitude cutoffAmplitude vs p.1 * markedAmplitude cutoffAmplitude vs p.2 /
      (laplaceExponent p.1 + laplaceExponent p.2) ∂volume.prod volume) =
      ((∫ u in Ioi 0, (markedDifferences (fun y => -deriv cutoff y) vs u)^2) : ℝ) :=
  markedAmplitude_energy_eq _ _ cutoffAmplitude_continuous cutoffAmplitude_integrable cutoffAmplitude_rep vs

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Set Complex Filter

lemma cutoffDerivative_memLp : MemLp (deriv cutoff) 2 volume := by
  have hc : HasCompactSupport cutoff := by
    apply HasCompactSupport.intro' (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)) isClosed_Icc
    intro u hu
    have hout : 1 ≤ |u| := le_of_not_gt (fun h => hu (by have h' := abs_lt.mp h; exact ⟨h'.1.le,h'.2.le⟩))
    have eq : cutoff u = Real.exp (-u) * sieveEta u := by simp [cutoff,sieveEta]; ring
    simp [eq,eta_zero hout]
  exact (smooth_cutoff.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv

/-- Repair of (6.9). Its single-shift main constant is at least one for the exact cutoff. -/
theorem cutoff_energy_ge_one : 1 ≤ ∫ y in Ioi 0, (deriv cutoff y)^2 := by
  have hc : Continuous (deriv cutoff) := smooth_cutoff.continuous_deriv (by simp)
  have hi := hc.intervalIntegrable (a:=0) (b:=1) (μ:=volume)
  have hv : (∫ u in (0:ℝ)..1, deriv cutoff u) = -1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun u _ => (smooth_cutoff.differentiable (by simp)) u) hi,
      cutoff_at_zero, cutoff_zero_of_one_le (by norm_num : (1:ℝ) ≤ 1)]
    norm_num
  have hl : (∫ u in (0:ℝ)..1, (-2 : ℝ)*deriv cutoff u + (-1)) ≤ ∫ u in (0:ℝ)..1, (deriv cutoff u)^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((show Continuous (fun u => (-2 : ℝ)*deriv cutoff u + (-1)) by fun_prop).intervalIntegrable 0 1)
      ((hc.pow 2).intervalIntegrable 0 1)
    intro u _
    change (-2)*deriv cutoff u + (-1) ≤ (deriv cutoff u)^2
    nlinarith [sq_nonneg (deriv cutoff u+1)]
  rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hv, intervalIntegral.integral_const] at hl
  have hl' : 1 ≤ ∫ u in Ioc (0:ℝ) 1, (deriv cutoff u)^2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    norm_num at hl
    exact hl
  exact hl'.trans (setIntegral_mono_set cutoffDerivative_memLp.integrable_sq.integrableOn
    (Eventually.of_forall fun u => sq_nonneg (deriv cutoff u))
    (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1).eventuallySubset)

/-- For the exact sieve amplitude, all nonnegative marked shifts together
cost at most `4^r` times its unmarked constant. -/
theorem cutoff_marked_energy_le (vs : List ℝ) (hv : ∀ v ∈ vs, 0 ≤ v) :
    ‖∫ p : ℝ × ℝ, markedAmplitude cutoffAmplitude vs p.1 * markedAmplitude cutoffAmplitude vs p.2 /
      (laplaceExponent p.1 + laplaceExponent p.2) ∂volume.prod volume‖ ≤
      4^vs.length * ∫ u in Ioi 0, (deriv cutoff u)^2 := by
  rw [cutoff_marked_energy, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun u => sq_nonneg _)]
  simpa only [Even.neg_pow (by decide : Even 2)] using
    (markedDifferences_energy (fun u => -deriv cutoff u) cutoffDerivative_memLp.neg vs hv).2

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Set Complex FourierTransform
open scoped Convolution ComplexConjugate

/-- The fixed bump in angular coordinates. -/
private noncomputable def scaledBump (y : ℝ) : ℂ := (bump (2*Real.pi*y) : ℝ)

private lemma integral_scaledBump : Integrable scaledBump := by
  have hc : HasCompactSupport scaledBump := by
    apply HasCompactSupport.intro' (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)) isClosed_Icc
    intro x hx
    have h : 1 ≤ |x| := le_of_not_gt (fun h => hx (by have h' := abs_lt.mp h; exact ⟨h'.1.le,h'.2.le⟩))
    have h' : ¬ |2*Real.pi*x| < 1/2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi by positivity)]
    simp only [scaledBump,bump,ite_eq_right h',Complex.ofReal_zero]
  apply Continuous.integrable_of_hasCompactSupport _ hc
  exact Complex.continuous_ofReal.comp (smooth_bump.continuous.comp (by fun_prop))

private lemma scaledBump_fourier_real (t : ℝ) :
    ((𝓕 scaledBump t).re : ℂ) = 𝓕 scaledBump t := by
  apply Complex.conj_eq_iff_re.mp
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : scaledBump (-x)=scaledBump x := by simp [scaledBump,bump]
  simp only [he,smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal]
  rw [show conj (scaledBump x)=scaledBump x from Complex.conj_ofReal _]
  congr 2
  push_cast
  ring

private lemma angularCutoff_convolution (x : ℝ) :
    angularCutoff x = (((2*Real.pi)/(∫ t : ℝ, (bump t)^2) : ℝ) : ℂ) *
      (scaledBump ⋆[ContinuousLinearMap.mul ℂ ℂ] scaledBump) x := by
  let c:=2*Real.pi
  have hc : 0<c := by dsimp [c]; positivity
  change ((sieveEta (c*x) : ℝ) : ℂ) = _
  have eq : (scaledBump ⋆[ContinuousLinearMap.mul ℂ ℂ] scaledBump) x =
      (((c⁻¹ * ∫ t : ℝ, bump t * bump (c*x-t)) : ℝ) : ℂ) := by
    change (∫ t : ℝ, (↑(bump (c*t)):ℂ)*↑(bump (c*(x-t)))) = _
    simp_rw [mul_sub, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    congr 1
    simpa only [abs_of_pos (inv_pos.mpr hc),smul_eq_mul] using
      (Measure.integral_comp_mul_left (fun y : ℝ => bump y * bump (c*x-y)) c)
  rw [eq]
  change ((sieveEta (c*x) : ℝ) : ℂ) = ↑(c/_ : ℝ) * ↑(c⁻¹ * _ : ℝ)
  rw [← Complex.ofReal_mul]
  congr 1
  unfold sieveEta
  rw [corr_convolution]
  change (∫ t : ℝ, bump t*bump (c*x-t))/_ = _
  field_simp [hc.ne']

private lemma angularSpectrum_bump_square (t : ℝ) : angularSpectrum t =
    (((2*Real.pi)/(∫ u : ℝ, (bump u)^2) : ℝ) : ℂ)*(𝓕 scaledBump (-t))^2 := by
  let c := 2*Real.pi / (∫ u : ℝ, (bump u)^2)
  let B := scaledBump ⋆[ContinuousLinearMap.mul ℂ ℂ] scaledBump
  rw [angularSpectrum,SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg]
  have eq : (angularCutoff : ℝ → ℂ) = (c:ℂ) • B := funext angularCutoff_convolution
  rw [eq]
  have hlin : 𝓕 ((c:ℂ) • B) (-t) = (c:ℂ)*𝓕 B (-t) := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [hlin]
  rw [show 𝓕 B (-t) = (𝓕 scaledBump (-t))*(𝓕 scaledBump (-t)) from
    Real.fourier_mul_convolution_eq integral_scaledBump integral_scaledBump (-t), pow_two]

/-- The actual spectrum is real and nonnegative everywhere. -/
theorem angularSpectrum_nonnegative (t : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ angularSpectrum t = r := by
  let c := 2*Real.pi / (∫ u : ℝ, (bump u)^2)
  have hF : angularSpectrum t = (c:ℂ)*(𝓕 scaledBump (-t))^2 := angularSpectrum_bump_square t
  have hc : 0 ≤ c := div_nonneg (by positivity) bump_sq_integral_pos.le
  refine ⟨c*((𝓕 scaledBump (-t)).re)^2,mul_nonneg hc (sq_nonneg _), ?_⟩
  rw [hF,Complex.ofReal_mul,Complex.ofReal_pow,scaledBump_fourier_real]

/-- Fourier mass equals one for the normalized autocorrelation in the divisor sum. -/
theorem angularSpectrum_norm_integral : (∫ t : ℝ, ‖angularSpectrum t‖) = 1 := by
  have hi : (∫ t : ℝ, angularSpectrum t) = 1 := by simpa [cutoff_at_zero] using cutoff_inverse_spectrum 0
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one,← hi]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  obtain ⟨r,hr,he⟩ := angularSpectrum_nonnegative t
  rw [he,Complex.norm_real,Real.norm_of_nonneg hr]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Set Complex

/-- The two-frequency energy kernel including the scalar amplitudes. -/
noncomputable def energyKernel (a : ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  a x.1 * a x.2 / (laplaceExponent x.1 + laplaceExponent x.2)

theorem energyKernel_integrable (a : ℝ → ℂ) (ha : Continuous a) (hi : Integrable a) :
    Integrable (energyKernel a) (volume.prod volume) := by
  let d := fun x : ℝ × ℝ => laplaceExponent x.1 + laplaceExponent x.2
  have hd (x : ℝ × ℝ) : 1 ≤ ‖d x‖ := by
    have he : (d x).re = 2 := by simp [d,laplaceExponent,mul_re]; norm_num
    linarith [Complex.re_le_norm (d x)]
  refine (hi.norm.mul_prod hi.norm).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun x : ℝ×ℝ => a x.1 * a x.2 / (laplaceExponent x.1 + laplaceExponent x.2))
    unfold laplaceExponent
    fun_prop
  · change ‖a x.1 * a x.2 / d x‖ ≤ ‖a x.1‖*‖a x.2‖
    rw [norm_div, norm_mul]
    exact div_le_self (by positivity) (hd x)

/-- The two Fourier multipliers belonging to marked primes at a single shift. -/
noncomputable def markedMultiplier (l : List ℝ) (p : ℝ × ℝ) : ℂ :=
  markedAmplitude (fun _ => 1) l p.1 * markedAmplitude (fun _ => 1) l p.2

theorem markedMultiplier_properties (l : List ℝ) (hl : ∀ v ∈ l, 0 ≤ v) :
    Continuous (markedMultiplier l) ∧ ∀ p, ‖markedMultiplier l p‖ ≤ 4^l.length := by
  have H (vs : List ℝ) (hvs : ∀ v ∈ vs, 0 ≤ v) :
      Continuous (markedAmplitude (fun _ => 1) vs) ∧
      ∀ t, ‖markedAmplitude (fun _ => 1) vs t‖ ≤ 2^vs.length := by
    induction vs with
    | nil => exact ⟨continuous_const, by simp [markedAmplitude]⟩
    | cons v vs ih =>
      obtain ⟨hc,hb⟩ := ih (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
      have hv : 0 ≤ v := hvs v (by simp)
      refine ⟨?_, fun t => ?_⟩
      · unfold markedAmplitude
        exact hc.mul (by unfold laplaceExponent; fun_prop)
      · have hE : ‖Complex.exp (-laplaceExponent t * v)‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff]
          simp [laplaceExponent, Complex.mul_re, hv]
        rw [markedAmplitude, norm_mul, List.length_cons, pow_succ]
        apply mul_le_mul (hb t) _ (norm_nonneg _) (by positivity)
        calc
          _ ≤ ‖(1:ℂ)‖ + ‖Complex.exp (-laplaceExponent t * v)‖ := norm_sub_le _ _
          _ ≤ 2 := by simpa using (show 1+‖Complex.exp (-laplaceExponent t * v)‖ ≤ 2 by linarith)
  obtain ⟨hc,hh⟩ := H l hl
  refine ⟨(hc.comp continuous_fst).mul (hc.comp continuous_snd), fun p => ?_⟩
  rw [markedMultiplier, norm_mul]
  calc
    _ ≤ 2^l.length * 2^l.length := mul_le_mul (hh _) (hh _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem energyKernel_marked (a : ℝ → ℂ) (l : List ℝ) (p : ℝ × ℝ) :
    energyKernel a p * markedMultiplier l p = energyKernel (markedAmplitude a l) p := by
  have hm (t : ℝ) : markedAmplitude a l t = a t * markedAmplitude (fun _ => 1) l t := by
    induction l with
    | nil => simp [markedAmplitude]
    | cons v l ih => simp only [markedAmplitude, ih]; ring
  simp only [energyKernel, markedMultiplier, hm]
  ring

/-- Repair of (B) and (6.9) under a one-shift L¹ perturbation. The same error
bounds the unmarked signed mass and the change in absolute mass. At r prescribed
primes the signed bound loses at most 4^r, independently of coincidences. -/
theorem one_shift_integral_bounds (a : ℝ → ℂ) (g : ℝ → ℝ) (G : ℝ × ℝ → ℂ)
    (ha : Continuous a) (hi : Integrable a) (hg : MemLp g 2 volume)
    (hrep : ∀ u : ℝ, (∫ t : ℝ, a t * Complex.exp (-laplaceExponent t * u)) = g u)
    (hG : Integrable G (volume.prod volume)) (l : List ℝ) (hl : ∀ v ∈ l, 0 ≤ v) :
    let μ := volume.prod (volume : Measure ℝ)
    let K := energyKernel a
    let c₀ := ∫ u in Ioi (0:ℝ), (g u)^2
    let err := ∫ p, ‖G p-K p‖ ∂μ
    ‖(∫ p, G p ∂μ)-(c₀:ℂ)‖ ≤ err ∧
    (∫ p, ‖G p‖ ∂μ) ≤ (∫ p, ‖K p‖ ∂μ) + err ∧
    ‖∫ p, G p * markedMultiplier l p ∂μ‖ ≤ 4^l.length*(c₀+err) := by
  dsimp only
  let K := energyKernel a
  let V := markedMultiplier l
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  have hK : Integrable K μ := energyKernel_integrable a ha hi
  have hd : Integrable (fun p => G p-K p) μ := hG.sub hK
  obtain ⟨hc,hb⟩ := markedMultiplier_properties l hl
  have hV (F : ℝ × ℝ → ℂ) (hF : Integrable F μ) :
      Integrable (fun p => F p * V p) μ :=
    (hF.norm.mul_const (4^l.length : ℝ)).mono'
      (hF.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _))
  have h0 := markedAmplitude_energy_eq a g ha hi hrep []
  change (∫ p, K p ∂μ) = ((∫ u in Ioi 0, (g u)^2 : ℝ):ℂ) at h0
  refine ⟨?_, ?_, ?_⟩
  · change ‖(∫ p, G p ∂μ)-_‖ ≤ _
    rw [← h0, ← integral_sub hG hK]
    exact norm_integral_le_integral_norm _
  · rw [← integral_add hK.norm hd.norm]
    apply integral_mono hG.norm (hK.norm.add hd.norm)
    intro p
    calc
      _ = ‖K p + (G p-K p)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  · have henergy := markedAmplitude_energy_eq a g ha hi hrep l
    change (∫ p, energyKernel (markedAmplitude a l) p ∂μ) = _ at henergy
    simp_rw [← energyKernel_marked] at henergy
    have he := (markedDifferences_energy g hg l hl).2
    have hmain : ‖∫ p, K p * V p ∂μ‖ ≤ (4:ℝ)^l.length * ∫ u in Ioi 0, (g u)^2 := by
      rw [henergy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
      exact he
    have hpert : ‖∫ p, (G p-K p)*V p ∂μ‖ ≤ (4:ℝ)^l.length * ∫ p, ‖G p-K p‖ ∂μ := by
      calc
        _ ≤ ∫ p, ‖(G p-K p)*V p‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ p, (4:ℝ)^l.length * ‖G p-K p‖ ∂μ := by
          apply integral_mono (hV _ hd).norm (hd.norm.const_mul _)
          intro p
          change ‖(G p-K p)*V p‖ ≤ (4:ℝ)^l.length * ‖G p-K p‖
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)
        _ = _ := integral_const_mul _ _
    calc
      _ = ‖(∫ p, K p * V p ∂μ) + (∫ p, (G p-K p)*V p ∂μ)‖ := by
        rw [← integral_add (hV _ hK) (hV _ hd)]
        congr 1
        apply integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp [V,K]; ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [mul_add]; exact add_le_add hmain hpert)

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Complex Filter MeasureTheory
open scoped Topology

/-- The global comparison uses a real zeta majorant. It also proves convergence
of the actual product outside the small-frequency box. -/
theorem global_single_shift_bound (w : ℕ) (r : ℝ) (hr : 0<r) (z v : ℂ)
    (hz : r ≤ z.re) (hv : r ≤ v.re) :
    Multipliable (fun p => scaledSingleFactor w p z v) ∧
    ‖∏' p, scaledSingleFactor w p z v‖ ≤ ‖riemannZeta ((1+r:ℝ):ℂ)‖^3 ∧
    ∀ T : Finset Nat.Primes, ‖∏ p ∈ T, scaledSingleFactor w p z v‖ ≤ ‖riemannZeta ((1+r:ℝ):ℂ)‖^3 := by
  let s := 1+r
  let X := fun p : Nat.Primes => (p:ℝ)^(-s)
  have hs : 1<s := by dsimp [s]; linarith
  have hx0 (p : Nat.Primes) : 0 ≤ X p := Real.rpow_nonneg (by positivity) _
  have hx1 (p : Nat.Primes) : X p < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast p.property.one_lt) (by linarith)
  have hphase (p : Nat.Primes) (y : ℂ) (hy : r ≤ y.re) :
      ‖(p:ℂ)⁻¹ * primePhase p y‖ ≤ X p := by
    have hbase : (1:ℝ) ≤ p := by exact_mod_cast p.property.one_le
    have hpos : (0:ℝ)<p := by exact_mod_cast p.property.pos
    rw [primePhase, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re,
      ← Real.rpow_neg_one, ← Real.rpow_add hpos]
    apply Real.rpow_le_rpow_of_exponent_le hbase
    dsimp [s]; linarith
  have hord (p : Nat.Primes) :
      ‖(p:ℂ)⁻¹*(primePhase p z + primePhase p v - primePhase p z * primePhase p v)‖ ≤
        3 * X p := by
    let a := primePhase p z
    let b := primePhase p v
    have hb : ‖b‖ ≤ 1 := by
      change ‖(p:ℂ)^(-v)‖ ≤ 1
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.property.one_le) (by linarith)
    have ht : ‖((p:ℂ)⁻¹*a)*b‖ ≤ X p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hphase p z hz)
    change ‖(p:ℂ)⁻¹*(a+b-a*b)‖ ≤ _
    rw [mul_sub, mul_add, ← mul_assoc]
    exact (norm_sub_le _ _).trans (by grw [norm_add_le]; linarith [hphase p z hz, hphase p v hv])
  have hX : Summable X := by
    have H : Summable (fun n : ℕ => (n:ℝ)^(-s)) := Real.summable_nat_rpow.mpr (by linarith)
    exact H.subtype Nat.Prime
  have hfin : {p : Nat.Primes | (p:ℕ) ≤ w}.Finite :=
    (Set.finite_Iic w).preimage (f := fun p : Nat.Primes => (p:ℕ)) Subtype.val_injective.injOn
  have hlarge : ∀ᶠ p : Nat.Primes in cofinite, ¬(p:ℕ) ≤ w := hfin.compl_mem_cofinite
  have hsumm : Summable (fun p => scaledSingleFactor w p z v-1) := by
    apply (hX.mul_left 3).of_norm_bounded_eventually
    filter_upwards [hlarge] with p hp
    simpa [scaledSingleFactor,hp] using hord p
  have hM : Multipliable (fun p => scaledSingleFactor w p z v) := by
    simpa using Complex.multipliable_one_add_of_summable hsumm
  refine ⟨hM, ?_⟩
  let f := fun p : Nat.Primes => ((1 - (p:ℂ)^(-((s:ℝ):ℂ)))⁻¹)
  have hF : HasProd f (riemannZeta ((s:ℝ):ℂ)) := riemannZeta_eulerProduct_hasProd (by simpa)
  have hfn (p : Nat.Primes) : ‖f p‖ = (1-X p)⁻¹ := by
    have he : ((p:ℂ)^(-((s:ℝ):ℂ))) = ((X p:ℝ):ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
    rw [show f p = ((1:ℂ)-(p:ℂ)^(-((s:ℝ):ℂ)))⁻¹ from rfl, he, norm_inv,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hx1 p])]
  have hmajor (p : Nat.Primes) : ‖scaledSingleFactor w p z v‖ ≤ ‖f p‖^3 := by
    rw [hfn]
    have hpos : 0 < 1-X p := by linarith [hx1 p]
    have h₁ : 1 + X p ≤ (1-X p)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (X p)]
    have h₂ : 1+3*X p ≤ (1+X p)^3 := by nlinarith [hx0 p, sq_nonneg (X p), pow_nonneg (hx0 p) 3]
    refine le_trans ?_ (h₂.trans (pow_le_pow_left₀ (by positivity) h₁ 3))
    by_cases hp : (p:ℕ) ≤ w
    · rw [scaledSingleFactor, ite_eq_left hp, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hpinv : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast p.property.one_le)
      rw [abs_of_nonneg (by linarith)]
      linarith [hx0 p, (show 0 ≤ (p:ℝ)⁻¹ by positivity)]
    · rw [scaledSingleFactor, ite_eq_right hp]
      exact (norm_sub_le _ _).trans (by simpa using add_le_add_left (hord p) 1)
  have hcmp (T : Finset Nat.Primes) :
      T.prod (fun p => ‖scaledSingleFactor w p z v‖) ≤ T.prod (fun p => ‖f p‖^3) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hmajor p)
  refine ⟨le_of_tendsto_of_tendsto' hM.hasProd.norm (hF.norm.pow 3) hcmp, fun T => ?_⟩
  rw [norm_prod]
  refine (hcmp T).trans (prod_le_hasProd_of_nonneg (fun _ _ => by positivity) (fun p _ => ?_) (hF.norm.pow 3))
  apply one_le_pow₀
  rw [hfn, ← one_div, le_div_iff₀ (by linarith [hx1 p])]
  linarith [hx0 p]

/-- Two-frequency dominated convergence for finite prime products. The amplitude
may include any fixed collection of marked-prime factors. -/
theorem single_shift_integral_convergence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w : ℕ) (r : ℝ) (hr : 0<r) (z v : X → ℂ) (hz : Measurable z) (hv : Measurable v)
    (hzr : ∀ x, r ≤ (z x).re) (hvr : ∀ x, r ≤ (v x).re) (b : X → ℂ) (hb : Integrable b μ) :
    Tendsto (fun T : Finset Nat.Primes => ∫ x, (∏ p ∈ T, scaledSingleFactor w p (z x) (v x))*b x ∂μ)
      atTop (𝓝 (∫ x, (∏' p, scaledSingleFactor w p (z x) (v x))*b x ∂μ)) ∧
    Tendsto (fun T : Finset Nat.Primes => ∫ x, ‖(∏ p ∈ T, scaledSingleFactor w p (z x) (v x))*b x‖ ∂μ)
      atTop (𝓝 (∫ x, ‖(∏' p, scaledSingleFactor w p (z x) (v x))*b x‖ ∂μ)) := by
  let A := ‖riemannZeta ((1+r:ℝ):ℂ)‖^3
  let F (T : Finset Nat.Primes) (x : X) := (∏ p ∈ T, scaledSingleFactor w p (z x) (v x))*b x
  let G (x : X) := (∏' p, scaledSingleFactor w p (z x) (v x))*b x
  have hG (x : X) := global_single_shift_bound w r hr (z x) (v x) (hzr x) (hvr x)
  have hmeas (p : Nat.Primes) : Measurable (fun x => scaledSingleFactor w p (z x) (v x)) := by
    have hp : (p:ℂ)≠0 := by exact_mod_cast p.property.ne_zero
    by_cases hw : (p:ℕ) ≤ w
    · simp only [scaledSingleFactor, ite_eq_left hw]; exact measurable_const
    · simp only [scaledSingleFactor, ite_eq_right hw, primePhase, Complex.cpow_def_of_ne_zero hp]
      fun_prop
  have hF (T : Finset Nat.Primes) : AEStronglyMeasurable (F T) μ :=
    (Finset.measurable_prod T (fun p _ => hmeas p)).aestronglyMeasurable.mul hb.aestronglyMeasurable
  have hlim (x : X) : Tendsto (fun T => F T x) atTop (𝓝 (G x)) :=
    (hG x).1.hasProd.mul_const (b x)
  have hdom (T : Finset Nat.Primes) (x : X) : ‖F T x‖ ≤ A*‖b x‖ := by
    change ‖(∏ p ∈ T, scaledSingleFactor w p (z x) (v x))*b x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hG x).2.2 T) (norm_nonneg _)
  constructor
  · exact tendsto_integral_filter_of_dominated_convergence (fun x => A*‖b x‖)
      (.of_forall hF) (.of_forall fun T => .of_forall (hdom T)) (hb.norm.const_mul _)
      (.of_forall hlim)
  · apply tendsto_integral_filter_of_dominated_convergence (fun x => A*‖b x‖)
      (.of_forall fun T => (hF T).norm) _ (hb.norm.const_mul _) (.of_forall fun x => (hlim x).norm)
    exact .of_forall fun T => .of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hdom T x

/-- The real zeta majorant costs O(L) for abscissa 1+1/L, uniformly outside
the Fourier box. -/
theorem eventually_zeta_majorant :
    ∀ᶠ L : ℝ in atTop, ‖riemannZeta ((1+1/L:ℝ):ℂ)‖ ≤ 2*L := by
  have htop : Tendsto (fun L : ℝ => ((1+1/L:ℝ):ℂ)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_inv_atTop_zero)
    simpa [one_div,Function.comp_def] using h
  have hlim := differentiable_riemannZeta₁.continuous.continuousAt.tendsto.comp htop
  have hh : ∀ᶠ L : ℝ in atTop, ‖riemannZeta₁ ((1+1/L:ℝ):ℂ)‖ ≤ 2 :=
    (show Tendsto _ atTop (𝓝 (1:ℝ)) by simpa [Function.comp_def] using hlim.norm).eventually_le_const (by norm_num)
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with L hb hL
  have hne : ((1+1/L:ℝ):ℂ) ≠ 1 := by
    exact_mod_cast (show (1+1/L:ℝ) ≠ 1 by linarith [one_div_pos.mpr hL])
  rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv]
  have hn : ‖((1+1/L:ℝ):ℂ)-1‖ = 1/L := by
    push_cast
    simp [abs_of_pos hL,one_div]
  rw [hn]
  simpa [one_div,mul_comm] using mul_le_mul_of_nonneg_left hb hL.le

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter Complex MeasureTheory
open scoped Topology

/-- The one-shift product multiplied by log R, including the small-prime scaling. -/
noncomputable def normalizedSingleProduct (L : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((L/(100*(i:ℝ)^50):ℝ):ℂ) * ∏' q, scaledSingleFactor ⌊(3/20:ℝ)*L⌋₊ q
    (lauFrequency L i p.1) (lauFrequency L i p.2)

/-- Pointwise comparison on the full plane. Outside Lau's box a fixed polynomial
majorant replaces the growing-dimensional truncation. -/
theorem global_lau_kernel_error :
    ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ L^(1/1000:ℝ) → ∀ p : ℝ × ℝ,
      ‖normalizedSingleProduct L i p - energyKernel laplaceExponent p‖ ≤
        L^(-(69/100):ℝ)*‖energyKernel laplaceExponent p‖ +
          (9/L)*(1+max |p.1| |p.2|)^25 := by
  filter_upwards [lau_single_shift_box, eventually_zeta_majorant, eventually_ge_atTop (20:ℝ)]
    with L hbox hζ hL i hi hiK p
  let ℓ := L / (100*(i:ℝ)^50)
  let z := lauFrequency L i p.1
  let v := lauFrequency L i p.2
  let W := ⌊(3/20:ℝ)*L⌋₊
  let H := energyKernel laplaceExponent p
  let P := ∏' q, scaledSingleFactor W q z v
  let R := max |p.1| |p.2|
  have hL0 : 0<L := by linarith
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : 0<(i:ℝ) := by linarith
  have hℓ : 0<ℓ := by dsimp [ℓ]; positivity
  have hℓL : ℓ ≤ L := by
    apply div_le_self hL0.le
    nlinarith [one_le_pow₀ (n:=50) hi1]
  have fre (t : ℝ) : (lauFrequency L i t).re = 1/ℓ := by
    rw [lauFrequency,Complex.div_ofReal_re]
    simp [Complex.mul_re,ℓ]
  have h1 : 1/L ≤ 1/ℓ := one_div_le_one_div_of_le hℓ hℓL
  have hz1 : 1/L ≤ z.re := by rw [show z.re = _ from fre _]; exact h1
  have hv1 : 1/L ≤ v.re := by rw [show v.re = _ from fre _]; exact h1
  have hpR : |p.1| ≤ R := le_max_left _ _
  have hpR' : |p.2| ≤ R := le_max_right _ _
  have hR : 0 ≤ R := (abs_nonneg _).trans hpR
  have hden : 1 ≤ ‖laplaceExponent p.1 + laplaceExponent p.2‖ := by
    have he : (laplaceExponent p.1 + laplaceExponent p.2).re = 2 := by
      simp [laplaceExponent,Complex.mul_re]; norm_num
    linarith [Complex.re_le_norm (laplaceExponent p.1+laplaceExponent p.2)]
  have hdn : laplaceExponent p.1+laplaceExponent p.2 ≠ 0 :=
    norm_pos_iff.mp (by linarith)
  have hscale : (ℓ:ℂ) * (z*v/(z+v)) = H := by
    have h₁ : z = laplaceExponent p.1/(ℓ:ℂ) := rfl
    have h₂ : v = laplaceExponent p.2/(ℓ:ℂ) := rfl
    rw [h₁,h₂, ← add_div]
    dsimp only [H,energyKernel]
    field_simp [hℓ.ne',hdn]
  change ‖(ℓ:ℂ)*P-H‖ ≤ _ * ‖H‖ + _
  by_cases hsmall : R ≤ L^(1/5:ℝ)
  · obtain ⟨e,he,he'⟩ := hbox i p.1 p.2 hi hiK (hpR.trans hsmall) (hpR'.trans hsmall)
    have eq : P = z*v/(z+v)*(1+e) := he'.tprod_eq
    rw [eq, ← mul_assoc, hscale, mul_add, mul_one, add_sub_cancel_left]
    rw [norm_mul,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (le_add_of_nonneg_right (by positivity))
  · have hbase : L ≤ (1+R)^5 := by
      have hrt := le_of_lt (lt_of_not_ge hsmall)
      calc
        _ = (L^(1/5:ℝ))^5 := by
          rw [← Real.rpow_mul_natCast hL0.le]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 5
    have hbig := (global_single_shift_bound W (1/L) (by positivity) z v hz1 hv1).2.1
    have hP : ‖P‖ ≤ (2*L)^3 := hbig.trans (pow_le_pow_left₀ (norm_nonneg _) hζ 3)
    have hk (s : ℝ) : ‖laplaceExponent s‖ ≤ 1+|s| := by
      simpa [laplaceExponent,norm_mul] using norm_add_le (1:ℂ) (Complex.I*(s:ℂ))
    have hH : ‖H‖ ≤ (1+R)^2 := by
      dsimp only [H,energyKernel]
      rw [norm_div,norm_mul,pow_two]
      refine (div_le_self (by positivity) hden).trans ?_
      exact mul_le_mul ((hk _).trans (by linarith)) ((hk _).trans (by linarith)) (norm_nonneg _) (by positivity)
    have hpow : L^5 ≤ (1+R)^25 := by
      convert! pow_le_pow_left₀ hL0.le hbase 5 using 1; ring
    have hH' : (1+R)^2 * L ≤ (1+R)^25 := by
      calc
        _ ≤ (1+R)^2*(1+R)^5 := mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = (1+R)^7 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    have hlarge : ‖(ℓ:ℂ)*P - H‖ ≤ (9/L)*(1+R)^25 := by
      calc
        _ ≤ ‖(ℓ:ℂ)*P‖+‖H‖ := norm_sub_le _ _
        _ ≤ L*(2*L)^3+(1+R)^2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
          gcongr
        _ ≤ _ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
          nlinarith
    exact (le_add_of_nonneg_left (show 0 ≤ L^(-(69/100):ℝ)*‖H‖ by positivity)).trans' hlarge

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset

private lemma sum_half_le_two (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^i) ≤ 2 := by
  have h := geom_sum_mul (1/2:ℝ) n
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

/-- Total nonconstant weight at an ordinary prime starts in degree two.
All constants are independent of the number of shifts. -/
theorem ordinary_charge (s : Finset ι) {v : ℝ} (hv : 0 ≤ v)
    (hy : (s.card:ℝ)*v ≤ 1/4) :
    (∑ t ∈ s.powerset, ‖(1:ℂ) - t.card‖ * v^t.card) ≤
      1 + 2*((s.card:ℝ)*v)^2 := by
  let y := (s.card:ℝ)*v
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  let f (m : ℕ) := ‖(1:ℂ) - m‖ * v^m
  have hs : (∑ t ∈ s.powerset, f t.card) = ∑ m ∈ range (s.card+1), s.card.choose m • f m := by
    rw [sum_powerset]
    apply sum_congr rfl
    intro m _
    exact sum_powersetCard m s f
  change (∑ t ∈ s.powerset, f t.card) ≤ 1+2*y^2
  rw [hs]
  calc
    _ ≤ ∑ m ∈ range (s.card+2), s.card.choose m • f m :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun m _ _ => by dsimp [f]; positivity)
    _ = 1 + ∑ k ∈ range s.card, (s.card.choose (k+2):ℝ) *
          ((k+1:ℕ):ℝ) * v^(k+2) := by
      rw [sum_range_succ', sum_range_succ']
      simp only [f, nsmul_eq_mul, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero,
        Nat.zero_add, norm_one, pow_zero, mul_one, sub_self, norm_zero, zero_mul, mul_zero, add_zero]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro k _
      have hn : ‖(1:ℂ) - (k+1+1:ℕ)‖ = ((k+1:ℕ):ℝ) := by
        rw [show (1:ℂ) - (k+1+1:ℕ) = -((k+1:ℕ):ℂ) by push_cast; ring, norm_neg]
        exact Complex.norm_natCast _
      rw [hn]
      ring
    _ ≤ 1 + ∑ k ∈ range s.card, y^2 * (1/2:ℝ)^k := by
      apply add_le_add_right
      apply sum_le_sum
      intro k _
      have hc : (s.card.choose (k+2):ℝ) ≤ (s.card:ℝ)^(k+2) := by
        exact_mod_cast Nat.choose_le_pow s.card (k+2)
      have hk : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
      calc
        _ ≤ (s.card:ℝ)^(k+2) * (2:ℝ)^k * v^(k+2)  := mul_le_mul_of_nonneg_right
            (mul_le_mul hc hk (by positivity) (by positivity)) (pow_nonneg hv _)
        _ = y^2 * (2*y)^k := by dsimp [y]; rw [mul_pow, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp [y]; linarith) _) (sq_nonneg y)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (sum_half_le_two s.card) (sq_nonneg y)]

/-- A deleted Euler denominator permits singleton terms at a marked prime. -/
theorem marked_charge (s : Finset ι) {v : ℝ} (hv : 0 ≤ v) :
    (∑ t ∈ s.powerset, v^t.card) ≤ Real.exp ((s.card:ℝ)*v) := by
  calc
    _ = (1+v)^s.card := by simpa using (prod_one_add (f := fun _ : ι => v) s).symm
    _ ≤ (Real.exp v)^s.card := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp v]
    _ = _ := by rw [Real.exp_nat_mul]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset MeasureTheory

/-- The monomial coefficient for an ordinary or deleted prime denominator. -/
def interactionCoeff (marked : Bool) (r : ℕ) : ℂ :=
  if marked then 1 else 1 - r

/-- Repair of (6.9) and (B), before the limit in the prime cutoff. This bound
retains all signed base integrals and is uniform in the number of coordinates. -/
theorem finite_euler_error
    {I P X : Type*} [Fintype I] [Fintype P] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, SigmaFinite (μ i)] (g : I → X → ℂ)
    (A : I → ℝ) (B : ℝ) (hB : 1 ≤ B) (hA : ∀ i, 0 ≤ A i)
    (hg : ∀ i, Integrable (g i) (μ i))
    (hsigned : ∀ i, ‖∫ x, g i x ∂μ i‖ ≤ A i)
    (habs : ∀ i, (∫ x, ‖g i x‖ ∂μ i) ≤ B * A i)
    (marked : P → Bool) (v : P → ℝ) (hv : ∀ p, 0 < v p)
    (h : P → I → X → ℂ)
    (hh : ∀ p i x, ‖h p i x‖ ≤ v p)
    (hm : ∀ p i, AEStronglyMeasurable (h p i) (μ i))
    (hy : ∀ p, marked p = false → (Fintype.card I:ℝ)*(B*v p) ≤ 1/4) :
    ‖(∫ x : I → X, (∏ i, g i (x i)) *
        ∏ p, ∑ s : Finset I, interactionCoeff (marked p) s.card * ∏ i ∈ s, h p i (x i)
        ∂Measure.pi μ) - ∏ i, ∫ x, g i x ∂μ i‖ ≤
      (∏ i, A i) * (Real.exp (∑ p, let y := (Fintype.card I:ℝ)*(B*v p)
        if marked p then y else 2*y^2) - 1) := by
  classical
  let q (p : P) (s : Finset I) (i : I) (x : X) : ℂ :=
    if i ∈ s then h p i x / (v p:ℂ) else 1
  let c (p : P) (s : Finset I) : ℂ := interactionCoeff (marked p) s.card * (v p:ℂ)^s.card
  have hc p : c p ∅ = 1 := by simp [c, interactionCoeff]
  have hq p s i x : ‖q p s i x‖ ≤ 1 := by
    dsimp [q]
    split_ifs
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv p),
        div_le_one (hv p)]
      apply hh
    · simp
  have hqm p s i : AEStronglyMeasurable (q p s i) (μ i) := by
    by_cases hi : i ∈ s
    · simpa [q, hi, div_eq_mul_inv] using (hm p i).mul_const (v p:ℂ)⁻¹
    · simpa [q, hi] using (aestronglyMeasurable_const (b := (1:ℂ)) (μ := μ i))
  have heq p s (x : I → X) :
      c p s * ∏ i, q p s i (x i) =
        interactionCoeff (marked p) s.card * ∏ i ∈ s, h p i (x i) := by
    simp [q, c, prod_div_distrib, mul_assoc]
    left
    field_simp [(hv p).ne']
  have hh' := integrated_corrections μ g A B hB hA hg hsigned habs
    (fun (_:P) (s:Finset I) => s) (fun _ => ∅) c q (fun _ => rfl) hc
    (fun p s i hi x => by simp [q,hi]) hq hqm
  simp_rw [heq] at hh'
  apply hh'.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hA i)
  apply sub_le_sub_right
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun s _ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)) fun p _ => ?_
  have he (s : Finset I) : ‖c p s‖ * B^s.card =
      ‖interactionCoeff (marked p) s.card‖ * (B*v p)^s.card := by
    dsimp only [c]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hv p),mul_pow]
    ring
  simp_rw [he]
  have hvB : 0 ≤ B*v p := mul_nonneg (by linarith) (hv p).le
  cases hpm : marked p with
  | false =>
    simpa [interactionCoeff, hpm] using
      ((ordinary_charge (univ : Finset I) hvB (by simpa using hy p hpm)).trans
        (by rw [card_univ]; linarith [Real.add_one_le_exp (2*((Fintype.card I:ℝ)*(B*v p))^2)] :
          _ ≤ Real.exp (2*((Fintype.card I:ℝ)*(B*v p))^2)))
  | true =>
    simpa [interactionCoeff, hpm] using marked_charge (univ : Finset I) hvB

end Erdos413.Lau.Repair

namespace Erdos413.Lau

open Filter Finset

/-- Repair of (B). The signed CRT endpoint errors for the marked and unmarked
classes can both be paid uniformly at the squarefree level. -/
theorem probability_of_forcedMean {b k d : ℕ} {A : ℝ} (hb : 2 ≤ b) (hk : k ≤ b)
    (hd : 0 < d) (hWd : (fourthMod b).Coprime d) (hA : 1 ≤ A)
    (hlevel : (d:ℝ) ≤ (scale b:ℝ)^(1/10:ℝ))
    (hmass : (scale b:ℝ)^(7/20:ℝ) ≤ total b)
    (hmean : (d:ℝ)*forcedCompleteMean b k d ≤ A*completeMean b) :
    FourthTail.event (support b) (weight b) (fun n => d ∣ n-k) ≤ 3*A/d := by
  let x : ℝ := scale b
  let F : ℝ := (x+1) / fourthMod b
  have hx1 : 1 ≤ x := by dsimp [x,scale]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hx := zero_lt_one.trans_le hx1
  have ht : 0 < total b := (Real.rpow_pos_of_pos hx (7/20)).trans_le hmass
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have h1 := (abs_le.mp (forced_completeMean_error hb hk hd hWd)).2
  have h2 := (abs_le.mp (total_completeMean_error hb)).1
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hE : x^(1/25:ℝ) ≤ total b :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/25:ℝ) ≤ 7/20)).trans hmass
  have hde : (d:ℝ)*x^(1/25:ℝ) ≤ total b := calc
    _ ≤ x^(1/10:ℝ)*x^(1/25:ℝ) := mul_le_mul_of_nonneg_right hlevel (Real.rpow_nonneg hx.le _)
    _ = x^(1/10+1/25:ℝ) := (Real.rpow_add hx _ _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/10+1/25:ℝ) ≤ 7/20)).trans hmass
  have hR : FourthTail.event (support b) (rawWeight b) (fun n => d ∣ n-k) ≤
      F*forcedCompleteMean b k d + x^(1/25:ℝ) := by
    change _ - F*forcedCompleteMean b k d ≤ x^(1/25:ℝ) at h1
    linarith
  have hU : F*completeMean b ≤ 2*total b := by
    change -(x^(1/25:ℝ)) ≤ total b - F*completeMean b at h2
    linarith
  rw [normalized_event, div_le_div_iff₀ ht hd']
  nlinarith only [mul_le_mul_of_nonneg_right hR hd'.le, mul_le_mul_of_nonneg_left hmean hF,
    mul_le_mul_of_nonneg_left hU (by linarith : 0 ≤ A), hde,
    mul_le_mul_of_nonneg_right hA ht.le]

/-- Eventually each sieve cutoff is at least the small-prime cutoff. -/
theorem eventually_wCut_le_rCut : ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → wCut b ≤ rCut b k := by
  have hl : Tendsto (fun b : ℕ => Real.log (b:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
    simpa [scale,Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ)<100)
  have hY := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp hscale
  filter_upwards [hY.eventually_ge_atTop 100, hscale.eventually_ge_atTop 1] with b hy hl k hk
  let L := Real.log (scale b)
  let Y := L^(1/1000:ℝ)
  change 100 ≤ Y at hy
  have hy1 : 1 ≤ Y := by linarith
  have hL : 0 < L := zero_lt_one.trans_le hl
  have heq : Y^1000 = L := by
    dsimp [Y]; rw [← Real.rpow_mul_natCast hL.le]; norm_num
  unfold rCut
  split_ifs with h
  · have hk' : (0:ℝ) < k := by positivity
    have hpow := pow_le_pow_left₀ hk'.le (show (k:ℝ) ≤ Y from h) 50
    have hYpow := pow_le_pow_right₀ hy1 (by decide : 1 ≤ 350)
    have h350 : 100 ≤ Y^350 := hy.trans (by simpa using hYpow)
    have hlarge : Y^600 ≤ L/(100*(k:ℝ)^50) := by
      rw [le_div_iff₀ (by positivity), ← heq]
      calc
        _ ≤ Y^600*(100*Y^50) := by gcongr
        _ ≤ Y^600*(Y^350*Y^50) := by gcongr
        _ = _ := by ring
    have hv : 0 ≤ L/(100*(k:ℝ)^50) := by positivity
    have hExp := Real.sum_le_exp_of_nonneg hv 3
    norm_num [sum_range_succ,Nat.factorial] at hExp
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Y^600) hlarge 2
    have hdom : Y^1000 ≤ Y^1200 := pow_le_pow_right₀ hy1 (by decide)
    rw [← pow_mul] at hsq
    change 3/20 * L ≤ _
    nlinarith [heq]
  · rfl

end Erdos413.Lau

namespace Erdos413.Lau.Repair

open Finset MeasureTheory

/-- Primes active in the row for shift j in a finite Euler product. -/
noncomputable def activePrimes (P : Finset ℕ) (n j : ℕ) : Finset ℕ :=
  P.filter fun p => n ≡ j [MOD p]

lemma modEq_prod_primes {n j : ℕ} (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hc : ∀ p ∈ s, n ≡ j [MOD p]) :
    n ≡ j [MOD s.prod id] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p s hs ih =>
    rw [prod_insert hs]
    have hco : p.Coprime (s.prod id) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (hp _ (mem_insert_self _ _)) (hp _ (mem_insert_of_mem hq))).mpr
        (fun e => hs (e ▸ hq))
    apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
    exact ⟨hc _ (mem_insert_self _ _),
      ih (fun q hq => hp _ (mem_insert_of_mem hq)) (fun q hq => hc _ (mem_insert_of_mem hq))⟩

/-- Reindex the actual truncated row by subsets of the active primes. Extra
divisors introduced by an arbitrarily large prime cutoff have zero coefficient. -/
theorem sieveRow_powerset {b j : ℕ} (n : ℕ) (hb : 2 ≤ b) (hj : j ∈ sieveShifts b)
    (P : Finset ℕ) (hbig : primeBand (wCut b) b ⊆ P)
    (hgood : ∀ p ∈ P, Nat.Prime p ∧ p ∉ smallPrimes b) :
    (∑ d ∈ sieveDivisors b j, if n ≡ j [MOD d] then sieveCoefficient b j d else 0) =
      ∑ S ∈ (activePrimes P n j).powerset, sieveCoefficient b j (S.prod id) := by
  classical
  let f := fun d : ℕ => if n ≡ j [MOD d] then sieveCoefficient b j d else 0
  have hfact {d : ℕ} (h : f d ≠ 0) : n ≡ j [MOD d] ∧ Squarefree d := by
    have hnd : n ≡ j [MOD d] := by by_contra hh; simp [f,hh] at h
    refine ⟨hnd, ?_⟩
    by_contra hh
    simp [f,hnd,sieveCoefficient,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hh] at h
  apply Finset.sum_bij_ne_zero (fun d _ _ => d.primeFactors)
  · intro d hd hc
    obtain ⟨hcong,_⟩ := hfact (d := d) hc
    exact Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr
      ⟨hbig (sieveDivisor_primes hb hj hd hp), hcong.of_dvd (Nat.dvd_of_mem_primeFactors hp)⟩
  · intro a ha hfa d hd hfd h
    rw [← Nat.prod_primeFactors_of_squarefree (hfact (d := a) hfa).2,
      ← Nat.prod_primeFactors_of_squarefree (hfact (d := d) hfd).2, h]
  · intro S hS hcoef
    have hs := Finset.mem_powerset.mp hS
    have hP (p : ℕ) (hp : p ∈ S) := hgood p (Finset.mem_filter.mp (hs hp)).1
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p h => (hP p h).1
    have hpos : 0 < S.prod id := Finset.prod_pos fun p h => (hpr p h).pos
    have hR : ((S.prod id : ℕ) : ℝ) ≤ rCut b j :=
      le_of_not_gt fun h => hcoef (sieveCoefficient_zero hb hj _ h)
    have hcop : (S.prod id).Coprime ((smallPrimes b).prod id) :=
      Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes (hpr p hp) (smallPrimes_prime hq)).mpr (fun e => (hP p hp).2 (e ▸ hq))
    have hmem : S.prod id ∈ sieveDivisors b j :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,Nat.le_floor hR⟩,hcop⟩
    have hcong := modEq_prod_primes S hpr (fun p hp => (Finset.mem_filter.mp (hs hp)).2)
    refine ⟨_,hmem,?_,Nat.primeFactors_prod hpr⟩
    rw [ite_eq_left hcong]
    exact hcoef
  · intro a ha h
    obtain ⟨hc,hs⟩ := hfact (d := a) h
    simpa [hc] using congrArg (sieveCoefficient b j) (Nat.prod_primeFactors_of_squarefree hs).symm

/-- Mellin factor attached to a prime or a squarefree divisor. -/
noncomputable def mellinFactor (ℓ t : ℝ) (d : ℕ) : ℂ :=
  Complex.exp (-(1 + Complex.I * (t:ℂ)) * ((Real.log d / ℓ : ℝ):ℂ))

private lemma mellin_prod (ℓ t : ℝ) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, (-mellinFactor ℓ t p) =
      (ArithmeticFunction.moebius (S.prod id) : ℂ) * mellinFactor ℓ t (S.prod id) := by
  classical
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime S hp
  have hneg : (ArithmeticFunction.moebius (S.prod id) : ℂ) = ∏ p ∈ S, (-1:ℂ) := by
    change (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℂ) = _
    rw [hμ]
    push_cast
    exact Finset.prod_congr rfl fun p h => by simp [ArithmeticFunction.moebius_apply_prime (hp p h)]
  have hR : Real.log ((S.prod id : ℕ) : ℝ) = ∑ p ∈ S, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)]
    rfl
  rw [hneg,show (∏ p ∈ S, (-mellinFactor ℓ t p)) =
      ∏ p ∈ S, (-1:ℂ) * mellinFactor ℓ t p by simp, Finset.prod_mul_distrib]
  congr 1
  unfold mellinFactor
  rw [hR,Finset.sum_div]
  push_cast
  rw [Finset.mul_sum,Complex.exp_sum]

private lemma integrable_spectrum_mellin (ℓ : ℝ) (d : ℕ) :
    Integrable (fun t : ℝ => angularSpectrum t * mellinFactor ℓ t d) := by
  let u := Real.log d / ℓ
  have he (t : ℝ) : ‖mellinFactor ℓ t d‖ = Real.exp (-u) := by
    rw [mellinFactor,Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero,sub_self,neg_one_mul,u]
  refine ((angularSpectrum.integrable (μ := volume)).norm.const_mul (Real.exp (-u))).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold mellinFactor
    exact angularSpectrum.continuous.mul (by fun_prop)
  · exact Filter.Eventually.of_forall fun t => by rw [norm_mul,he,mul_comm]

noncomputable def rowKernel (P : Finset ℕ) (ℓ : ℝ) (n j : ℕ) (t : ℝ) : ℂ :=
  angularSpectrum t * ∏ p ∈ activePrimes P n j, (1-mellinFactor ℓ t p)

/-- Exact one-coordinate Fourier identity for the row of Lau's original weight. -/
theorem sieveRow_integral {b j : ℕ} (n : ℕ) (hb : 2 ≤ b) (hj : j ∈ sieveShifts b)
    (P : Finset ℕ) (hbig : primeBand (wCut b) b ⊆ P)
    (hgood : ∀ p ∈ P, Nat.Prime p ∧ p ∉ smallPrimes b) :
    (((∑ d ∈ sieveDivisors b j, if n ≡ j [MOD d] then sieveCoefficient b j d else 0) : ℝ) : ℂ) =
      ∫ t : ℝ, rowKernel P (Real.log (rCut b j)) n j t := by
  classical
  let ℓ := Real.log (rCut b j)
  let A := activePrimes P n j
  have hp (S : Finset ℕ) (hs : S ∈ A.powerset) : ∀ p ∈ S, Nat.Prime p := fun p h =>
    (hgood p (Finset.mem_filter.mp (Finset.mem_powerset.mp hs h)).1).1
  have he (t : ℝ) : rowKernel P ℓ n j t = ∑ S ∈ A.powerset,
      (ArithmeticFunction.moebius (S.prod id) : ℂ) * (angularSpectrum t * mellinFactor ℓ t (S.prod id)) := by
    rw [rowKernel]
    change angularSpectrum t * (∏ p ∈ A, (1-mellinFactor ℓ t p)) = _
    simp only [sub_eq_add_neg, Finset.prod_one_add,Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [mellin_prod ℓ t S (hp S hS)]
    ring
  rw [sieveRow_powerset n hb hj P hbig hgood]
  change _ = ∫ t : ℝ, rowKernel P ℓ n j t
  simp_rw [he]
  rw [MeasureTheory.integral_finsetSum _ (fun S _ => (integrable_spectrum_mellin ℓ
    (S.prod id)).const_mul _)]
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MeasureTheory.integral_const_mul]
  change _ = (ArithmeticFunction.moebius (S.prod id) : ℂ) * (∫ t : ℝ, angularSpectrum t *
    Complex.exp (-(1+Complex.I*(t:ℂ))*((Real.log (S.prod id : ℕ)/ℓ : ℝ):ℂ)))
  rw [cutoff_inverse_spectrum]
  simp [sieveCoefficient,ℓ]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset MeasureTheory

/-- CRT factors the sum of a product of local functions over a complete period. -/
theorem residue_product_sum {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hco : Pairwise (fun i j => (m i).Coprime (m j)))
    (g : ι → ℕ → ℂ) :
    (∑ n ∈ Finset.range (∏ i, m i), ∏ i, g i (n % m i)) =
      ∏ i, ∑ r ∈ Finset.range (m i), g i r := by
  classical
  let Q := ∏ i, m i
  let V := (i : ι) → Fin (m i)
  let f := fun (n : Fin Q) (i : ι) => (⟨n.val % m i, Nat.mod_lt _ (hm i)⟩ : Fin (m i))
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by simp [Q,Fintype.card_pi]⟩
    intro v
    let a := fun i => (v i).val
    have hs : ∀ i ∈ (Finset.univ : Finset ι), m i ≠ 0 := fun i _ => (hm i).ne'
    have hp : Set.Pairwise (Finset.univ : Finset ι) (fun i j => (m i).Coprime (m j)) :=
      fun _ _ _ _ hij => hco hij
    let r := Nat.chineseRemainderOfFinset a m Finset.univ hs hp
    refine ⟨⟨r.val,Nat.chineseRemainderOfFinset_lt_prod a m hs hp⟩,?_⟩
    funext i
    apply Fin.ext
    have he := r.property i (Finset.mem_univ i)
    change r.val % m i = (v i).val % m i at he
    exact he.trans (Nat.mod_eq_of_lt (v i).isLt)
  let e : Fin Q ≃ V := Equiv.ofBijective f hbij
  calc
    _ = ∑ n : Fin Q, ∏ i, g i ((e n) i).val := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ v : V, ∏ i, g i (v i).val := e.sum_comp (fun v : V => ∏ i, g i (v i).val)
    _ = ∏ i, ∑ r : Fin (m i), g i r.val := by
      rw [Finset.prod_univ_sum]
      simp [V]
    _ = _ := Finset.prod_congr rfl fun i _ => Fin.sum_univ_eq_sum_range _ _

private lemma rowKernel_integrable (P : Finset ℕ) (ℓ : ℝ) (n j : ℕ) :
    Integrable (rowKernel P ℓ n j) := by
  let A := activePrimes P n j
  let B := ∏ p ∈ A, (1 + Real.exp (-(Real.log p / ℓ)))
  have hk (t : ℝ) (p : ℕ) : ‖mellinFactor ℓ t p‖ = Real.exp (-(Real.log p / ℓ)) := by
    rw [mellinFactor,Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero,sub_self,neg_mul,one_mul]
  apply ((angularSpectrum.integrable (μ := volume)).norm.mul_const B).mono'
  · apply Continuous.aestronglyMeasurable
    unfold rowKernel mellinFactor
    exact angularSpectrum.continuous.mul (continuous_finsetProd _ (fun _ _ => by fun_prop))
  · apply Filter.Eventually.of_forall
    intro t
    change ‖angularSpectrum t * _‖ ≤ ‖angularSpectrum t‖ * _
    rw [norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ =>
      (norm_sub_le _ _).trans_eq (by rw [norm_one,hk])

/-- The two Fourier variables at each sieve shift use the product Lebesgue measure. -/
noncomputable abbrev freqMeasure (b : ℕ) : Measure (sieveShifts b → ℝ × ℝ) :=
  Measure.pi (fun _ => volume.prod volume)

noncomputable def pairKernel (b n : ℕ) (P : Finset ℕ) (i : sieveShifts b) (t : ℝ × ℝ) : ℂ :=
  rowKernel P (Real.log (rCut b i.val)) n i.val t.1 *
    rowKernel P (Real.log (rCut b i.val)) n i.val t.2

/-- The complete-period weight is the integral of its per-shift kernels. -/
theorem periodWeight_integral {b : ℕ} (n : ℕ) (hb : 2 ≤ b)
    (P : Finset ℕ) (hbig : primeBand (wCut b) b ⊆ P)
    (hgood : ∀ p ∈ P, Nat.Prime p ∧ p ∉ smallPrimes b) :
    (periodWeight b n:ℂ) =
      ∫ t, ∏ i : sieveShifts b, pairKernel b n P i (t i) ∂freqMeasure b := by
  classical
  rw [freqMeasure,integral_fintype_prod_eq_prod]
  have hh (i : sieveShifts b) : (∫ t, pairKernel b n P i t ∂volume.prod volume) =
      (((∑ d ∈ sieveDivisors b i, if n ≡ i.val [MOD d] then sieveCoefficient b i d else 0) : ℝ):ℂ)^2 := by
    simp only [pairKernel,integral_prod_mul]
    rw [ ← sieveRow_integral n hb i.property P hbig hgood, sq]
  simp_rw [hh]
  rw [periodWeight, ← tuple_sum, ← Finset.prod_pow]
  push_cast
  rfl

theorem pairProduct_integrable (b n : ℕ) (P : Finset ℕ) :
    Integrable (fun t => ∏ i : sieveShifts b, pairKernel b n P i (t i)) (freqMeasure b) := by
  apply Integrable.fintype_prod_dep
  intro i
  exact (rowKernel_integrable P _ n i.val).mul_prod (rowKernel_integrable P _ n i.val)

/-- The pre-sieve contributes one common Fourier weight at each variable. -/
noncomputable def spectrumProduct {b : ℕ} (t : sieveShifts b → ℝ × ℝ) : ℂ :=
  ∏ i, angularSpectrum (t i).1 * angularSpectrum (t i).2

/-- Local factor at residue r modulo p before taking the average over residues. -/
noncomputable def localColumn {b : ℕ} (t : sieveShifts b → ℝ × ℝ) (p r : ℕ) : ℂ :=
  ∏ i : sieveShifts b, if r ≡ i.val [MOD p] then
    (1-mellinFactor (Real.log (rCut b i.val)) (t i).1 p) *
    (1-mellinFactor (Real.log (rCut b i.val)) (t i).2 p) else 1

theorem pairProduct_columns {b n : ℕ} (P : Finset ℕ) (t : sieveShifts b → ℝ × ℝ) :
    (∏ i : sieveShifts b, pairKernel b n P i (t i)) = spectrumProduct t * ∏ p ∈ P, localColumn t p n := by
  classical
  have row (i : sieveShifts b) : pairKernel b n P i (t i) =
      (angularSpectrum (t i).1 * angularSpectrum (t i).2) * ∏ p ∈ P,
        (if n ≡ i.val [MOD p] then
          (1-mellinFactor (Real.log (rCut b i.val)) (t i).1 p) *
          (1-mellinFactor (Real.log (rCut b i.val)) (t i).2 p) else 1) := by
    unfold pairKernel rowKernel activePrimes
    simp only [Finset.prod_filter]
    rw [show (∏ p ∈ P, if n ≡ i.val [MOD p] then
        (1-mellinFactor (Real.log (rCut b i.val)) (t i).1 p) *
        (1-mellinFactor (Real.log (rCut b i.val)) (t i).2 p) else 1) =
      (∏ p ∈ P, if n ≡ i.val [MOD p] then
        (1-mellinFactor (Real.log (rCut b i.val)) (t i).1 p) else 1) *
      (∏ p ∈ P, if n ≡ i.val [MOD p] then
        (1-mellinFactor (Real.log (rCut b i.val)) (t i).2 p) else 1) by
          rw [←Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p _ => by split_ifs <;> simp]
    ring
  simp_rw [row]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm


/-- A marked prime fixes its residue at k before the local average. -/
noncomputable def markedColumn {b : ℕ} (t : sieveShifts b → ℝ × ℝ) (k d p r : ℕ) : ℂ :=
  if p ∣ d ∧ ¬r ≡ k [MOD p] then 0 else localColumn t p r

theorem marked_product_columns {b k d n : ℕ} (P : Finset ℕ) (hsq : Squarefree d)
    (hPd : d.primeFactors ⊆ P) (t : sieveShifts b → ℝ × ℝ) :
    (if n ≡ k [MOD d] then ∏ p ∈ P, localColumn t p n else 0) =
      ∏ p ∈ P, markedColumn t k d p (n % p) := by
  classical
  have hg {p : ℕ} : localColumn t p (n%p) = localColumn t p n := by
    simp only [localColumn,Nat.ModEq,Nat.mod_mod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp_all
  by_cases hc : n ≡ k [MOD d]
  · rw [ite_eq_left hc]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hh : ¬ (p ∣ d ∧ ¬ n%p ≡ k [MOD p]) := by
      rintro ⟨hp,h⟩
      apply h
      exact (Nat.mod_modEq _ _).trans (hc.of_dvd hp)
    simp [markedColumn,hh,hg]
  · rw [ite_eq_right hc,eq_comm]
    have hbad : ∃ p ∈ d.primeFactors, ¬ n ≡ k [MOD p] := by
      by_contra! h
      apply hc
      have hm := modEq_prod_primes d.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) h
      simpa only [show d.primeFactors.prod id = d from Nat.prod_primeFactors_of_squarefree hsq] using hm
    obtain ⟨p,hp,h⟩ := hbad
    apply Finset.prod_eq_zero (hPd hp)
    have hh : ¬ n%p ≡ k [MOD p] := fun ht => h ((Nat.mod_modEq _ _).symm.trans ht)
    simp [markedColumn,Nat.dvd_of_mem_primeFactors hp,hh]

/-- Exact finite marked Euler integral. Any large-prime cutoff containing all
active divisors and all marked primes gives the same forced complete mean. -/
theorem forcedCompleteMean_euler {b k d : ℕ} (hb : 2 ≤ b) (hsq : Squarefree d)
    (P : Finset ℕ) (hbig : primeBand (wCut b) b ⊆ P) (hPd : d.primeFactors ⊆ P)
    (hgood : ∀ p ∈ P, Nat.Prime p ∧ p ∉ smallPrimes b) :
    (forcedCompleteMean b k d:ℂ) =
      ∫ t : sieveShifts b → ℝ × ℝ, spectrumProduct t *
        ∏ p ∈ P, ((∑ r ∈ Finset.range p, markedColumn t k d p r) / (p:ℂ)) ∂freqMeasure b := by
  classical
  let Q := P.prod id
  let A := (Finset.range Q).filter fun n => n ≡ k [MOD d]
  let R := fun n (t : sieveShifts b → ℝ × ℝ) => ∏ i, pairKernel b n P i (t i)
  have hQ : 0 < Q := Finset.prod_pos fun p hp => (hgood p hp).1.pos
  have hQ' : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hdiv : d ∣ Q := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hPd
  have hw := forcedCompleteMean_sum_period_of_dvd (k:=k) (Q := Q) hsq.ne_zero.bot_lt hdiv
    (Finset.prod_dvd_prod_of_subset _ _ _ hbig) hb
  have hcast : ((Q:ℂ) * (forcedCompleteMean b k d:ℂ)) =
      ∑ n ∈ A, (periodWeight b n:ℂ) := by exact_mod_cast hw.symm
  have hsum (t : sieveShifts b → ℝ × ℝ) : (∑ n ∈ A, R n t) =
      spectrumProduct t * ∏ p ∈ P, ∑ r ∈ Finset.range p, markedColumn t k d p r := by
    unfold A
    rw [Finset.sum_filter]
    have hcol (n : ℕ) : (if n ≡ k [MOD d] then R n t else 0) =
        spectrumProduct t * ∏ p ∈ P, markedColumn t k d p (n%p) := by
      rw [← marked_product_columns P hsq hPd t]
      by_cases h : n ≡ k [MOD d]
      · rw [ite_eq_left h,ite_eq_left h]
        exact pairProduct_columns P t
      · simp [h]
    simp_rw [hcol]
    rw [← Finset.mul_sum]
    congr 1
    let m : P → ℕ := Subtype.val
    have hm (p : P) : 0 < m p := (hgood p p.property).1.pos
    have hco : Pairwise (fun p q : P => (m p).Coprime (m q)) := fun {p q} hpq =>
      (Nat.coprime_primes (hgood p p.property).1 (hgood q q.property).1).mpr (fun h => hpq (Subtype.ext h))
    have hcrt := residue_product_sum m hm hco (fun p r => markedColumn t k d p.val r)
    have hq : (∏ i : P, m i) = Q := Finset.prod_coe_sort P id
    have hn (n : ℕ) : (∏ i : P, markedColumn t k d i.val (n%m i)) =
        ∏ p ∈ P, markedColumn t k d p (n%p) := Finset.prod_coe_sort P (fun p => markedColumn t k d p (n%p))
    rw [hq] at hcrt
    simp_rw [hn] at hcrt
    exact hcrt.trans (Finset.prod_coe_sort P (fun p => ∑ r ∈ Finset.range p, markedColumn t k d p r))
  rw [show (forcedCompleteMean b k d:ℂ) = ((Q:ℂ)*forcedCompleteMean b k d)/(Q:ℂ) by
    field_simp, hcast]
  simp_rw [periodWeight_integral _ hb P hbig hgood]
  change (∑ n ∈ A, ∫ t, R n t ∂freqMeasure b)/(Q:ℂ) = _
  rw [← integral_finsetSum A (fun n _ => pairProduct_integrable b n P),
    ← integral_div]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [hsum,Finset.prod_div_distrib,mul_div_assoc]
  have ht : (Q:ℂ) = ∏ p ∈ P, (p:ℂ) := Nat.cast_prod (R := ℂ) id P
  rw [ht]


/-- The local row if prime p hits shift i. -/
noncomputable def struckFactor {b : ℕ} (t : sieveShifts b → ℝ × ℝ) (p : ℕ)
    (i : sieveShifts b) : ℂ :=
  (1-mellinFactor (Real.log (rCut b i.val)) (t i).1 p) *
  (1-mellinFactor (Real.log (rCut b i.val)) (t i).2 p)

private theorem localColumn_hit {b p r : ℕ} (t : sieveShifts b → ℝ × ℝ)
    (hsep : ∀ i : sieveShifts b, i.val < p) (hr : r < p) :
    localColumn t p r = 1 + ∑ i : sieveShifts b, if r = i.val then struckFactor t p i - 1 else 0 := by
  classical
  have hm (i : sieveShifts b) : (r ≡ i.val [MOD p]) ↔ r = i.val := by
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt (hsep i)]
  unfold localColumn
  simp_rw [hm]
  by_cases he : ∃ i : sieveShifts b, r = i.val
  · obtain ⟨i,hi⟩ := he
    rw [Finset.prod_eq_single i,Finset.sum_eq_single i]
    · simp [hi,struckFactor]
    · intro j _ hji
      exact ite_eq_right (fun h => hji (Subtype.ext (h.symm.trans hi)))
    · simp
    · intro j _ hji
      exact ite_eq_right (fun h => hji (Subtype.ext (h.symm.trans hi)))
    · simp
  · push Not at he
    simp [he]

/-- Taking the prime residue average gives the exact unmarked and marked
Euler factors of Lau (6.6). No large-parameter or Fourier estimate enters. -/
theorem markedColumn_average {b k d p : ℕ} (t : sieveShifts b → ℝ × ℝ) (hp : 0 < p)
    (hsep : ∀ i : sieveShifts b, i.val < p) :
    (∑ r ∈ Finset.range p, markedColumn t k d p r) / (p:ℂ) =
      if p ∣ d then localColumn t p (k%p) / p else
        1 + ∑ i : sieveShifts b, (struckFactor t p i - 1) / p := by
  classical
  by_cases hpd : p ∣ d
  · rw [ite_eq_left hpd,Finset.sum_eq_single (k%p)]
    · simp [markedColumn,Nat.mod_modEq]
    · intro r hr hne
      have hbad : ¬r ≡ k [MOD p] := fun h =>
        hne ((Nat.mod_eq_of_lt (Finset.mem_range.mp hr)).symm.trans h)
      simp [markedColumn,hpd,hbad]
    · simp [Nat.mod_lt k hp]
  · rw [ite_eq_right hpd]
    have hh (r : ℕ) (hr : r ∈ Finset.range p) : markedColumn t k d p r =
        1 + ∑ i : sieveShifts b, if r = i.val then struckFactor t p i - 1 else 0 := by
      rw [markedColumn,ite_eq_right (by tauto),localColumn_hit t hsep (Finset.mem_range.mp hr)]
    rw [Finset.sum_congr rfl hh,Finset.sum_add_distrib,Finset.sum_comm
      (s := Finset.range p) (t := Finset.univ)]
    rw [← Finset.sum_div]
    simp [Finset.mem_range.mpr, hsep, add_div,
      show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne']

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset

/-- Exact factorization at both ordinary and marked primes. The marked
multipliers in V are one at every unmarked prime. -/
theorem factored_euler_kernel {P I : Type*} [Fintype P] [Fintype I]
    (marked : P → Bool) (a V : P → I → ℂ)
    (ha : ∀ p i, 1 - a p i ≠ 0) (hV : ∀ p, marked p = false → ∀ i, V p i = 1) :
    (∏ p, if marked p then ∏ i, V p i else 1 - ∑ i, a p i) =
      (∏ i, ∏ p, (1-a p i)*V p i) * ∏ p, ∑ s : Finset I,
        interactionCoeff (marked p) s.card * ∏ i ∈ s, a p i/(1-a p i) := by
  classical
  let h (p : P) (i : I) := a p i / (1-a p i)
  have hid p i : 1+h p i = (1-a p i)⁻¹ := by
    dsimp [h]; field_simp [ha p i]; ring
  have hm p : (∏ i, (1-a p i)) * (∏ i, (1+h p i)) = 1 := by
    simp only [hid, ← prod_mul_distrib, mul_inv_cancel₀ (ha _ _), prod_const_one]
  rw [prod_comm (f := fun i p => (1-a p i)*V p i), ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  cases hp : marked p with
  | false =>
    have he := ordinary_factor_expansion univ (a p) (h p) (fun i _ => by
      rw [hid]; rfl)
    simp only [powerset_univ] at he
    simp only [Bool.false_eq_true, ite_false, interactionCoeff, hV p hp, mul_one]
    change _ = (∏ i, (1-a p i)) * ∑ s : Finset I, (1-(s.card:ℂ)) * ∏ i ∈ s, h p i
    rw [← he, ← mul_assoc, mul_comm (∏ i, (1-a p i)), mul_assoc, hm, mul_one]
  | true =>
    simp only [ite_true, interactionCoeff, one_mul, prod_mul_distrib]
    change _ = _ * ∑ s : Finset I, ∏ i ∈ s, h p i
    have he : (∑ s : Finset I, ∏ i ∈ s, h p i) = ∏ i, (1+h p i) := by
      simpa using (prod_one_add (f := h p) univ).symm
    rw [he, mul_comm (∏ i, (1-a p i)), mul_assoc, hm, mul_one]

/-- Pointwise bound on each normalized prime interaction. -/
theorem interaction_norm_le {p : ℝ} {a : ℂ} (hp : 12 ≤ p) (ha : ‖a‖ ≤ 3/p) :
    1-a ≠ 0 ∧ ‖a/(1-a)‖ ≤ 4/p := by
  have hpos : 0 < p := by linarith
  have h3 : 3/p ≤ 1/4 := (div_le_iff₀ hpos).mpr (by linarith)
  have hnorm := norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hnorm
  have hden : 3/4 ≤ ‖1-a‖ := by linarith
  have hd : 0 < ‖1-a‖ := by linarith
  refine ⟨norm_pos_iff.mp hd, ?_⟩
  rw [norm_div, div_le_iff₀ hd]
  apply ha.trans
  calc
    (3:ℝ)/p = 4/p*(3/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

end Erdos413.Lau.Repair

namespace Erdos413.Lau

open Filter Finset

/-- Repair of (B). A complete-period estimate for a set of marked primes
gives the precise sparse-exponent statement used by the moment proof. -/
theorem wide_of_complete_bound {C : ℝ} (hC : 1 ≤ C)
    (H : ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ wCut b < (p:ℝ)) →
        ((P.prod id : ℕ):ℝ) ≤ (scale b:ℝ)^(1/10:ℝ) →
        ((P.prod id : ℕ):ℝ) * forcedCompleteMean b k (P.prod id) ≤
          C^P.card * completeMean b) : WideSquarefree := by
  classical
  refine ⟨3*C, by linarith, ?_⟩
  filter_upwards [H,normalization_input,eventually_wCut_le_rCut,eventually_ge_atTop 2]
    with b h hm hw hb k hk hkb I _ p a horder hband
  let s := univ.filter fun i => a i ≠ 0
  let P := s.map p
  let d := P.prod id
  have hpa i : (p i).Prime ∧ wCut b < (p i:ℝ) ∧ (p i:ℝ) ≤ tCut 128 b k := by
    rcases hband i with h | h
    · obtain ⟨hu,hp⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hu
      exact ⟨hp,(hw k (by omega)).trans_lt ((Nat.floor_lt' hp.ne_zero).mp hl),
        (Nat.le_floor_iff' hp.ne_zero).mp hr⟩
    · exact h
  have hP q (hq : q ∈ P) : Nat.Prime q ∧ wCut b < (q:ℝ) := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hq
    exact ⟨(hpa i).1,(hpa i).2.1⟩
  have hd : 0 < d := Finset.prod_pos fun q hq => (hP q hq).1.pos
  have hcard : P.card ≤ ∑ i, a i := by
    simp only [P,card_map]
    calc
      _ = ∑ i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, a i := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hprod : (∏ i, if a i = 0 then (1:ℝ) else (p i:ℝ)⁻¹) = (d:ℝ)⁻¹ := by
    simp [d,P,s,prod_map,Nat.cast_prod,prod_ite,prod_inv_distrib]
  have hdiv (n : ℕ) (he : ∀ i, a i ≠ 0 → p i ∣ n-k) : d ∣ n-k := by
    by_cases hz : n-k=0
    · simp [hz]
    change (P.prod id) ∣ n-k
    have ht := (primeMod_dvd_iff (fun q hq => (hP q hq).1) (fun _ => 1) hz).mpr
      (fun q hq => by
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hq
        have hdv := he i (mem_filter.mp hi).2
        exact ((hpa i).1.pow_dvd_iff_le_factorization hz).mp (by simpa using hdv))
    simpa [primeMod] using ht
  rw [hprod]
  have hp0 : 0 < total b := (Real.rpow_pos_of_pos
    (by unfold scale; positivity : (0:ℝ) < scale b) (7/20)).trans_le hm
  have hev : FourthTail.event (support b) (weight b) (fun n => ∀ i, a i ≠ 0 → p i ∣ n-k) ≤
      FourthTail.event (support b) (weight b) (fun n => d ∣ n-k) := by
    unfold FourthTail.event
    refine sum_le_sum fun n hn => ?_
    split_ifs with hh hj hj <;> simp_all [weight_nonneg]
  by_cases hzero : P=∅
  · have hd1 : d=1 := by simp [d,hzero]
    have htotal : FourthTail.event (support b) (weight b) (fun n => 1 ∣ n-k) = 1 := by
      simpa [FourthTail.event] using weights_sum hp0
    rw [hd1, htotal] at hev
    rw [hd1]
    simpa using hev.trans (one_le_pow₀ (by linarith : 1 ≤ 3*C))
  have hpow : (tCut 128 b k)^(10*Nat.log 2 k) ≤ (b:ℝ)^2 := by
    have hkpos : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
    have hbl := Real.log_natCast_nonneg b
    apply (Real.log_le_log_iff (pow_pos (Real.exp_pos _) _) (by positivity)).mp
    simp only [Real.log_pow, Real.log_exp, scale, Nat.cast_pow]
    norm_num
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (ten_log_scale hk) hbl
    push_cast at hmul
    nlinarith [mul_nonneg hkpos.le hbl]
  have hlevel : (d:ℝ) ≤ (scale b:ℝ)^(1/10:ℝ) := calc
    _ = ∏ q ∈ P, (q:ℝ) := by simp [d]
    _ ≤ (tCut 128 b k)^P.card := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun q _ => Nat.cast_nonneg q) fun q hq => ?_
      obtain ⟨i,_,rfl⟩ := mem_map.mp hq
      exact (hpa i).2.2
    _ ≤ _ := by
      have ht : 1 ≤ tCut 128 b k := Real.one_le_exp (by
        exact div_nonneg (Real.log_natCast_nonneg _) (by positivity))
      have H := (pow_le_pow_right₀ ht (hcard.trans horder)).trans hpow
      apply H.trans
      simp only [scale, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ b)]
      norm_num
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by decide)
  have hWd : (fourthMod b).Coprime d := by
    unfold fourthMod primeMod
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_left
    have hq' := Nat.mem_primesBelow.mp (show q ∈ (⌊wCut b⌋₊+1).primesBelow from hq)
    have hqw := (Nat.cast_le.mpr (by omega : q ≤ ⌊wCut b⌋₊) : (q:ℝ) ≤ _) |>.trans
      (Nat.floor_le (mul_nonneg (by norm_num : 0 ≤ (3/20:ℝ)) (Real.log_natCast_nonneg _)))
    exact Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hq'.2 (hP r hr).1).mpr (fun e => (hP r hr).2.not_ge (e ▸ hqw))
  apply hev.trans
  apply (probability_of_forcedMean hb hkb hd hWd (one_le_pow₀ hC)
    hlevel hm (h k hk hkb P hP hlevel)).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (3:ℝ)^P.card * C^P.card := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
        (show 1 ≤ P.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hzero))
    _ = (3*C)^P.card := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hcard

end Erdos413.Lau

namespace Erdos413.Lau.Repair

open MeasureTheory Filter Complex
open scoped SchwartzMap

/-- The product of the two prescribed Fourier weights. -/
noncomputable def spectrumPair (b : 𝓢(ℝ,ℂ)) (p : ℝ × ℝ) := b p.1 * b p.2

/-- The full single-shift sieve integrand, scaled so the target mass is c₀. -/
noncomputable def weightedSingleProduct (b : 𝓢(ℝ,ℂ)) (L : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℂ :=
  normalizedSingleProduct L i p * spectrumPair b p

private lemma envelope_integrable (b : 𝓢(ℝ,ℂ)) :
    Integrable (fun p : ℝ×ℝ => (1+max |p.1| |p.2|)^25*‖spectrumPair b p‖)
        (volume.prod volume) := by
  let h (x : ℝ) := (1+|x|)^25 * ‖b x‖
  have ih : Integrable h := by
    have H := (b.integrable.norm.add (b.integrable_pow_mul volume 25)).const_mul (2^25:ℝ)
    refine H.mono' (by dsimp [h]; fun_prop) (Eventually.of_forall fun x => ?_)
    have hs : (1+|x|)^25 ≤ 2^25*(1+|x|^25) := by
      rcases le_total |x| 1 with hx|hx
      · calc
          _ ≤ (2:ℝ)^25 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by norm_num) (by linarith [pow_nonneg (abs_nonneg x) 25])
      · calc
          _ ≤ (2*|x|)^25 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2^25*|x|^25 := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    have hh := mul_le_mul_of_nonneg_right hs (norm_nonneg (b x))
    simpa [h, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+|x| by positivity), mul_add, add_mul, mul_assoc] using hh
  apply (ih.mul_prod ih).mono' (by dsimp [spectrumPair]; fun_prop)
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  have hmax : 1+max |x| |y| ≤ (1+|x|)*(1+|y|) := by
    rcases le_total |x| |y| with hy|hx
    · rw [max_eq_right hy]; nlinarith [abs_nonneg x,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    · rw [max_eq_left hx]; nlinarith [abs_nonneg y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax 25)
    (mul_nonneg (norm_nonneg (b x)) (norm_nonneg (b y)))
  simp only [h, spectrumPair, norm_mul, Real.norm_of_nonneg (show 0 ≤
    (1+max |x| |y|)^25*(‖b x‖*‖b y‖) by positivity), mul_pow] at *
  linarith only [hh]

private lemma measurable_normalizedSingle (L : ℝ) (i : ℕ) : Measurable (normalizedSingleProduct L i) := by
  have ht (q : Nat.Primes) : Measurable (fun x : ℝ×ℝ => scaledSingleFactor ⌊(3/20:ℝ)*L⌋₊ q
      (lauFrequency L i x.1) (lauFrequency L i x.2)) := by
    have hq : (q:ℂ)≠0 := by exact_mod_cast q.property.ne_zero
    unfold scaledSingleFactor
    split_ifs
    · exact measurable_const
    · unfold primePhase lauFrequency
      simp only [Complex.cpow_def_of_ne_zero hq]
      fun_prop
  exact measurable_const.mul (Measurable.tprod ht)

/-- For every fixed Schwartz spectrum the full single-coordinate L¹ error is
O(L^(-0.69)+L^(-1)), uniformly in the shift. The constant is an integral of a
fixed 25th moment of the spectrum. -/
theorem weighted_single_shift_L1 (b : 𝓢(ℝ,ℂ)) :
    ∃ D ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ L^(1/1000:ℝ) →
      let G := weightedSingleProduct b L i
      let K := energyKernel (fun t => laplaceExponent t * b t)
      Integrable G (volume.prod volume) ∧
        (∫ p, ‖G p - K p‖ ∂volume.prod volume) ≤ D*(L^(-(69/100):ℝ)+9/L) := by
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let M (p : ℝ×ℝ) := (1+max |p.1| |p.2|)^25*‖spectrumPair b p‖
  let K := energyKernel (fun t => laplaceExponent t * b t)
  let H := energyKernel laplaceExponent
  let B := spectrumPair b
  have heq (p : ℝ×ℝ) : K p = H p*B p := by dsimp [K,H,B,energyKernel,spectrumPair]; ring
  have hM : Integrable M μ := envelope_integrable b
  have hK (p : ℝ×ℝ) : ‖H p‖ ≤ (1+max |p.1| |p.2|)^25 := by
    let R := max |p.1| |p.2|
    have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
    have hk (t : ℝ) : ‖laplaceExponent t‖ ≤ 1+|t| := by
      simpa [laplaceExponent,norm_mul] using norm_add_le (1:ℂ) (Complex.I*(t:ℂ))
    have he : (laplaceExponent p.1 + laplaceExponent p.2).re = 2 := by simp [laplaceExponent,Complex.mul_re]; norm_num
    have hd : 1 ≤ ‖laplaceExponent p.1+laplaceExponent p.2‖ := by
      linarith [Complex.re_le_norm (laplaceExponent p.1+laplaceExponent p.2)]
    calc
      _ ≤ ‖laplaceExponent p.1‖*‖laplaceExponent p.2‖ := by
        dsimp only [H,energyKernel]; rw [norm_div,norm_mul]; exact div_le_self (by positivity) hd
      _ ≤ (1+R)^2 := by
        rw [pow_two]
        exact mul_le_mul ((hk _).trans (by dsimp [R]; gcongr; exact le_max_left _ _))
          ((hk _).trans (by dsimp [R]; gcongr; exact le_max_right _ _)) (norm_nonneg _) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hKi : Integrable K μ := hM.mono' (by change AEStronglyMeasurable (fun p : ℝ×ℝ => _ * _ / _) μ; apply Measurable.aestronglyMeasurable; unfold laplaceExponent; fun_prop)
    (.of_forall fun p => by rw [heq,norm_mul]; exact mul_le_mul_of_nonneg_right (hK p) (norm_nonneg _))
  refine ⟨∫ p, M p ∂μ, integral_nonneg (fun p => by dsimp [M]; positivity), ?_⟩
  filter_upwards [global_lau_kernel_error,eventually_ge_atTop (20:ℝ)] with L hL hL' i hi hiK
  let G := weightedSingleProduct b L i
  let ε := L^(-(69/100):ℝ)
  have he0 : 0 ≤ ε := Real.rpow_nonneg (by linarith) _
  have hB (p : ℝ×ℝ) : ‖G p-K p‖ ≤ (ε+9/L)*M p := by
    rw [heq, show G p = normalizedSingleProduct L i p * B p from rfl, ← sub_mul, norm_mul]
    have hd := hL i hi hiK p
    change ‖normalizedSingleProduct L i p - H p‖ ≤ ε*‖H p‖+9/L*(1+max |p.1| |p.2|)^25 at hd
    calc
      _ ≤ (ε*((1+max |p.1| |p.2|)^25)+9/L*(1+max |p.1| |p.2|)^25)*‖B p‖ := by
        gcongr
        exact hd.trans (add_le_add (mul_le_mul_of_nonneg_left (hK p) he0) le_rfl)
      _ = _ := by dsimp [M,B]; ring
  have hGi : AEStronglyMeasurable G μ := (measurable_normalizedSingle L i).aestronglyMeasurable.mul
    (show AEStronglyMeasurable B μ by change AEStronglyMeasurable (fun p : ℝ×ℝ => b p.1*b p.2) μ; fun_prop)
  have hdiff : Integrable (fun p => G p-K p) μ :=
    (hM.const_mul (ε+9/L)).mono' (hGi.sub hKi.aestronglyMeasurable) (.of_forall hB)
  refine ⟨?_, ?_⟩
  · have hint := hdiff.add hKi
    simpa only [Pi.add_def,sub_add_cancel] using hint
  · calc
      _ ≤ ∫ p, (ε+9/L)*M p ∂μ := integral_mono hdiff.norm (hM.const_mul _) hB
      _ = _ := by rw [integral_const_mul,mul_comm]
end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Complex Filter
open scoped Topology SchwartzMap

/-- A finite prime truncation of the single-shift product, scaled by log R. -/
noncomputable def finiteWeightedSingle (b : 𝓢(ℝ,ℂ)) (L : ℝ) (i : ℕ)
    (T : Finset Nat.Primes) (p : ℝ×ℝ) : ℂ :=
  ((L/(100*(i:ℝ)^50):ℝ):ℂ)*(∏ q ∈ T, scaledSingleFactor ⌊(3/20:ℝ)*L⌋₊ q
    (lauFrequency L i p.1) (lauFrequency L i p.2))*spectrumPair b p

private lemma marked_integrable_amplitude (b : 𝓢(ℝ,ℂ)) (ℓ : ℝ) (vs : List ℝ)
    (hvs : ∀ v ∈ vs, 0 ≤ v) : Integrable (fun x => (ℓ:ℂ)*spectrumPair b x*markedMultiplier vs x)
      (volume.prod volume) := by
  have hb : Integrable (spectrumPair b) (volume.prod volume) := b.integrable.mul_prod b.integrable
  have h := hb.const_mul (ℓ:ℂ)
  have hV := markedMultiplier_properties vs hvs
  exact (h.norm.mul_const (4^vs.length:ℝ)).mono'
    (h.aestronglyMeasurable.mul hV.1.aestronglyMeasurable) (.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hV.2 p) (norm_nonneg _))

theorem finiteWeightedSingle_marked_limit (b : 𝓢(ℝ,ℂ)) (L : ℝ) (i : ℕ)
    (hL : 0<L) (hi : 1 ≤ i) (vs : List ℝ) (hvs : ∀ v ∈ vs, 0 ≤ v) :
    let Q := fun T p => finiteWeightedSingle b L i T p * markedMultiplier vs p
    let G := fun p => weightedSingleProduct b L i p * markedMultiplier vs p
    let μ := volume.prod (volume : Measure ℝ)
    Tendsto (fun T => ∫ p, Q T p ∂μ) atTop (𝓝 (∫ p, G p ∂μ)) ∧
      Tendsto (fun T => ∫ p, ‖Q T p‖ ∂μ) atTop (𝓝 (∫ p, ‖G p‖ ∂μ)) := by
  let ℓ := L/(100*(i:ℝ)^50)
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hr (t : ℝ) : 1/ℓ ≤ (lauFrequency L i t).re := by
    rw [lauFrequency,Complex.div_ofReal_re]
    simp [Complex.mul_re,ℓ]
  have hc (f : ℝ×ℝ → ℝ) (hf : Measurable f) : Measurable (fun p => lauFrequency L i (f p)) := by
    unfold lauFrequency; fun_prop
  have H := single_shift_integral_convergence (μ := volume.prod volume) ⌊(3/20:ℝ)*L⌋₊ (1/ℓ)
    (by positivity) (fun p : ℝ×ℝ => lauFrequency L i p.1) (fun p : ℝ×ℝ => lauFrequency L i p.2)
    (hc _ measurable_fst) (hc _ measurable_snd) (fun p => hr _) (fun p => hr _) _
    (marked_integrable_amplitude b ℓ vs hvs)
  simpa only [finiteWeightedSingle, weightedSingleProduct, normalizedSingleProduct, ℓ,
    mul_assoc, mul_comm, mul_left_comm] using H

/-- Ordinary and marked bounds for finite Euler products of one shift. The
threshold for the prime truncation may depend on the finitely many marked primes.
The constants D and J and the threshold for L are independent of all shifts. -/
theorem finite_lau_single_shift_bounds (b : 𝓢(ℝ,ℂ)) (g : ℝ → ℝ) (hg : MemLp g 2 volume)
    (hamp : Integrable (fun t => laplaceExponent t * b t))
    (hrep : ∀ u : ℝ, (∫ t : ℝ, (laplaceExponent t*b t)*Complex.exp (-laplaceExponent t*u)) = g u) :
    ∃ D ≥ (0:ℝ), ∃ J ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, 1 ≤ i →
      (i:ℝ) ≤ L^(1/1000:ℝ) → ∀ l : List ℝ, (∀ v ∈ l, 0 ≤ v) →
      let μ := volume.prod (volume : Measure ℝ)
      let c₀ := ∫ u in Set.Ioi 0, (g u)^2
      let E := D*(L^(-(69/100):ℝ)+9/L)+1/L
      ∀ᶠ T : Finset Nat.Primes in atTop,
        ‖(∫ p, finiteWeightedSingle b L i T p ∂μ) - (c₀:ℂ)‖ ≤ E ∧
        ‖∫ p, finiteWeightedSingle b L i T p * markedMultiplier l p ∂μ‖ ≤ 4^l.length*(c₀+E) ∧
        (∫ p, ‖finiteWeightedSingle b L i T p * markedMultiplier l p‖ ∂μ) ≤ 4^l.length*(J+E) := by
  obtain ⟨D,hD,h⟩ := weighted_single_shift_L1 b
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let a := fun t => laplaceExponent t*b t
  let K := energyKernel a
  let J := ∫ p, ‖K p‖ ∂μ
  let c := ∫ u in Set.Ioi 0, (g u)^2
  have hc : Continuous a := by dsimp [a,laplaceExponent]; fun_prop
  refine ⟨D,hD,J,integral_nonneg (fun _ => norm_nonneg _),?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with L hL hL0 i hi hiK l hl
  let F := finiteWeightedSingle b L i
  let G := weightedSingleProduct b L i
  let V := markedMultiplier l
  let E := D*(L^(-(69/100):ℝ)+9/L)
  obtain ⟨hG,herr⟩ := hL i hi hiK
  obtain ⟨h₀,h₁,h₂⟩ := one_shift_integral_bounds a g G hc hamp hg hrep hG l hl
  let hlim := finiteWeightedSingle_marked_limit b L i hL0 hi l hl
  have hzero := (finiteWeightedSingle_marked_limit b L i hL0 hi [] (by simp)).1
  simp only [markedMultiplier, markedAmplitude, mul_one] at hzero
  have h0' : ‖(∫ p, G p ∂μ)-(c:ℂ)‖ < E+1/L :=
    lt_of_le_of_lt (h₀.trans herr) (lt_add_of_pos_right _ (by positivity))
  have h2' : ‖∫ p, G p * V p ∂μ‖ < 4^l.length*(c+(E+1/L)) := by
    refine lt_of_le_of_lt (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right herr _) (by positivity))) ?_
    gcongr
    linarith [one_div_pos.mpr hL0]
  have hV := markedMultiplier_properties l hl
  have hN : (∫ p, ‖G p*V p‖ ∂μ) ≤ (4:ℝ)^l.length * ∫ p, ‖G p‖ ∂μ := by
    have hmaj := hG.norm.const_mul (4^l.length : ℝ)
    have hp (p : ℝ×ℝ) : ‖G p*V p‖ ≤ (4:ℝ)^l.length * ‖G p‖ := by
      rw [norm_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (hV.2 p) (norm_nonneg _)
    have hi' := hmaj.mono' (hG.aestronglyMeasurable.mul hV.1.aestronglyMeasurable) (.of_forall hp)
    exact (integral_mono hi'.norm hmaj hp).trans_eq (integral_const_mul _ _)
  have h1' : (∫ p, ‖G p*V p‖ ∂μ) < 4^l.length*(J+(E+1/L)) := by
    refine lt_of_le_of_lt (hN.trans (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right herr _)) (by positivity))) ?_
    gcongr
    linarith [one_div_pos.mpr hL0]
  exact ((hzero.sub_const (c:ℂ)).norm.eventually_le_const h0').and
    ((hlim.1.norm.eventually_le_const h2').and (hlim.2.eventually_le_const h1'))

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter MeasureTheory Complex
open scoped Topology

/-- The accumulated scalar error remains small against the growing shift count. -/
theorem eventually_shift_precision (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, D*(L^(-(69/100):ℝ)+9/L)+1/L ≤
      1/(100*(1+L^(1/1000:ℝ))^2) := by
  have htop := tendsto_rpow_atTop (by norm_num : 0<(1/100:ℝ))
  filter_upwards [htop.eventually_ge_atTop (400*(10*D+1)), eventually_ge_atTop (1:ℝ)] with L hY hL
  let Y := L^(1/100:ℝ)
  change 400*(10*D+1) ≤ Y at hY
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hy : 1 ≤ Y := Real.one_le_rpow hL (by norm_num)
  have hy0 : 0 < Y := zero_lt_one.trans_le hy
  have he (n : ℕ) : Y^n=L^((1/100:ℝ)*(n:ℝ)) := (Real.rpow_mul_natCast hpos.le _ n).symm
  have h100 : L = Y^100 := by rw [he]; norm_num
  have h69 : L^(-(69/100):ℝ) = 1/Y^69 := by rw [Real.rpow_neg hpos.le,one_div,he]; norm_num
  have hk : L^(1/1000:ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hc : 400*(10*D+1) ≤ Y^67 := hY.trans (by simpa using pow_le_pow_right₀ hy (show 1≤67 by decide))
  have hd : 1/(Y^100) ≤ 1/Y^69 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy (by decide))
  have hA : D*(L^(-(69/100):ℝ)+9/L)+1/L ≤ (10*D+1)/Y^69 := by
    rw [h69,h100]
    have h9 : 9/Y^100 ≤ 9/Y^69 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hy (by decide))
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h9) hD) hd).trans_eq (by ring)
  apply hA.trans
  have h1 : 0 < 100*(1+L^(1/1000:ℝ))^2 := by positivity
  apply (div_le_div_iff₀ (by positivity) h1).mpr
  calc
    _ ≤ (10*D+1)*(100*(2*Y)^2) := by gcongr; linarith
    _ = (400*(10*D+1))*Y^2 := by ring
    _ ≤ Y^67*Y^2 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- The actual cutoff, finite prime truncations, and arbitrary lists of prescribed
prime translations. Both unmarked comparisons and the marked upper bounds hold
for all sufficiently large truncations. -/
theorem cutoff_finite_single_bounds :
    ∃ B ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ L^(1/1000:ℝ) →
      ∀ l : List ℝ, (∀ v ∈ l, 0 ≤ v) →
      let μ := volume.prod (volume : Measure ℝ)
      let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
      let δ := 1/(100*(1+L^(1/1000:ℝ))^2)
      ∀ᶠ T : Finset Nat.Primes in atTop,
        ‖(∫ p, finiteWeightedSingle angularSpectrum L i T p ∂μ) - (c:ℂ)‖ ≤ δ ∧
        ‖∫ p, finiteWeightedSingle angularSpectrum L i T p * markedMultiplier l p ∂μ‖ ≤
          4^l.length*(c+δ) ∧
        (∫ p, ‖finiteWeightedSingle angularSpectrum L i T p * markedMultiplier l p‖ ∂μ) ≤
          4^l.length*B := by
  obtain ⟨D,hD,J,hJ,h⟩ := finite_lau_single_shift_bounds angularSpectrum (fun u => -deriv cutoff u)
    cutoffDerivative_memLp.neg cutoffAmplitude_integrable cutoffAmplitude_rep
  refine ⟨1+J, by linarith, ?_⟩
  filter_upwards [h,eventually_shift_precision D hD,eventually_ge_atTop (1:ℝ)] with L hL hδ hL1 i hi hiK l hl
  filter_upwards [hL i hi hiK l hl] with T hT
  simp only [Even.neg_pow (by decide : Even 2)] at hT
  refine ⟨hT.1.trans hδ, hT.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add_right hδ _) (by positivity)), ?_⟩
  have hpow : 0 ≤ L^(1/1000:ℝ) := Real.rpow_nonneg (by linarith) _
  have hq : 1/(100*(1+L^(1/1000:ℝ))^2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (L^(1/1000:ℝ))]
  exact hT.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Set Complex FourierTransform
open scoped Interval

private noncomputable def contourDen (z : ℂ) := 1 - 4*z^2
private noncomputable def contourBump (t : ℝ) (z : ℂ) :=
  cexp (-(contourDen z)⁻¹ + I*t*z)

private lemma contourDen_re (z : ℂ) : (contourDen z).re = 1 - 4*z.re^2 + 4*z.im^2 := by
  simp [contourDen,pow_two,Complex.mul_re,Complex.mul_im]; ring

private lemma contourDen_im (z : ℂ) : (contourDen z).im = -8*z.re*z.im := by
  simp [contourDen,pow_two,Complex.mul_re,Complex.mul_im]; ring

private lemma contourBump_norm (t : ℝ) (z : ℂ) :
    ‖contourBump t z‖ = Real.exp (-(contourDen z).re / normSq (contourDen z) - t*z.im) := by
  simp [contourBump,Complex.norm_exp,Complex.inv_re,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]; ring_nf

private lemma contourDen_re_pos {x y d : ℝ} (hd : 0 < d) (hx : x ∈ Icc (d-1/2) (1/2-d)) :
    0 < (contourDen ⟨x,y⟩).re := by
  rw [contourDen_re]
  change 0 < 1-4*x^2+4*y^2
  nlinarith [mul_pos (show 0<x+1/2 by linarith [hx.1]) (show 0<1/2-x by linarith [hx.2]),sq_nonneg y]

private lemma contour_top {t d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc (d-1/2) (1/2-d)) :
    ‖contourBump t ⟨x,d⟩‖ ≤ Real.exp (-t*d) := by
  rw [contourBump_norm]
  apply Real.exp_le_exp.mpr
  have h := div_nonneg (contourDen_re_pos (y:=d) hd hx).le (normSq_nonneg (contourDen ⟨x,d⟩))
  rw [neg_div]
  dsimp
  linarith [h]

private lemma contour_side {t d x y : ℝ} (ht : 0 ≤ t) (hd : 0<d) (hd' : d≤1/4)
    (hx : x = d-1/2 ∨ x = 1/2-d) (hy : y ∈ Icc 0 d) :
    ‖contourBump t ⟨x,y⟩‖ ≤ Real.exp (-1/(16*d)) := by
  let z : ℂ := ⟨x,y⟩
  let q := contourDen z
  have hs : x^2 = (1/2-d)^2 := by
    rcases hx with hi|hi
    · rw [hi]; ring
    · rw [hi]
  have hl : 3*d ≤ q.re := by
    change _ ≤ (contourDen z).re
    rw [contourDen_re]
    change _ ≤ 1-4*x^2+4*y^2
    rw [hs]; nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd'),sq_nonneg y]
  have hu : q.re ≤ 4*d := by
    change (contourDen z).re ≤ _
    rw [contourDen_re]
    change 1-4*x^2+4*y^2 ≤ _
    rw [hs]; nlinarith [pow_le_pow_left₀ hy.1 hy.2 2]
  have hab : |x|≤1/2 := abs_le.mpr (by rcases hx with hi|hi <;> constructor <;> linarith)
  have hi : |q.im| ≤ 4*d := by
    change |(contourDen z).im| ≤ _
    rw [contourDen_im]
    change |(-8)*x*y| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg hy.1]
    norm_num
    nlinarith [mul_le_mul hab hy.2 hy.1 (by norm_num : (0:ℝ)≤1/2)]
  have hN : normSq q ≤ 32*d^2 := by
    rw [Complex.normSq_apply]
    nlinarith [pow_le_pow_left₀ (by linarith : 0≤q.re) hu 2,
      pow_le_pow_left₀ (abs_nonneg q.im) hi 2, sq_abs q.im]
  have hq : q ≠ 0 := by intro h; rw [h] at hl; simp at hl; linarith
  have hdiv : (1/(16*d)) ≤ q.re / normSq q := by
    apply (div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr hq)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0≤16*d by positivity)]
  rw [contourBump_norm]
  apply Real.exp_le_exp.mpr
  change -q.re / normSq q - t*y ≤ -1/(16*d)
  rw [neg_div,neg_div]
  linarith [mul_nonneg ht hy.1]

/-- The ordinary angular transform of the undilated real bump (without a scalar normalization). -/
noncomputable def bumpOscillation (t x : ℝ) : ℂ := (bump x : ℂ) * cexp (I*t*x)

private lemma contour_bottom {t x : ℝ} (hx : |x| < 1/2) :
    contourBump t (x:ℂ) = bumpOscillation t x := by
  unfold contourBump bumpOscillation contourDen
  rw [Complex.exp_add,bump,ite_eq_left hx,Complex.ofReal_exp]
  push_cast
  simp only [neg_div, one_div]

private lemma oscillation_edge {t d x : ℝ} (hd : 0<d) (hd' : d≤1/4) (hx : 1/2-d ≤ |x|) :
    ‖bumpOscillation t x‖ ≤ Real.exp (-1/(16*d)) := by
  unfold bumpOscillation
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,one_mul,Real.exp_zero,mul_one]
  by_cases h : |x| < 1/2
  · rw [bump,ite_eq_left h,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hl : 0<1-4*x^2 := by
      have hh := abs_lt.mp h
      nlinarith [mul_pos (show 0<x+1/2 by linarith [hh.1]) (show 0<1/2-x by linarith [hh.2])]
    have hu : 1-4*x^2 ≤ 16*d := by
      nlinarith [pow_le_pow_left₀ (by linarith : 0≤1/2-d) hx 2,sq_abs x,sq_nonneg d]
    simp only [neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le hl hu)
  · rw [bump,ite_eq_right h,Complex.ofReal_zero,norm_zero]
    positivity

private lemma real_add_I (x y : ℝ) : ((x:ℂ)+(y:ℂ)*I) = ⟨x,y⟩ := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private lemma bump_transform_rect {t d : ℝ} (ht : 0≤t) (hd : 0<d) (hd' : d≤1/4) :
    ‖∫ x : ℝ, bumpOscillation t x‖ ≤ Real.exp (-t*d) + (4*d)*Real.exp (-1/(16*d)) := by
  let a := d-1/2
  let b := 1/2-d
  let F := contourBump t
  let phi := bumpOscillation t
  let A := Real.exp (-1/(16*d))
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hp : Continuous phi := by
    dsimp [phi,bumpOscillation]; exact (Complex.continuous_ofReal.comp smooth_bump.continuous).mul (by fun_prop)
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,0⟩ ⟨b,d⟩ (by
    intro z hz
    have hzre : z.re ∈ Icc a b := by
      have h0 : z.re ∈ uIcc a b := hz.1
      rwa [uIcc_of_le hab] at h0
    have hn : contourDen z ≠ 0 := by
      have hh : 0 < (contourDen z).re := contourDen_re_pos (y:=z.im) hd hzre
      intro h; simp [h] at hh
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun w => cexp (-(1-4*w^2)⁻¹ + I*t*w)) z
    fun_prop (disch := exact hn))
  change (∫ x : ℝ in a..b, F (x+(0:ℝ)*I)) - (∫ x : ℝ in a..b, F (x+d*I)) +
    I • (∫ y : ℝ in (0:ℝ)..d,F (b+y*I)) - I • (∫ y : ℝ in (0:ℝ)..d,F (a+y*I))=0 at rect
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at rect
  have mid : (∫ x in a..b, phi x) = (∫ x in a..b, F x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (contour_bottom (abs_lt.mpr (by dsimp [a,b] at hx; constructor <;> linarith [hx.1,hx.2]))).symm
  have top : ‖∫ x in a..b,F ((x:ℂ)+d*I)‖ ≤ Real.exp (-t*d) := by
    have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=Real.exp (-t*d)) (f:=fun x => F ((x:ℂ)+d*I)) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      rw [real_add_I]
      exact contour_top hd ⟨hx.1.le,hx.2⟩)
    refine bound.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    dsimp [a,b]
    nlinarith [mul_nonneg (Real.exp_pos (-t*d)).le hd.le]
  have vert (x : ℝ) (hx : x=a ∨ x=b) : ‖∫ y in (0:ℝ)..d, F ((x:ℂ)+y*I)‖ ≤ A*d := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) ?_).trans_eq ?_
    · intro y hy
      rw [uIoc_of_le hd.le] at hy
      rw [real_add_I]
      exact contour_side ht hd hd' hx ⟨hy.1.le,hy.2⟩
    · rw [sub_zero,abs_of_pos hd]
  have middle : ‖∫ x in a..b,phi x‖ ≤ Real.exp (-t*d)+2*A*d := by
    rw [mid]
    have E : (∫ x in a..b,F x) = (∫ x in a..b,F ((x:ℂ)+d*I)) -
      I • (∫ y in (0:ℝ)..d,F ((b:ℂ)+y*I)) + I • (∫ y in (0:ℝ)..d,F ((a:ℂ)+y*I)) := by
      linear_combination rect
    rw [E]
    refine (norm_add_le _ _).trans ?_
    have v₁ := vert a (Or.inl rfl)
    have v₂ := vert b (Or.inr rfl)
    have hn := norm_sub_le (∫ x in a..b,F ((x:ℂ)+d*I)) (I • (∫ y in (0:ℝ)..d,F ((b:ℂ)+y*I)))
    simp only [norm_smul,Complex.norm_I,one_mul] at hn ⊢
    linarith
  have left : ‖∫ x in (-(1/2:ℝ))..a,phi x‖ ≤ A*d := by
    have ord : -(1/2:ℝ) ≤ a := by dsimp [a]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) ?_).trans_eq ?_
    · intro x hx; rw [uIoc_of_le ord] at hx
      exact oscillation_edge hd hd' (by dsimp [a] at hx; linarith [neg_le_abs x,hx.2])
    · rw [abs_of_nonneg (sub_nonneg.mpr ord)]; dsimp [a]; ring
  have right : ‖∫ x in b..(1/2:ℝ),phi x‖ ≤ A*d := by
    have ord : b ≤ (1/2:ℝ) := by dsimp [b]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) ?_).trans_eq ?_
    · intro x hx; rw [uIoc_of_le ord] at hx
      exact oscillation_edge hd hd' (hx.1.le.trans (le_abs_self x))
    · rw [abs_of_nonneg (sub_nonneg.mpr ord)]; dsimp [b]; ring
  have whole : (∫ x, phi x) = ∫ x in (-(1/2:ℝ))..(1/2), phi x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : ¬ |x|<1/2 := fun h => hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    simp only [phi,bumpOscillation,bump,ite_eq_right hn,Complex.ofReal_zero,zero_mul]
  change ‖∫ x, phi x‖ ≤ _
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable (μ:=volume) (-(1/2)) a) (hp.intervalIntegrable a (1/2))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable (μ:=volume) a b) (hp.intervalIntegrable b (1/2))
  rw [whole,← e1,← e2]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (∫ x in a..b,phi x) (∫ x in b..(1/2:ℝ),phi x)
  change _ ≤ Real.exp _ + (4*d)*A
  linarith

private lemma bump_transform_pos_rate (t : ℝ) (ht : 16 ≤ t) :
    ‖∫ x : ℝ, bumpOscillation t x‖ ≤ 2*Real.exp (-Real.sqrt t/16) := by
  let v := Real.sqrt t
  have hv : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hvt : v^2=t := Real.sq_sqrt (by linarith)
  have hvp : 0<v := by linarith
  let d := 1/v
  have hdp : 0<d := by dsimp [d]; positivity
  have hd : d≤1/4 := by dsimp [d]; exact one_div_le_one_div_of_le (by norm_num) hv
  have h := bump_transform_rect (t:=t) (by linarith) hdp hd
  have he : -t*d = -v := by dsimp [d]; rw [←hvt]; field_simp
  have he' : -1/(16*d) = -v/16 := by dsimp [d]; field_simp
  rw [he,he'] at h
  refine h.trans ?_
  have hh : Real.exp (-v) ≤ Real.exp (-v/16) := Real.exp_le_exp.mpr (by linarith)
  change _ ≤ 2*Real.exp (-v/16)
  nlinarith [mul_le_mul_of_nonneg_right hd (Real.exp_pos (-v/16)).le]

private lemma bump_transform_rate (t : ℝ) (ht : 16 ≤ |t|) :
    ‖∫ x : ℝ, bumpOscillation t x‖ ≤ 2*Real.exp (-Real.sqrt |t|/16) := by
  by_cases h : 0≤t
  · rw [abs_of_nonneg h] at ht ⊢; exact bump_transform_pos_rate _ ht
  · rw [abs_of_neg (lt_of_not_ge h)] at ht ⊢
    have eq : (∫ x : ℝ, bumpOscillation t x) = ∫ x : ℝ, bumpOscillation (-t) x := by
      rw [← integral_neg_eq_self (bumpOscillation t)]
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold bumpOscillation
      rw [show bump (-x) = bump x by simp [bump] ]
      push_cast
      congr 2
      ring
    rw [eq]; exact bump_transform_pos_rate _ ht

private lemma scaledBump_oscillation (t : ℝ) : 𝓕 scaledBump (-t) =
    (((2*Real.pi)⁻¹ : ℝ) : ℂ)*(∫ x : ℝ, bumpOscillation t x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e : (∫ x : ℝ, bumpOscillation t (2*Real.pi*x)) = _ :=
    Measure.integral_comp_mul_left (bumpOscillation t) (2*Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity))] at e
  change _ = (((2*Real.pi)⁻¹ : ℝ):ℂ)*_ at e
  refine Eq.trans ?_ e
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul,scaledBump,bumpOscillation]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- Half-exponential Fourier decay of the actual normalized autocorrelation.
This estimate comes from moving the bump integral across a rectangle of height `1/√|t|`. -/
theorem angularSpectrum_decay : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ,
    ‖angularSpectrum t‖ ≤ D*Real.exp (-Real.sqrt |t|/8) := by
  let c := 2*Real.pi / ∫ u : ℝ, (bump u)^2
  let q := (2*Real.pi)⁻¹
  let N := ∫ x : ℝ, ‖angularCutoff x‖
  have hc : 0 ≤ c := div_nonneg (by positivity) bump_sq_integral_pos.le
  have hq : 0≤q := by dsimp [q]; positivity
  have hN : 0≤N := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨max (4*c*q^2) ((N+1)*Real.exp 1),lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro t
  by_cases ht : 16≤|t|
  · have h := bump_transform_rate t ht
    have he := angularSpectrum_bump_square t
    rw [scaledBump_oscillation] at he
    rw [he,norm_mul,norm_pow,norm_mul]
    change ‖(c:ℂ)‖ * (‖(q:ℂ)‖*_)^2 ≤ _
    rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hc,Real.norm_of_nonneg hq]
    calc
      _ ≤ c * (q*(2*Real.exp (-Real.sqrt |t|/16)))^2 := by gcongr
      _ = (4*c*q^2)*Real.exp (-Real.sqrt |t|/8) := by
        rw [show -Real.sqrt |t|/8 = -Real.sqrt |t|/16 + -Real.sqrt |t|/16 by ring,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hs : Real.sqrt |t| ≤ 4 := by apply (Real.sqrt_le_iff).mpr; constructor <;> linarith
    have h : ‖angularSpectrum t‖ ≤ N := by
      rw [angularSpectrum,SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    have hp : 1 ≤ Real.exp (1 + -Real.sqrt |t|/8) := Real.one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤N+1 by linarith)]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset

private lemma exp_hundredth : Real.exp (1/100) ≤ 9/8 := by
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

private theorem perturbed_power {c δ : ℝ} {N : ℕ} (hc : 1 ≤ c) (hδ : 0 ≤ δ)
    (hN : (N:ℝ)*δ ≤ 1/100) : (c+δ)^N ≤ 9/8*c^N := by
  have hc0 : 0 < c := by linarith
  have he := Real.add_one_le_exp (δ/c)
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ 1+δ/c)
    (by linarith : 1+δ/c ≤ Real.exp (δ/c)) N
  rw [← Real.exp_nat_mul] at hn
  have ht : (N:ℝ)*(δ/c) ≤ 1/100 := (mul_le_mul_of_nonneg_left
    (div_le_self hδ hc) (Nat.cast_nonneg N)).trans hN
  have := hn.trans ((Real.exp_le_exp.mpr ht).trans exp_hundredth)
  calc
    _ = (1+δ/c)^N*c^N := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right this (pow_nonneg hc0.le _)

/-- The signed principal term remains above half its main term after all
ordinary Euler corrections. -/
theorem unmarked_mass_lower {I : Type*} [Fintype I] {c δ z : ℝ} (hc : 1 ≤ c)
    (hδ : 0 ≤ δ) (hN : (Fintype.card I:ℝ)*δ ≤ 1/100) (f : I → ℂ)
    (hf : ∀ i, ‖f i - (c:ℂ)‖ ≤ δ)
    (herr : ‖(z:ℂ) - ∏ i, f i‖ ≤ (c+δ)^Fintype.card I * (Real.exp (1/100)-1)) :
    c^Fintype.card I/2 ≤ z := by
  classical
  let N := Fintype.card I
  have hc0 : 0 < c := by linarith
  have hcod : (c:ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have h1 i : ‖f i/(c:ℂ)-1‖ ≤ δ/c := by
    rw [div_sub_one hcod, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    exact div_le_div_of_nonneg_right (hf i) hc0.le
  have hsum : (∑ i, ‖f i/(c:ℂ)-1‖) ≤ 1/100 := calc
    _ ≤ ∑ _ : I, δ := sum_le_sum fun i _ => (h1 i).trans (div_le_self hδ hc)
    _ = (Fintype.card I:ℝ)*δ := by simp
    _ ≤ _ := hN
  have hprod : ‖(∏ i, f i/(c:ℂ)) - 1‖ ≤ 1/8 := calc
    _ ≤ Real.exp (∑ i, ‖f i/(c:ℂ)-1‖)-1 := by
      simpa using univ.norm_prod_one_add_sub_one_le (fun i => f i/(c:ℂ)-1)
    _ ≤ _ := by linarith [(Real.exp_le_exp.mpr hsum).trans exp_hundredth]
  have he : ‖(∏ i, f i) - (c:ℂ)^N‖ ≤ c^N/8 := by
    have hp : (∏ i, f i/(c:ℂ))-1 = ((∏ i,f i)-(c:ℂ)^N)/(c:ℂ)^N := by
      rw [prod_div_distrib]; simp [N, div_sub_one (pow_ne_zero _ hcod)]
    rw [hp, norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc0] at hprod
    linarith [(div_le_iff₀ (pow_pos hc0 N)).mp hprod]
  have hz := dist_triangle (z:ℂ) (∏ i, f i) ((c:ℂ)^N)
  simp only [dist_eq_norm] at hz
  have hbound := perturbed_power hc hδ hN
  have hE : ‖(z:ℂ)-(c:ℂ)^N‖ ≤ c^N/2 := calc
    _ ≤ _ := hz
    _ ≤ (c+δ)^N*(Real.exp (1/100)-1) + c^N/8 := add_le_add herr he
    _ ≤ c^N/2 := by
      have hp := mul_le_mul hbound (sub_le_sub_right exp_hundredth 1)
        (by linarith [Real.add_one_le_exp (1/100)] : 0 ≤ Real.exp (1/100)-1)
        (by positivity)
      change (c+δ)^N ≤ 9/8*c^N at hbound
      dsimp only [N] at *
      linarith [pow_nonneg hc0.le (Fintype.card I)]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hE
  linarith [(abs_le.mp hE).1]

/-- Summing all marked corrections charges at most a factor 8 per prime. -/
theorem marked_mass_upper {I : Type*} [Fintype I] {c δ z : ℝ} {j : ℕ}
    (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hN : (Fintype.card I:ℝ)*δ ≤ 1/100)
    (f : I → ℂ) (m : I → ℕ) (hm : ∑ i, m i ≤ j)
    (hf : ∀ i, ‖f i‖ ≤ 4^(m i)*(c+δ))
    (herr : ‖(z:ℂ) - ∏ i, f i‖ ≤
      (∏ i, (4:ℝ)^(m i)*(c+δ)) * (Real.exp (1/100+(j:ℝ)/4)-1)) :
    z ≤ 2*(8:ℝ)^j*c^Fintype.card I := by
  have hprod : ‖∏ i, f i‖ ≤ ∏ i, (4:ℝ)^(m i)*(c+δ) := by
    rw [norm_prod]; exact prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hf i
  have hh := dist_triangle (z:ℂ) (∏ i, f i) 0
  simp only [dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs] at hh
  have he4 : Real.exp (1/4) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num)).trans (by norm_num)
  have he : Real.exp (1/100+(j:ℝ)/4) ≤ 9/8*(2:ℝ)^j := by
    rw [Real.exp_add, show (j:ℝ)/4=(j:ℝ)*(1/4) by ring,Real.exp_nat_mul]
    exact mul_le_mul exp_hundredth (pow_le_pow_left₀ (Real.exp_pos _).le he4 _)
      (by positivity) (by norm_num)
  let V := ∏ i, (4:ℝ)^(m i)*(c+δ)
  have hv : V ≤ (4:ℝ)^j*(9/8*c^Fintype.card I) := by
    simp only [V,prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,card_univ]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hm) (perturbed_power hc hδ hN)
      (pow_nonneg (by linarith) _) (by positivity)
  calc
    _ ≤ V * Real.exp (1/100+(j:ℝ)/4) := by
      change _ ≤ V at hprod
      change _ ≤ V * _ at herr
      linarith [le_abs_self z]
    _ ≤ _ := (mul_le_mul hv he (Real.exp_pos _).le (by positivity)).trans (by
      rw [show (8:ℝ)=4*2 by norm_num, mul_pow]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (4:ℝ)^j)
        (by positivity : 0 ≤ (2:ℝ)^j)) (pow_nonneg (by linarith : 0 ≤ c) (Fintype.card I))])

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter Finset

/-- Lau's growing shift count and small-prime cutoff fit the interaction budget.
The same scale works for every test integer and every finite prime truncation. -/
theorem eventual_interaction_budget (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ b : ℕ in atTop,
      let K := Fintype.card (sieveShifts b)
      let W := ⌊wCut b⌋₊
      let Y := (Real.log (scale b))^(1/1000:ℝ)
      1 ≤ W ∧ 1 ≤ K ∧
      3200*(B*(K:ℝ))^2 ≤ W ∧ 16*B*(K:ℝ) ≤ W ∧
      (K:ℝ)*(1/(100*(1+Y)^2)) ≤ 1/100 := by
  have htop : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [scale,Real.log_pow] using h.const_mul_atTop (by norm_num : (0:ℝ)<100)
  have hyinf := (tendsto_rpow_atTop (by norm_num : 0<(1/1000:ℝ))).comp htop
  filter_upwards [htop.eventually_ge_atTop 1, hyinf.eventually_ge_atTop (max 100 (max (3200*B^2) (16*B)))]
    with b hL hY
  let L := Real.log (scale b)
  let Y := L^(1/1000:ℝ)
  let W := ⌊wCut b⌋₊
  let K := Fintype.card (sieveShifts b)
  change 1 ≤ L at hL
  change max 100 (max (3200*B^2) (16*B)) ≤ Y at hY
  have hy : 100 ≤ Y := (le_max_left _ _).trans hY
  have hy1 : 1 ≤ Y := by linarith
  have hy0 : 0 ≤ Y := by linarith
  have hlarge := (le_max_right _ _).trans hY
  have h1 := (le_max_left _ _).trans hlarge
  have h2 := (le_max_right _ _).trans hlarge
  have hk : K = ⌊Y⌋₊ := by simp [K,sieveShifts,Y,L]
  have hK : (K:ℝ) ≤ Y := hk ▸ Nat.floor_le hy0
  have hK1 : 1 ≤ K := by rw [hk]; exact Nat.le_floor (by simpa using hy1)
  have he : Y^1000=L := by dsimp [Y]; rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]; norm_num
  have hY3 : 100*Y^3 ≤ L := calc
    _ ≤ Y*Y^3 := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = Y^4 := by ring
    _ ≤ Y^1000 := pow_le_pow_right₀ hy1 (by decide)
    _ = _ := he
  have hW : Y^3 ≤ (W:ℝ) := by
    have hh := Nat.lt_floor_add_one (wCut b)
    change (3/20:ℝ)*L < (W:ℝ)+1 at hh
    linarith [one_le_pow₀ (n:=3) hy1]
  have hW1 : 1 ≤ W := by exact_mod_cast (one_le_pow₀ (n:=3) hy1).trans hW
  refine ⟨hW1,hK1,?_,?_,?_⟩
  · change 3200*(B*(K:ℝ))^2 ≤ (W:ℝ)
    calc
      _ ≤ 3200*(B*Y)^2 := by gcongr
      _ = (3200*B^2)*Y^2 := by ring
      _ ≤ Y*Y^2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Y^3 := by ring
      _ ≤ _ := hW
  · change 16*B*(K:ℝ) ≤ (W:ℝ)
    calc
      _ ≤ 16*B*Y := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ Y*Y := mul_le_mul_of_nonneg_right h2 hy0
      _ = Y^2 := by ring
      _ ≤ Y^3 := pow_le_pow_right₀ hy1 (by decide)
      _ ≤ _ := hW
  · change (K:ℝ)*(1/(100*(1+Y)^2)) ≤ 1/100
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg Y]

/-- Total weight of nonconstant monomials. Marked primes may contribute at
first order, and every other prime contributes only at second order. -/
theorem interaction_charge_bound (W K : ℕ) (B : ℝ) (hW : 1 ≤ W) (hB : 1 ≤ B)
    (h₂ : 3200*(B*(K:ℝ))^2 ≤ W) (h₁ : 16*B*(K:ℝ) ≤ W) (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, W < p) (hQ : Q ⊆ P) :
    let y := fun p : ℕ => (K:ℝ)*(B*(4/(p:ℝ)))
    (∀ p ∈ P, 0 ≤ y p ∧ y p ≤ 1/4) ∧
      (∑ p ∈ P, if p ∈ Q then y p else 2*(y p)^2) ≤ 1/100 + (Q.card:ℝ)/4 := by
  let y := fun p : ℕ => (K:ℝ)*(B*(4/(p:ℝ)))
  have hwpos : (0:ℝ) < W := by exact_mod_cast (show 0<W by omega)
  have hbound (p : ℕ) (hp : p ∈ P) : 0 ≤ y p ∧ y p ≤ 1/4 := by
    have hpW : (W:ℝ)<p := by exact_mod_cast hP p hp
    have hp0 : (0:ℝ)<p := hwpos.trans hpW
    refine ⟨by dsimp [y]; positivity,?_⟩
    have h : y p = ((K:ℝ)*B*4)/p := by dsimp [y]; ring
    rw [h,div_le_div_iff₀ hp0 (by norm_num)]
    nlinarith only [h₁,hpW.le]
  refine ⟨hbound,?_⟩
  have hquad : ∑ p ∈ P, 2*(y p)^2 ≤ 1/100 := by
    calc
      _ = (32*(B*(K:ℝ))^2)*(∑ p ∈ P, ((p:ℝ)⁻¹)^2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl
        intro p _; dsimp [y]; ring
      _ ≤ (32*(B*(K:ℝ))^2)*(W:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (reciprocal_square_tail W hW P hP) (by positivity)
      _ ≤ _ := by rw [← div_eq_mul_inv, div_le_div_iff₀ hwpos (by norm_num)]; linarith
  have hlinear : ∑ p ∈ P, (if p ∈ Q then y p else 0) ≤ (Q.card:ℝ)/4 := by
    rw [← Finset.sum_filter]
    have he : P.filter (· ∈ Q) = Q := Finset.ext (by simp (contextual := true) [hQ _])
    rw [he]
    calc
      _ ≤ ∑ _p ∈ Q, (1/4:ℝ) := Finset.sum_le_sum fun p hp => (hbound _ (hQ hp)).2
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
  change (∑ p ∈ P, if p ∈ Q then y p else 2*(y p)^2) ≤ _
  calc
    _ ≤ ∑ p ∈ P, (2*(y p)^2 + (if p ∈ Q then y p else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> nlinarith [sq_nonneg (y p)]
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hquad hlinear

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset MeasureTheory

/-- Lau's missing mass at a single prime before the different shifts interact. -/
noncomputable def shiftDefect {b : ℕ} (p : ℕ) (i : sieveShifts b) (v : ℝ × ℝ) : ℂ :=
  let ℓ := Real.log (rCut b i.val)
  (mellinFactor ℓ v.1 p + mellinFactor ℓ v.2 p -
    mellinFactor ℓ v.1 p * mellinFactor ℓ v.2 p) / p

/-- The marked multiplier is confined to the shift congruent to k at p. -/
noncomputable def markMultiplier {b : ℕ} (k d p : ℕ) (i : sieveShifts b) (v : ℝ × ℝ) : ℂ :=
  if p ∣ d ∧ k ≡ i.val [MOD p] then
    (1-mellinFactor (Real.log (rCut b i.val)) v.1 p) *
    (1-mellinFactor (Real.log (rCut b i.val)) v.2 p) else 1

/-- The scalar contributed by all marked primes is exactly 1/d. -/
theorem columns_collect_marks {b k d : ℕ} (P : Finset ℕ) (t : sieveShifts b → ℝ × ℝ)
    (hsq : Squarefree d) (hPd : d.primeFactors ⊆ P) (hpr : ∀ p ∈ P, Nat.Prime p)
    (hsep : ∀ p ∈ P, ∀ i : sieveShifts b, i.val < p) :
    (∏ p ∈ P, ((∑ r ∈ Finset.range p, markedColumn t k d p r) / (p:ℂ))) =
      (d:ℂ)⁻¹ * ∏ p ∈ P, if p ∣ d then ∏ i, markMultiplier k d p i (t i) else
        1 - ∑ i, shiftDefect p i (t i) := by
  classical
  let V := fun p => if p ∣ d then ∏ i, markMultiplier k d p i (t i) else
        1 - ∑ i, shiftDefect p i (t i)
  have he (p : ℕ) (hp : p ∈ P) :
      (∑ r ∈ Finset.range p, markedColumn t k d p r) / (p:ℂ) =
        (if p ∣ d then (p:ℂ)⁻¹ else 1) * V p := by
    rw [markedColumn_average t (hpr p hp).pos (hsep p hp)]
    by_cases hd : p ∣ d
    · simp only [V,ite_eq_left hd]
      rw [div_eq_mul_inv,mul_comm]
      congr 1
      unfold localColumn markMultiplier
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hd,true_and,Nat.ModEq,Nat.mod_mod]
    · simp only [V,ite_eq_right hd,one_mul,sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold struckFactor shiftDefect
      ring
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  have hf : P.filter (fun p => p ∣ d) = d.primeFactors := by
    ext p
    exact ⟨fun h => (Nat.mem_primeFactors.mpr
      ⟨hpr p (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2,hsq.ne_zero⟩),
      fun h => Finset.mem_filter.mpr ⟨hPd h,Nat.dvd_of_mem_primeFactors h⟩⟩
  rw [hf,Finset.prod_inv_distrib]
  congr 1
  calc
    _ = ((∏ p ∈ d.primeFactors, p : ℕ):ℂ) := (Nat.cast_prod (fun p:ℕ => p) d.primeFactors).symm
    _ = _ := by rw [Nat.prod_primeFactors_of_squarefree hsq]

/-- Every large prime separates all sieve shifts once the scale is large. -/
theorem eventually_separated_shifts :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ p : ℕ, wCut b < (p:ℝ) →
        ∀ i : sieveShifts b, i.val < p := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Filter.Tendsto (fun b : ℕ => Real.log (scale b)) Filter.atTop Filter.atTop := by
    simpa [scale,Real.log_pow] using hlog.const_mul_atTop (by norm_num : (0:ℝ)<100)
  filter_upwards [ht.eventually_ge_atTop 100] with b hL p hp i
  let L := Real.log (scale b)
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  have hi := (Finset.mem_Icc.mp (show i.val ∈ Finset.Icc 1 _ from i.property)).2
  have hiL := (Nat.cast_le.mpr hi).trans (Nat.floor_le (Real.rpow_nonneg hL0 (1/1000:ℝ)))
  have hs : L^(1/1000:ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by dsimp [L]; linarith) (by norm_num)
  have hsL : 10 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt (show 100 ≤ L from hL)
    norm_num at this
    exact this
  have hsmall : Real.sqrt L ≤ wCut b := by
    change _ ≤ 3/20*L
    nlinarith [Real.sq_sqrt hL0, mul_le_mul_of_nonneg_right hsL (Real.sqrt_nonneg L)]
  exact_mod_cast ((hiL.trans hs).trans hsmall).trans_lt hp

/-- This is the prime phase in the zeta-ratio estimate at the exact sieve scale. -/
theorem mellin_eq_primePhase {b : ℕ} (i : sieveShifts b) (p : Nat.Primes) (t : ℝ) :
    mellinFactor (Real.log (rCut b i.val)) t p.val =
      primePhase p (lauFrequency (Real.log (scale b)) i.val t) := by
  have hL : 0 ≤ Real.log (scale b) := Real.log_natCast_nonneg _
  have hi := (Finset.mem_Icc.mp (show i.val ∈ Finset.Icc 1 _ from i.property)).2
  have hh := (Nat.cast_le.mpr hi).trans (Nat.floor_le (Real.rpow_nonneg hL (1/1000:ℝ)))
  have hr : Real.log (rCut b i.val) = Real.log (scale b) / (100*(i.val:ℝ)^50) := by
    rw [rCut,ite_eq_left hh,Real.log_exp]
  have hpR : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hpC : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [mellinFactor,hr,primePhase,Complex.cpow_def_of_ne_zero hpC,lauFrequency]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpR.le]
  push_cast
  ring

/-- Conversion of the large-prime factor to the scaled zeta product. -/
theorem scaled_factor_large {b : ℕ} (p : Nat.Primes) (i : sieveShifts b) (v : ℝ × ℝ)
    (hp : ⌊wCut b⌋₊ < p.val) :
    scaledSingleFactor ⌊wCut b⌋₊ p (lauFrequency (Real.log (scale b)) i.val v.1)
      (lauFrequency (Real.log (scale b)) i.val v.2) = 1-shiftDefect p.val i v := by
  rw [scaledSingleFactor,ite_eq_right (not_le.mpr hp),shiftDefect,
    mellin_eq_primePhase i p,mellin_eq_primePhase i p]
  ring

/-- Only the small-prime constant separates the finite unscaled row product
from the zeta normalization. Both products stop at the same prime cutoff. -/
theorem scaled_product_split {b : ℕ} (P : Finset Nat.Primes) (i : sieveShifts b) (v : ℝ × ℝ) :
    (∏ p ∈ P, scaledSingleFactor ⌊wCut b⌋₊ p (lauFrequency (Real.log (scale b)) i.val v.1)
        (lauFrequency (Real.log (scale b)) i.val v.2)) =
      (∏ p ∈ P.filter (fun p => p.val ≤ ⌊wCut b⌋₊), (1-(p.val:ℂ)⁻¹)) *
      ∏ p ∈ P.filter (fun p => ⌊wCut b⌋₊ < p.val), (1-shiftDefect p.val i v) := by
  classical
  rw [Finset.prod_filter,Finset.prod_filter,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  by_cases h : p.val ≤ ⌊wCut b⌋₊
  · simp [scaledSingleFactor,h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h,scaled_factor_large p i v (lt_of_not_ge h)]


/-- The fixed list of logarithmic shifts introduced by the marks at coordinate i. -/
noncomputable def markList {b : ℕ} (k d : ℕ) (i : sieveShifts b) : List ℝ :=
  (d.primeFactors.filter fun p => k ≡ i.val [MOD p]).toList.map
    (fun p : ℕ => Real.log p / Real.log (rCut b i.val))

private theorem markedAmplitude_list (l : List ℝ) (t : ℝ) :
    markedAmplitude (fun _ => 1) l t =
      (l.map fun v : ℝ => 1 - Complex.exp (-laplaceExponent t * (v:ℂ))).prod := by
  induction l with
  | nil => simp [markedAmplitude]
  | cons v l ih => simp [markedAmplitude,ih,mul_comm]

theorem markList_prod {b k d : ℕ} (P : Finset ℕ) (i : sieveShifts b) (v : ℝ × ℝ)
    (hsq : Squarefree d) (hPd : d.primeFactors ⊆ P) (hpr : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, markMultiplier k d p i v) = markedMultiplier (markList k d i) v := by
  classical
  unfold markMultiplier
  rw [← Finset.prod_filter]
  have he : P.filter (fun p => p ∣ d ∧ k ≡ i.val [MOD p]) =
      d.primeFactors.filter (fun p => k ≡ i.val [MOD p]) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp,hpd,hk⟩ => ⟨Nat.mem_primeFactors.mpr ⟨hpr p hp,hpd,hsq.ne_zero⟩,hk⟩,
      fun ⟨hp,hk⟩ => ⟨hPd hp,Nat.dvd_of_mem_primeFactors hp,hk⟩⟩
  rw [he,Finset.prod_mul_distrib,markedMultiplier,markedAmplitude_list,markedAmplitude_list]
  simp only [markList,List.map_map,Finset.prod_map_toList,Function.comp_def,mellinFactor,laplaceExponent]

theorem markList_nonneg {b : ℕ} (hb : 2 ≤ b) (k d : ℕ) (i : sieveShifts b) :
    ∀ u ∈ markList k d i, 0 ≤ u := by
  intro u hu
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
  exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (one_lt_rCut hb i.property)).le

/-- Each marked prime costs at most one coordinate, even if a single coordinate
carries several marks. -/
theorem sum_markList_length {b k d : ℕ}
    (hsep : ∀ p ∈ d.primeFactors, ∀ i : sieveShifts b, i.val < p) :
    (∑ i : sieveShifts b, (markList k d i).length) ≤ d.primeFactors.card := by
  classical
  have hc (p : ℕ) (hp : p ∈ d.primeFactors) :
      ((Finset.univ : Finset (sieveShifts b)).filter (fun i => k ≡ i.val [MOD p])).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have he := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    apply Subtype.ext
    change i.val % p = j.val % p at he
    rwa [Nat.mod_eq_of_lt (hsep p hp i), Nat.mod_eq_of_lt (hsep p hp j)] at he
  calc
    _ = ∑ i : sieveShifts b, ∑ p ∈ d.primeFactors, if k ≡ i.val [MOD p] then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [markList,List.length_map,Finset.length_toList,←Finset.sum_filter,
        Finset.sum_const,nsmul_one,Nat.cast_id]
    _ = ∑ p ∈ d.primeFactors, ∑ i : sieveShifts b, if k ≡ i.val [MOD p] then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _p ∈ d.primeFactors, 1 := by
      refine Finset.sum_le_sum fun p hp => ?_
      simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_one,Nat.cast_id] using hc p hp
    _ = _ := by simp

private theorem mellin_norm_le {b : ℕ} (hb : 2 ≤ b) (i : sieveShifts b) (t : ℝ) (p : ℕ) :
    ‖mellinFactor (Real.log (rCut b i.val)) t p‖ ≤ 1 := by
  rw [mellinFactor, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    add_zero,sub_self,neg_one_mul]
  exact neg_nonpos.mpr (div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (one_lt_rCut hb i.property)).le)

theorem shiftDefect_norm_le {b : ℕ} (hb : 2 ≤ b) (p : ℕ) (i : sieveShifts b) (v : ℝ × ℝ) :
    ‖shiftDefect p i v‖ ≤ 3/(p:ℝ) := by
  let u := mellinFactor (Real.log (rCut b i.val)) v.1 p
  let w := mellinFactor (Real.log (rCut b i.val)) v.2 p
  change ‖(u+w-u*w)/(p:ℂ)‖ ≤ _
  have hu : ‖u‖ ≤ 1 := mellin_norm_le hb i _ _
  have hw : ‖w‖ ≤ 1 := mellin_norm_le hb i _ _
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub := norm_sub_le (u+w) (u*w)
  rw [norm_mul] at hsub
  linarith [norm_add_le u w, mul_le_mul hu hw (norm_nonneg w) zero_le_one]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset Filter MeasureTheory

private def primeValEmbedding : Nat.Primes ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩

private lemma primeValEmbedding_apply (p : Nat.Primes) : primeValEmbedding p = p.val := rfl

/-- Large primes in a finite prime truncation. -/
noncomputable def largePrimeTrunc (b : ℕ) (T : Finset Nat.Primes) : Finset ℕ :=
  (T.filter fun p => ⌊wCut b⌋₊ < p.val).map primeValEmbedding

private lemma mem_largeTrunc {b : ℕ} {T : Finset Nat.Primes} {p : Nat.Primes} :
    p.val ∈ largePrimeTrunc b T ↔ p ∈ T ∧ ⌊wCut b⌋₊ < p.val := by
  classical
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    have : q = p := Subtype.ext he
    simpa only [this] using Finset.mem_filter.mp hq
  · intro h
    exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr h,rfl⟩

lemma largeTrunc_info {b p : ℕ} {T : Finset Nat.Primes} (h : p ∈ largePrimeTrunc b T) :
    Nat.Prime p ∧ wCut b < (p:ℝ) ∧ p ∉ smallPrimes b := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
  obtain ⟨_,hw⟩ := Finset.mem_filter.mp hq
  refine ⟨q.property,(Nat.floor_lt' q.property.ne_zero).mp hw,?_⟩
  intro hp
  have hlt := (Nat.mem_primesBelow.mp hp).1
  change q.val < ⌊wCut b⌋₊+1 at hlt
  omega

@[simp] theorem forcedCompleteMean_one (b k : ℕ) : forcedCompleteMean b k 1 = completeMean b := by
  classical
  have hd (f g : sieveShifts b → ℕ) : forcedTupleDensity b k 1 f g = tupleDensity b f g := by
    simp [forcedTupleDensity,tupleDensity,Nat.ModEq,Nat.mod_one]
  simp [forcedCompleteMean,completeMean,hd]

@[simp] theorem markList_one {b : ℕ} (k : ℕ) (i : sieveShifts b) : markList k 1 i = [] := by
  simp [markList]

/-- Common scalar for the finite-cutoff mean, including the small-prime factors. -/
noncomputable def normalizationScalar (b : ℕ) : ℝ :=
  ∏ i : sieveShifts b, (Real.log (rCut b i.val) * ∏ p ∈ smallPrimes b, (1-(p:ℝ)⁻¹))

theorem normalizationScalar_pos {b : ℕ} (hb : 2 ≤ b) : 0 < normalizationScalar b := by
  apply Finset.prod_pos
  intro i _
  apply mul_pos (Real.log_pos (one_lt_rCut hb i.property)) (Finset.prod_pos _)
  intro p hp
  have h : 1 < (p:ℝ) := by exact_mod_cast (smallPrimes_prime hp).one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

private theorem scaled_marked_row {b k d : ℕ} (T : Finset Nat.Primes) (i : sieveShifts b)
    (v : ℝ × ℝ) (hsq : Squarefree d) (hPd : d.primeFactors ⊆ largePrimeTrunc b T)
    (hsmall : (T.filter fun q => q.val ≤ ⌊wCut b⌋₊).map primeValEmbedding = smallPrimes b) :
    finiteWeightedSingle angularSpectrum (Real.log (scale b)) i.val T v * markedMultiplier (markList k d i) v =
      (((Real.log (rCut b i.val) * ∏ p ∈ smallPrimes b, (1-(p:ℝ)⁻¹)):ℝ):ℂ) *
      (angularSpectrum v.1 * angularSpectrum v.2) *
      ∏ p ∈ largePrimeTrunc b T, ((1-shiftDefect p i v)*markMultiplier k d p i v) := by
  classical
  have hi := (Finset.mem_Icc.mp (show i.val ∈ Finset.Icc 1 _ from i.property)).2
  have hcut := (Nat.cast_le.mpr hi).trans (Nat.floor_le (Real.rpow_nonneg
    (Real.log_natCast_nonneg (scale b)) (1/1000:ℝ)))
  have hr : Real.log (rCut b i.val) = Real.log (scale b) / (100*(i.val:ℝ)^50) := by
    rw [rCut,ite_eq_left hcut,Real.log_exp]
  have hsmallprod : (∏ q ∈ T.filter (fun p => p.val ≤ ⌊wCut b⌋₊), (1-(q.val:ℂ)⁻¹)) =
     ∏ p ∈ smallPrimes b, (1-(p:ℂ)⁻¹) := by rw [← hsmall,Finset.prod_map]; rfl
  unfold finiteWeightedSingle
  change ((Real.log (scale b)/(100*(i.val:ℝ)^50):ℝ):ℂ) *
    (∏ p ∈ T, scaledSingleFactor ⌊wCut b⌋₊ p (lauFrequency (Real.log (scale b)) i.val v.1)
      (lauFrequency (Real.log (scale b)) i.val v.2)) * spectrumPair angularSpectrum v *
      markedMultiplier (markList k d i) v = _
  rw [scaled_product_split, hsmallprod, ← markList_prod (largePrimeTrunc b T) i v hsq hPd
    (fun _ h => (largeTrunc_info h).1),Finset.prod_mul_distrib,hr,spectrumPair]
  unfold largePrimeTrunc
  simp only [Finset.prod_map,primeValEmbedding_apply]
  push_cast
  ring

/-- Exact normalized Euler integral with one fixed list of marks per shift.
Once T contains the sieve and marked primes, enlarging it preserves the identity. -/
theorem eventually_forcedMean_factored :
    ∀ᶠ b : ℕ in atTop, ∀ k d : ℕ, Squarefree d →
      (∀ p ∈ d.primeFactors, wCut b < (p:ℝ)) → ∀ᶠ T : Finset Nat.Primes in atTop,
      (normalizationScalar b:ℂ) * (d:ℂ) * (forcedCompleteMean b k d:ℂ) =
        ∫ t : sieveShifts b → ℝ×ℝ,
          (∏ i : sieveShifts b, finiteWeightedSingle angularSpectrum (Real.log (scale b)) i.val T (t i) *
            markedMultiplier (markList k d i) (t i)) *
          ∏ p ∈ largePrimeTrunc b T, ∑ s : Finset (sieveShifts b), interactionCoeff (decide (p ∣ d)) s.card *
            ∏ i ∈ s, (shiftDefect p i (t i)/(1-shiftDefect p i (t i))) ∂freqMeasure b := by
  classical
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto wCut atTop atTop := by
    have hL : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
      simpa [scale,Real.log_pow] using hlog.const_mul_atTop (by norm_num : (0:ℝ)<100)
    exact hL.const_mul_atTop (by norm_num : (0:ℝ) < 3/20)
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop 12,eventually_separated_shifts] with b hb hw hsep k d hsq hcd
  let A := smallPrimes b ∪ primeBand (wCut b) b ∪ d.primeFactors
  let U : Finset Nat.Primes := A.subtype Nat.Prime
  filter_upwards [eventually_ge_atTop U] with T hT
  let P := largePrimeTrunc b T
  have hinc {p : ℕ} (hp : p ∈ A) (hpr : p.Prime) : (⟨p,hpr⟩:Nat.Primes) ∈ T :=
    hT (Finset.mem_subtype.mpr hp)
  have hbig : primeBand (wCut b) b ⊆ P := by
    intro p h
    obtain ⟨h',hp⟩ := Finset.mem_filter.mp h
    exact (mem_largeTrunc (p := ⟨p,hp⟩)).mpr
      ⟨hinc (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hp,(Finset.mem_Ioc.mp h').1⟩
  have hPd : d.primeFactors ⊆ P := by
    intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    exact (mem_largeTrunc (p := ⟨p,hp⟩)).mpr ⟨hinc (Finset.mem_union_right _ h) hp,
      (Nat.floor_lt' hp.ne_zero).mpr (hcd p h)⟩
  have hgood : ∀ p ∈ P, Nat.Prime p ∧ p ∉ smallPrimes b := fun p h =>
    ⟨(largeTrunc_info h).1,(largeTrunc_info h).2.2⟩
  have hsmall : (T.filter fun q => q.val ≤ ⌊wCut b⌋₊).map primeValEmbedding = smallPrimes b := by
    ext p
    constructor
    · intro hm
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hm
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2,q.property⟩
    · intro hp
      have hhc := Nat.mem_primesBelow.mp hp
      let q : Nat.Primes := ⟨p,hhc.2⟩
      exact Finset.mem_map.mpr ⟨q,Finset.mem_filter.mpr
        ⟨hinc (Finset.mem_union_left _ (Finset.mem_union_left _ hp)) _,Nat.le_of_lt_succ hhc.1⟩,rfl⟩
  rw [forcedCompleteMean_euler hb hsq P hbig hPd hgood, ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [columns_collect_marks P t hsq hPd (fun _ h => (hgood _ h).1)
    (fun p h => hsep p (largeTrunc_info h).2.1)]
  let a := fun p i => shiftDefect p i (t i)
  let V := fun p i => markMultiplier k d p i (t i)
  let m := fun p : ℕ => decide (p ∣ d)
  let C := fun p => ∑ s : Finset (sieveShifts b), interactionCoeff (m p) s.card *
    ∏ i ∈ s, (a p i/(1-a p i))
  let F := fun p => if p ∣ d then ∏ i, V p i else 1-∑ i, a p i
  have hne (p : P) (i : sieveShifts b) : 1 - a p.val i ≠ 0 := by
    have hp : 12 ≤ (p.val:ℝ) := hw.trans (largeTrunc_info p.property).2.1.le
    have ha := shiftDefect_norm_le hb p.val i (t i)
    intro he
    have h1 : a p.val i = 1 := by linear_combination -he
    change ‖a p.val i‖ ≤ _ at ha
    rw [h1,norm_one] at ha
    have := (le_div_iff₀ (by linarith : 0 < (p.val:ℝ))).mp ha
    linarith
  have h1 (p : P) (hh : m p.val = false) (i : sieveShifts b) : V p.val i = 1 := by
    have h : ¬ p.val ∣ d := by simpa [m] using hh
    simp [V,markMultiplier,h]
  have hf := factored_euler_kernel (fun p : P => m p.val) (fun p i => a p.val i)
    (fun p i => V p.val i) hne h1
  have hfe : (∏ p ∈ P, F p) = (∏ i, ∏ p ∈ P, ((1-a p i)*V p i)) * ∏ p ∈ P, C p := by
    simp only [m,decide_eq_true_eq] at hf
    change (∏ p : P, F p.val) = (∏ i, ∏ p : P, ((1-a p.val i)*V p.val i)) *
      ∏ p : P, C p.val at hf
    simpa only [Finset.prod_coe_sort P F,Finset.prod_coe_sort P C,
      fun i => Finset.prod_coe_sort P (fun p => (1-a p i)*V p i)] using hf
  have hrow (i : sieveShifts b) := scaled_marked_row (k := k) T i (t i) hsq hPd hsmall
  simp_rw [hrow]
  change (normalizationScalar b:ℂ)*d*(spectrumProduct t*((d:ℂ)⁻¹ * ∏ p ∈ P, F p)) =
    (∏ i : sieveShifts b, (((Real.log (rCut b i.val) * ∏ p ∈ smallPrimes b,
      (1-(p:ℝ)⁻¹)):ℝ):ℂ)*(angularSpectrum (t i).1 * angularSpectrum (t i).2) *
      ∏ p ∈ P, ((1-a p i)*V p i)) * ∏ p ∈ P, C p
  rw [hfe,Finset.prod_mul_distrib,Finset.prod_mul_distrib,spectrumProduct,normalizationScalar]
  push_cast
  field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast hsq.ne_zero]
  simp only [mul_comm,mul_left_comm,mul_assoc]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Complex
open scoped SchwartzMap

/-- Absolute integrability of each finite marked single-shift integrand. -/
theorem finite_marked_integrable (b : 𝓢(ℝ,ℂ)) (L : ℝ) (i : ℕ) (hL : 0 < L) (hi : 1 ≤ i)
    (T : Finset Nat.Primes) (l : List ℝ) (hl : ∀ v ∈ l, 0 ≤ v) :
    Integrable (fun p : ℝ×ℝ => finiteWeightedSingle b L i T p * markedMultiplier l p)
      (volume.prod volume) := by
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let ℓ := L/(100*(i:ℝ)^50)
  let w := ⌊(3/20:ℝ)*L⌋₊
  let z (t : ℝ) := lauFrequency L i t
  let Q (p : ℝ×ℝ) := ∏ q ∈ T, scaledSingleFactor w q (z p.1) (z p.2)
  let V := markedMultiplier l
  let A : ℝ := ‖riemannZeta ((1+1/ℓ:ℝ):ℂ)‖^3
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hr (t : ℝ) : 1/ℓ ≤ (z t).re := by
    change 1/ℓ ≤ (lauFrequency L i t).re
    rw [lauFrequency,Complex.div_ofReal_re]; simp [Complex.mul_re,ℓ]
  have hQ (p : ℝ×ℝ) : ‖Q p‖ ≤ A :=
    (global_single_shift_bound w (1/ℓ) (by positivity) (z _) (z _) (hr _) (hr _)).2.2 T
  have hQm : Measurable Q := by
    apply Finset.measurable_prod
    intro q _
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast q.property.ne_zero
    dsimp only [scaledSingleFactor]
    split_ifs
    · exact measurable_const
    · simp only [z, primePhase, lauFrequency, Complex.cpow_def_of_ne_zero hq]; fun_prop
  have hB : Integrable (spectrumPair b) μ := b.integrable.mul_prod b.integrable
  have hV := markedMultiplier_properties l hl
  have hF : AEStronglyMeasurable (fun p : ℝ×ℝ => ((ℓ:ℂ)*Q p)*spectrumPair b p*V p) μ :=
    (((aestronglyMeasurable_const.mul hQm.aestronglyMeasurable).mul hB.aestronglyMeasurable).mul
      hV.1.aestronglyMeasurable)
  apply (hB.norm.const_mul (ℓ*A*(4:ℝ)^l.length)).mono' hF
  apply Filter.Eventually.of_forall
  intro p
  change ‖(ℓ:ℂ)* Q p*spectrumPair b p*V p‖ ≤ (ℓ*A*(4:ℝ)^l.length)*‖spectrumPair b p‖
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ]
  calc
    _ ≤ ℓ*A*‖spectrumPair b p‖*(4:ℝ)^l.length := by
      gcongr
      · exact hQ p
      · exact hV.2 p
    _ = _ := by ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter MeasureTheory Finset

/-- Uniform comparison of the actual marked complete mean and its common
normalizing scalar. The bounds use the signed integral at each untouched shift. -/
theorem complete_mean_mass_bounds :
    ∀ᶠ b : ℕ in atTop, ∀ k d : ℕ, Squarefree d →
      (∀ p ∈ d.primeFactors, wCut b < (p:ℝ)) →
      let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
      let N := Fintype.card (sieveShifts b)
      let z := normalizationScalar b * d * forcedCompleteMean b k d
      (d = 1 → c^N/2 ≤ z) ∧ z ≤ 2*(8:ℝ)^d.primeFactors.card*c^N := by
  classical
  obtain ⟨B,hB,H⟩ := cutoff_finite_single_bounds
  have Hlog : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
    have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [scale,Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ)<100)
  filter_upwards [Hlog.eventually H, eventual_interaction_budget B hB,
      eventually_forcedMean_factored, eventually_separated_shifts,
      eventually_ge_atTop 2, Hlog.eventually_ge_atTop 100] with b hbShift hbudget hfact hsep hb hL k d hsq hd
  let I := sieveShifts b
  let N := Fintype.card I
  let L := Real.log (scale b)
  let W := ⌊wCut b⌋₊
  let Y := L^(1/1000:ℝ)
  let δ := 1/(100*(1+Y)^2)
  let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let l (i : I) := markList k d i
  let m (i : I) := (l i).length
  let z := normalizationScalar b * d * forcedCompleteMean b k d
  let j := d.primeFactors.card
  have hc : 1 ≤ c := cutoff_energy_ge_one
  have hY : 0 ≤ Y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨hW,hN,h₂,h₁,hδN⟩ := hbudget
  have hi (i : I) : 1 ≤ i.val ∧ (i.val:ℝ) ≤ Y := by
    have ht := mem_Icc.mp (show i.val ∈ Icc 1 ⌊Y⌋₊ from i.property)
    exact ⟨ht.1,(Nat.cast_le.mpr ht.2).trans (Nat.floor_le hY)⟩
  have hmark := sum_markList_length (k := k) (fun p hp => hsep p (hd p hp))
  have hsieve := (Filter.eventually_all.mpr (fun i : I =>
    hbShift i.val (hi i).1 (hi i).2 (l i) (markList_nonneg hb k d i)))
  obtain ⟨T, hT, hrepr⟩ := (hsieve.and (hfact k d hsq hd)).exists
  let P := largePrimeTrunc b T
  let Q := P.filter fun p => p ∣ d
  have hP p (hp : p ∈ P) : W < p :=
    (Nat.floor_lt' (largeTrunc_info hp).1.ne_zero).mpr (largeTrunc_info hp).2.1
  obtain ⟨hrow,hsum⟩ := interaction_charge_bound W N B hW hB h₂ h₁ P Q hP (filter_subset ..)
  have hQ : Q ⊆ d.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(largeTrunc_info (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,hsq.ne_zero⟩
  let f (i : I) (v : ℝ×ℝ) := finiteWeightedSingle angularSpectrum L i.val T v * markedMultiplier (l i) v
  let a (p : P) (i : I) (v : ℝ×ℝ) := shiftDefect p.val i v / (1-shiftDefect p.val i v)
  let u (p : P) := (4:ℝ)/p.val
  let A (i : I) := (4:ℝ)^(m i)*(c+δ)
  have hA i : 0 ≤ A i := by dsimp [A]; positivity
  have hg i : Integrable (f i) μ :=
    finite_marked_integrable _ _ _ (by dsimp [L]; linarith) (hi i).1 T (l i) (markList_nonneg hb k d i)
  have hsa i : ‖∫ x, f i x ∂μ‖ ≤ A i := (hT i).2.1
  have hab i : (∫ x, ‖f i x‖ ∂μ) ≤ B*A i := by
    apply (hT i).2.2.trans
    have hs : 1 ≤ c+δ := by linarith
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity : 0 ≤ (4:ℝ)^(m i)) (by linarith : 0 ≤ B))]
  have hp12 (p : P) : 12 ≤ (p.val:ℝ) := by
    have hp := (largeTrunc_info p.property).2.1
    change 3/20*Real.log (scale b) < (p.val:ℝ) at hp
    linarith
  have hm i p : AEStronglyMeasurable (a p i) μ := by
    apply Measurable.aestronglyMeasurable
    unfold a shiftDefect mellinFactor
    fun_prop
  have Hfin := finite_euler_error (fun _ : I => μ) f A B hB hA hg hsa hab
    (fun p : P => decide (p.val ∣ d)) u (fun p => div_pos (by norm_num) (by linarith [hp12 p]))
    a (fun p i v => (interaction_norm_le (hp12 p) (shiftDefect_norm_le hb p.val i v)).2)
    (fun p i => hm i p) (fun p _ => (hrow p.val p.property).2)
  have heZ : (z:ℂ) = ∫ x : I → ℝ×ℝ, (∏ i, f i (x i)) *
      (∏ p : P, ∑ s : Finset I, interactionCoeff (decide (p.val ∣ d)) s.card * ∏ i ∈ s, a p i (x i))
      ∂Measure.pi (fun _ => μ) := by
    simp only [z,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [hrepr]
    apply integral_congr_ae
    filter_upwards with x
    apply congrArg ((∏ i, f i (x i)) * ·)
    exact (P.prod_coe_sort (fun p : ℕ => ∑ s : Finset I, interactionCoeff (decide (p∣d)) s.card *
      ∏ i ∈ s, shiftDefect p i (x i)/(1-shiftDefect p i (x i)))).symm
  rw [← heZ] at Hfin
  have hcharges : (∑ p : P, let y := (N:ℝ)*(B*u p)
        if decide (p.val ∣ d) then y else 2*y^2) ≤ 1/100 + (j:ℝ)/4 := by
    let y (p : ℕ) := (N:ℝ)*(B*(4/p))
    simp only [decide_eq_true_eq]
    change (∑ p : P, (fun q : ℕ => if q ∣ d then y q else 2*(y q)^2) p.val) ≤ _
    rw [P.sum_coe_sort (fun q : ℕ => if q ∣ d then y q else 2*(y q)^2)]
    apply le_trans _ (hsum.trans (by gcongr; exact card_le_card hQ))
    apply sum_le_sum
    intro p hp
    simp [Q,hp,y]
  have HE : ‖(z:ℂ) - ∏ i, ∫ x, f i x ∂μ‖ ≤
      (∏ i, A i)*(Real.exp (1/100+(j:ℝ)/4)-1) :=
    Hfin.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hcharges) _)
      (prod_nonneg fun i _ => hA i))
  refine ⟨?_, marked_mass_upper hc hδ hδN _ m hmark hsa HE⟩
  intro hd1
  have hm0 (i : I) : l i = [] := by simp [l,hd1,markList]
  have hzero i : ‖(∫ x, f i x ∂μ)-(c:ℂ)‖ ≤ δ := by
    simpa [f,hm0,markedMultiplier,markedAmplitude,μ,L,c,δ,Y] using (hT i).1
  change c^N/2 ≤ z
  apply unmarked_mass_lower hc hδ hδN _ hzero
  have hj0 : j=0 := by simp [j,hd1]
  simpa only [A,m,hm0,List.length_nil,pow_zero,one_mul,prod_const,card_univ,hj0,
    Nat.cast_zero,zero_div,add_zero] using HE

/-- Repair of the wide squarefree input, including primes below the sieve radius. -/
theorem wide_squarefree_repaired : WideSquarefree := by
  classical
  apply wide_of_complete_bound (C := 32) (by norm_num)
  filter_upwards [complete_mean_mass_bounds,eventually_ge_atTop 2] with b hh hb k hk hkb P hP _
  let d := P.prod id
  have hsq : Squarefree d := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq
    have he := primeMod_val (P:=P) (fun p hp => (hP p hp).1) (fun _ => 1) q
    have hd := Nat.pos_of_ne_zero (show d ≠ 0 by exact ne_of_gt (prod_pos fun p hp => (hP p hp).1.pos))
    have hval : d.factorization q ≤ 1 := by
      change ((P.prod id).factorization q) ≤ 1
      simpa [primeMod] using he.le.trans (show (if q ∈ P then (1:ℕ) else 0) ≤ 1 by split_ifs <;> omega)
    intro h
    have hh2 : 2 ≤ d.factorization q := (hq.pow_dvd_iff_le_factorization hd.ne').mp (by simpa [sq] using h)
    omega
  have hpr : d.primeFactors = P := Nat.primeFactors_prod (fun p hp => (hP p hp).1)
  have h0 := (hh k 1 (by simp) (by simp)).1 rfl
  have h1 := (hh k d hsq (fun q hq => (hP q (hpr ▸ hq)).2)).2
  simp only [forcedCompleteMean_one, Nat.cast_one, mul_one] at h0
  rw [hpr] at h1
  by_cases hem : P = ∅
  · simp [hem, forcedCompleteMean_one]
  have hp : 1 ≤ P.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
  have hscale := normalizationScalar_pos hb
  have hc : 0 ≤ completeMean b := by
    have he : 0 ≤ (∫ u in Set.Ioi 0, (deriv cutoff u)^2)^Fintype.card (sieveShifts b) :=
      pow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _
    by_contra! h
    nlinarith only [h0,he,mul_neg_of_pos_of_neg hscale h]
  have he : (4:ℝ)*8^P.card ≤ 32^P.card := by
    rw [show (32:ℝ)=4*8 by norm_num,mul_pow]
    gcongr
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hp
  apply le_of_mul_le_mul_left (a := normalizationScalar b) _ hscale
  calc
    _ ≤ 2*8^P.card*(∫ u in Set.Ioi 0, (deriv cutoff u)^2)^Fintype.card (sieveShifts b) := by
      simpa only [mul_assoc,d] using h1
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 4*(8:ℝ)^P.card),
        mul_le_mul_of_nonneg_right he (mul_nonneg hscale.le hc)]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset Real Filter

/-- The prime factors of the factorial give a uniform weighted reciprocal sum. -/
private lemma prime_log_recip_le {n : ℕ} (hn : 0<n) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p≤n) :
    (∑ p ∈ P, log p / p) ≤ 2*log n := by
  have hterm (p : ℕ) (hP : p ∈ P) : (n:ℝ)*(log p / p) ≤
      2*((Nat.factorial n).factorization p : ℝ)*log p := by
    obtain ⟨hprime,hle⟩ := hp p hP
    have hquot : n/p ≤ (Nat.factorial n).factorization p := by
      rw [Nat.factorization_factorial hprime (show Nat.log p n < Nat.log p n + 2 by omega)]
      simpa using (Finset.single_le_sum (f:=fun j => n/p^j) (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n+2) by simp))
    have hq1 : 1≤n/p := Nat.div_pos hle hprime.pos
    have hprod : n≤ 2*((Nat.factorial n).factorization p)*p := calc
      n = n%p+p*(n/p) := (Nat.mod_add_div _ _).symm
      _ ≤ p + p*(n/p) := Nat.add_le_add_right (Nat.mod_lt _ hprime.pos).le _
      _ ≤ 2*((Nat.factorial n).factorization p)*p := by
        nlinarith [Nat.mul_le_mul_left p hq1, Nat.mul_le_mul_left p hquot]
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
    have hl := log_nonneg (show (1:ℝ)≤p by exact_mod_cast hprime.one_le)
    have hb : (n:ℝ) ≤ 2*((Nat.factorial n).factorization p : ℝ)*p := by exact_mod_cast hprod
    calc
      _ = ((n:ℝ)/p)*log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp0).mpr hb) hl
  have hsub : P ⊆ (Nat.factorial n).primeFactors := fun p hP => Nat.mem_primeFactors.mpr
    ⟨(hp p hP).1,Nat.dvd_factorial (hp p hP).1.pos (hp p hP).2, n.factorial_ne_zero⟩
  have hsum : ∑ p ∈ P, ((Nat.factorial n).factorization p : ℝ)*log p ≤ log (Nat.factorial n) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p h _ => mul_nonneg (by positivity) (log_nonneg ?_))
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le
  have hf : log (Nat.factorial n) ≤ (n:ℝ)*log n := by
    have h := log_le_log (by exact_mod_cast Nat.factorial_pos n : (0:ℝ)<Nat.factorial n)
        (by exact_mod_cast n.factorial_le_pow : (Nat.factorial n:ℝ) ≤ (n:ℝ)^n)
    simpa only [log_pow] using h
  apply (le_of_mul_le_mul_left ?_ (by exact_mod_cast hn : (0:ℝ)<n))
  rw [Finset.mul_sum]
  refine (sum_le_sum hterm).trans ?_
  simp_rw [mul_assoc,←Finset.mul_sum]
  linarith

/-- The weighted one-prime sum in the repaired inner correlation estimate. -/
theorem eventually_weighted_prime_sum : ∀ᶠ w : ℝ in atTop, ∀ R ≥ w, ∀ V ≥ (1:ℝ),
    ∑ p ∈ primeBand w R, min 2 (V * log p / log R) / p ≤ 10*(1+log V) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventually_primeReciprocals_le
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (exp 1)] with w hw hwe R hR V hV
  let y:=exp (log R/V)
  let z:=max w y
  let P:=primeBand w R
  let U:=P.filter (fun p : ℕ => (p:ℝ)≤y)
  let T:=P.filter (fun p : ℕ => ¬(p:ℝ)≤y)
  have hpV : 0<V := by linarith
  have hpR : 0<R := (exp_pos _).trans_le (hwe.trans hR)
  have hLR : 1 ≤ log R := by simpa using log_le_log (exp_pos _) (hwe.trans hR)
  have hLRp : 0<log R := by linarith
  have hy : 1≤y := one_le_exp (by positivity)
  have hyR : y≤R := by
    dsimp [y]; rw [← Real.le_log_iff_exp_le hpR]; exact div_le_self hLRp.le hV
  have hzR : z≤R := max_le hR hyR
  have hly : log y = log R/V := log_exp _
  have low := prime_log_recip_le (n:=⌊y⌋₊) (Nat.floor_pos.mpr hy) U (fun p hp =>
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,Nat.le_floor (mem_filter.mp hp).2⟩)
  have hlow : (V/log R)*(∑ p ∈ U,log p/p) ≤ 2 := by
    have hn : 0 < (⌊y⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hy
    have hN := Real.log_le_log hn (Nat.floor_le (by linarith : 0≤y))
    calc
      _ ≤ (V/log R)*(2*log y) := mul_le_mul_of_nonneg_left (low.trans (by linarith)) (by positivity)
      _ = 2 := by rw [hly]; field_simp
  have hsub : T ⊆ primeBand z R := by
    intro p hp
    obtain ⟨hin,hpy⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hin).2
    have had := mem_Ioc.mp (mem_filter.mp hin).1
    have hpw := (Nat.floor_lt' hpr.ne_zero).mp had.1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt' hpr.ne_zero).mpr (max_lt hpw (not_le.mp hpy)),had.2⟩,hpr⟩
  have hhi : (∑ p ∈ T,(p:ℝ)⁻¹) ≤ 4*(1+log V) := by
    have hfull : ∑ p ∈ primeBand z R,(p:ℝ)⁻¹ = primeReciprocals z R := by
      simp only [primeBand,Finset.sum_filter,primeReciprocals]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp_all
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [hfull]
    have hr := hM z (hw.trans (le_max_left _ _)) R hzR
    have hh : log (log R) - log (log z) ≤ log V := by
      have hl := log_le_log (exp_pos _) (show exp (log R/V)≤z from le_max_right _ _)
      rw [log_exp] at hl
      have hhl := log_le_log (div_pos hLRp hpV) hl
      rw [log_div hLRp.ne' hpV.ne'] at hhl
      linarith
    have hD : log 4 + 1 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have hD0 : 0≤log 4 + 1 := by positivity
    have hsum := div_le_self hD0 hLR
    have hVlog := log_nonneg hV
    refine hr.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hh hD0, mul_le_mul_of_nonneg_right hD hVlog]
  calc
    _ ≤ ∑ p ∈ P, (if (p:ℝ)≤y then (V/log R)*(log p/p) else 2*(p:ℝ)⁻¹) := by
      apply sum_le_sum
      intro p hp
      split_ifs
      · calc
          _ ≤ (V*log p/log R)/p := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = _ := by ring
      · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity : 0≤(p:ℝ))).trans_eq (by ring)
    _ = (V/log R)*(∑ p ∈ U, log p / p) + 2 * (∑ p ∈ T, (p:ℝ)⁻¹) := by
      rw [Finset.sum_ite, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith [log_nonneg hV]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Set Filter Real

lemma log_moment_point (s : ℕ) (hs : 3 ≤ s) (t : ℝ) :
    (1+log (1+|t|))^s * exp (-sqrt |t|/8) ≤
      (14*log s)^s * exp (-sqrt |t|/16) := by
  let u:=sqrt |t|
  let S := (s:ℝ)
  have hS : 3 ≤ S := by dsimp [S]; exact_mod_cast hs
  have hSp : 0 < S := by linarith
  have hu : 0 ≤ u := sqrt_nonneg _
  have hu2 : u^2=|t| := sq_sqrt (abs_nonneg _)
  have hslog : 1/2 ≤ log S := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤S)
    norm_num at h; linarith
  have hlog2 : log 2 ≤ log S := log_le_log (by norm_num) (by linarith)
  have hlog32 : log (32:ℝ)≤5*log S := by
    rw [show (32:ℝ)=2^5 by norm_num,log_pow]; norm_num; linarith
  have hl : log (1+|t|) ≤ 2*log (1+u) := by
    calc
      _ ≤ log ((1+u)^2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_pow]; norm_num
  have hlow : 1+u ≤ (32*S)*(1+u/(32*S)) := by field_simp [hSp.ne']; nlinarith
  have hlog : log (1+u) ≤ log 32 + log S + u/(32*S) := calc
    _ ≤ log ((32*S)*(1+u/(32*S))) := log_le_log (by positivity) hlow
    _ = log 32 + log S + log (1+u/(32*S)) := by
      rw [log_mul (by positivity : (32:ℝ)*S≠0) (by positivity),log_mul (by norm_num : (32:ℝ)≠0) hSp.ne']
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by positivity : 0<1+u/(32*S))]
  have hpre : 1+log (1+|t|) ≤ (14*log S)*exp (u/(16*S)) := by
    have hp := add_one_le_exp (u/(16*S))
    have h0 : 0 ≤ u/(16*S) := by positivity
    have he : u/(32*S)*2 = u/(16*S) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0≤14*log S),
      mul_nonneg h0 (show 0≤14*log S-1 by linarith)]
  have hpow := pow_le_pow_left₀ (by linarith [log_nonneg (by linarith [abs_nonneg t] : 1≤1+|t|)]) hpre s
  rw [mul_pow,← Real.exp_nat_mul,show (s:ℝ)*(u/(16*S))=u/16 by dsimp [S] at *; field_simp [hSp.ne']] at hpow
  refine (mul_le_mul_of_nonneg_right hpow (exp_pos _).le).trans_eq ?_
  change (14*log S)^s * exp (u/16) * exp (-u/8) = (14*log S)^s * exp (-u/16)
  rw [mul_assoc,← exp_add]; congr 2; ring

private noncomputable def momentEnvelope (t : ℝ) := (1+|t|)*exp (-sqrt |t|/16)

private lemma momentEnvelope_integrable : Integrable momentEnvelope := by
  have h₀ := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(0:ℝ)) (by norm_num)
    (p:=(1/2:ℝ)) (by norm_num) (b:=(1/16:ℝ)) (by norm_num)
  have h₁ := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(1:ℝ)) (by norm_num)
    (p:=(1/2:ℝ)) (by norm_num) (b:=(1/16:ℝ)) (by norm_num)
  have h : IntegrableOn momentEnvelope (Ioi 0) := by
    refine (h₀.add h₁).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    change x^(0:ℝ)*exp (-(1/16)*x^(1/2:ℝ)) + x^(1:ℝ)*exp (-(1/16)*x^(1/2:ℝ)) = (1+|x|)*exp (-sqrt |x|/16)
    rw [abs_of_pos hx', rpow_zero, rpow_one, sqrt_eq_rpow]
    ring_nf
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,h⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  change IntegrableOn (fun x : ℝ => (1+|x|)*exp (-sqrt |x|/16)) (Ioi (0:ℝ)) volume at h
  simpa [Function.comp_def,momentEnvelope, neg_preimage,neg_Iio] using h

/-- The actual one-shift kernel has log moments of order `(C log s)^s`.
The estimate keeps opposite frequencies, where the kernel denominator is smallest. -/
theorem actual_kernel_log_moment : ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 3 ≤ s →
    (∫ p : ℝ × ℝ, ‖cutoffAmplitude p.1 * cutoffAmplitude p.2 /
       (laplaceExponent p.1 + laplaceExponent p.2)‖ * (1+log (1+|p.1|))^s ∂volume.prod volume) ≤
       (C*log s)^s := by
  obtain ⟨D,hD,hdec⟩ := angularSpectrum_decay
  let J := ∫ p : ℝ × ℝ, momentEnvelope p.1 * momentEnvelope p.2 ∂volume.prod volume
  let K := max 1 (D^2 * J)
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨14*K,by positivity [show 0<K by linarith],?_⟩
  intro s hs
  have hlog : 0 ≤ log s := log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
  have ha (t : ℝ) : ‖cutoffAmplitude t‖ ≤ D*(1+|t|)*exp (-sqrt |t|/8) := by
    unfold cutoffAmplitude laplaceExponent
    rw [norm_mul]
    have he := norm_add_le (1:ℂ) (Complex.I*t)
    simp only [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
    exact (mul_le_mul he (hdec t) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ham (t : ℝ) : ‖cutoffAmplitude t‖ * (1+log (1+|t|))^s ≤
      (14*log s)^s * D * momentEnvelope t := by
    have hL : 0 ≤ log (1+|t|) := log_nonneg (by linarith [abs_nonneg t])
    refine (mul_le_mul_of_nonneg_right (ha t) (by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_left (log_moment_point s hs t) (by positivity : 0≤D*(1+|t|))
    dsimp [momentEnvelope]; linarith
  have hau (t : ℝ) : ‖cutoffAmplitude t‖ ≤ D * momentEnvelope t := by
    refine (ha t).trans ?_
    dsimp [momentEnvelope]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    linarith [sqrt_nonneg |t|]
  have hm0 (t : ℝ) : 0 ≤ momentEnvelope t := by dsimp [momentEnvelope]; positivity
  have href := (momentEnvelope_integrable.mul_prod momentEnvelope_integrable).const_mul ((14*log s)^s * D^2)
  have hbound (p : ℝ × ℝ) : ‖cutoffAmplitude p.1 * cutoffAmplitude p.2 /
       (laplaceExponent p.1 + laplaceExponent p.2)‖ * (1+log (1+|p.1|))^s ≤
       ((14*log s)^s*D^2) * (momentEnvelope p.1 * momentEnvelope p.2) := by
    have hden : 1 ≤ ‖laplaceExponent p.1 + laplaceExponent p.2‖ := by
      have h := Complex.re_le_norm (laplaceExponent p.1+laplaceExponent p.2)
      have he : (laplaceExponent p.1+laplaceExponent p.2).re = 2 := by norm_num [laplaceExponent,Complex.mul_re]
      rw [he] at h
      linarith
    have hl : 0≤log (1+|p.1|) := log_nonneg (by linarith [abs_nonneg p.1])
    rw [norm_div,norm_mul]
    refine (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)).trans ?_
    have hh := mul_le_mul (ham p.1) (hau p.2) (norm_nonneg _) (by positivity [hm0 p.1])
    linarith
  have hInt := integral_mono_of_nonneg (μ:=volume.prod volume)
    (f:=fun p : ℝ × ℝ => ‖cutoffAmplitude p.1 * cutoffAmplitude p.2 /
       (laplaceExponent p.1 + laplaceExponent p.2)‖ * (1+log (1+|p.1|))^s)
    (Eventually.of_forall fun p => by
      have h := log_nonneg (by linarith [abs_nonneg p.1] : 1≤1+|p.1|); positivity)
    href (Eventually.of_forall hbound)
  refine hInt.trans ?_
  rw [integral_const_mul]
  have hkpow : D^2*J ≤ K^s := by
    exact (le_max_right _ _).trans (le_self_pow₀ hK (by omega : s≠0))
  have hh := mul_le_mul_of_nonneg_left hkpow (by positivity : 0≤(14*log s)^s)
  change (14*log s)^s * D^2 * J ≤ _
  calc
    _ = (14*log s)^s*(D^2*J) := by ring
    _ ≤ _ := hh
    _ = _ := by rw [←mul_pow]; congr 1; ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter Real MeasureTheory Set
open scoped Topology

private noncomputable def polynomialEnvelope (t : ℝ) := (1+|t|^25)*exp (-sqrt |t|/16)

private lemma polynomialEnvelope_integrable : Integrable polynomialEnvelope := by
  have h₀ := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(0:ℝ)) (by norm_num)
    (p:=(1/2:ℝ)) (by norm_num) (b:=(1/16:ℝ)) (by norm_num)
  have h₁ := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(25:ℝ)) (by norm_num)
    (p:=(1/2:ℝ)) (by norm_num) (b:=(1/16:ℝ)) (by norm_num)
  have h : IntegrableOn polynomialEnvelope (Ioi 0) := by
    refine (h₀.add h₁).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    change x^(0:ℝ)*exp (-(1/16)*x^(1/2:ℝ)) + x^(25:ℝ)*exp (-(1/16)*x^(1/2:ℝ)) = _
    dsimp only [polynomialEnvelope]
    rw [abs_of_pos hx',rpow_zero, sqrt_eq_rpow, show x^(25:ℝ)=x^(25:ℕ) by norm_cast]
    ring_nf
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,h⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
       (Homeomorph.neg ℝ).measurableEmbedding]
  change IntegrableOn (fun x : ℝ => (1+|x|^25)*exp (-sqrt |x|/16)) (Ioi (0:ℝ)) volume at h
  simpa [Function.comp_def,polynomialEnvelope,neg_preimage,neg_Iio] using h

/-- Global one-shift envelope for weighting the sum over marked tuples. -/
theorem eventual_global_polynomial :
    ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ L^(1/1000:ℝ) → ∀ p : ℝ×ℝ,
      ‖normalizedSingleProduct L i p‖ ≤ 3*(1+max |p.1| |p.2|)^25 := by
  filter_upwards [global_lau_kernel_error,eventually_ge_atTop (20:ℝ)] with L hr hL i hi hiK p
  let R := max |p.1| |p.2|
  let H := energyKernel laplaceExponent p
  have h1 := le_max_left |p.1| |p.2|
  have h2 := le_max_right |p.1| |p.2|
  have hR : 0 ≤ R := (abs_nonneg _).trans h1
  have hL0 : 0<L := by linarith
  have hf (t : ℝ) : ‖laplaceExponent t‖ ≤ 1+|t| := by
    simpa [laplaceExponent,norm_mul] using norm_add_le (1:ℂ) (Complex.I*(t:ℂ))
  have hd : 1 ≤ ‖laplaceExponent p.1+laplaceExponent p.2‖ := by
    have he : (laplaceExponent p.1+laplaceExponent p.2).re=2 := by
      simp [laplaceExponent,Complex.mul_re]; norm_num
    linarith [Complex.re_le_norm (laplaceExponent p.1+laplaceExponent p.2)]
  have hH : ‖H‖ ≤ (1+R)^25 := by
    dsimp only [H,energyKernel]; rw [norm_div,norm_mul]
    refine (div_le_self (by positivity) hd).trans ?_
    calc
      _ ≤ (1+R)*(1+R) := mul_le_mul ((hf _).trans (add_le_add_right h1 _))
        ((hf _).trans (add_le_add_right h2 _)) (norm_nonneg _) (by positivity)
      _ = (1+R)^2 := (pow_two _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hε : L^(-(69/100):ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have ha : 9/L ≤ 1 := (div_le_one hL0).mpr (by linarith)
  have herr := hr i hi hiK p
  have hh := norm_le_norm_sub_add (normalizedSingleProduct L i p) H
  change ‖normalizedSingleProduct L i p - H‖ ≤ L^(-(69/100):ℝ)*‖H‖ + 9/L*(1+R)^25 at herr
  linarith [mul_le_of_le_one_left (norm_nonneg H) hε,
    mul_le_of_le_one_left (show 0 ≤ (1+R)^25 by positivity) ha]

private theorem polynomialEnvelope_pair (p : ℝ×ℝ) :
    (1+max |p.1| |p.2|)^25 ≤ 2^25*((1+|p.1|^25)*(1+|p.2|^25)) := by
  let R := max |p.1| |p.2|
  have h0 : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  have hx : 0 ≤ |p.1|^25 := pow_nonneg (abs_nonneg _) _
  have hy : 0 ≤ |p.2|^25 := pow_nonneg (abs_nonneg _) _
  have hxy := mul_nonneg hx hy
  have hR : R^25 ≤ (1+|p.1|^25)*(1+|p.2|^25) := by
    rcases le_total |p.1| |p.2| with h|h
    · rw [show R=|p.2| from max_eq_right h]; nlinarith
    · rw [show R=|p.1| from max_eq_left h]; nlinarith
  change (1+R)^25 ≤ _
  rcases le_total R 1 with h|h
  · calc
      (1+R)^25 ≤ (2:ℝ)^25 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 2^25*((1+|p.1|^25)*(1+|p.2|^25)) := by nlinarith
  · calc
      _ ≤ (2*R)^25 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2^25*R^25 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by norm_num)

/-- The absolute one-shift Euler integrals retain Lau's logarithmic moment
after any sufficiently large finite prime truncation. -/
theorem finite_weighted_log_moment :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ L^(1/1000:ℝ) →
      ∀ s : ℕ, 3 ≤ s → ∀ᶠ T : Finset Nat.Primes in atTop,
        (∫ p : ℝ×ℝ, ‖finiteWeightedSingle angularSpectrum L i T p‖ *
            (1+log (1+|p.1|))^s ∂volume.prod volume) ≤ (C*log s)^s := by
  obtain ⟨D,hD,hdec⟩ := angularSpectrum_decay
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let M (p : ℝ×ℝ) := polynomialEnvelope p.1 * polynomialEnvelope p.2
  let A := 3*2^25*D^2
  let J := ∫ p, M p ∂μ
  let R := max 1 (A*J)
  have hR : 1 ≤ R := le_max_left _ _
  have hA : 0 < A := by dsimp [A]; positivity
  have hI : Integrable M μ := polynomialEnvelope_integrable.mul_prod polynomialEnvelope_integrable
  have hNN (t : ℝ) : 0 ≤ polynomialEnvelope t := by dsimp [polynomialEnvelope]; positivity
  refine ⟨28*R, by positivity [show 0<R by linarith], ?_⟩
  filter_upwards [eventual_global_polynomial,eventually_ge_atTop (20:ℝ)] with L hpoly hL i hi hiK s hs
  let Z (t : ℝ) := (1+log (1+|t|))^s
  let B := spectrumPair angularSpectrum
  let Wp := weightedSingleProduct angularSpectrum L i
  have hL0 : 0<L := by linarith
  have hspos : 0 < log s := Real.log_pos (by exact_mod_cast (show 1<s by omega))
  have hz (t : ℝ) : 0 ≤ Z t := by
    have he : 0 ≤ log (1+|t|) := log_nonneg (by linarith [abs_nonneg t])
    dsimp [Z]; positivity
  have hM (p : ℝ×ℝ) :
      (3*(1+max |p.1| |p.2|)^25 * ‖B p‖)*Z p.1 ≤
        (A*(14*log s)^s)*M p := by
    have hx := log_moment_point s hs p.1
    have hy : exp (-sqrt |p.2|/8) ≤ exp (-sqrt |p.2|/16) :=
      exp_le_exp.mpr (by linarith [sqrt_nonneg |p.2|])
    have h1 : ‖angularSpectrum p.1‖ * Z p.1 ≤ (14*log s)^s*D*exp (-sqrt |p.1|/16) := by
      refine (mul_le_mul_of_nonneg_right (hdec _) (hz _)).trans ?_
      dsimp only [Z]
      linarith only [mul_le_mul_of_nonneg_left hx hD.le]
    have h2 := (hdec p.2).trans (mul_le_mul_of_nonneg_left hy hD.le)
    change (3*(1+max |p.1| |p.2|)^25 * ‖angularSpectrum p.1 * angularSpectrum p.2‖)*Z p.1 ≤ _
    rw [norm_mul]
    calc
      _ = 3*(1+max |p.1| |p.2|)^25*(‖angularSpectrum p.1‖*Z p.1)*‖angularSpectrum p.2‖ := by ring
      _ ≤ 3*(2^25*((1+|p.1|^25)*(1+|p.2|^25)))*((14*log s)^s*D*exp (-sqrt |p.1|/16))*
            (D*exp (-sqrt |p.2|/16)) := by
        gcongr <;> first | exact polynomialEnvelope_pair p | positivity [hz p.1]
      _ = _ := by dsimp [A,M,polynomialEnvelope]; ring
  have hmajor (p : ℝ×ℝ) : ‖Wp p‖*Z p.1 ≤ (A*(14*log s)^s)*M p := by
    change ‖normalizedSingleProduct L i p * B p‖ * Z p.1 ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpoly i hi hiK p)
      (norm_nonneg _)) (hz _)).trans (hM p)
  have hint : (∫ p, ‖Wp p‖*Z p.1 ∂μ) ≤ (14*R*log s)^s := by
    have hu := integral_mono_of_nonneg (μ:=μ) (f:=fun p => ‖Wp p‖*Z p.1)
      (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hz _))
      (hI.const_mul (A*(14*log s)^s)) (Eventually.of_forall hmajor)
    rw [integral_const_mul] at hu
    have hpow := (le_max_right 1 (A*J)).trans (le_self_pow₀ hR (by omega : s≠0))
    change _ ≤ (A*(14*log s)^s)*J at hu
    refine hu.trans ?_
    change A*J ≤ R^s at hpow
    calc
      _ = (14*log s)^s*(A*J) := by ring
      _ ≤ (14*log s)^s*R^s := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  let ℓ := L/(100*(i:ℝ)^50)
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hB (p : ℝ×ℝ) : ‖B p‖ * Z p.1 ≤ (A*(14*log s)^s)*M p := by
    apply le_trans ?_ (hM p)
    apply mul_le_mul_of_nonneg_right _ (hz _)
    apply le_mul_of_one_le_left (norm_nonneg _)
    nlinarith [one_le_pow₀ (n:=25) (show 1 ≤ 1+max |p.1| |p.2| by linarith [(abs_nonneg p.1).trans (le_max_left |p.1| |p.2|)])]
  have hbc : Integrable (fun p : ℝ×ℝ => B p * ((Z p.1:ℝ):ℂ)) μ := by
    refine (hI.const_mul (A*(14*log s)^s)).mono' ?_ (Eventually.of_forall fun p => ?_)
    · apply Measurable.aestronglyMeasurable
      change Measurable (fun p : ℝ×ℝ => (angularSpectrum p.1*angularSpectrum p.2)*((Z p.1:ℝ):ℂ))
      unfold Z; fun_prop
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hz _)]
      exact hB p
  have hr (t : ℝ) : 1/ℓ ≤ (lauFrequency L i t).re := by
    rw [lauFrequency,Complex.div_ofReal_re]; simp [Complex.mul_re,ℓ]
  have hc (f : ℝ×ℝ → ℝ) (hf : Measurable f) : Measurable (fun p => lauFrequency L i (f p)) := by
    unfold lauFrequency; fun_prop
  have H := (single_shift_integral_convergence (μ := μ) ⌊(3/20:ℝ)*L⌋₊ (1/ℓ)
    (by positivity) (fun p : ℝ×ℝ => lauFrequency L i p.1) (fun p : ℝ×ℝ => lauFrequency L i p.2)
    (hc _ measurable_fst) (hc _ measurable_snd) (fun p => hr _) (fun p => hr _) _
    (hbc.const_mul (ℓ:ℂ))).2
  have hlim : Tendsto (fun T : Finset Nat.Primes => ∫ p, ‖finiteWeightedSingle angularSpectrum L i T p‖*Z p.1 ∂μ)
      atTop (𝓝 (∫ p, ‖Wp p‖*Z p.1 ∂μ)) := by
    simpa only [Wp,finiteWeightedSingle,weightedSingleProduct,normalizedSingleProduct,ℓ,B,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hz _),mul_assoc,mul_comm,mul_left_comm] using H
  apply hlim.eventually_le_const
  refine hint.trans_lt (pow_lt_pow_left₀ ?_ (by positivity [show 0 < R by linarith]) (by omega))
  nlinarith only [mul_pos (show 0<R by linarith) hspos]

end Erdos413.Lau.Repair

namespace Erdos413.Lau

open Finset Filter

/-- The number of ordered inner tuples is below the CRT level. -/
theorem innerTuple_level {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hkS : k ∈ sieveShifts b) :
    (Fintype.card (Fin (order k) ↪ primeBand (wCut b) (rCut b k)) : ℝ) ≤
      (scale b:ℝ)^(1/10:ℝ) := by
  classical
  let B := primeBand (wCut b) (rCut b k)
  let x : ℝ := scale b
  have hx : 0 < x := by dsimp [x,scale]; positivity
  have hL : 0 ≤ Real.log x := Real.log_natCast_nonneg _
  have hcut := (Nat.cast_le.mpr (Finset.mem_Icc.mp (show k ∈ Finset.Icc 1 _ from hkS)).2).trans
    (Nat.floor_le (Real.rpow_nonneg hL (1/1000:ℝ)))
  have hcard : (Fintype.card B:ℝ) ≤ rCut b k := by
    have hc : B.card ≤ ⌊rCut b k⌋₊ := (Finset.card_filter_le _ _).trans (by
      rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    exact (by exact_mod_cast (by simpa only [Fintype.card_coe] using hc : Fintype.card B ≤ _) : (Fintype.card B:ℝ) ≤ ⌊rCut b k⌋₊).trans
      (Nat.floor_le ((one_lt_rCut hb hkS).le.trans' zero_le_one))
  let e : (Fin (order k) ↪ B) ↪ (Fin (order k) → B) := ⟨fun f => f, fun _ _ h => DFunLike.ext' h⟩
  have ht := Fintype.card_le_of_injective e e.injective
  have hn : (order k : ℝ) ≤ 10*(k:ℝ)^50 := by
    have hh := (order_scale hk).2
    have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ (k:ℝ)) (by decide : 2 ≤ 50)
    nlinarith [Real.log_le_self (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg k)]
  calc
    _ ≤ (Fintype.card B : ℝ)^(order k) := by exact_mod_cast (by simpa using ht :
      Fintype.card (Fin (order k) ↪ B) ≤ (Fintype.card B)^(order k))
    _ ≤ (rCut b k)^(order k) := pow_le_pow_left₀ (by positivity) hcard _
    _ ≤ _ := by
      rw [rCut,ite_eq_left hcut, ← Real.exp_nat_mul,Real.rpow_def_of_pos hx]
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 100*(k:ℝ)^50)]
      nlinarith [mul_le_mul_of_nonneg_right hn hL]

private lemma innerRaw_le {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b)
    (f : Fin (order k) ↪ primeBand (wCut b) (rCut b k)) :
    FourthTail.event (support b) (rawWeight b) (fun n => ∀ i, (f i).val ∣ n-k) ≤
      (((scale b:ℝ)+1)/fourthMod b) * forcedCompleteMean b k (∏ i, (f i).val) +
        (scale b:ℝ)^(1/25:ℝ) := by
  classical
  let e : Fin (order k) ↪ ℕ := f.trans ⟨Subtype.val,Subtype.val_injective⟩
  let P := Finset.univ.map e
  have hp q (hq : q ∈ P) : q.Prime ∧ ⌊wCut b⌋₊ < q := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp (f i).property
    exact ⟨hp,(Finset.mem_Ioc.mp h).1⟩
  have hprod : P.prod id = ∏ i, (f i).val := by simp [P,e]
  have hdiv (n : ℕ) (h : ∀ i, (f i).val ∣ n-k) : P.prod id ∣ n-k := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Repair.modEq_prod_primes _ (fun p h => (hp p h).1)
    intro p hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
    exact Nat.modEq_zero_iff_dvd.mpr (h i)
  have hd : 0 < P.prod id := Finset.prod_pos fun p h => (hp p h).1.pos
  have hw : (fourthMod b).Coprime (P.prod id) := by
    unfold fourthMod primeMod
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_left
    obtain ⟨hq',hqp⟩ := Nat.mem_primesBelow.mp (show q ∈ (⌊wCut b⌋₊+1).primesBelow from hq)
    exact Nat.coprime_prod_right_iff.mpr fun p h => (Nat.coprime_primes hqp (hp _ h).1).mpr (by
      have := (hp _ h).2; omega)
  rw [←hprod]
  have hcmp := (abs_le.mp (forced_completeMean_error hb hk hd hw)).2
  rw [add_comm]
  apply le_trans _ (sub_le_iff_le_add.mp hcmp)
  unfold FourthTail.event
  apply sum_le_sum
  intro n _
  by_cases h : ∀ i, (f i).val ∣ n-k
  · rw [ite_eq_left h,ite_eq_left (hdiv n h)]
  · rw [ite_eq_right h]
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
    · rfl

/-- Repair of (C). A summed estimate for the complete means at active shifts
implies the exact probabilistic moment on every shift. -/
theorem inner_of_complete_bound {C : ℝ} (hC : 1 ≤ C)
    (H : ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b → k ∈ sieveShifts b →
      (∑ f : Fin (order k) ↪ primeBand (wCut b) (rCut b k),
        forcedCompleteMean b k (∏ i, (f i).val)) ≤
          (C*Real.log (order k))^(order k) * completeMean b) :
    ∃ D > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      (∑ f : Fin (order k) ↪ primeBand (wCut b) (rCut b k),
        FourthTail.event (support b) (weight b) (fun n => ∀ i, (f i).val ∣ n-k)) ≤
        (D * Real.log (order k))^(order k) := by
  classical
  refine ⟨3*C, by linarith, ?_⟩
  filter_upwards [H,normalization_input,eventually_ge_atTop 2] with b h hm hb k hk hkb
  let s := order k
  let B := primeBand (wCut b) (rCut b k)
  let U := Fin s ↪ B
  let x : ℝ := scale b
  let F := (x+1)/(fourthMod b:ℝ)
  let A := (C*Real.log s)^s
  have hs : 8 ≤ s := by dsimp [s,order]; omega
  have hlog : 1 ≤ Real.log s := by
    have he : Real.exp 1 ≤ (s:ℝ) := by
      have := Real.exp_one_lt_d9; have : (8:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    simpa using Real.log_le_log (Real.exp_pos _) he
  have hA : 1 ≤ A := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hlog)
  by_cases hactive : k ∈ sieveShifts b
  · have hx1 : 1 ≤ x := by dsimp [x,scale]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have hx := zero_lt_one.trans_le hx1
    have ht := (Real.rpow_pos_of_pos hx (7/20)).trans_le hm
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have hupper := (abs_le.mp (total_completeMean_error hb)).1
    change -(x^(1/25:ℝ)) ≤ total b - F*completeMean b at hupper
    have hE : x^(1/25:ℝ) ≤ total b :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/25:ℝ) ≤ 7/20)).trans hm
    have hmul : (Fintype.card U:ℝ) * x^(1/25:ℝ) ≤ total b := calc
      _ ≤ x^(1/10:ℝ)*x^(1/25:ℝ) := mul_le_mul_of_nonneg_right
        (innerTuple_level hb hk hactive) (Real.rpow_nonneg hx.le _)
      _ = x^(1/10+1/25:ℝ) := (Real.rpow_add hx _ _).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/10+1/25:ℝ) ≤ 7/20)).trans hm
    have hmeans := mul_le_mul_of_nonneg_left (h k hk hkb hactive) hF
    have hbase : F*completeMean b ≤ 2*total b := by linarith
    have hS := Finset.sum_le_sum (s := Finset.univ) fun (f : U) _ => innerRaw_le hb hkb f
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at hS
    simp_rw [normalized_event, ← Finset.sum_div]
    rw [div_le_iff₀ ht]
    have htail : 3*A ≤ (3*C*Real.log s)^s := calc
      _ ≤ (3:ℝ)^s*A := mul_le_mul_of_nonneg_right (by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
          (show 1 ≤ s by omega)) (by linarith)
      _ = _ := by rw [← mul_pow]; congr 1; ring
    have hfinal := mul_le_mul_of_nonneg_right htail ht.le
    dsimp only [A] at hfinal
    change _ ≤ (3*C*Real.log s)^s*total b
    apply le_trans hS
    change F*(∑ f : U, forcedCompleteMean b k (∏ i, (f i).val)) +
        (Fintype.card U:ℝ)*x^(1/25:ℝ) ≤ _
    change F*(∑ f : U, forcedCompleteMean b k (∏ i, (f i).val)) ≤ F*(A*completeMean b) at hmeans
    nlinarith only [hmeans,hmul,mul_le_mul_of_nonneg_left hbase (by linarith : 0 ≤ A),
      mul_le_mul_of_nonneg_right hA ht.le,show 3*A*total b ≤ (3*C*Real.log s)^s*total b from hfinal]
  · have hcut : ¬(k:ℝ) ≤ Real.log (scale b)^(1/1000:ℝ) := by
      intro he; apply hactive
      exact Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor he⟩
    have hr : rCut b k = wCut b := ite_eq_right hcut
    have hem : B = ∅ := by simp [B,primeBand,hr]
    have : IsEmpty U := ⟨fun f => by
      obtain ⟨a,hval⟩ := f (⟨0,by omega⟩ : Fin s)
      rw [hem] at hval
      exact Finset.notMem_empty _ hval⟩
    change (∑ f : U, _) ≤ _
    rw [Finset.sum_of_isEmpty]
    exact pow_nonneg (mul_nonneg (by linarith) (by linarith)) _


/-- The common normalization scalar cancels from the summed bound. -/
theorem inner_of_scaled_means {c : ℝ} (hc : 1 ≤ c)
    (hden : ∀ᶠ b : ℕ in atTop, c^(Fintype.card (sieveShifts b))/2 ≤
      Repair.normalizationScalar b * completeMean b)
    (HH : ∃ C > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b → k ∈ sieveShifts b →
      (∑ f : Fin (order k) ↪ primeBand (wCut b) (rCut b k),
        Repair.normalizationScalar b * forcedCompleteMean b k (∏ i, (f i).val)) ≤
          c^(Fintype.card (sieveShifts b)) * (C*Real.log (order k))^(order k)) :
    ∃ D > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      (∑ f : Fin (order k) ↪ primeBand (wCut b) (rCut b k),
        FourthTail.event (support b) (weight b) (fun n => ∀ i, (f i).val ∣ n-k)) ≤
        (D * Real.log (order k))^(order k) := by
  obtain ⟨C,hC,H⟩ := HH
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  have hCD : C ≤ D := le_max_right _ _
  apply inner_of_complete_bound (C := 2*D) (by linarith)
  filter_upwards [hden,H,eventually_ge_atTop 2] with b hden h hb k hk hkb hS
  let s := order k
  have hs : 1 ≤ s := by dsimp [s,order]; omega
  have hϵ : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs)
  let Z := Repair.normalizationScalar b
  let M := completeMean b
  let N := Fintype.card (sieveShifts b)
  have hZ : 0 < Z := Repair.normalizationScalar_pos hb
  have hcN : 0 ≤ c^N := pow_nonneg (by linarith) _
  change c^N/2 ≤ Z*M at hden
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Z*M) hZ
  have ha : 0 ≤ (D*Real.log s)^s := pow_nonneg (mul_nonneg (by linarith) hϵ) _
  have h0 := h k hk hkb hS
  rw [← Finset.mul_sum] at h0
  apply (mul_le_mul_iff_right₀ hZ).mp
  refine h0.trans ?_
  change c^N * (C*Real.log s)^s ≤ Z*((2*D*Real.log s)^s*M)
  have hup : (C*Real.log s)^s ≤ (D*Real.log s)^s :=
    pow_le_pow_left₀ (mul_nonneg hC.le hϵ) (mul_le_mul_of_nonneg_right hCD hϵ) _
  have htwo : (2:ℝ) ≤ (2:ℝ)^s := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
  have he : (2*D*Real.log s)^s = 2^s*(D*Real.log s)^s := by rw [mul_assoc,mul_pow]
  rw [he]
  apply (mul_le_mul_of_nonneg_left hup hcN).trans
  have hleft := mul_le_mul_of_nonneg_right (show c^N ≤ 2*(Z*M) by linarith) ha
  have hright := mul_le_mul_of_nonneg_right htwo (mul_nonneg (mul_nonneg hZ.le hM) ha)
  nlinarith only [hleft,hright]

end Erdos413.Lau

namespace Erdos413.Lau.Repair
open Filter MeasureTheory Finset

/-- Repair of (C). For an internal shift all marked primes affect the same
coordinate. Its whole absolute integral survives the other signed integrations. -/
theorem distinguished_row_bound :
    ∀ᶠ b : ℕ in atTop, ∀ (k : sieveShifts b) (d : ℕ), Squarefree d →
      (∀ p ∈ d.primeFactors, wCut b < (p:ℝ)) → ∀ᶠ T : Finset Nat.Primes in atTop,
      let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
      let N := Fintype.card (sieveShifts b)
      let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
      normalizationScalar b * d * forcedCompleteMean b k.val d ≤
        2 * (2:ℝ)^d.primeFactors.card * c^N *
        ∫ x, ‖finiteWeightedSingle angularSpectrum (Real.log (scale b)) k.val T x *
          markedMultiplier (markList k.val d k) x‖ ∂μ := by
  classical
  obtain ⟨B,hB,H⟩ := cutoff_finite_single_bounds
  have Hlog : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
    have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [scale,Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ)<100)
  filter_upwards [Hlog.eventually H, eventual_interaction_budget B hB,
      eventually_forcedMean_factored, eventually_separated_shifts,
      eventually_ge_atTop 2, Hlog.eventually_ge_atTop 100] with b hbShift hbudget hfact hsep hb hL k d hsq hd
  let I := sieveShifts b
  let N := Fintype.card I
  let L := Real.log (scale b)
  let W := ⌊wCut b⌋₊
  let Y := L^(1/1000:ℝ)
  let δ := 1/(100*(1+Y)^2)
  let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let l (i : I) := markList k d i
  let z := normalizationScalar b * d * forcedCompleteMean b k d
  let j := d.primeFactors.card
  have hc : 1 ≤ c := cutoff_energy_ge_one
  have hY : 0 ≤ Y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨hW,hN,h₂,h₁,hδN⟩ := hbudget
  have hi (i : I) : 1 ≤ i.val ∧ (i.val:ℝ) ≤ Y := by
    have ht := mem_Icc.mp (show i.val ∈ Icc 1 ⌊Y⌋₊ from i.property)
    exact ⟨ht.1,(Nat.cast_le.mpr ht.2).trans (Nat.floor_le hY)⟩
  have hsieve := (Filter.eventually_all.mpr (fun i : I =>
    hbShift i.val (hi i).1 (hi i).2 (l i) (markList_nonneg hb k d i)))
  filter_upwards [hsieve, hfact k d hsq hd] with T hT hrepr
  let P := largePrimeTrunc b T
  let Q := P.filter fun p => p ∣ d
  have hP p (hp : p ∈ P) : W < p :=
    (Nat.floor_lt' (largeTrunc_info hp).1.ne_zero).mpr (largeTrunc_info hp).2.1
  obtain ⟨hrow,hsum⟩ := interaction_charge_bound W N B hW hB h₂ h₁ P Q hP (filter_subset ..)
  have hQ : Q ⊆ d.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(largeTrunc_info (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,hsq.ne_zero⟩
  let f (i : I) (v : ℝ×ℝ) := finiteWeightedSingle angularSpectrum L i.val T v * markedMultiplier (l i) v
  let a (p : P) (i : I) (v : ℝ×ℝ) := shiftDefect p.val i v / (1-shiftDefect p.val i v)
  let u (p : P) := (4:ℝ)/p.val
  let Astar := ∫ x, ‖f k x‖ ∂μ
  let A (i : I) := if i = k then Astar else c+δ
  have hstar : 0 ≤ Astar := integral_nonneg fun _ => norm_nonneg _
  have hemp (i : I) (hne : i ≠ k) : l i = [] := by
    have hno : d.primeFactors.filter (fun p => k.val ≡ i.val [MOD p]) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp he
      apply hne
      apply Subtype.ext
      have hs := hsep p (hd p hp)
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (hs i),Nat.mod_eq_of_lt (hs k)] using he.symm
    simp [l,markList,hno]

  have hA i : 0 ≤ A i := by dsimp [A]; split_ifs <;> linarith
  have hg i : Integrable (f i) μ :=
    finite_marked_integrable _ _ _ (by dsimp [L]; linarith) (hi i).1 T (l i) (markList_nonneg hb k d i)
  have hsa i : ‖∫ x, f i x ∂μ‖ ≤ A i := by
    by_cases e : i = k
    · subst i; simpa [A,Astar] using (norm_integral_le_integral_norm (f k) (μ := μ))
    · have h := (hT i).2.1
      change ‖∫ x, f i x ∂μ‖ ≤ 4^(l i).length*(c+δ) at h
      simpa [A,e,hemp i e] using h
  have hab i : (∫ x, ‖f i x‖ ∂μ) ≤ B*A i := by
    by_cases e : i = k
    · subst i; simpa [A,Astar] using (le_mul_of_one_le_left hstar hB)
    · have hh := (hT i).2.2
      change (∫ x, ‖f i x‖ ∂μ) ≤ 4^(l i).length * B at hh
      rw [hemp i e] at hh
      simp only [List.length_nil,pow_zero,one_mul] at hh
      simpa [A,e] using hh.trans (le_mul_of_one_le_right (by linarith : 0 ≤ B) (by linarith : 1 ≤ c+δ))
  have hp12 (p : P) : 12 ≤ (p.val:ℝ) := by
    have hp := (largeTrunc_info p.property).2.1
    change 3/20*Real.log (scale b) < (p.val:ℝ) at hp
    linarith
  have hm i p : AEStronglyMeasurable (a p i) μ := by
    apply Measurable.aestronglyMeasurable
    unfold a shiftDefect mellinFactor
    fun_prop
  have Hfin := finite_euler_error (fun _ : I => μ) f A B hB hA hg hsa hab
    (fun p : P => decide (p.val ∣ d)) u (fun p => div_pos (by norm_num) (by linarith [hp12 p]))
    a (fun p i v => (interaction_norm_le (hp12 p) (shiftDefect_norm_le hb p.val i v)).2)
    (fun p i => hm i p) (fun p _ => (hrow p.val p.property).2)
  have heZ : (z:ℂ) = ∫ x : I → ℝ×ℝ, (∏ i, f i (x i)) *
      (∏ p : P, ∑ s : Finset I, interactionCoeff (decide (p.val ∣ d)) s.card * ∏ i ∈ s, a p i (x i))
      ∂Measure.pi (fun _ => μ) := by
    simp only [z,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [hrepr]
    apply integral_congr_ae
    filter_upwards with x
    apply congrArg ((∏ i, f i (x i)) * ·)
    exact (P.prod_coe_sort (fun p : ℕ => ∑ s : Finset I, interactionCoeff (decide (p∣d)) s.card *
      ∏ i ∈ s, shiftDefect p i (x i)/(1-shiftDefect p i (x i)))).symm
  rw [← heZ] at Hfin
  have hcharges : (∑ p : P, let y := (N:ℝ)*(B*u p)
        if decide (p.val ∣ d) then y else 2*y^2) ≤ 1/100 + (j:ℝ)/4 := by
    let y (p : ℕ) := (N:ℝ)*(B*(4/p))
    simp only [decide_eq_true_eq]
    change (∑ p : P, (fun q : ℕ => if q ∣ d then y q else 2*(y q)^2) p.val) ≤ _
    rw [P.sum_coe_sort (fun q : ℕ => if q ∣ d then y q else 2*(y q)^2)]
    apply le_trans _ (hsum.trans (by gcongr; exact card_le_card hQ))
    apply sum_le_sum
    intro p hp
    simp [Q,hp,y]
  have HE : ‖(z:ℂ) - ∏ i, ∫ x, f i x ∂μ‖ ≤
      (∏ i, A i)*(Real.exp (1/100+(j:ℝ)/4)-1) :=
    Hfin.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hcharges) _)
      (prod_nonneg fun i _ => hA i))
  have hprod : (∏ i, A i) ≤ Astar*(c+δ)^N := by
    rw [← prod_erase_mul univ A (mem_univ k)]
    have he : (∏ i ∈ univ.erase k, A i) = (c+δ)^(univ.erase k).card := by
      apply prod_eq_pow_card
      intro i hi
      simp [A,(mem_erase.mp hi).1]
    rw [he,show A k = Astar by simp [A],mul_comm]
    apply mul_le_mul_of_nonneg_left _ hstar
    exact pow_le_pow_right₀ (by linarith) (card_le_card (erase_subset ..))
  have hz := dist_triangle (z:ℂ) (∏ i, ∫ x, f i x ∂μ) 0
  simp only [dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs] at hz
  have hfn : ‖∏ i, ∫ x, f i x ∂μ‖ ≤ ∏ i, A i := by
    rw [norm_prod]; exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hsa i)
  have hlead : z ≤ (∏ i, A i)*Real.exp (1/100+(j:ℝ)/4) := by linarith [le_abs_self z]
  have he14 : Real.exp (1/4) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he : Real.exp (1/100+(j:ℝ)/4) ≤ (9/8)*(2:ℝ)^j := by
    rw [Real.exp_add,show (j:ℝ)/4=(j:ℝ)*(1/4) by ring,Real.exp_nat_mul]
    exact mul_le_mul exp_hundredth (pow_le_pow_left₀ (Real.exp_pos _).le he14 _) (by positivity) (by norm_num)
  change z ≤ 2*(2:ℝ)^j*c^N*Astar
  calc
    _ ≤ _ := hlead
    _ ≤ (Astar*(9/8*c^N))*(9/8*(2:ℝ)^j) :=
      mul_le_mul (hprod.trans (mul_le_mul_of_nonneg_left (perturbed_power hc hδ hδN) hstar))
        he (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^j)
      (pow_nonneg (by linarith : 0 ≤ c) N)) hstar]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset

/-- All primes of an ordered inner tuple hit the distinguished shift. Every
other shift has an empty list of marks once the large primes separate shifts. -/
theorem inner_tuple_marks {b s : ℕ} (a : sieveShifts b)
    (f : Fin s ↪ primeBand (wCut b) (rCut b a.val))
    (hsep : ∀ p : ℕ, wCut b < (p:ℝ) → ∀ i : sieveShifts b, i.val < p) :
    let d := ∏ j, (f j).val
    Squarefree d ∧ (∀ p ∈ d.primeFactors, wCut b < (p:ℝ)) ∧
    d.primeFactors.card = s ∧ (markList a.val d a).length = s ∧
    (∀ i : sieveShifts b, i ≠ a → markList a.val d i = []) ∧
    (∀ v : ℝ × ℝ, markedMultiplier (markList a.val d a) v =
      ∏ j, ((1-mellinFactor (Real.log (rCut b a.val)) v.1 (f j).val) *
        (1-mellinFactor (Real.log (rCut b a.val)) v.2 (f j).val))) := by
  classical
  intro d
  let e : Fin s ↪ ℕ := f.trans ⟨Subtype.val,Subtype.val_injective⟩
  let P := Finset.univ.map e
  have hP p (hp : p ∈ P) : p.Prime ∧ wCut b < (p:ℝ) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hm,hq⟩ := Finset.mem_filter.mp (f j).property
    exact ⟨hq,(Nat.floor_lt' hq.ne_zero).mp (Finset.mem_Ioc.mp hm).1⟩
  have hprod : P.prod id = d := by simp [P,e,d]
  have hprime : d.primeFactors = P := hprod ▸ Nat.primeFactors_prod (fun p hp => (hP p hp).1)
  have hpos : 0 < d := hprod ▸ Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have hsq : Squarefree d := by
    apply Nat.squarefree_of_factorization_le_one hpos.ne'
    intro p
    have hval := primeMod_val (P:=P) (fun q hq => (hP q hq).1) (fun _ => 1) p
    have he : primeMod P (fun _ => 1) = d := by simpa [primeMod] using hprod
    rw [he] at hval
    rw [hval]; split <;> omega
  have hw : ∀ p ∈ d.primeFactors, wCut b < (p:ℝ) := fun p hp => (hP p (hprime ▸ hp)).2
  have hc : d.primeFactors.card = s := by simp [hprime,P]
  refine ⟨hsq,hw,hc,?_,?_,?_⟩
  · simpa [markList,Nat.ModEq.refl] using hc
  · intro i hi
    have hz : (d.primeFactors.filter (fun p => a.val ≡ i.val [MOD p])) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp h
      change a.val % p = i.val % p at h
      rw [Nat.mod_eq_of_lt (hsep p (hw p hp) a), Nat.mod_eq_of_lt (hsep p (hw p hp) i)] at h
      exact hi (Subtype.ext h.symm)
    simp [markList,hz]
  · intro v
    rw [← markList_prod P a v hsq hprime.le (fun p hp => (hP p hp).1)]
    unfold P
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    have hd : e j ∣ d := Nat.dvd_of_mem_primeFactors
      (hprime.symm ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    simp only [markMultiplier,ite_eq_left (And.intro hd (Nat.ModEq.refl _))]
    rfl

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open MeasureTheory Filter Real
open scoped SchwartzMap

/-- Absolute integrability of every finite Euler logarithmic moment. -/
theorem finite_log_integrable (L : ℝ) (i : ℕ) (hL : 0 < L) (hi : 1 ≤ i)
    (T : Finset Nat.Primes) (s : ℕ) :
    Integrable (fun p : ℝ×ℝ => ‖finiteWeightedSingle angularSpectrum L i T p‖ *
      (1+log (1+|p.1|))^s) (volume.prod volume) := by
  let b := angularSpectrum
  let Z (t : ℝ) := (1+log (1+|t|))^s
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hz t : 0 ≤ Z t := by
    dsimp [Z]
    have h := log_nonneg (by linarith [abs_nonneg t] : 1 ≤ 1+|t|)
    positivity
  have hZ (t : ℝ) : Z t ≤ 2^s*(1+|t|^s) := by
    have hl : log (1+|t|) ≤ |t| := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+|t|)]
    have h0 : 0 ≤ log (1+|t|) := log_nonneg (by linarith [abs_nonneg t])
    dsimp [Z]
    refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+log (1+|t|) ≤ 1+|t|) s).trans ?_
    rcases le_total |t| 1 with hx|hx
    · calc
        _ ≤ (2:ℝ)^s := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg t) s])
    · calc
        _ ≤ (2*|t|)^s := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2^s*|t|^s := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 : Integrable (fun t : ℝ => Z t*‖b t‖) := by
    have H := (b.integrable.norm.add (b.integrable_pow_mul volume s)).const_mul (2^s:ℝ)
    apply H.mono' (by apply Measurable.aestronglyMeasurable; dsimp [Z]; fun_prop)
    apply Eventually.of_forall
    intro t
    have hp := mul_le_mul_of_nonneg_right (hZ t) (norm_nonneg (b t))
    simpa [Real.norm_eq_abs,abs_of_nonneg (hz t),mul_add,add_mul,mul_assoc] using hp
  let ℓ := L/(100*(i:ℝ)^50)
  let w := ⌊(3/20:ℝ)*L⌋₊
  let z (t : ℝ) := lauFrequency L i t
  let Q (p : ℝ×ℝ) := ∏ q ∈ T, scaledSingleFactor w q (z p.1) (z p.2)
  let A : ℝ := ‖riemannZeta ((1+1/ℓ:ℝ):ℂ)‖^3
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hr (t : ℝ) : 1/ℓ ≤ (z t).re := by
    change 1/ℓ ≤ (lauFrequency L i t).re
    rw [lauFrequency,Complex.div_ofReal_re]; simp [Complex.mul_re,ℓ]
  have hQ (p : ℝ×ℝ) : ‖Q p‖ ≤ A :=
    (global_single_shift_bound w (1/ℓ) (by positivity) (z _) (z _) (hr _) (hr _)).2.2 T
  have hQm : Measurable Q := by
    apply Finset.measurable_prod
    intro q _
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast q.property.ne_zero
    dsimp only [scaledSingleFactor]
    split_ifs
    · exact measurable_const
    · simp only [z, primePhase, lauFrequency, Complex.cpow_def_of_ne_zero hq]; fun_prop
  apply ((h1.mul_prod b.integrable.norm).const_mul (ℓ*A)).mono'
  · change AEStronglyMeasurable (fun p : ℝ×ℝ => ‖((ℓ:ℂ)*Q p)*(b p.1*b p.2)‖*Z p.1) μ
    have hb : Measurable b := b.continuous.measurable
    apply Measurable.aestronglyMeasurable
    dsimp only [Z]; fun_prop
  · apply Eventually.of_forall
    intro p
    change ‖‖((ℓ:ℂ)*Q p)*(b p.1*b p.2)‖*Z p.1‖ ≤ (ℓ*A)*((Z p.1*‖b p.1‖)*‖b p.2‖)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ,abs_of_nonneg (hz _),abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ (ℓ*A)*(‖b p.1‖*‖b p.2‖)*Z p.1 := by gcongr <;> first | exact hQ p | exact hz _
      _ = _ := by ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset Real Filter MeasureTheory

private lemma mellin_diff_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (p : ℕ) :
    ‖1-mellinFactor ℓ t p‖ ≤ 2 ∧
    ‖1-mellinFactor ℓ t p‖ ≤ 2*min 2 ((1+|t|)*log p/ℓ) := by
  let v := log p/ℓ
  let z := -laplaceExponent t * (v:ℂ)
  have hv : 0 ≤ v := div_nonneg (log_natCast_nonneg _) hℓ.le
  have he : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp [z,laplaceExponent,Complex.mul_re,hv]
  have h2 : ‖1-Complex.exp z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hz : ‖z‖ ≤ (1+|t|)*log p/ℓ := by
    have hl := norm_add_le (1:ℂ) (Complex.I*t)
    simp only [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hl
    dsimp only [z]
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_right hl hv).trans_eq (by dsimp [v]; ring)
  change ‖1-Complex.exp z‖ ≤ 2 ∧ ‖1-Complex.exp z‖ ≤ _
  refine ⟨h2,?_⟩
  by_cases h : (1+|t|)*log p/ℓ ≤ 1
  · rw [min_eq_right (by linarith),norm_sub_rev]
    exact (Complex.norm_exp_sub_one_le (hz.trans h)).trans (by linarith)
  · exact h2.trans (by have := le_min (by norm_num : (1:ℝ)≤2) (le_of_not_ge h); linarith)

/-- Sum the actual distinguished multipliers over ordered distinct prime tuples. -/
theorem distinguished_mark_sum_point :
    ∀ᶠ b : ℕ in atTop, ∀ i : sieveShifts b, ∀ s : ℕ, ∀ v : ℝ×ℝ,
      (∑ f : Fin s ↪ primeBand (wCut b) (rCut b i.val),
        ‖markedMultiplier (markList i.val (∏ j, (f j).val) i) v‖ /
          ((∏ j, (f j).val : ℕ):ℝ)) ≤ (40*(1+log (1+|v.1|)))^s := by
  classical
  have hL : Tendsto (fun b : ℕ => log (scale b)) atTop atTop := by
    simpa [scale,Real.log_pow] using
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num : (0:ℝ)<100)
  have hw : Tendsto wCut atTop atTop := hL.const_mul_atTop (by norm_num : (0:ℝ)<3/20)
  filter_upwards [hw.eventually eventually_weighted_prime_sum,eventually_wCut_le_rCut,
    hw.eventually_ge_atTop 2,eventually_separated_shifts] with b hsum hR hb hsep i s v
  let R := rCut b i.val
  let P := primeBand (wCut b) R
  let V := 1+|v.1|
  let ℓ := log R
  let u (q : ℕ) := 4 * (min 2 (V*log q/ℓ) / q)
  have hi := (mem_Icc.mp (show i.val ∈ Icc 1 _ from i.property)).1
  have hℓ : 0 < ℓ := log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (hb.trans (hR _ hi)))
  have hV : 1 ≤ V := by dsimp [V]; linarith [abs_nonneg v.1]
  have hu (q : ℕ) : 0 ≤ u q := by
    have hl := log_natCast_nonneg q
    dsimp [u]; positivity [le_min (by norm_num : (0:ℝ) ≤ 2) (div_nonneg (mul_nonneg (by linarith : 0≤V) hl) hℓ.le)]
  have hsu : (∑ q : P, u q.val) ≤ 40*(1+log V) := by
    rw [P.sum_coe_sort u]
    simp only [u,←mul_sum]
    have H := hsum R (hR _ hi) V hV
    change 4* _ ≤ _
    change _ ≤ 10*(1+log V) at H
    dsimp only [P,ℓ] at *
    linarith only [H]
  let E : (Fin s ↪ P) ↪ (Fin s → P) := ⟨fun f=>f,fun _ _ h => DFunLike.ext' h⟩
  calc
    _ ≤ ∑ f : Fin s ↪ P, ∏ j, u (f j).val := by
      apply sum_le_sum
      intro f _
      have hprod := (inner_tuple_marks i f hsep).2.2.2.2.2 v
      rw [hprod,norm_prod,Nat.cast_prod,←prod_div_distrib]
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      intro j _
      let q := (f j).val
      have hq := mellin_diff_bounds hℓ v.1 q
      have ht := mellin_diff_bounds hℓ v.2 q
      rw [norm_mul]
      have hh := mul_le_mul hq.2 ht.1 (norm_nonneg _) (by dsimp [V] at *; linarith [norm_nonneg (1-mellinFactor ℓ v.1 q)])
      exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg q)).trans_eq (by dsimp [u,V]; ring)
    _ = ∑ f ∈ univ.map E, ∏ j, u (f j).val := by rw [sum_map]; rfl
    _ ≤ ∑ f : Fin s → P, ∏ j, u (f j).val := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun f _ _ => prod_nonneg fun j _ => hu _)
    _ ≤ _ := by rw [←Fintype.sum_pow (fun q : P => u q.val) s]; exact pow_le_pow_left₀ (sum_nonneg fun q _ => hu _) hsu _

/-- The total absolute integral for the distinguished row, with each divisor
weighted by its true CRT density. The prime truncation is common to all tuples. -/
theorem distinguished_mark_sum_integral :
    ∃ C > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ i : sieveShifts b, ∀ s : ℕ, 3 ≤ s →
      ∀ᶠ T : Finset Nat.Primes in atTop,
        (∑ f : Fin s ↪ primeBand (wCut b) (rCut b i.val),
          (∫ p : ℝ×ℝ, ‖finiteWeightedSingle angularSpectrum (log (scale b)) i.val T p *
            markedMultiplier (markList i.val (∏ j,(f j).val) i) p‖ ∂volume.prod volume) /
            ((∏ j,(f j).val : ℕ):ℝ)) ≤ (C*log s)^s := by
  classical
  obtain ⟨C,hC,hbnd⟩ := finite_weighted_log_moment
  refine ⟨40*C,by positivity,?_⟩
  have hlim : Tendsto (fun b : ℕ => log (scale b)) atTop atTop := by
    simpa [scale,Real.log_pow] using
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num : (0:ℝ)<100)
  filter_upwards [hlim.eventually hbnd, distinguished_mark_sum_point, eventually_ge_atTop 2,
    hlim.eventually_ge_atTop 1] with b hB hM hb hL1 i s hs
  let L := log (scale b)
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let U := Fin s ↪ primeBand (wCut b) (rCut b i.val)
  let d (f : U) := ∏ j,(f j).val
  let m (f : U) := markList i.val (d f) i
  let Z (p : ℝ×ℝ) := (1+log (1+|p.1|))^s
  have hL : 0 < L := by change 0 < log _; linarith
  have hi := mem_Icc.mp (show i.val ∈ Icc 1 ⌊L^(1/1000:ℝ)⌋₊ from i.property)
  have hiy := (Nat.cast_le.mpr hi.2).trans (Nat.floor_le (Real.rpow_nonneg hL.le _))
  filter_upwards [hB i.val hi.1 hiy s hs] with T hT
  let g := finiteWeightedSingle angularSpectrum L i.val T
  let A (f : U) (p : ℝ×ℝ) := ‖g p * markedMultiplier (m f) p‖ / (d f:ℝ)
  have hA (f : U) : Integrable (A f) μ :=
    (finite_marked_integrable angularSpectrum L i.val hL hi.1 T (m f)
      (markList_nonneg hb _ _ i)).norm.div_const _
  have hG : Integrable (fun p : ℝ×ℝ => ‖g p‖*Z p) μ :=
    finite_log_integrable L i.val hL hi.1 T s
  have hsum (p : ℝ×ℝ) : (∑ f, A f p) ≤ (40:ℝ)^s*(‖g p‖*Z p) := by
    calc
      _ = ‖g p‖ * ∑ f : U, ‖markedMultiplier (m f) p‖/(d f:ℝ) := by
        simp only [A,norm_mul,mul_div_assoc,Finset.mul_sum]
      _ ≤ ‖g p‖*(40*(1+log (1+|p.1|)))^s :=
        mul_le_mul_of_nonneg_left (hM i s p) (norm_nonneg _)
      _ = _ := by rw [mul_pow]; dsimp only [Z]; ring
  calc
    _ = ∑ f : U, ∫ p, A f p ∂μ := by
      apply Finset.sum_congr rfl
      intro f _
      change (∫ p, ‖g p * markedMultiplier (m f) p‖ ∂μ)/(d f:ℝ) =
        ∫ p, ‖g p * markedMultiplier (m f) p‖/(d f:ℝ) ∂μ
      rw [integral_div]
    _ = ∫ p, ∑ f : U, A f p ∂μ := (integral_finsetSum _ (fun f _ => hA f)).symm
    _ ≤ ∫ p, (40:ℝ)^s*(‖g p‖*Z p) ∂μ := integral_mono
      (integrable_finsetSum _ fun f _ => hA f) (hG.const_mul _) hsum
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ (40:ℝ)^s*(C*log s)^s := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = _ := by rw [←mul_pow]; congr 1; ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset Filter MeasureTheory

/-- Repair of (C). Sum the distinguished-coordinate estimates at one common
prime cutoff and cancel the normalization of the original measure. -/
theorem inner_of_distinguished_integrals
    (J : ∃ C > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ i : sieveShifts b, ∀ s : ℕ, 3 ≤ s →
      ∀ᶠ T : Finset Nat.Primes in atTop,
      (∑ f : Fin s ↪ primeBand (wCut b) (rCut b i.val),
        (∫ p : ℝ×ℝ, ‖finiteWeightedSingle angularSpectrum (Real.log (scale b)) i.val T p *
          markedMultiplier (markList i.val (∏ j, (f j).val) i) p‖ ∂volume.prod volume) /
          ((∏ j, (f j).val : ℕ):ℝ)) ≤ (C*Real.log s)^s) :
    ∃ D > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      (∑ f : Fin (order k) ↪ primeBand (wCut b) (rCut b k),
        FourthTail.event (support b) (weight b) (fun n => ∀ i, (f i).val ∣ n-k)) ≤
        (D * Real.log (order k))^(order k) := by
  classical
  let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
  have hc : 1 ≤ c := cutoff_energy_ge_one
  apply inner_of_scaled_means hc
  · filter_upwards [complete_mean_mass_bounds] with b hb
    have h := (hb 0 1 squarefree_one (by simp)).1 rfl
    simpa [c] using h
  obtain ⟨C,hC,H⟩ := J
  refine ⟨4*C,by linarith,?_⟩
  filter_upwards [H,distinguished_row_bound,eventually_separated_shifts] with b hM hrow hsep k hk hkb hkS
  let i : sieveShifts b := ⟨k,hkS⟩
  let s := order k
  let U := Fin s ↪ primeBand (wCut b) (rCut b i.val)
  let N := Fintype.card (sieveShifts b)
  let Z := normalizationScalar b
  let d := fun f : U => ∏ j, (f j).val
  let I := fun (T : Finset Nat.Primes) (f : U) => ∫ p : ℝ×ℝ,
    ‖finiteWeightedSingle angularSpectrum (Real.log (scale b)) i.val T p *
      markedMultiplier (markList k (d f) i) p‖ ∂volume.prod volume
  have hs : 3 ≤ s := by dsimp [s,order]; omega
  have hp (f : U) : 0 < d f :=
    Finset.prod_pos fun j _ => (Finset.mem_filter.mp (f j).property).2.pos
  have hall (f : U) : ∀ᶠ T : Finset Nat.Primes in atTop,
      Z * (d f:ℝ) * forcedCompleteMean b k (d f) ≤ 2*2^s*c^N * I T f := by
    obtain ⟨hSq,hp',hc',_⟩ := inner_tuple_marks i f hsep
    filter_upwards [hrow i (d f) hSq hp'] with T h
    change Z * (d f:ℝ) * forcedCompleteMean b k (d f) ≤
      2*2^(d f).primeFactors.card*c^N * I T f at h
    change (d f).primeFactors.card = s at hc'
    simpa only [hc'] using h
  have hf : ∀ᶠ T : Finset Nat.Primes in atTop, ∀ f : U,
      Z * (d f:ℝ) * forcedCompleteMean b k (d f) ≤ 2*2^s*c^N * I T f := Filter.eventually_all.mpr hall
  obtain ⟨T,hT,hJ⟩ := (hf.and (hM i s hs)).exists
  have hterm (f : U) : Z * forcedCompleteMean b k (d f) ≤
      (2*2^s*c^N)*(I T f/(d f:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp f : 0 < (d f:ℝ))]
    linarith only [show Z * forcedCompleteMean b k (d f) * (d f:ℝ) ≤
      2*2^s*c^N * I T f by simpa only [mul_comm,mul_assoc,mul_left_comm] using hT f]
  have hz : 0 ≤ c^N := pow_nonneg (by linarith) _
  have hH : 0 ≤ (C*Real.log s)^s := pow_nonneg (mul_nonneg hC.le
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ s by omega)))) _
  have htwo : (2:ℝ) ≤ 2^s := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ s by omega)
  have hp2 : (2:ℝ)*2^s ≤ 4^s := calc
    _ ≤ 2^s*2^s := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num
  change (∑ f : U, I T f/(d f:ℝ)) ≤ _ at hJ
  calc
    _ ≤ ∑ f : U, (2*2^s*c^N)*(I T f/(d f:ℝ)) := Finset.sum_le_sum fun f _ => hterm f
    _ ≤ (2*2^s*c^N)*(C*Real.log s)^s := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ c^N * ((4*C)*Real.log s)^s := by
      rw [mul_assoc (4:ℝ), mul_pow (4:ℝ) (C*Real.log s)]
      nlinarith only [mul_le_mul_of_nonneg_right hp2 (mul_nonneg hz hH)]

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Filter MeasureTheory Finset Real
open scoped Topology

private theorem unmarked_relative_bound {I : Type*} [Fintype I] {c δ z e : ℝ}
    (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hN : (Fintype.card I:ℝ)*δ ≤ e)
    (hsmall : (Fintype.card I:ℝ)*δ ≤ 1/100) (f : I → ℂ)
    (hf : ∀ i, ‖f i-(c:ℂ)‖ ≤ δ)
    (herr : ‖(z:ℂ) - ∏ i, f i‖ ≤ (c+δ)^Fintype.card I * (exp e-1)) :
    |z/c^Fintype.card I-1| ≤ 3*(exp e-1) := by
  classical
  let N := Fintype.card I
  have hc0 : 0<c := by linarith
  have hn0 : 0 < c^N := pow_pos hc0 _
  have hcod : (c:ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have h1 i : ‖f i/(c:ℂ)-1‖ ≤ δ/c := by
    rw [div_sub_one hcod,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc0]
    exact div_le_div_of_nonneg_right (hf i) hc0.le
  have hsum : (∑ i, ‖f i/(c:ℂ)-1‖) ≤ e := calc
    _ ≤ ∑ _ : I, δ := sum_le_sum fun i _ => (h1 i).trans (div_le_self hδ hc)
    _ = (Fintype.card I:ℝ)*δ := by simp
    _ ≤ _ := hN
  have hp : ‖(∏ i, f i/(c:ℂ))-1‖ ≤ exp e-1 := calc
    _ ≤ exp (∑ i, ‖f i/(c:ℂ)-1‖)-1 := by
      simpa using univ.norm_prod_one_add_sub_one_le (fun i => f i/(c:ℂ)-1)
    _ ≤ _ := sub_le_sub_right (exp_le_exp.mpr hsum) _
  have heq : (∏ i,f i/(c:ℂ))-1=((∏ i,f i)-(c:ℂ)^N)/(c:ℂ)^N := by
    rw [prod_div_distrib]; simp [N,div_sub_one (pow_ne_zero _ hcod)]
  rw [heq,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc0] at hp
  have he := (div_le_iff₀ hn0).mp hp
  have hfactor : (c+δ)^N ≤ 2*c^N := by
    have hh := Real.add_one_le_exp (δ/c)
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+δ/c) (by linarith : 1+δ/c ≤ exp (δ/c)) N
    rw [← Real.exp_nat_mul] at h
    have hsmall' : (N:ℝ)*(δ/c) ≤ 1/100 := (mul_le_mul_of_nonneg_left (div_le_self hδ hc) (Nat.cast_nonneg _)).trans hsmall
    have hh' : exp (1/100) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    calc
      _ = (1+δ/c)^N*c^N := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans ((exp_le_exp.mpr hsmall').trans hh')) hn0.le
  have e0 : 0 ≤ e := (mul_nonneg (Nat.cast_nonneg _) hδ).trans hN
  have E0 : 0 ≤ exp e-1 := by linarith [Real.add_one_le_exp e]
  have hz := dist_triangle (z:ℂ) (∏ i, f i) ((c:ℂ)^N)
  simp only [dist_eq_norm] at hz
  rw [← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hz
  rw [div_sub_one hn0.ne',abs_div,abs_of_pos hn0,div_le_iff₀ hn0]
  change ‖(z:ℂ)-∏ i,f i‖ ≤ (c+δ)^N*(exp e-1) at herr
  rw [Complex.ofReal_pow] at hz
  nlinarith only [hz,he,herr,mul_le_mul_of_nonneg_right hfactor E0]

private theorem norm_limit_geometry :
    ∀ᶠ b : ℕ in atTop,
      let L := Real.log (scale b)
      let Y := L^(1/1000:ℝ)
      1 ≤ Y ∧ (Fintype.card (sieveShifts b):ℝ) ≤ Y ∧ Y^3 ≤ (⌊wCut b⌋₊:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htop : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
    simpa [scale,Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ)<100)
  have hyinf := (tendsto_rpow_atTop (by norm_num : 0<(1/1000:ℝ))).comp htop
  filter_upwards [htop.eventually_ge_atTop 1,hyinf.eventually_ge_atTop 100] with b hL hY
  let L := Real.log (scale b)
  let Y := L^(1/1000:ℝ)
  change 1 ≤ L at hL
  change 100 ≤ Y at hY
  have hY1 : 1 ≤ Y := by linarith
  have he : Y^1000=L := by dsimp [Y]; rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]; norm_num
  have hY3 : 100*Y^3 ≤ L := calc
    _ ≤ Y*Y^3 := mul_le_mul_of_nonneg_right hY (by positivity [show 0≤Y by linarith])
    _ = Y^4 := by ring
    _ ≤ Y^1000 := pow_le_pow_right₀ hY1 (by decide)
    _ = _ := he
  refine ⟨hY1,?_,?_⟩
  · have hcard : Fintype.card (sieveShifts b) = ⌊Y⌋₊ := calc
      _ = (sieveShifts b).card := Fintype.card_coe _
      _ = _ := by change (Finset.Icc 1 ⌊Y⌋₊).card = _; rw [Nat.card_Icc]; omega
    rw [hcard]; exact Nat.floor_le (by linarith : 0 ≤ Y)
  · have hh := Nat.lt_floor_add_one (wCut b)
    change (3/20:ℝ)*L < (⌊wCut b⌋₊:ℝ)+1 at hh
    change Y^3 ≤ _
    linarith [one_le_pow₀ (n:=3) hY1]

/-- The signed complete mean satisfies Lau's relative asymptotic (6.9). -/
theorem normalized_completeMean_tendsto_one :
    let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
    Tendsto (fun b => normalizationScalar b * completeMean b / c^Fintype.card (sieveShifts b))
      atTop (𝓝 1) := by
  classical
  let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
  change Tendsto (fun b : ℕ => normalizationScalar b * completeMean b / c^Fintype.card (sieveShifts b)) _ _
  obtain ⟨B,hB,H⟩ := cutoff_finite_single_bounds
  have Hlog : Tendsto (fun b : ℕ => Real.log (scale b)) atTop atTop := by
    have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [scale,Real.log_pow] using hl.const_mul_atTop (by norm_num : (0:ℝ)<100)
  let Yb (b : ℕ) := (Real.log (scale b))^(1/1000:ℝ)
  have htop : Tendsto Yb atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(1/1000:ℝ))).comp Hlog
  have hε : Tendsto (fun b => (1+32*B^2)/Yb b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have htarget : Tendsto (fun b => 3*(exp ((1+32*B^2)/Yb b)-1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).mul ((Real.continuous_exp.continuousAt.tendsto.comp hε).sub (tendsto_const_nhds (x := (1:ℝ))))
  rw [Metric.tendsto_nhds]
  intro η hη
  have hbound := htarget.eventually_lt_const hη
  filter_upwards [Hlog.eventually H, eventual_interaction_budget B hB,
      eventually_forcedMean_factored, eventually_separated_shifts,
      eventually_ge_atTop 2, Hlog.eventually_ge_atTop 100,norm_limit_geometry,hbound] with b hbShift hbudget hfact hsep hb hL hgeom hbnd
  let k : ℕ := 1
  let d : ℕ := 1
  have hsq : Squarefree d := by simp [d]
  have hd : ∀ p ∈ d.primeFactors, wCut b < (p:ℝ) := by simp [d]
  let I := sieveShifts b
  let N := Fintype.card I
  let L := Real.log (scale b)
  let W := ⌊wCut b⌋₊
  let Y := L^(1/1000:ℝ)
  let δ := 1/(100*(1+Y)^2)
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let l (i : I) := markList k d i
  let m (i : I) := (l i).length
  let z := normalizationScalar b * d * forcedCompleteMean b k d
  let j := d.primeFactors.card
  have hc : 1 ≤ c := cutoff_energy_ge_one
  have hY : 0 ≤ Y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨hW,hN,h₂,h₁,hδN⟩ := hbudget
  have hi (i : I) : 1 ≤ i.val ∧ (i.val:ℝ) ≤ Y := by
    have ht := mem_Icc.mp (show i.val ∈ Icc 1 ⌊Y⌋₊ from i.property)
    exact ⟨ht.1,(Nat.cast_le.mpr ht.2).trans (Nat.floor_le hY)⟩
  have hsieve := (Filter.eventually_all.mpr (fun i : I =>
    hbShift i.val (hi i).1 (hi i).2 (l i) (markList_nonneg hb k d i)))
  obtain ⟨T, hT, hrepr⟩ := (hsieve.and (hfact k d hsq hd)).exists
  let P := largePrimeTrunc b T
  let Q := P.filter fun p => p ∣ d
  have hP p (hp : p ∈ P) : W < p :=
    (Nat.floor_lt' (largeTrunc_info hp).1.ne_zero).mpr (largeTrunc_info hp).2.1
  obtain ⟨hrow,hsum⟩ := interaction_charge_bound W N B hW hB h₂ h₁ P Q hP (filter_subset ..)
  have hQ : Q ⊆ d.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(largeTrunc_info (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,hsq.ne_zero⟩
  let f (i : I) (v : ℝ×ℝ) := finiteWeightedSingle angularSpectrum L i.val T v * markedMultiplier (l i) v
  let a (p : P) (i : I) (v : ℝ×ℝ) := shiftDefect p.val i v / (1-shiftDefect p.val i v)
  let u (p : P) := (4:ℝ)/p.val
  let A (i : I) := (4:ℝ)^(m i)*(c+δ)
  have hA i : 0 ≤ A i := by dsimp [A]; positivity
  have hg i : Integrable (f i) μ :=
    finite_marked_integrable _ _ _ (by dsimp [L]; linarith) (hi i).1 T (l i) (markList_nonneg hb k d i)
  have hsa i : ‖∫ x, f i x ∂μ‖ ≤ A i := (hT i).2.1
  have hab i : (∫ x, ‖f i x‖ ∂μ) ≤ B*A i := by
    apply (hT i).2.2.trans
    have hs : 1 ≤ c+δ := by linarith
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity : 0 ≤ (4:ℝ)^(m i)) (by linarith : 0 ≤ B))]
  have hp12 (p : P) : 12 ≤ (p.val:ℝ) := by
    have hp := (largeTrunc_info p.property).2.1
    change 3/20*Real.log (scale b) < (p.val:ℝ) at hp
    linarith
  have hm i p : AEStronglyMeasurable (a p i) μ := by
    apply Measurable.aestronglyMeasurable
    unfold a shiftDefect mellinFactor
    fun_prop
  have Hfin := finite_euler_error (fun _ : I => μ) f A B hB hA hg hsa hab
    (fun p : P => decide (p.val ∣ d)) u (fun p => div_pos (by norm_num) (by linarith [hp12 p]))
    a (fun p i v => (interaction_norm_le (hp12 p) (shiftDefect_norm_le hb p.val i v)).2)
    (fun p i => hm i p) (fun p _ => (hrow p.val p.property).2)
  have heZ : (z:ℂ) = ∫ x : I → ℝ×ℝ, (∏ i, f i (x i)) *
      (∏ p : P, ∑ s : Finset I, interactionCoeff (decide (p.val ∣ d)) s.card * ∏ i ∈ s, a p i (x i))
      ∂Measure.pi (fun _ => μ) := by
    simp only [z,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [hrepr]
    apply integral_congr_ae
    filter_upwards with x
    apply congrArg ((∏ i, f i (x i)) * ·)
    exact (P.prod_coe_sort (fun p : ℕ => ∑ s : Finset I, interactionCoeff (decide (p∣d)) s.card *
      ∏ i ∈ s, shiftDefect p i (x i)/(1-shiftDefect p i (x i)))).symm
  rw [← heZ] at Hfin
  let e := (1+32*B^2)/Y
  have hYp : 0 < Y := by linarith [hgeom.1]
  have hNY : (N:ℝ) ≤ Y := hgeom.2.1
  have hWY : Y^3 ≤ (W:ℝ) := hgeom.2.2
  have hWpos : (0:ℝ) < W := by exact_mod_cast (show 0<W by omega)
  have epos : 0 ≤ e := by dsimp [e]; positivity
  have hδe : (N:ℝ)*δ ≤ e := by
    have h' : (N:ℝ)*δ ≤ 1/Y := by
      dsimp only [δ]
      rw [mul_one_div,div_le_div_iff₀ (by positivity) hYp]
      nlinarith [mul_le_mul_of_nonneg_right hNY hYp.le]
    exact h'.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg B]) hYp.le)
  have hcharges : (∑ p : P, let y := (N:ℝ)*(B*u p)
      if decide (p.val ∣ d) then y else 2*y^2) ≤ e := by
    let y (p : ℕ) := (N:ℝ)*(B*(4/p))
    have hp (p : P) : ¬p.val ∣ d := by
      intro hd'
      have he : p.val = 1 := Nat.eq_one_of_dvd_one hd'
      exact (largeTrunc_info p.property).1.ne_one he
    simp only [decide_eq_true_eq, hp,ite_false]
    change (∑ p : P, (fun q : ℕ => 2*(y q)^2) p.val) ≤ _
    rw [P.sum_coe_sort (fun q : ℕ => 2*(y q)^2)]
    calc
      _ = (32*(B*(N:ℝ))^2)*(∑ p ∈ P, ((p:ℝ)⁻¹)^2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl
        intro p _; dsimp [y]; ring
      _ ≤ (32*(B*(N:ℝ))^2)*(W:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (reciprocal_square_tail W hW P hP) (by positivity)
      _ ≤ (32*(B*Y)^2)/(Y^3) := by
        rw [← div_eq_mul_inv]
        apply div_le_div₀ (by positivity) _ (by positivity) hWY
        gcongr
      _ ≤ e := by dsimp [e]; field_simp [hYp.ne']; nlinarith [sq_nonneg Y]
  have hE := Hfin.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (exp_le_exp.mpr hcharges) _)
    (prod_nonneg fun i _ => hA i))
  have hm0 (i : I) : l i=[] := by simp [l,d]
  have hzero i : ‖(∫ x, f i x ∂μ)-(c:ℂ)‖ ≤ δ := by
    simpa [f,hm0,markedMultiplier,markedAmplitude,μ,L,c,δ,Y] using (hT i).1
  have HE : ‖(z:ℂ)-∏ i, ∫ x, f i x ∂μ‖ ≤ (c+δ)^N*(exp e-1) := by
    simpa [A,m,hm0,N] using hE
  have hrel := unmarked_relative_bound hc hδ hδe hδN _ hzero HE
  have hz : z = normalizationScalar b * completeMean b := by simp [z,d]
  simpa only [Real.dist_eq,hz] using hrel.trans_lt hbnd

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair
open Filter MeasureTheory
open scoped Topology

/-- Repair of (6.9). The interval CRT error is negligible relative to the actual
mass. This transfers the signed complete-period limit to the original interval. -/
theorem total_main_ratio_of_complete
    (H : Tendsto (fun b : ℕ => normalizationScalar b * completeMean b /
      (∫ u in Set.Ioi 0, (deriv cutoff u)^2)^(Fintype.card (sieveShifts b))) atTop (𝓝 1)) :
    Tendsto (fun b : ℕ => (total b * (fourthMod b:ℝ) * normalizationScalar b) /
      ((scale b:ℝ) * (∫ u in Set.Ioi 0, (deriv cutoff u)^2)^(Fintype.card (sieveShifts b))))
      atTop (𝓝 1) := by
  let x (b : ℕ) : ℝ := scale b
  let F (b : ℕ) := (x b+1)/(fourthMod b:ℝ)
  let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
  let N (b : ℕ) := Fintype.card (sieveShifts b)
  have hx : Tendsto x atTop atTop := by
    dsimp [x,scale]
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_pow_atTop (by decide : 100 ≠ 0))
  have herr : ∀ᶠ b : ℕ in atTop, |F b*completeMean b / total b-1| ≤ x b^(-(31/100):ℝ) := by
    filter_upwards [normalization_input,eventually_ge_atTop 2,hx.eventually_ge_atTop 1] with b hm hb hx'
    have hxp : 0 < x b := by linarith
    have ht : 0 < total b := (Real.rpow_pos_of_pos hxp (7/20)).trans_le hm
    rw [div_sub_one ht.ne', abs_div,abs_of_pos ht]
    rw [div_le_iff₀ ht, abs_sub_comm]
    apply (total_completeMean_error hb).trans
    calc
      x b^(1/25:ℝ) = x b^(-(31/100):ℝ) * x b^(7/20:ℝ) := by
        rw [←Real.rpow_add hxp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hxp.le _)
  have hzero : Tendsto (fun b => x b^(-(31/100):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<31/100)).comp hx
  have hF : Tendsto (fun b => F b*completeMean b / total b) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun b => norm_nonneg _) _ hzero
    simpa only [Real.norm_eq_abs] using herr
  have hFi := hF.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hxinv := tendsto_inv_atTop_zero.comp hx
  have hL : Tendsto (fun b => (F b*completeMean b / total b)⁻¹ *
      (1+(x b)⁻¹)*(normalizationScalar b*completeMean b/c^(N b))) atTop (𝓝 1) := by
    simpa [c,N] using ((hFi.mul (tendsto_const_nhds.add hxinv)).mul H :
      Tendsto _ atTop (𝓝 ((1:ℝ)⁻¹ * (1+0) * 1)))
  apply hL.congr'
  filter_upwards [normalization_input,eventually_ge_atTop 2,hx.eventually_ge_atTop 1,
    hF.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with b hm hb hxb hpos
  have hxp : 0 < x b := by linarith
  have ht : 0 < total b := (Real.rpow_pos_of_pos hxp (7/20)).trans_le hm
  have hmod : (fourthMod b:ℝ) ≠ 0 := by
    have hp : 0 < fourthMod b := Finset.prod_pos fun p h => pow_pos (smallPrimes_prime h).pos _
    exact_mod_cast hp.ne'
  have hmean : completeMean b ≠ 0 := by
    intro h
    simp [h] at hpos
  have hh : x b+1 ≠ 0 := by linarith
  have hc : c ≠ 0 := by have hz : 1 ≤ c := cutoff_energy_ge_one; linarith
  change (F b*completeMean b / total b)⁻¹ * (1+(x b)⁻¹) *
    (normalizationScalar b*completeMean b/c^(N b)) = total b*(fourthMod b:ℝ)*normalizationScalar b/(x b*c^(N b))
  dsimp only [F]
  field_simp [hxp.ne',ht.ne',hmod,hmean,hh,hc]

/-- Lau's interval normalization (6.9) along the scales of the formal theorem. -/
theorem normalized_total_tendsto_one :
    Tendsto (fun b : ℕ => (total b * (fourthMod b:ℝ) * normalizationScalar b) /
      ((scale b:ℝ) * (∫ u in Set.Ioi 0, (deriv cutoff u)^2)^(Fintype.card (sieveShifts b))))
      atTop (𝓝 1) := total_main_ratio_of_complete normalized_completeMean_tendsto_one

end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair

open Finset Filter MeasureTheory
open scoped Topology

/-- The scalar in the Fourier normalization, expressed using Euler's totient. -/
theorem normalizationScalar_totient (b : ℕ) :
    normalizationScalar b = (∏ i : sieveShifts b, Real.log (rCut b i.val)) *
      ((fourthMod b).totient / (fourthMod b : ℝ))^(Fintype.card (sieveShifts b)) := by
  have hw : 0 < fourthMod b := Finset.prod_pos fun p h => pow_pos (smallPrimes_prime h).pos _
  have hs : (fourthMod b).primeFactors = smallPrimes b := by
    rw [fourthMod,primeMod, Finset.prod_pow,Nat.primeFactors_pow _ (by decide : 4 ≠ 0)]
    exact Nat.primeFactors_prod fun p h => smallPrimes_prime h
  have hq := Nat.totient_eq_mul_prod_factors (fourthMod b)
  rw [hs] at hq
  have hr : ((fourthMod b).totient : ℝ) =
      (fourthMod b : ℝ)*∏ p ∈ smallPrimes b, (1-(p:ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hq
  have hf : (∏ p ∈ smallPrimes b, (1-(p:ℝ)⁻¹)) =
      (fourthMod b).totient / (fourthMod b : ℝ) := by
    apply (eq_div_iff (by exact_mod_cast hw.ne' : (fourthMod b:ℝ) ≠ 0)).mpr
    rw [mul_comm,←hr]
  simp only [normalizationScalar,hf,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

/-- Repair of (6.9) with the original Euler totient and the product of log Rᵢ. -/
theorem normalized_total_totient_tendsto_one :
    Tendsto (fun b : ℕ => total b /
      (((scale b:ℝ) / ((fourthMod b:ℝ) * ∏ i : sieveShifts b, Real.log (rCut b i.val))) *
        ((∫ u in Set.Ioi 0, (deriv cutoff u)^2) *
          ((fourthMod b:ℝ) / (fourthMod b).totient))^(Fintype.card (sieveShifts b)))) atTop (𝓝 1) := by
  apply normalized_total_tendsto_one.congr'
  filter_upwards [eventually_ge_atTop 2] with b hb
  let L := ∏ i : sieveShifts b, Real.log (rCut b i.val)
  let c := ∫ u in Set.Ioi 0, (deriv cutoff u)^2
  let N := Fintype.card (sieveShifts b)
  rw [normalizationScalar_totient]
  change (total b*fourthMod b*(L*((fourthMod b).totient/(fourthMod b:ℝ))^N)) /
    ((scale b:ℝ)*c^N) = total b/((scale b/(fourthMod b*L):ℝ)*(c*(fourthMod b/(fourthMod b).totient:ℝ))^N)
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv,mul_pow]
  ring
end Erdos413.Lau.Repair

namespace Erdos413.Lau.Repair
open Filter Finset MeasureTheory

/-- Repair of Proposition 5.5(B) with its printed exponential base, uniformly
in the shift and in every squarefree modulus up to the CRT level. -/
theorem squarefree_probability_eight :
    ∀ᶠ b : ℕ in atTop, ∀ k d : ℕ, k ≤ b → Squarefree d →
      (∀ p ∈ d.primeFactors, wCut b < (p:ℝ)) →
      (d:ℝ) ≤ (scale b:ℝ)^(1/10:ℝ) →
      FourthTail.event (support b) (weight b) (fun n => d ∣ n-k) ≤
        12*(8:ℝ)^d.primeFactors.card / d := by
  filter_upwards [complete_mean_mass_bounds,normalization_input,eventually_ge_atTop 2]
    with b hh hm hb k d hk hsq hlarge hlevel
  have hd : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hWd : (fourthMod b).Coprime d := by
    unfold fourthMod primeMod
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.pow_left
    apply (smallPrimes_prime hp).coprime_iff_not_dvd.mpr
    intro h
    have hhi := hlarge p (Nat.mem_primeFactors.mpr ⟨smallPrimes_prime hp,h,hsq.ne_zero⟩)
    have hlow := (Nat.mem_primesBelow.mp (show p ∈ (⌊wCut b⌋₊+1).primesBelow from hp)).1
    have hq := Nat.floor_le (show 0 ≤ wCut b from
      mul_nonneg (by norm_num : (0:ℝ) ≤ 3/20) (Real.log_natCast_nonneg _))
    exact hhi.not_ge ((Nat.cast_le.mpr (show p ≤ ⌊wCut b⌋₊ by omega)).trans hq)
  have hlo := (hh k 1 (by simp) (by simp)).1 rfl
  simp only [forcedCompleteMean_one,Nat.cast_one,mul_one] at hlo
  have hup := (hh k d hsq hlarge).2
  let t : ℝ := 8^d.primeFactors.card
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num : (1:ℝ)≤8)
  have hmean : (d:ℝ)*forcedCompleteMean b k d ≤ (4*t)*completeMean b := by
    apply le_of_mul_le_mul_left (a:=normalizationScalar b) _ (normalizationScalar_pos hb)
    change normalizationScalar b * d * forcedCompleteMean b k d ≤
      2*t*(∫ u in Set.Ioi 0, (deriv cutoff u)^2)^Fintype.card (sieveShifts b) at hup
    nlinarith only [hup,mul_le_mul_of_nonneg_left hlo (show 0 ≤ 4*t by linarith)]
  have h := probability_of_forcedMean hb hk hd hWd (show 1 ≤ 4*t by linarith) hlevel hm hmean
  convert h using 1
  dsimp [t]
  ring

end Erdos413.Lau.Repair

namespace Erdos413.Lau
open Finset Filter

/-- The backward joint-divisibility sum in Proposition 5.5(C), at the single
order needed here (Lau, lines 311–314 and 817–822). -/
lemma inner_correlation_input :
    ∃ C > (0 : ℝ), ∀ᶠ b : ℕ in Filter.atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      (∑ f : Fin (order k) ↪ primeBand (wCut b) (rCut b k),
        FourthTail.event (support b) (weight b) (fun n => ∀ i, (f i).val ∣ n-k)) ≤
        (C * Real.log (order k))^(order k) := by
  exact Repair.inner_of_distinguished_integrals Repair.distinguished_mark_sum_integral

end Erdos413.Lau

namespace Erdos413.Lau
open Finset
/-- Lau, lines 603–611 and 778–801. The local-factor estimate is required for all
w<p≤T, including the part below R. Repair via the signed Euler integral. -/
lemma wide_squarefree_input : WideSquarefree := by
  exact Repair.wide_squarefree_repaired

/-- The backward version of Proposition 5.5(B), lines 308–310 and 738–746.
The constant also absorbs the absolute implied factor since the order is positive. -/
lemma middle_correlation_input :
    ∃ D > (0 : ℝ), ∀ᶠ b : ℕ in Filter.atTop, ∀ k : ℕ, 2 ≤ k → k ≤ b →
      ∀ f : Fin (order k) ↪ primeBand (rCut b k) (tCut 128 b k),
        FourthTail.event (support b) (weight b) (fun n => ∀ i, (f i).val ∣ n-k) ≤
          D^(order k) * ∏ i, ((f i).val : ℝ)⁻¹ := by
  exact middle_of_wideSquarefree wide_squarefree_input

theorem inner_tail : TailBound innerCount := by
  obtain ⟨C, hC, hc⟩ := inner_correlation_input
  refine ⟨(2*C+1)*20, by positivity, ?_⟩
  filter_upwards [hc] with b hb k hk hkb
  have ho : 1 ≤ order k := by unfold order; omega
  have ho' : 1 ≤ (order k : ℝ) := by exact_mod_cast ho
  apply primeBand_tail (support b) (weight b) (fun n _ => weight_nonneg b n)
    hk (wCut b) (rCut b k) (B := C*(order k : ℝ)) (by positivity)
  · calc
      _ = (2*C+1) * (order k : ℝ) := by ring
      _ ≤ (2*C+1) * (20*Real.log k) :=
        mul_le_mul_of_nonneg_left (order_scale hk).2 (by positivity)
      _ = _ := by ring
  · refine (hb k hk hkb).trans (pow_le_pow_left₀ ?_ ?_ _)
    · exact mul_nonneg hC.le (Real.log_nonneg ho')
    · exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hC.le

theorem middle_tail : TailBound middleCount := by
  obtain ⟨D, hD, hd⟩ := middle_correlation_input
  obtain ⟨M, hM, hm⟩ := middle_primeReciprocals 128 (by norm_num)
  refine ⟨2*(D*M)+20, by positivity, ?_⟩
  filter_upwards [hd, hm] with b hb hm' k hk hkb
  have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hsum := correlation_sum_le_of_joint (support b) (weight b) (order k)
    (fun (f : Fin (order k) ↪ primeBand (rCut b k) (tCut 128 b k)) n => ∀ i, (f i).val ∣ n-k)
    (fun p => (p.val : ℝ)⁻¹) (fun _ => by positivity) hD.le (hb k hk hkb)
  rw [sum_inv_primeBand] at hsum
  apply primeBand_tail (support b) (weight b) (fun n _ => weight_nonneg b n)
    hk (rCut b k) (tCut 128 b k) (B := D*(M*Real.log k)) (by positivity)
  · calc
      _ ≤ 2*(D*(M*Real.log k)) + 20*Real.log k := add_le_add_right (order_scale hk).2 _
      _ = _ := by ring
  · refine hsum.trans (pow_le_pow_left₀ ?_ ?_ _)
    · apply mul_nonneg hD.le
      rw [← sum_inv_primeBand]
      positivity
    · exact mul_le_mul_of_nonneg_left (hm' k hk hkb) hD.le

end Erdos413.Lau

namespace Erdos413

@[expose] def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, (m : ℝ) + f m ≤ n

open ArithmeticFunction


/-- The conclusion of Lau, Theorem 1.3, at one `N`: `Ω(N - k) ≤ C log k` for all
`1 < k < N`. -/
def LauBound (C : ℝ) (N : ℕ) : Prop :=
  ∀ k : ℕ, 1 < k → k < N → (Ω (N - k) : ℝ) ≤ C * Real.log k

/-- If `N` satisfies Lau's bound then `N - 1` is a barrier for `(1 / C) Ω`. -/
lemma isBarrier_Omega_of_lauBound {C : ℝ} (hC : 0 < C) {N : ℕ} (h : LauBound C N) :
    IsBarrier (fun m => (1 / C) * Ω m) (N - 1) := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  -- k := N - m satisfies 1 < k < N and N - k = m
  have hk := h (N - m) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega)] at hk
  have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - m := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast] at hk
  -- log (N - m) ≤ (N - m) - 1
  have hlog : Real.log ((N : ℝ) - m) ≤ ((N : ℝ) - m) - 1 :=
    Real.log_le_sub_one_of_pos (by
      have : (m : ℝ) + 1 ≤ N := by exact_mod_cast (show m + 1 ≤ N by omega)
      linarith)
  have hΩ : (Ω m : ℝ) ≤ C * (((N : ℝ) - m) - 1) :=
    hk.trans (mul_le_mul_of_nonneg_left hlog hC.le)
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hN1]
  have : (1 / C) * (Ω m : ℝ) ≤ ((N : ℝ) - m) - 1 := by
    rw [one_div, inv_mul_le_iff₀ hC]
    exact hΩ
  linarith

/-- If `N` satisfies Lau's bound then `N - 1` is a barrier for `(1 / C) ω`. -/
lemma isBarrier_omega_of_lauBound {C : ℝ} (hC : 0 < C) {N : ℕ} (h : LauBound C N) :
    IsBarrier (fun m => (1 / C) * ω m) (N - 1) := by
  intro m hm
  have h1 := isBarrier_Omega_of_lauBound hC h m hm
  have h2 : (ω m : ℝ) ≤ Ω m := by exact_mod_cast (show ω m ≤ Ω m by
    rw [cardDistinctFactors_apply, cardFactors_apply]
    exact (List.dedup_sublist _).length_le)
  have h3 : (1 / C) * (ω m : ℝ) ≤ (1 / C) * Ω m :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- `N ↦ N - 1` sends an infinite set of naturals to an infinite set. -/
lemma infinite_image_pred {S : Set ℕ} (hS : S.Infinite) : ((fun N => N - 1) '' S).Infinite := by
  refine Set.infinite_of_injOn_mapsTo (f := fun N => N - 1) (s := S \ {0}) ?_ ?_
    (hS.sdiff (Set.finite_singleton 0))
  · intro a ha b hb hab
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    simp only at hab
    omega
  · intro a ha
    exact ⟨a, ha.1, rfl⟩

/-- Part (ii) of Erdős 413, in the formal-conjectures statement, follows from
Lau's Theorem 1.3 holding at infinitely many `N`, with `ε = 1 / C`. -/
theorem part_ii_of_lau {C : ℝ} (hC : 0 < C) (h : {N | LauBound C N}.Infinite) :
    ∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite := by
  refine ⟨1 / C, by positivity, (infinite_image_pred h).mono ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  exact isBarrier_omega_of_lauBound hC hN

open Lau in
theorem erdos_413.variants.lau_log_bound :
    ∃ C > (0 : ℝ), {N : ℕ | ∀ k : ℕ, 1 < k → k < N →
      (Ω (N - k) : ℝ) ≤ C * Real.log k}.Infinite := by
  apply infinite_of_scale_tails normalization_pos
  apply short_shift_tail inner_tail middle_tail
    (repeat_tail_of_joint (repeatJoint_of_squarefree_lift wide_squarefree_input repeatLift_of_normalization))
  filter_upwards [joint_input] with b hb k hk hkb
  apply smallExcess_tail _ _ (fun n _ => weight_nonneg b n) hk (wCut b) (scale b)
  · exact_mod_cast Nat.pow_le_pow_left hkb 100
  · exact hb k hk hkb

theorem erdos_413.parts.ii :
    ∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite := by
  obtain ⟨C, hC, h⟩ := erdos_413.variants.lau_log_bound
  exact part_ii_of_lau hC h

open ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

/-- Lau, Theorem 1.3, including the positivity of N and both prime counts. -/
theorem lau_theorem_1_3 : ∃ C > (0:ℝ), {N : ℕ | 0 < N ∧ ∀ k : ℕ, 1 < k → k < N →
    (ω (N-k) : ℝ) ≤ Ω (N-k) ∧ (Ω (N-k):ℝ) ≤ C*Real.log k}.Infinite := by
  obtain ⟨C,hC,hI⟩ := erdos_413.variants.lau_log_bound
  refine ⟨C,hC,(hI.sdiff (Set.finite_singleton 0)).mono ?_⟩
  intro N hN
  refine ⟨Nat.pos_of_ne_zero (fun h => hN.2 (Set.mem_singleton_iff.mpr h)),?_⟩
  intro k hk hkN
  refine ⟨?_, hN.1 k hk hkN⟩
  exact_mod_cast (show ω (N-k) ≤ Ω (N-k) by
    rw [cardDistinctFactors_apply,cardFactors_apply]
    exact (List.dedup_sublist _).length_le)

#print axioms lau_theorem_1_3
#print axioms Lau.Repair.squarefree_probability_eight
#print axioms Lau.Repair.normalized_total_totient_tendsto_one
#print axioms Lau.Repair.normalized_total_tendsto_one
#print axioms Erdos413.Lau.wide_squarefree_input
#print axioms Erdos413.Lau.inner_correlation_input
#print axioms Erdos413.Lau.normalization_input
#print axioms part_ii_of_lau
#print axioms erdos_413.variants.lau_log_bound
#print axioms erdos_413.parts.ii

end Erdos413

end
