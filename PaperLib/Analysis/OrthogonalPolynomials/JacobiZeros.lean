module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.FieldTheory.Separable

import Mathlib.Topology.Algebra.Polynomial

/-!
# Zeros and Reciprocal-Root Polynomials of Classical Jacobi Polynomials

Develops the general theory of derivative-shift identities, real simple zeros localized in
`(-1, 1)`, canonical ascending zero enumerations `jacobiZero`, extreme zeros
`jacobiSmallestZero` / `jacobiLargestZero` with reflection symmetry, and the monic
hypergeometric reciprocal-root polynomial `jacobiReciprocalPoly` for classical Jacobi polynomials
`Polynomial.jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`).

## Main declarations

* `Polynomial.derivative_jacobiPoly_succ`, `Polynomial.natDegree_jacobiPoly_of_gt_neg_one`,
  `Polynomial.jacobiPoly_ne_zero_of_gt_neg_one`, `Polynomial.eval_one_jacobiPoly_pos`,
  `Polynomial.eval_neg_one_jacobiPoly_sign`.
* `Polynomial.splits_jacobiPoly`, `Polynomial.nodup_roots_jacobiPoly`,
  `Polynomial.separable_jacobiPoly`, `Polynomial.mem_Ioo_of_mem_roots_jacobiPoly`,
  `Polynomial.card_roots_jacobiPoly`, `Polynomial.card_roots_toFinset_jacobiPoly`.
* `Polynomial.jacobiZero`, `Polynomial.jacobiZero_def`, `Polynomial.jacobiSmallestZero`,
  `Polynomial.jacobiSmallestZero_def`, `Polynomial.jacobiLargestZero`,
  `Polynomial.jacobiLargestZero_def`, `Polynomial.strictMono_jacobiZero`,
  `Polynomial.jacobiZero_mem_roots`, `Polynomial.eval_jacobiZero`,
  `Polynomial.jacobiZero_mem_Ioo`, `Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero`,
  `Polynomial.jacobiSmallestZero_mem_Ioo`, `Polynomial.jacobiLargestZero_mem_Ioo`,
  `Polynomial.jacobiSmallestZero_le_jacobiZero`, `Polynomial.jacobiZero_le_jacobiLargestZero`,
  `Polynomial.eval_jacobiSmallestZero`, `Polynomial.eval_jacobiLargestZero`,
  `Polynomial.jacobiLargestZero_one`, `Polynomial.jacobiSmallestZero_one`,
  `Polynomial.jacobiZero_eq_neg_jacobiZero_rev`,
  `Polynomial.jacobiSmallestZero_eq_neg_jacobiLargestZero`,
  `Polynomial.one_add_jacobiSmallestZero_eq_one_sub_jacobiLargestZero`.
* `Polynomial.jacobiReciprocalCoeff`, `Polynomial.jacobiReciprocalCoeff_def`,
  `Polynomial.jacobiReciprocalPoly`, `Polynomial.jacobiReciprocalPoly_def`,
  `Polynomial.jacobiReciprocalZero`, `Polynomial.jacobiReciprocalZero_def`,
  `Polynomial.jacobiReciprocalCoeff_zero`, `Polynomial.jacobiReciprocalPoly_monic`,
  `Polynomial.natDegree_jacobiReciprocalPoly`, `Polynomial.coeff_jacobiReciprocalPoly_sub`,
  `Polynomial.eval_jacobiReciprocalPoly_eq`, `Polynomial.strictMono_jacobiReciprocalZero`,
  `Polynomial.one_lt_jacobiReciprocalZero`, `Polynomial.eval_jacobiReciprocalZero`,
  `Polynomial.splits_jacobiReciprocalPoly`, `Polynomial.nodup_roots_jacobiReciprocalPoly`,
  `Polynomial.roots_jacobiReciprocalPoly_eq`, `Polynomial.mem_roots_jacobiReciprocalPoly_iff`.
* `Polynomial.jacobiZero_legendre_one`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section AlgebraicAndEndpoints

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ring_choose_add_pos {a : ℝ} (ha : -1 < a) (n : ℕ) :
    0 < Ring.choose (a + n) n := by
  have hmul := factorial_mul_choose_eq_ascPochhammer (a + 1) n
  rw [show a + 1 + (n : ℝ) - 1 = a + n by ring] at hmul
  have hpos : 0 < (ascPochhammer ℝ n).eval (a + 1) :=
    ascPochhammer_eval_pos_of_pos (by linarith) n
  have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact pos_of_mul_pos_right (hmul.symm ▸ hpos) hfac.le

/-- Derivative-shift identity for classical Jacobi polynomials over any characteristic-zero field:
`(P_{n+1}^{(α, β)})' = ((n + α + β + 2) / 2) * P_n^{(α + 1, β + 1)}`. -/
theorem derivative_jacobiPoly_succ (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (jacobiPoly K α β (n + 1)).derivative =
      C (((n : K) + α + β + 2) / 2) * jacobiPoly K (α + 1) (β + 1) n := by
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, derivative_sum,
    sum_range_succ', mul_sum]
  simp only [Nat.sub_zero, pow_zero, mul_one, derivative_C, add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hL : (C (2 : K)⁻¹ * (X - 1)).derivative = C (2 : K)⁻¹ := by simp
  rw [derivative_C_mul, derivative_pow, hL, Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel]
  have h1 := Ring.choose_smul_choose ((n + 1 : K) + α + β + (j + 1))
    (show 1 ≤ j + 1 by omega)
  have hch1 : (j + 1).choose 1 = j + 1 := Nat.choose_one_right (j + 1)
  rw [hch1, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at h1
  have h2 : Ring.choose ((n + 1 : K) + α + β + (j + 1)) (j + 1) * ((j + 1 : K) * 2⁻¹) =
      ((n : K) + α + β + 2) / 2 * Ring.choose ((n : K) + (α + 1) + (β + 1) + j) j := by
    have h1' : ((j : K) + 1) * Ring.choose ((n : K) + 1 + α + β + (j + 1)) (j + 1) =
        ((n : K) + α + β + 2) * Ring.choose ((n : K) + (α + 1) + (β + 1) + j) j := by
      have hsym : Ring.choose ((n + 1 : K) + α + β + (j + 1)) (j + 1) =
          Ring.choose ((n : K) + 1 + α + β + (j + 1)) (j + 1) := by congr 1
      have hsub := Ring.choose_smul_choose ((n : K) + α + β + j + 2) (show j ≤ j + 1 by omega)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at hsub
      have harg1 : ((n : K) + 1 + α + β + (j + 1)) = (n : K) + α + β + j + 2 := by ring
      have harg2 : (n : K) + α + β + j + 2 - (j : K) = (n : K) + α + β + 2 := by ring
      have harg3 : (n : K) + (α + 1) + (β + 1) + j = (n : K) + α + β + j + 2 := by ring
      rw [harg1, harg3]
      rw [harg2] at hsub
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hsub
    rw [div_eq_mul_inv]
    linear_combination (2 : K)⁻¹ * h1'
  have hargα : α + ((n + 1 : ℕ) : K) = (α + 1) + (n : K) := by push_cast; ring
  have hargn : ((n + 1 : ℕ) : K) + α + β + ((j + 1 : ℕ) : K) =
      (n : K) + 1 + α + β + (j + 1) := by push_cast; ring
  have hcoeff : C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n - j) *
      Ring.choose (((n + 1 : ℕ) : K) + α + β + ((j + 1 : ℕ) : K)) (j + 1)) *
      (((j + 1 : ℕ) : K[X]) * C (2 : K)⁻¹) =
      C (((n : K) + α + β + 2) / 2) *
        C (Ring.choose (α + 1 + (n : K)) (n - j) *
          Ring.choose ((n : K) + (α + 1) + (β + 1) + j) j) := by
    rw [← C_eq_natCast, ← map_mul, ← map_mul, ← map_mul, hargα, hargn]
    congr 1
    push_cast
    linear_combination Ring.choose (α + 1 + (n : K)) (n - j) * h2
  calc C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n - j) *
          Ring.choose (((n + 1 : ℕ) : K) + α + β + ((j + 1 : ℕ) : K)) (j + 1)) *
        (((j + 1 : ℕ) : K[X]) * (C (2 : K)⁻¹ * (X - 1)) ^ j * C (2 : K)⁻¹)
      = (C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n - j) *
          Ring.choose (((n + 1 : ℕ) : K) + α + β + ((j + 1 : ℕ) : K)) (j + 1)) *
          (((j + 1 : ℕ) : K[X]) * C (2 : K)⁻¹)) * (C (2 : K)⁻¹ * (X - 1)) ^ j := by ring
    _ = _ := by rw [hcoeff]; ring

/-- Exact natural degree `natDegree (jacobiPoly ℝ α β n) = n` for `-1 < α` and `-1 < β`. -/
theorem natDegree_jacobiPoly_of_gt_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).natDegree = n := by
  refine natDegree_jacobiPoly α β n fun k hk ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Nonvanishing of `jacobiPoly ℝ α β n` for `-1 < α`. -/
theorem jacobiPoly_ne_zero_of_gt_neg_one {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    jacobiPoly ℝ α β n ≠ 0 := by
  intro hz
  have h1 : (jacobiPoly ℝ α β n).eval 1 = 0 := by rw [hz, eval_zero]
  rw [eval_one_jacobiPoly] at h1
  exact (ring_choose_add_pos hα n).ne' h1

/-- Endpoint positivity `0 < (jacobiPoly ℝ α β n).eval 1` for `-1 < α`. -/
theorem eval_one_jacobiPoly_pos {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    0 < (jacobiPoly ℝ α β n).eval 1 := by
  rw [eval_one_jacobiPoly]
  exact ring_choose_add_pos hα n

/-- Endpoint sign `0 < (-1) ^ n * (jacobiPoly ℝ α β n).eval (-1)` for `-1 < β`. -/
theorem eval_neg_one_jacobiPoly_sign (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (jacobiPoly ℝ α β n).eval (-1) := by
  rw [eval_neg_one_jacobiPoly, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
  exact ring_choose_add_pos hβ n

end AlgebraicAndEndpoints

section RealRoots

private lemma eval_constant_sign_on_Ioo_of_no_roots {R : ℝ[X]}
    (hR : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, R.eval x ≠ 0) :
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < R.eval x) ∨ (∀ x ∈ Set.Ioo (-1 : ℝ) 1, R.eval x < 0) := by
  have h0 : R.eval 0 ≠ 0 := hR 0 ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right
    intro x hx
    by_contra hge
    push Not at hge
    have hlt : 0 < R.eval x := lt_of_le_of_ne hge (hR x hx).symm
    rcases le_total x 0 with hx0 | hx0
    · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval 0) (R.eval x) := ⟨hneg.le, hlt.le⟩
      have hivt := intermediate_value_Icc' hx0 R.continuous.continuousOn h0mem
      rcases hivt with ⟨c, hc, hce⟩
      exact hR c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 (by norm_num)⟩ hce
    · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval 0) (R.eval x) := ⟨hneg.le, hlt.le⟩
      have hivt := intermediate_value_Icc hx0 R.continuous.continuousOn h0mem
      rcases hivt with ⟨c, hc, hce⟩
      exact hR c ⟨lt_of_lt_of_le (by norm_num) hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hce
  · left
    intro x hx
    by_contra hle
    push Not at hle
    have hlt : R.eval x < 0 := lt_of_le_of_ne hle (hR x hx)
    rcases le_total x 0 with hx0 | hx0
    · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval x) (R.eval 0) := ⟨hlt.le, hpos.le⟩
      have hivt := intermediate_value_Icc hx0 R.continuous.continuousOn h0mem
      rcases hivt with ⟨c, hc, hce⟩
      exact hR c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 (by norm_num)⟩ hce
    · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval x) (R.eval 0) := ⟨hlt.le, hpos.le⟩
      have hivt := intermediate_value_Icc' hx0 R.continuous.continuousOn h0mem
      rcases hivt with ⟨c, hc, hce⟩
      exact hR c ⟨lt_of_lt_of_le (by norm_num) hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hce

private lemma integral_jacobiWeight_mul_pos_of_nonneg_on_Ioo {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfnonneg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f x)
    (hfpos : ∃ c ∈ Set.Ioo (-1 : ℝ) 1, 0 < f c) :
    0 < ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * f x := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * f x
  have hint : IntervalIntegrable g volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul hα hβ hfcont.continuousOn
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)] g := by
    rw [Filter.EventuallyLE, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) α)
      (Real.rpow_nonneg (by linarith [hx.1]) β)) (hfnonneg x hx)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hint]
  refine ⟨by norm_num, ?_⟩
  rcases hfpos with ⟨c, hc, hfc⟩
  have hgcont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ α) (Set.Ioo (-1 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [hx.2])
    have h2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ β) (Set.Ioo (-1 : ℝ) 1) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [hx.1])
    exact (h1.mul h2).mul hfcont.continuousOn
  have hgc : 0 < g c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [hc.2]) α)
      (Real.rpow_pos_of_pos (by linarith [hc.1]) β)) hfc
  let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ g ⁻¹' Set.Ioi 0
  have hUopen : IsOpen U := hgcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hUne : U.Nonempty := ⟨c, hc, hgc⟩
  have hUsub : U ⊆ Function.support g ∩ Set.Ioc (-1 : ℝ) 1 := fun x hx ↦
    ⟨Function.mem_support.mpr (ne_of_gt hx.2), Set.Ioo_subset_Ioc_self hx.1⟩
  exact (hUopen.measure_pos volume hUne).trans_le (measure_mono hUsub)

private lemma jacobiPoly_odd_roots_in_Ioo_card_ge {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    n ≤ ((jacobiPoly ℝ α β n).roots.toFinset.filter
      (fun r ↦ r ∈ Set.Ioo (-1 : ℝ) 1 ∧ Odd ((jacobiPoly ℝ α β n).rootMultiplicity r))).card := by
  classical
  set P := jacobiPoly ℝ α β n
  have hPne : P ≠ 0 := jacobiPoly_ne_zero_of_gt_neg_one hα β n
  set S : Finset ℝ :=
    P.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo (-1 : ℝ) 1 ∧ Odd (P.rootMultiplicity r))
  by_contra hlt
  push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQmon : Q.Monic := monic_prod_X_sub_C id S
  have hQdeg : Q.degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hQmon.ne_zero]
    have hnd : Q.natDegree = S.card := by
      rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
      simp
    rw [hnd]
    exact WithBot.coe_lt_coe.mpr hlt
  have horth : ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * (Q.eval x * P.eval x) = 0 := by
    simpa [mul_assoc] using integral_jacobiWeight_mul_poly_eq_zero hα hβ n hQdeg
  obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hPne (by rw [hPfac, hq0, mul_zero])
  set A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo (-1 : ℝ) 1)
  set B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∉ Set.Ioo (-1 : ℝ) 1)
  have hsplit : P.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hSA : S ⊆ A := fun r hr ↦ by
    simp only [S, A, mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1⟩
  let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ P.rootMultiplicity r) * q
  have hRno : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, R.eval x ≠ 0 := by
    intro x hx hRx
    rw [eval_mul, eval_prod] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hq0
    · rw [Finset.prod_eq_zero_iff] at hB0
      rcases hB0 with ⟨r, hrB, hr0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      have hxr : x = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)
      subst hxr
      exact (mem_filter.mp hrB).2 hx
    · have hmem : x ∈ q.roots := (mem_roots hqne).mpr hq0
      rw [hqroots] at hmem
      exact Multiset.notMem_zero x hmem
  have hQPeval : ∀ x : ℝ, Q.eval x * P.eval x =
      (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) * R.eval x := by
    intro x
    have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hPfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [R, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      refine Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [hQev, hPev, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm]
  have heven_exp : ∀ r ∈ A, Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    intro r hr
    by_cases hodd : Odd (P.rootMultiplicity r)
    · have hrS : r ∈ S := by
        simp only [S, A, mem_filter] at hr ⊢
        exact ⟨hr.1, hr.2, hodd⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]
      exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (mem_filter.mp h).2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hprod_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hex : ∃ c ∈ Set.Ioo (-1 : ℝ) 1,
      0 < ∏ r ∈ A, (c - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    obtain ⟨c, hcIoo, hcnot⟩ := (hinf.sdiff A.finite_toSet).nonempty
    refine ⟨c, hcIoo, Finset.prod_pos fun r hr ↦ ?_⟩
    have hcr : c - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hcnot (h ▸ hr)
    exact lt_of_le_of_ne ((heven_exp r hr).pow_nonneg (c - r)) (pow_ne_zero _ hcr).symm
  rcases eval_constant_sign_on_Ioo_of_no_roots hRno with hRpos | hRneg
  · have hpos := integral_jacobiWeight_mul_pos_of_nonneg_on_Ioo hα hβ
      (f := fun x ↦ Q.eval x * P.eval x) (Q.continuous.mul P.continuous)
      (fun x hx ↦ by rw [hQPeval x]; exact mul_nonneg (hprod_nonneg x) (hRpos x hx).le)
      (by rcases hex with ⟨c, hc, hcp⟩
          exact ⟨c, hc, by rw [hQPeval c]; exact mul_pos hcp (hRpos c hc)⟩)
    linarith
  · have hpos := integral_jacobiWeight_mul_pos_of_nonneg_on_Ioo hα hβ
      (f := fun x ↦ -(Q.eval x * P.eval x)) (Q.continuous.mul P.continuous).neg
      (fun x hx ↦ by
        rw [hQPeval x]
        have hle : (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) *
            R.eval x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hprod_nonneg x) (hRneg x hx).le
        linarith)
      (by rcases hex with ⟨c, hc, hcp⟩
          refine ⟨c, hc, ?_⟩
          rw [hQPeval c]
          have hlt0 : (∏ r ∈ A, (c - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) *
              R.eval c < 0 := mul_neg_of_pos_of_neg hcp (hRneg c hc)
          linarith)
    have hneg_int : ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * -(Q.eval x * P.eval x) =
        -(∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * (Q.eval x * P.eval x)) := by
      simp_rw [mul_neg]
      exact intervalIntegral.integral_neg
    rw [hneg_int, horth, neg_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Exact root multiplicity count: `(jacobiPoly ℝ α β n).roots.card = n` for `-1 < α`, `-1 < β`. -/
theorem card_roots_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).roots.card = n := by
  classical
  have hodd := jacobiPoly_odd_roots_in_Ioo_card_ge hα hβ n
  have h1 : ((jacobiPoly ℝ α β n).roots.toFinset.filter
      (fun r ↦ r ∈ Set.Ioo (-1 : ℝ) 1 ∧
        Odd ((jacobiPoly ℝ α β n).rootMultiplicity r))).card ≤
      (jacobiPoly ℝ α β n).roots.toFinset.card :=
    Finset.card_filter_le _ _
  have h2 : (jacobiPoly ℝ α β n).roots.toFinset.card ≤ (jacobiPoly ℝ α β n).roots.card :=
    Multiset.toFinset_card_le _
  have h3 : (jacobiPoly ℝ α β n).roots.card ≤ n := by
    simpa [natDegree_jacobiPoly_of_gt_neg_one hα hβ n] using
      card_roots' (jacobiPoly ℝ α β n)
  omega

/-- Exact distinct root count: `(jacobiPoly ℝ α β n).roots.toFinset.card = n` for `-1 < α`,
`-1 < β`. -/
theorem card_roots_toFinset_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).roots.toFinset.card = n := by
  classical
  have hodd := jacobiPoly_odd_roots_in_Ioo_card_ge hα hβ n
  have h1 := Finset.card_filter_le (jacobiPoly ℝ α β n).roots.toFinset
    (fun r ↦ r ∈ Set.Ioo (-1 : ℝ) 1 ∧ Odd ((jacobiPoly ℝ α β n).rootMultiplicity r))
  have h2 : (jacobiPoly ℝ α β n).roots.toFinset.card ≤ (jacobiPoly ℝ α β n).roots.card :=
    Multiset.toFinset_card_le _
  rw [card_roots_jacobiPoly hα hβ n] at h2
  omega

/-- Every classical Jacobi polynomial `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) splits over `ℝ`. -/
theorem splits_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).Splits := by
  rw [splits_iff_card_roots, card_roots_jacobiPoly hα hβ n,
    natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

/-- All real roots of `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) are simple (no duplicates). -/
theorem nodup_roots_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, card_roots_toFinset_jacobiPoly hα hβ n,
    card_roots_jacobiPoly hα hβ n]

/-- Every classical Jacobi polynomial `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) is separable. -/
theorem separable_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).Separable :=
  (nodup_roots_iff_of_splits (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
    (splits_jacobiPoly hα hβ n)).mp (nodup_roots_jacobiPoly hα hβ n)

/-- Every root of `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) lies strictly inside `(-1, 1)`. -/
theorem mem_Ioo_of_mem_roots_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {r : ℝ}
    (hr : r ∈ (jacobiPoly ℝ α β n).roots) : r ∈ Set.Ioo (-1 : ℝ) 1 := by
  classical
  set S := (jacobiPoly ℝ α β n).roots.toFinset.filter
    (fun x ↦ x ∈ Set.Ioo (-1 : ℝ) 1 ∧ Odd ((jacobiPoly ℝ α β n).rootMultiplicity x))
  have hsub : S ⊆ (jacobiPoly ℝ α β n).roots.toFinset := Finset.filter_subset _ _
  have hcard : S.card = (jacobiPoly ℝ α β n).roots.toFinset.card := by
    have hle : S.card ≤ (jacobiPoly ℝ α β n).roots.toFinset.card := Finset.card_le_card hsub
    have hge : n ≤ S.card := jacobiPoly_odd_roots_in_Ioo_card_ge hα hβ n
    rw [card_roots_toFinset_jacobiPoly hα hβ n] at hle ⊢
    omega
  have heq : S = (jacobiPoly ℝ α β n).roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hrS : r ∈ S := by rw [heq]; exact Multiset.mem_toFinset.mpr hr
  exact (Finset.mem_filter.mp hrS).2.1

end RealRoots

section OrderedZeros

/-- The `k`-th smallest zero of `jacobiPoly ℝ α β n` (for `k : Fin n`), defaulting to `0` if
the distinct root set does not have cardinality `n`. -/
noncomputable def jacobiZero (α β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  if h : (jacobiPoly ℝ α β n).roots.toFinset.card = n then
    (jacobiPoly ℝ α β n).roots.toFinset.orderEmbOfFin h k
  else 0

/-- Definitional characterization of `jacobiZero`. -/
theorem jacobiZero_def (α β : ℝ) (n : ℕ) (k : Fin n) :
    jacobiZero α β n k =
      if h : (jacobiPoly ℝ α β n).roots.toFinset.card = n then
        (jacobiPoly ℝ α β n).roots.toFinset.orderEmbOfFin h k
      else 0 :=
  (rfl)

/-- The smallest zero of `jacobiPoly ℝ α β n` for `0 < n`, defaulting to `0` at `n = 0`. -/
noncomputable def jacobiSmallestZero (α β : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then jacobiZero α β n ⟨0, h⟩ else 0

/-- Definitional characterization of `jacobiSmallestZero`. -/
theorem jacobiSmallestZero_def (α β : ℝ) (n : ℕ) :
    jacobiSmallestZero α β n = if h : 0 < n then jacobiZero α β n ⟨0, h⟩ else 0 :=
  (rfl)

/-- The largest zero of `jacobiPoly ℝ α β n` for `0 < n`, defaulting to `0` at `n = 0`. -/
noncomputable def jacobiLargestZero (α β : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then jacobiZero α β n ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-- Definitional characterization of `jacobiLargestZero`. -/
theorem jacobiLargestZero_def (α β : ℝ) (n : ℕ) :
    jacobiLargestZero α β n =
      if h : 0 < n then jacobiZero α β n ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 :=
  (rfl)

private lemma jacobiZero_eq_orderEmbOfFin {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    jacobiZero α β n k =
      (jacobiPoly ℝ α β n).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_jacobiPoly hα hβ n) k := by
  simp only [jacobiZero_def, card_roots_toFinset_jacobiPoly hα hβ n, ↓reduceDIte]

/-- The zeros `jacobiZero α β n` are strictly increasing in `k : Fin n` for `-1 < α`, `-1 < β`. -/
theorem strictMono_jacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictMono (jacobiZero α β n) := by
  intro i j hij
  rw [jacobiZero_eq_orderEmbOfFin hα hβ n i, jacobiZero_eq_orderEmbOfFin hα hβ n j]
  exact ((jacobiPoly ℝ α β n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_jacobiPoly hα hβ n)).strictMono hij

/-- Every `jacobiZero α β n k` lies in `(jacobiPoly ℝ α β n).roots` for `-1 < α`, `-1 < β`. -/
theorem jacobiZero_mem_roots {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    jacobiZero α β n k ∈ (jacobiPoly ℝ α β n).roots := by
  rw [jacobiZero_eq_orderEmbOfFin hα hβ n k]
  exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ k)

/-- Every `jacobiZero α β n k` is a root of `jacobiPoly ℝ α β n` for `-1 < α`, `-1 < β`. -/
@[simp]
theorem eval_jacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    (jacobiPoly ℝ α β n).eval (jacobiZero α β n k) = 0 :=
  ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n)).mp
    (jacobiZero_mem_roots hα hβ n k)).eq_zero

/-- Every `jacobiZero α β n k` lies in `(-1, 1)` for `-1 < α`, `-1 < β`. -/
theorem jacobiZero_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    jacobiZero α β n k ∈ Set.Ioo (-1 : ℝ) 1 :=
  mem_Ioo_of_mem_roots_jacobiPoly hα hβ (jacobiZero_mem_roots hα hβ n k)

/-- Membership in `(jacobiPoly ℝ α β n).roots` is equivalent to being `jacobiZero α β n k` for
some `k : Fin n`. -/
theorem mem_roots_jacobiPoly_iff_exists_jacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : ℝ} :
    x ∈ (jacobiPoly ℝ α β n).roots ↔ ∃ k : Fin n, jacobiZero α β n k = x := by
  constructor
  · intro hx
    have hx' : x ∈ ((jacobiPoly ℝ α β n).roots.toFinset : Set ℝ) :=
      Multiset.mem_toFinset.mpr hx
    rw [← Finset.range_orderEmbOfFin _ (card_roots_toFinset_jacobiPoly hα hβ n)] at hx'
    rcases hx' with ⟨k, rfl⟩
    exact ⟨k, jacobiZero_eq_orderEmbOfFin hα hβ n k⟩
  · rintro ⟨k, rfl⟩
    exact jacobiZero_mem_roots hα hβ n k

/-- The smallest zero `jacobiSmallestZero α β n` lies in `(-1, 1)` for `-1 < α`, `-1 < β`,
`0 < n`. -/
theorem jacobiSmallestZero_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    jacobiSmallestZero α β n ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [jacobiSmallestZero_def, hn, ↓reduceDIte]
  exact jacobiZero_mem_Ioo hα hβ n ⟨0, hn⟩

/-- The largest zero `jacobiLargestZero α β n` lies in `(-1, 1)` for `-1 < α`, `-1 < β`,
`0 < n`. -/
theorem jacobiLargestZero_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    jacobiLargestZero α β n ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [jacobiLargestZero_def, hn, ↓reduceDIte]
  exact jacobiZero_mem_Ioo hα hβ n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

/-- Lower extremity: `jacobiSmallestZero α β n ≤ jacobiZero α β n k`. -/
theorem jacobiSmallestZero_le_jacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiSmallestZero α β n ≤ jacobiZero α β n k := by
  have hn : 0 < n := Fin.pos k
  simp only [jacobiSmallestZero_def, hn, ↓reduceDIte]
  exact (strictMono_jacobiZero hα hβ n).monotone (show (0 : ℕ) ≤ k.val from Nat.zero_le k.val)

/-- Upper extremity: `jacobiZero α β n k ≤ jacobiLargestZero α β n`. -/
theorem jacobiZero_le_jacobiLargestZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β n k ≤ jacobiLargestZero α β n := by
  have hn : 0 < n := Fin.pos k
  simp only [jacobiLargestZero_def, hn, ↓reduceDIte]
  exact (strictMono_jacobiZero hα hβ n).monotone (by change k.val ≤ n - 1; omega)

/-- `jacobiSmallestZero α β n` is a root of `jacobiPoly ℝ α β n` for `0 < n`. -/
@[simp]
theorem eval_jacobiSmallestZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    (jacobiPoly ℝ α β n).eval (jacobiSmallestZero α β n) = 0 := by
  simp only [jacobiSmallestZero_def, hn, ↓reduceDIte]
  exact eval_jacobiZero hα hβ n ⟨0, hn⟩

/-- `jacobiLargestZero α β n` is a root of `jacobiPoly ℝ α β n` for `0 < n`. -/
@[simp]
theorem eval_jacobiLargestZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    (jacobiPoly ℝ α β n).eval (jacobiLargestZero α β n) = 0 := by
  simp only [jacobiLargestZero_def, hn, ↓reduceDIte]
  exact eval_jacobiZero hα hβ n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

/-- Explicit degree-one largest zero `jacobiLargestZero α β 1 = (β - α) / (α + β + 2)`. -/
theorem jacobiLargestZero_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    jacobiLargestZero α β 1 = (β - α) / (α + β + 2) := by
  have hev := eval_jacobiLargestZero hα hβ Nat.zero_lt_one
  rw [jacobiPoly_one, eval_add, eval_mul, eval_C, eval_X, eval_C] at hev
  have hden : α + β + 2 ≠ 0 := by linarith
  field_simp [hden]
  linarith

/-- Explicit degree-one smallest zero `jacobiSmallestZero α β 1 = (β - α) / (α + β + 2)`. -/
theorem jacobiSmallestZero_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    jacobiSmallestZero α β 1 = (β - α) / (α + β + 2) := by
  have h1 : jacobiSmallestZero α β 1 = jacobiLargestZero α β 1 := by
    simp only [jacobiSmallestZero_def, jacobiLargestZero_def, Nat.zero_lt_one, ↓reduceDIte]
  rw [h1, jacobiLargestZero_one hα hβ]

/-- Reflection symmetry of ordered Jacobi zeros:
`jacobiZero α β n k = -jacobiZero β α n k.rev`. -/
theorem jacobiZero_eq_neg_jacobiZero_rev {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) : jacobiZero α β n k = -jacobiZero β α n k.rev := by
  have hf_mem : ∀ j : Fin n, -jacobiZero β α n j.rev ∈ (jacobiPoly ℝ α β n).roots.toFinset := by
    intro j
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n), IsRoot.def,
      jacobiPoly_eval_neg, eval_jacobiZero hβ hα n j.rev, mul_zero]
  have hf_mono : StrictMono (fun j : Fin n ↦ -jacobiZero β α n j.rev) := fun i j hij ↦
    neg_lt_neg (strictMono_jacobiZero hβ hα n (Fin.rev_lt_rev.mpr hij))
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_jacobiPoly hα hβ n)
    hf_mem hf_mono
  have hk := congrFun huniq k
  rw [jacobiZero_eq_orderEmbOfFin hα hβ n k]
  exact hk.symm

/-- Reflection symmetry between extreme zeros:
`jacobiSmallestZero α β n = -jacobiLargestZero β α n`. -/
theorem jacobiSmallestZero_eq_neg_jacobiLargestZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) : jacobiSmallestZero α β n = -jacobiLargestZero β α n := by
  by_cases hn : 0 < n
  · simp only [jacobiSmallestZero_def, jacobiLargestZero_def, hn, ↓reduceDIte]
    rw [jacobiZero_eq_neg_jacobiZero_rev hα hβ n ⟨0, hn⟩]
    have hrev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
      ext
      simp [Fin.rev]
    rw [hrev]
  · simp [jacobiSmallestZero_def, jacobiLargestZero_def, hn]

/-- Boundary distance reflection:
`1 + jacobiSmallestZero α β n = 1 - jacobiLargestZero β α n`. -/
theorem one_add_jacobiSmallestZero_eq_one_sub_jacobiLargestZero {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) :
    1 + jacobiSmallestZero α β n = 1 - jacobiLargestZero β α n := by
  rw [jacobiSmallestZero_eq_neg_jacobiLargestZero hα hβ n, sub_eq_add_neg]

end OrderedZeros

section ReciprocalPolynomial

/-- Coefficient `b_i = C(n, i) * (n + α + β + 1)_i / (α + 1)_i` of the monic reciprocal-root
Jacobi polynomial. -/
noncomputable def jacobiReciprocalCoeff (α β : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * (ascPochhammer ℝ i).eval ((n : ℝ) + α + β + 1) /
    (ascPochhammer ℝ i).eval (α + 1)

/-- Definitional expansion of `jacobiReciprocalCoeff`. -/
theorem jacobiReciprocalCoeff_def (α β : ℝ) (n i : ℕ) :
    jacobiReciprocalCoeff α β n i =
      (n.choose i : ℝ) * (ascPochhammer ℝ i).eval ((n : ℝ) + α + β + 1) /
        (ascPochhammer ℝ i).eval (α + 1) :=
  (rfl)

/-- Leading coefficient `b_0 = 1` of the reciprocal-root Jacobi polynomial. -/
@[simp]
theorem jacobiReciprocalCoeff_zero (α β : ℝ) (n : ℕ) :
    jacobiReciprocalCoeff α β n 0 = 1 := by
  simp [jacobiReciprocalCoeff_def]

/-- Monic reciprocal-root polynomial `P(z) = ∑_{i=0}^n (-1)^i b_i z^{n - i}` whose zeros are
`2 / (1 - x_{k,n}(α, β))`. -/
noncomputable def jacobiReciprocalPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), C ((-1 : ℝ) ^ i * jacobiReciprocalCoeff α β n i) * X ^ (n - i)

/-- Definitional expansion of `jacobiReciprocalPoly`. -/
theorem jacobiReciprocalPoly_def (α β : ℝ) (n : ℕ) :
    jacobiReciprocalPoly α β n =
      ∑ i ∈ range (n + 1), C ((-1 : ℝ) ^ i * jacobiReciprocalCoeff α β n i) * X ^ (n - i) :=
  (rfl)

/-- The `k`-th reciprocal zero `z_k = 2 / (1 - x_{k,n}(α, β))` of `jacobiReciprocalPoly α β n`. -/
noncomputable def jacobiReciprocalZero (α β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  2 / (1 - jacobiZero α β n k)

/-- Definitional expansion of `jacobiReciprocalZero`. -/
theorem jacobiReciprocalZero_def (α β : ℝ) (n : ℕ) (k : Fin n) :
    jacobiReciprocalZero α β n k = 2 / (1 - jacobiZero α β n k) :=
  (rfl)

/-- Coefficient of `X ^ (n - i)` in `jacobiReciprocalPoly α β n` for `i ≤ n`. -/
theorem coeff_jacobiReciprocalPoly_sub (α β : ℝ) {n i : ℕ} (hi : i ≤ n) :
    (jacobiReciprocalPoly α β n).coeff (n - i) =
      (-1 : ℝ) ^ i * jacobiReciprocalCoeff α β n i := by
  rw [jacobiReciprocalPoly_def, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow]
    simp only [↓reduceIte, mul_one]
  · intro j hj hji
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne : n - i ≠ n - j := by omega
    rw [coeff_C_mul, coeff_X_pow]
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hi'
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) hi'

/-- `jacobiReciprocalPoly α β n` is monic. -/
theorem jacobiReciprocalPoly_monic (α β : ℝ) (n : ℕ) :
    (jacobiReciprocalPoly α β n).Monic := by
  have hle : (jacobiReciprocalPoly α β n).natDegree ≤ n := by
    rw [jacobiReciprocalPoly_def]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.sub_le n i)
  have h1 : (jacobiReciprocalPoly α β n).coeff n = 1 := by
    simpa using coeff_jacobiReciprocalPoly_sub α β (Nat.zero_le n)
  exact monic_of_natDegree_le_of_coeff_eq_one n hle h1

/-- Exact natural degree `natDegree (jacobiReciprocalPoly α β n) = n`. -/
@[simp]
theorem natDegree_jacobiReciprocalPoly (α β : ℝ) (n : ℕ) :
    (jacobiReciprocalPoly α β n).natDegree = n := by
  have hle : (jacobiReciprocalPoly α β n).natDegree ≤ n := by
    rw [jacobiReciprocalPoly_def]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.sub_le n i)
  have h1 : (jacobiReciprocalPoly α β n).coeff n = 1 := by
    simpa using coeff_jacobiReciprocalPoly_sub α β (Nat.zero_le n)
  exact natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)

/-- Exact evaluation identity relating `jacobiReciprocalPoly` to `jacobiPoly`:
for `-1 < α` and `z ≠ 0`,
`P(z) = (n! / (α + 1)_n) * z^n * P_n^{(α, β)}(1 - 2 / z)`. -/
theorem eval_jacobiReciprocalPoly_eq {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) {z : ℝ}
    (hz : z ≠ 0) :
    (jacobiReciprocalPoly α β n).eval z =
      (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) * z ^ n *
        (jacobiPoly ℝ α β n).eval (1 - 2 / z) := by
  have hα_ne : ∀ k < n, α + 1 + (k : ℝ) ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [jacobiPoly_eval_eq_ordinaryHypergeometric α β n hα_ne (1 - 2 / z),
    ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := range (n + 1))]
  · have hch : Ring.choose (α + n) n = (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) := by
      have hmul := factorial_mul_choose_eq_ascPochhammer (α + 1) n
      rw [show α + 1 + (n : ℝ) - 1 = α + n by ring] at hmul
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hfac]
      linarith
    have hpoch_n_ne : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hcancel : (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) * z ^ n *
        (Ring.choose (α + n) n) = z ^ n := by
      rw [hch]
      field_simp [hpoch_n_ne, hfac_ne]
    rw [← mul_assoc, hcancel, jacobiReciprocalPoly_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpoch_i_ne : (ascPochhammer ℝ i).eval (α + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) i).ne'
    have hifac_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hneg_n : (ascPochhammer ℝ i).eval (-(n : ℝ)) =
        (-1 : ℝ) ^ i * (i ! : ℝ) * (n.choose i : ℝ) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
    have hzpow : z ^ n * (z⁻¹) ^ i = z ^ (n - i) := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hz), ← pow_add,
        Nat.sub_add_cancel hin]
    have harg : (1 - (1 - 2 / z)) / 2 = z⁻¹ := by
      field_simp [hz]
      ring
    simp only [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, jacobiReciprocalCoeff_def,
      harg, hneg_n]
    calc (-1 : ℝ) ^ i * ((n.choose i : ℝ) * (ascPochhammer ℝ i).eval ((n : ℝ) + α + β + 1) /
            (ascPochhammer ℝ i).eval (α + 1)) * z ^ (n - i)
        = (-1 : ℝ) ^ i * ((n.choose i : ℝ) * (ascPochhammer ℝ i).eval ((n : ℝ) + α + β + 1) /
            (ascPochhammer ℝ i).eval (α + 1)) * (z ^ n * (z⁻¹) ^ i) := by rw [hzpow]
      _ = z ^ n * ((i ! : ℝ)⁻¹ * ((-1 : ℝ) ^ i * (i ! : ℝ) * (n.choose i : ℝ)) *
            (ascPochhammer ℝ i).eval ((n : ℝ) + α + β + 1) *
            ((ascPochhammer ℝ i).eval (α + 1))⁻¹ * (z⁻¹) ^ i) := by
            field_simp [hpoch_i_ne, hifac_ne]
  · intro k hk
    have hnk : n < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [ascPochhammer_eval_neg_natCast_of_lt hnk]

/-- Every reciprocal zero `jacobiReciprocalZero α β n k` strictly exceeds `1`. -/
theorem one_lt_jacobiReciprocalZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) : 1 < jacobiReciprocalZero α β n k := by
  have hx := jacobiZero_mem_Ioo hα hβ n k
  rw [jacobiReciprocalZero_def, one_lt_div (by linarith [hx.2])]
  linarith [hx.1]

/-- The reciprocal zeros `jacobiReciprocalZero α β n` are strictly increasing in `k : Fin n`. -/
theorem strictMono_jacobiReciprocalZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictMono (jacobiReciprocalZero α β n) := by
  intro i j hij
  have hlt : jacobiZero α β n i < jacobiZero α β n j := strictMono_jacobiZero hα hβ n hij
  have hxi := jacobiZero_mem_Ioo hα hβ n i
  have hxj := jacobiZero_mem_Ioo hα hβ n j
  rw [jacobiReciprocalZero_def, jacobiReciprocalZero_def]
  exact div_lt_div_of_pos_left two_pos (by linarith [hxj.2]) (by linarith)

/-- Every `jacobiReciprocalZero α β n k` is a root of `jacobiReciprocalPoly α β n`. -/
@[simp]
theorem eval_jacobiReciprocalZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    (jacobiReciprocalPoly α β n).eval (jacobiReciprocalZero α β n k) = 0 := by
  have hzpos : 0 < jacobiReciprocalZero α β n k :=
    lt_trans zero_lt_one (one_lt_jacobiReciprocalZero hα hβ n k)
  rw [eval_jacobiReciprocalPoly_eq hα β n hzpos.ne']
  have h1x : 1 - jacobiZero α β n k ≠ 0 := by linarith [(jacobiZero_mem_Ioo hα hβ n k).2]
  have hinv : 1 - 2 / jacobiReciprocalZero α β n k = jacobiZero α β n k := by
    rw [jacobiReciprocalZero_def]
    field_simp [h1x]
    ring
  rw [hinv, eval_jacobiZero hα hβ n k, mul_zero]

/-- Exact multiset of roots of `jacobiReciprocalPoly α β n` for `-1 < α`, `-1 < β`. -/
theorem roots_jacobiReciprocalPoly_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiReciprocalPoly α β n).roots =
      (Finset.univ.image (jacobiReciprocalZero α β n)).val := by
  have hinj : Function.Injective (jacobiReciprocalZero α β n) :=
    (strictMono_jacobiReciprocalZero hα hβ n).injective
  refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_
    (jacobiReciprocalPoly_monic α β n).ne_zero
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact eval_jacobiReciprocalZero hα hβ n k
  · rw [natDegree_jacobiReciprocalPoly, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]

/-- `jacobiReciprocalPoly α β n` splits completely over `ℝ` for `-1 < α`, `-1 < β`. -/
theorem splits_jacobiReciprocalPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiReciprocalPoly α β n).Splits := by
  have hinj : Function.Injective (jacobiReciprocalZero α β n) :=
    (strictMono_jacobiReciprocalZero hα hβ n).injective
  rw [splits_iff_card_roots, roots_jacobiReciprocalPoly_eq hα hβ n, natDegree_jacobiReciprocalPoly]
  change (Finset.univ.image (jacobiReciprocalZero α β n)).card = n
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- All roots of `jacobiReciprocalPoly α β n` are simple (no duplicates) for `-1 < α`,
`-1 < β`. -/
theorem nodup_roots_jacobiReciprocalPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiReciprocalPoly α β n).roots.Nodup := by
  rw [roots_jacobiReciprocalPoly_eq hα hβ n]
  exact (Finset.univ.image (jacobiReciprocalZero α β n)).nodup

/-- Membership in `(jacobiReciprocalPoly α β n).roots` is equivalent to being
`jacobiReciprocalZero α β n k` for some `k : Fin n`. -/
theorem mem_roots_jacobiReciprocalPoly_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {z : ℝ} :
    z ∈ (jacobiReciprocalPoly α β n).roots ↔ ∃ k : Fin n, jacobiReciprocalZero α β n k = z := by
  rw [roots_jacobiReciprocalPoly_eq hα hβ n]
  change z ∈ Finset.univ.image (jacobiReciprocalZero α β n) ↔ _
  simp

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: the degree-one Legendre polynomial `P_1^{(0, 0)}(X) = X` has unique zero
`0 ∈ (-1, 1)` and reciprocal zero `2 > 1`. -/
theorem jacobiZero_legendre_one :
    jacobiZero 0 0 1 ⟨0, Nat.zero_lt_one⟩ = 0 ∧
      jacobiSmallestZero 0 0 1 = 0 ∧
      jacobiLargestZero 0 0 1 = 0 ∧
      jacobiReciprocalZero 0 0 1 ⟨0, Nat.zero_lt_one⟩ = 2 := by
  have hmax : jacobiLargestZero 0 0 1 = 0 := by
    rw [jacobiLargestZero_one (by norm_num) (by norm_num)]
    norm_num
  have hmin : jacobiSmallestZero 0 0 1 = 0 := by
    rw [jacobiSmallestZero_one (by norm_num) (by norm_num)]
    norm_num
  have hz0 : jacobiZero 0 0 1 ⟨0, Nat.zero_lt_one⟩ = 0 := by
    simpa [jacobiSmallestZero_def] using hmin
  refine ⟨hz0, hmin, hmax, ?_⟩
  rw [jacobiReciprocalZero_def, hz0]
  norm_num

end ReciprocalPolynomial

end Polynomial
