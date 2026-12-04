module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Extremal Growth Outside [-1, 1]

Hyperbolic-cosine representation, strict monotonicity on `[1, ∞)`, reflection parity, and
classical Chebyshev extremal growth bounds outside `[-1, 1]` for real polynomials bounded by `1`
on `[-1, 1]` (the polynomial foundation of Dolph--Chebyshev window and array synthesis):

1. Hyperbolic evaluation `(T ℝ m).eval x = Real.cosh (m * Real.arcosh x)` for `1 ≤ x`, strict
   monotonicity of `x ↦ (T ℝ m).eval x` on `[1, ∞)` for `m ≥ 1`, and algebraic reflection parity
   `(T R m).comp (-X) = (-1) ^ m * T R m` over any commutative ring `R`.
2. Uniqueness of extremal growth: if `P : ℝ[X]` has `P.natDegree ≤ m` (`m ≥ 1`), `|P(u)| ≤ 1` on
   `[-1, 1]`, and `P(x₀) = T_m(x₀)` at some `x₀ > 1`, then `P = T ℝ m` (proved by counting zeros
   and double interior tangential zeros of `T_m - P` at the Chebyshev extrema
   `cos (k * π / m)`).
3. Chebyshev extremal growth inequalities `|P(x₀)| ≤ T_m(x₀) = cosh (m * arcosh x₀)` for `x₀ > 1`,
   strict inequality `|P(x₀)| < T_m(x₀)` whenever `P ≠ ±T_m` (`m ≥ 1`), and degree-bound sharpness.

## Main results

* `PaperLib.Polynomial.Chebyshev.eval_T_of_one_le`,
  `PaperLib.Polynomial.Chebyshev.strictMonoOn_eval_T_Ici`,
  `PaperLib.Polynomial.Chebyshev.eval_T_neg_nat`.
* `PaperLib.Polynomial.Chebyshev.eq_T_of_eval_eq_of_one_lt`,
  `PaperLib.Polynomial.Chebyshev.abs_eval_le_eval_T_of_one_lt`,
  `PaperLib.Polynomial.Chebyshev.abs_eval_le_cosh_of_one_lt`,
  `PaperLib.Polynomial.Chebyshev.abs_eval_lt_eval_T_of_ne_of_one_lt`.
* `PaperLib.Polynomial.Chebyshev.chebyshev_extremal_growth_degree_sharpness`.

## References

* H. Dette, *A note on some peculiar nonlinear extremal phenomena of the Chebyshev polynomials*,
  Proc. Edinb. Math. Soc. 38 (1995), 343–355, `doi:10.1017/s001309150001912x`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Extended Edition,
  SIAM, 2019, `doi:10.1137/1.9781611975949`.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 1939,
  `doi:10.1090/coll/023`.
-/

public section

open _root_.Polynomial.Chebyshev
open scoped _root_.Polynomial

namespace PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Hyperbolic Representation, Monotonicity, and Parity -/

/-- For `1 ≤ x`, the `m`-th real Chebyshev polynomial of the first kind evaluates via hyperbolic
cosine as `(T ℝ m).eval x = Real.cosh (m * Real.arcosh x)`. -/
theorem eval_T_of_one_le (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ m).eval x = Real.cosh ((m : ℝ) * Real.arcosh x) := by
  nth_rw 1 [← Real.cosh_arcosh hx]
  rw [T_real_cosh]
  simp

/-- For `m ≥ 1`, `x ↦ (T ℝ m).eval x` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_eval_T_Ici {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun x : ℝ ↦ (T ℝ m).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [eval_T_of_one_le m hx, eval_T_of_one_le m hy]
  refine Real.cosh_strictMonoOn
    (mul_nonneg (Nat.cast_nonneg m) (Real.arcosh_nonneg hx))
    (mul_nonneg (Nat.cast_nonneg m) (Real.arcosh_nonneg hy)) ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact mul_lt_mul_of_pos_left
    ((Real.arcosh_lt_arcosh (by linarith [Set.mem_Ici.mp hx])
      (by linarith [Set.mem_Ici.mp hy])).mpr hxy) hm_pos

private theorem T_comp_neg_X (R : Type*) [CommRing R] (m : ℕ) :
    (T R m).comp (-Polynomial.X) = (-1 : R[X]) ^ m * T R m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    have hrec : T R (k + 2 : ℕ) = 2 * Polynomial.X * T R (k + 1 : ℕ) - T R (k : ℕ) := by
      have h := T_add_two R (k : ℕ)
      norm_cast at h ⊢
    rw [hrec, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, ih1, ih2]
    have hpow1 : (-1 : R[X]) ^ (k + 1) = -((-1 : R[X]) ^ k) := by rw [pow_succ]; ring
    have hpow2 : (-1 : R[X]) ^ (k + 2) = (-1 : R[X]) ^ k := by rw [pow_succ, pow_succ]; ring
    rw [hpow1, hpow2]
    ring

/-- Pointwise parity of `T R m` over any commutative ring `R`:
`(T R m).eval (-x) = (-1 : R) ^ m * (T R m).eval x`. -/
theorem eval_T_neg_nat (R : Type*) [CommRing R] (m : ℕ) (x : R) :
    (T R m).eval (-x) = (-1 : R) ^ m * (T R m).eval x := by
  have h := congr_arg (Polynomial.eval x) (T_comp_neg_X R m)
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h
  exact h

/-! ### Section 2: Uniqueness and Extremal Growth Outside [-1, 1] -/

private lemma sum_rootMultiplicity_le_natDegree (p : ℝ[X]) (S : Finset ℝ) :
    ∑ x ∈ S, p.rootMultiplicity x ≤ p.natDegree := by
  classical
  let M : Multiset ℝ := S.sum fun x ↦ Multiset.replicate (p.rootMultiplicity x) x
  have hle : M ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro y
    simp only [M, Multiset.count_sum', Multiset.count_replicate, Polynomial.count_roots]
    by_cases hy : y ∈ S
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        simp [hxy]
      · intro hny
        exact absurd hy hny
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro x hx
        have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
        simp [hxy]
  calc
    ∑ x ∈ S, p.rootMultiplicity x
      = M.card := by simp [M]
    _ ≤ p.roots.card := Multiset.card_le_card hle
    _ ≤ p.natDegree := Polynomial.card_roots' p

private lemma strictAnti_chebNode {m : ℕ} (hm : 1 ≤ m) {j k : ℕ} (hjk : j < k) (hkm : k ≤ m) :
    Real.cos ((k : ℝ) * Real.pi / m) < Real.cos ((j : ℝ) * Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj_nonneg : 0 ≤ (j : ℝ) * Real.pi / m := by positivity
  have hk_le_pi : (k : ℝ) * Real.pi / m ≤ Real.pi := by
    rw [div_le_iff₀ hm_pos]
    calc
      (k : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi := by gcongr
      _ = Real.pi * m := mul_comm _ _
  have hlt : (j : ℝ) * Real.pi / m < (k : ℝ) * Real.pi / m := by gcongr
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hj_nonneg hk_le_pi hlt

private lemma chebNode_le_of_le {m : ℕ} (hm : 1 ≤ m) {j k : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) :
    Real.cos ((k : ℝ) * Real.pi / m) ≤ Real.cos ((j : ℝ) * Real.pi / m) := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · exact (strictAnti_chebNode hm hlt hkm).le

private lemma negOnePow_mul_eval_sub_nonneg {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * (T ℝ m - P).eval (Real.cos ((k : ℝ) * Real.pi / m)) := by
  set t : ℝ := Real.cos ((k : ℝ) * Real.pi / m)
  have hPt : |P.eval t| ≤ 1 := hbnd t (Real.cos_mem_Icc _)
  have hTt : (T ℝ m).eval t = (-1 : ℝ) ^ k := by
    rw [eval_T_real_cos_int_mul_pi_div (Nat.ne_of_gt hm)]
    simp
  rw [Polynomial.eval_sub, hTt]
  rcases k.even_or_odd with hk_even | hk_odd
  · rw [hk_even.neg_one_pow, one_mul, sub_nonneg]
    exact (abs_le.mp hPt).2
  · rw [hk_odd.neg_one_pow]
    linarith [(abs_le.mp hPt).1]

private lemma one_lt_rootMultiplicity_sub_of_interior {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) (hR : T ℝ m - P ≠ 0)
    {k : ℕ} (hk0 : 0 < k) (hkm : k < m)
    (hzt : (T ℝ m - P).eval (Real.cos ((k : ℝ) * Real.pi / m)) = 0) :
    1 < (T ℝ m - P).rootMultiplicity (Real.cos ((k : ℝ) * Real.pi / m)) := by
  set t : ℝ := Real.cos ((k : ℝ) * Real.pi / m)
  have ht_mem : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpos : 0 < (k : ℝ) * Real.pi / m := by positivity
    have hlt : (k : ℝ) * Real.pi / m < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      calc
        (k : ℝ) * Real.pi < (m : ℝ) * Real.pi := by gcongr
        _ = Real.pi * m := mul_comm _ _
    refine ⟨?_, ?_⟩
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le le_rfl hlt
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le hpos
  have hPt : P.eval t = (T ℝ m).eval t := by
    rw [Polynomial.eval_sub, sub_eq_zero] at hzt
    exact hzt.symm
  have hPderiv : P.derivative.eval t = 0 := by
    rw [← P.deriv]
    rcases k.even_or_odd with hk_even | hk_odd
    · have hval : P.eval t = 1 := by
        rw [hPt, eval_T_real_cos_int_mul_pi_div (Nat.ne_of_gt hm),
          Int.negOnePow_even k ((Int.even_natCast k).mpr hk_even)]
        norm_num
      have hmax : IsLocalMax P.eval t := by
        refine eventually_nhds_iff.mpr ⟨Set.Ioo (-1 : ℝ) 1, fun u hu ↦ ?_, isOpen_Ioo, ht_mem⟩
        dsimp only
        rw [hval]
        exact (abs_le.mp (hbnd u (Set.Ioo_subset_Icc_self hu))).2
      exact hmax.deriv_eq_zero
    · have hval : P.eval t = -1 := by
        rw [hPt, eval_T_real_cos_int_mul_pi_div (Nat.ne_of_gt hm),
          Int.negOnePow_odd k ((Int.odd_natCast k).mpr hk_odd)]
        norm_num
      have hmin : IsLocalMin P.eval t := by
        refine eventually_nhds_iff.mpr ⟨Set.Ioo (-1 : ℝ) 1, fun u hu ↦ ?_, isOpen_Ioo, ht_mem⟩
        dsimp only
        rw [hval]
        exact (abs_le.mp (hbnd u (Set.Ioo_subset_Icc_self hu))).1
      exact hmin.deriv_eq_zero
  have hTderiv : (T ℝ m).derivative.eval t = 0 := by
    rw [← (T ℝ m).deriv]
    exact (isLocalExtr_T_real hk0 hkm).deriv_eq_zero
  have hRderiv : (T ℝ m - P).derivative.IsRoot t := by
    rw [Polynomial.IsRoot, Polynomial.derivative_sub, Polynomial.eval_sub, hTderiv, hPderiv,
      sub_zero]
  exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hR).mpr ⟨hzt, hRderiv⟩

private lemma exists_root_Ioo_of_ne_zero {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) {j : ℕ} (hj : j < m)
    (hj0 : (T ℝ m - P).eval (Real.cos ((j : ℝ) * Real.pi / m)) ≠ 0)
    (hj1 : (T ℝ m - P).eval (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / m)) ≠ 0) :
    ∃ r ∈ Set.Ioo (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / m))
      (Real.cos ((j : ℝ) * Real.pi / m)), (T ℝ m - P).eval r = 0 := by
  set t0 : ℝ := Real.cos ((j : ℝ) * Real.pi / m)
  set t1 : ℝ := Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / m)
  have ht_lt : t1 < t0 := strictAnti_chebNode hm (Nat.lt_succ_self j) (by omega)
  have h0 := negOnePow_mul_eval_sub_nonneg hm hbnd j
  have h1 := negOnePow_mul_eval_sub_nonneg hm hbnd (j + 1)
  have hcont : ContinuousOn (fun x ↦ (T ℝ m - P).eval x) (Set.Icc t1 t0) :=
    (T ℝ m - P).differentiable.continuous.continuousOn
  rcases j.even_or_odd with hj_even | hj_odd
  · have hj1_odd : Odd (j + 1) := hj_even.add_one
    rw [hj_even.neg_one_pow, one_mul] at h0
    rw [hj1_odd.neg_one_pow, neg_one_mul, neg_nonneg] at h1
    have h0' : 0 < (T ℝ m - P).eval t0 := lt_of_le_of_ne h0 hj0.symm
    have h1' : (T ℝ m - P).eval t1 < 0 := lt_of_le_of_ne h1 hj1
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ht_lt.le hcont ⟨h1'.le, h0'.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
    · rintro rfl; exact hj1 hr_eq
    · rintro rfl; exact hj0 hr_eq
  · have hj1_even : Even (j + 1) := hj_odd.add_one
    rw [hj_odd.neg_one_pow, neg_one_mul, neg_nonneg] at h0
    rw [hj1_even.neg_one_pow, one_mul] at h1
    have h0' : (T ℝ m - P).eval t0 < 0 := lt_of_le_of_ne h0 hj0
    have h1' : 0 < (T ℝ m - P).eval t1 := lt_of_le_of_ne h1 hj1.symm
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' ht_lt.le hcont ⟨h0'.le, h1'.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
    · rintro rfl; exact hj1 hr_eq
    · rintro rfl; exact hj0 hr_eq

/-- Uniqueness of extremal growth outside `[-1, 1]`: if `P : ℝ[X]` has degree at most `m` (`m ≥ 1`),
satisfies `|P(u)| ≤ 1` on `[-1, 1]`, and attains `P(x₀) = (T ℝ m).eval x₀` at some `x₀ > 1`, then
`P = T ℝ m`. -/
theorem eq_T_of_eval_eq_of_one_lt {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]} (hdeg : P.natDegree ≤ m)
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) {x₀ : ℝ} (hx₀ : 1 < x₀)
    (heq : P.eval x₀ = (T ℝ m).eval x₀) :
    P = T ℝ m := by
  classical
  by_contra hPne
  set R : ℝ[X] := T ℝ m - P
  have hR : R ≠ 0 := sub_ne_zero.mpr (Ne.symm hPne)
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  let t : ℕ → ℝ := fun k ↦ Real.cos ((k : ℝ) * Real.pi / m)
  let Z : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦ R.eval (t k) = 0
  let E_nz : Finset ℕ := (Finset.range m).filter fun j ↦ R.eval (t j) ≠ 0 ∧ R.eval (t (j + 1)) ≠ 0
  let r : ℕ → ℝ := fun j ↦
    if h : j < m ∧ R.eval (t j) ≠ 0 ∧ R.eval (t (j + 1)) ≠ 0 then
      Classical.choose (exists_root_Ioo_of_ne_zero hm hbnd h.1 h.2.1 h.2.2)
    else
      0
  have hr_spec : ∀ j ∈ E_nz, r j ∈ Set.Ioo (t (j + 1)) (t j) ∧ R.eval (r j) = 0 := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hcond : j < m ∧ R.eval (t j) ≠ 0 ∧ R.eval (t (j + 1)) ≠ 0 :=
      ⟨Finset.mem_range.mp hj'.1, hj'.2.1, hj'.2.2⟩
    have hsp := Classical.choose_spec
      (exists_root_Ioo_of_ne_zero hm hbnd hcond.1 hcond.2.1 hcond.2.2)
    simpa only [r, dite_eq_left hcond, R, t] using hsp
  let adjEdges : ℕ → Finset ℕ := fun k ↦
    if k = 0 then {0} else if k = m then {m - 1} else {k - 1, k}
  have hcover : Finset.range m ⊆ Z.biUnion adjEdges ∪ E_nz := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    by_cases hj0 : R.eval (t j) = 0
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj0⟩
      · by_cases hjz : j = 0
        · simp [adjEdges, hjz]
        · have hjne : j ≠ m := by omega
          simp [adjEdges, hjz, hjne]
    · by_cases hj1 : R.eval (t (j + 1)) = 0
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j + 1, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj1⟩
        · by_cases hjm1 : j + 1 = m
          · have hsub : m - 1 = j := by omega
            simp [adjEdges, hm0, hjm1, hsub]
          · simp [adjEdges, hjm1]
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hj0, hj1⟩)
  let S₁ : Finset ℝ := Z.image t
  let S₂ : Finset ℝ := E_nz.image r
  let S₃ : Finset ℝ := {x₀}
  have ht_inj : Set.InjOn t Z := by
    intro k₁ hk₁ k₂ hk₂ htk
    have hk₁m : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
    have hk₂m : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd htk (ne_of_gt (strictAnti_chebNode hm hlt hk₂m))
    · rfl
    · exact absurd htk (ne_of_lt (strictAnti_chebNode hm hgt hk₁m))
  have hr_inj : Set.InjOn r E_nz := by
    intro j₁ hj₁ j₂ hj₂ hrj
    have hj₁m : j₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have hj₂m : j₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    have hsp₁ := (hr_spec j₁ hj₁).1
    have hsp₂ := (hr_spec j₂ hj₂).1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hle : t j₂ ≤ t (j₁ + 1) := chebNode_le_of_le hm hlt hj₂m.le
      linarith [hsp₁.1, hsp₂.2]
    · rfl
    · have hle : t j₁ ≤ t (j₂ + 1) := chebNode_le_of_le hm hgt hj₁m.le
      linarith [hsp₂.1, hsp₁.2]
  have hS₁ : ∑ k ∈ Z, (adjEdges k).card ≤ ∑ x ∈ S₁, R.rootMultiplicity x := by
    rw [Finset.sum_image ht_inj]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_filter.mp hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'.1)
    have hzk : R.eval (t k) = 0 := hk'.2
    have hpos_mult : 0 < R.rootMultiplicity (t k) := (Polynomial.rootMultiplicity_pos hR).mpr hzk
    by_cases hk0 : k = 0
    · have hadj : (adjEdges k).card ≤ 1 := by simp [adjEdges, hk0]
      omega
    · by_cases hkm' : k = m
      · have hadj : (adjEdges k).card ≤ 1 := by simp [adjEdges, hm0, hkm']
        omega
      · have hlt_m : k < m := lt_of_le_of_ne hkm hkm'
        have hpos_k : 0 < k := Nat.pos_of_ne_zero hk0
        have hadj : (adjEdges k).card ≤ 2 := by
          simp only [adjEdges, hk0, ↓reduceIte, hkm']
          exact Finset.card_le_two
        have hmult : 1 < R.rootMultiplicity (t k) :=
          one_lt_rootMultiplicity_sub_of_interior hm hbnd hR hpos_k hlt_m hzk
        omega
  have hS₂ : E_nz.card ≤ ∑ x ∈ S₂, R.rootMultiplicity x := by
    rw [Finset.sum_image hr_inj, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact (Polynomial.rootMultiplicity_pos hR).mpr (hr_spec j hj).2
  have hS₃ : 1 ≤ ∑ x ∈ S₃, R.rootMultiplicity x := by
    simp only [S₃, Finset.sum_singleton]
    refine (Polynomial.rootMultiplicity_pos hR).mpr ?_
    rw [Polynomial.IsRoot, Polynomial.eval_sub, heq, sub_self]
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k, hk, htk⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hx₂
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hsp := (hr_spec j hj).1
    rw [hrj, ← htk] at hsp
    rcases le_or_gt k j with hkj | hjk
    · have hle : t j ≤ t k := chebNode_le_of_le hm hkj hjm.le
      linarith [hsp.2]
    · have hle : t k ≤ t (j + 1) := chebNode_le_of_le hm hjk hkm
      linarith [hsp.1]
  have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]
    rintro (hx₁ | hx₂)
    · obtain ⟨k, _, htk⟩ := Finset.mem_image.mp hx₁
      have hle : x₀ ≤ 1 := htk ▸ Real.cos_le_one _
      linarith
    · obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hx₂
      have hlt : x₀ < t j := hrj ▸ (hr_spec j hj).1.2
      have hle : t j ≤ 1 := Real.cos_le_one _
      linarith
  have hm_le : m + 1 ≤ R.natDegree := by
    calc
      m + 1
        = (Finset.range m).card + 1 := by rw [Finset.card_range]
      _ ≤ (Z.biUnion adjEdges ∪ E_nz).card + 1 :=
          Nat.add_le_add_right (Finset.card_le_card hcover) 1
      _ ≤ ((Z.biUnion adjEdges).card + E_nz.card) + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ ((∑ k ∈ Z, (adjEdges k).card) + E_nz.card) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right Finset.card_biUnion_le _) 1
      _ ≤ ((∑ x ∈ S₁, R.rootMultiplicity x) + (∑ x ∈ S₂, R.rootMultiplicity x)) +
            (∑ x ∈ S₃, R.rootMultiplicity x) :=
          Nat.add_le_add (Nat.add_le_add hS₁ hS₂) hS₃
      _ = ∑ x ∈ (S₁ ∪ S₂) ∪ S₃, R.rootMultiplicity x := by
          rw [← Finset.sum_union hdisj₁₂, ← Finset.sum_union hdisj₁₂₃]
      _ ≤ R.natDegree := sum_rootMultiplicity_le_natDegree R _
  have hRdeg : R.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le (T ℝ m) P).trans ?_
    rw [natDegree_T ℝ m]
    exact max_le le_rfl hdeg
  omega

/-- Classical Chebyshev extremal growth bound outside `[-1, 1]`: if `P : ℝ[X]` has
`P.natDegree ≤ m` and satisfies `|P(u)| ≤ 1` for all `u ∈ [-1, 1]`, then
`|P(x₀)| ≤ (T ℝ m).eval x₀` for every `x₀ > 1`. -/
theorem abs_eval_le_eval_T_of_one_lt {m : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ m)
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    |P.eval x₀| ≤ (T ℝ m).eval x₀ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    have h0 : |P.eval 0| ≤ 1 := hbnd 0 (by norm_num)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C] at h0
    simpa using h0
  · by_contra! hlt
    have hTone : 1 < (T ℝ m).eval x₀ :=
      one_lt_eval_T_real (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)) hx₀
    have hPne : P.eval x₀ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlt
      linarith
    set c : ℝ := (T ℝ m).eval x₀ / P.eval x₀
    set Q : ℝ[X] := Polynomial.C c * P
    have hc_abs : |c| < 1 := by
      rw [abs_div, abs_of_pos (by linarith)]
      exact (div_lt_one (abs_pos.mpr hPne)).mpr hlt
    have hQdeg : Q.natDegree ≤ m := (Polynomial.natDegree_C_mul_le c P).trans hdeg
    have hQbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := by
      intro u hu
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
      calc
        |c| * |P.eval u| ≤ 1 * 1 :=
          mul_le_mul hc_abs.le (hbnd u hu) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hQeq : Q.eval x₀ = (T ℝ m).eval x₀ := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_cancel₀ _ hPne]
    have hQT : Q = T ℝ m := eq_T_of_eval_eq_of_one_lt hm hQdeg hQbnd hx₀ hQeq
    have hQ1 : |Q.eval 1| = 1 := by
      rw [hQT]
      simp
    have hP1 : |P.eval 1| ≤ 1 := hbnd 1 (by norm_num)
    have hcontra : |Q.eval 1| < 1 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
      calc
        |c| * |P.eval 1| ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
        _ = |c| := mul_one _
        _ < 1 := hc_abs
    linarith

/-- Hyperbolic-cosine form of the Chebyshev extremal growth bound outside `[-1, 1]`: if
`P : ℝ[X]` has `P.natDegree ≤ m` and `|P(u)| ≤ 1` for all `u ∈ [-1, 1]`, then
`|P(x₀)| ≤ Real.cosh (m * Real.arcosh x₀)` for every `x₀ > 1`. -/
theorem abs_eval_le_cosh_of_one_lt {m : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ m)
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    |P.eval x₀| ≤ Real.cosh ((m : ℝ) * Real.arcosh x₀) := by
  rw [← eval_T_of_one_le m hx₀.le]
  exact abs_eval_le_eval_T_of_one_lt hdeg hbnd hx₀

/-- Strict Chebyshev extremal growth inequality outside `[-1, 1]`: if `P : ℝ[X]` has
`P.natDegree ≤ m` (`m ≥ 1`), `|P(u)| ≤ 1` on `[-1, 1]`, `P ≠ T ℝ m`, and `P ≠ -T ℝ m`, then
`|P(x₀)| < (T ℝ m).eval x₀` for every `x₀ > 1`. -/
theorem abs_eval_lt_eval_T_of_ne_of_one_lt {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hdeg : P.natDegree ≤ m) (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1)
    (hnePos : P ≠ T ℝ m) (hneNeg : P ≠ -T ℝ m) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    |P.eval x₀| < (T ℝ m).eval x₀ := by
  have hle : |P.eval x₀| ≤ (T ℝ m).eval x₀ := abs_eval_le_eval_T_of_one_lt hdeg hbnd hx₀
  refine lt_of_le_of_ne hle fun habs ↦ ?_
  have hTpos : 0 ≤ (T ℝ m).eval x₀ := by
    linarith [one_lt_eval_T_real (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)) hx₀]
  rcases abs_eq hTpos |>.mp habs with hpos | hneg
  · exact hnePos (eq_T_of_eval_eq_of_one_lt hm hdeg hbnd hx₀ hpos)
  · have hnegDeg : (-P).natDegree ≤ m := by simpa using hdeg
    have hnegBnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval u| ≤ 1 := by
      intro u hu
      simpa using hbnd u hu
    have hnegEq : (-P).eval x₀ = (T ℝ m).eval x₀ := by
      rw [Polynomial.eval_neg, hneg, neg_neg]
    have hnegT : -P = T ℝ m := eq_T_of_eval_eq_of_one_lt hm hnegDeg hnegBnd hx₀ hnegEq
    exact hneNeg (neg_eq_iff_eq_neg.mp hnegT)

/-! ### Section 3: Sharpness Witnesses -/

/-- Degree-bound sharpness for Chebyshev extremal growth: without `P.natDegree ≤ m`, a polynomial
bounded by `1` on `[-1, 1]` can exceed `(T ℝ m).eval 2` (for instance `P = X` at `m = 0`). -/
theorem chebyshev_extremal_growth_degree_sharpness :
    ¬ ∀ (m : ℕ) (P : ℝ[X]),
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) → |P.eval 2| ≤ (T ℝ m).eval 2 := by
  intro h
  have h0 := h 0 Polynomial.X fun u hu ↦ by
    simpa using abs_le.mpr hu
  simp at h0

/-- Boundary non-uniqueness witness at `x₀ = 1`: `P = X ^ 2` has degree `≤ 2`, satisfies
`|P(u)| ≤ 1` on `[-1, 1]`, and agrees with `(T ℝ 2).eval 1 = 1`, yet `P ≠ T ℝ 2`. -/
private theorem chebyshev_extremal_boundary_nonunique_witness :
    ∃ (P : ℝ[X]), P.natDegree ≤ 2 ∧ (∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1) ∧
      P.eval 1 = (T ℝ 2).eval 1 ∧ P ≠ T ℝ 2 := by
  refine ⟨Polynomial.X ^ 2, by simp, fun u hu ↦ ?_, ?_, ?_⟩
  · simpa using abs_le.mpr hu
  · simp [T_two]
    norm_num
  · intro h
    have h0 := congr_arg (Polynomial.eval 0) h
    simp [T_two] at h0

end PaperLib.Polynomial.Chebyshev
