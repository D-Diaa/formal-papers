/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Uniform Local Holomorphic Maps, Covering, Derivative Lower Bounds, and Inverse Stability

This module develops quantitative local univalence, disk covering, derivative lower bounds,
and uniform local inverse stability for holomorphic maps `f : ℂ → ℂ` in the uniform local
holomorphic class `Complex.IsUniformLocalHolomorphic`:

1. **Uniform local holomorphic class (`Complex.IsUniformLocalHolomorphic`)**:
   functions analytic on `Metric.closedBall 0 R` bounded in norm by `M`, normalized by
   `f 0 = 0` and `deriv f 0 = c > 0`, together with the Cauchy bound `c * R ≤ M` and
   Taylor coefficient estimates `‖iteratedDeriv n f 0‖ ≤ n! * M / R ^ n`.
2. **Quantitative local univalence and disk covering**:
   at radius `r ≤ Complex.localUnivalenceRadius R M c := min (R / 2) (c * R ^ 2 / (4 * M))`,
   `f` satisfies the lower bi-Lipschitz bound `(c / 9) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖` on
   `Metric.closedBall 0 r` (`Set.InjOn`), covers `Metric.closedBall 0 (c * r / 2)` by
   `f '' Metric.ball 0 r` via Rouché's theorem (`TauCeti.rouche_add_exists_eq_zero_iff`), maps
   every `z ∈ Metric.closedBall 0 r` with `f z ∈ Metric.closedBall 0 (c * r / 2)` into
   `Metric.ball 0 r`, and admits a holomorphic inverse `Function.invFunOn f (Metric.ball 0 r)` on
   `Metric.ball 0 (c * r / 2)`.
3. **Derivative lower bound**:
   at radius `r ≤ Complex.localDerivRadius R M c := min (R / 2) (c * R ^ 2 / (16 * M))`,
   `c / 2 ≤ ‖deriv f z‖` on `Metric.closedBall 0 r`, proved both without `f 0 = 0` and for
   `Complex.IsUniformLocalHolomorphic`.
4. **Uniform local inverse stability and sharpness witnesses**:
   if `‖f z - g z‖ < ε` (respectively `≤ ε`) on `Metric.ball 0 R` for
   `f, g ∈ IsUniformLocalHolomorphic · R M c`, then their local inverses on
   `Metric.closedBall 0 (c * r / 2)` differ by `< (9 / c) * ε` (respectively `≤ (9 / c) * ε`),
   together with positive (`id`) and `f 0 = 0`-sharpness (`z ↦ 1 + z`) witnesses.

## Main declarations

* `Complex.IsUniformLocalHolomorphic`, `Complex.isUniformLocalHolomorphic_def`,
  `Complex.isUniformLocalHolomorphic_iff`,
  `Complex.IsUniformLocalHolomorphic.c_mul_R_le_M`,
  `Complex.IsUniformLocalHolomorphic.norm_iteratedDeriv_le`.
* `Complex.localUnivalenceRadius`, `Complex.localUnivalenceRadius_def`,
  `Complex.localDerivRadius`, `Complex.localDerivRadius_def`,
  `Complex.localDerivRadius_le_localUnivalenceRadius`.
* `Complex.IsUniformLocalHolomorphic.mul_norm_sub_le_norm_sub`,
  `Complex.IsUniformLocalHolomorphic.injOn_closedBall`,
  `Complex.IsUniformLocalHolomorphic.injOn_ball`,
  `Complex.IsUniformLocalHolomorphic.closedBall_subset_image`,
  `Complex.IsUniformLocalHolomorphic.ball_subset_image`,
  `Complex.IsUniformLocalHolomorphic.mem_ball_of_map_mem_closedBall`,
  `Complex.IsUniformLocalHolomorphic.differentiableOn_invFunOn`,
  `Complex.IsUniformLocalHolomorphic.analyticOnNhd_invFunOn`,
  `Complex.IsUniformLocalHolomorphic.hasDerivAt_invFunOn`.
* `Complex.half_c_le_norm_deriv_of_analyticOnNhd`,
  `Complex.IsUniformLocalHolomorphic.half_c_le_norm_deriv`.
* `Complex.IsUniformLocalHolomorphic.norm_invFunOn_sub_lt`,
  `Complex.IsUniformLocalHolomorphic.norm_invFunOn_sub_le`,
  `Complex.exists_localInverse_stability`.
* `Complex.isUniformLocalHolomorphic_id`,
  `Complex.not_isUniformLocalHolomorphic_one_add`,
  `Complex.zero_notMem_image_one_add_closedBall`.
-/

@[expose] public section

open Metric Set

namespace Complex

section ClassAndRadii

/-- A holomorphic function `f : ℂ → ℂ` belongs to the uniform local holomorphic class
`IsUniformLocalHolomorphic f R M c` if `0 < R, M, c`, `f` is analytic on a neighborhood of
`Metric.closedBall 0 R` with `‖f z‖ ≤ M` there, `f 0 = 0`, and `deriv f 0 = c`. -/
structure IsUniformLocalHolomorphic (f : ℂ → ℂ) (R M c : ℝ) : Prop where
  /-- Radius of analyticity and uniform bound. -/
  pos_R : 0 < R
  /-- Uniform supremum bound on `Metric.closedBall 0 R`. -/
  pos_M : 0 < M
  /-- Positive real derivative at the origin. -/
  pos_c : 0 < c
  /-- Analyticity on a neighborhood of `Metric.closedBall 0 R`. -/
  analyticOnNhd : AnalyticOnNhd ℂ f (closedBall 0 R)
  /-- Uniform norm bound on `Metric.closedBall 0 R`. -/
  norm_le : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M
  /-- Normalization at the origin. -/
  map_zero : f 0 = 0
  /-- Positive real derivative normalization at the origin. -/
  deriv_zero : deriv f 0 = c

/-- Definitional equality for `Complex.IsUniformLocalHolomorphic`. -/
theorem isUniformLocalHolomorphic_def {f : ℂ → ℂ} {R M c : ℝ} :
    IsUniformLocalHolomorphic f R M c =
      (0 < R ∧ 0 < M ∧ 0 < c ∧ AnalyticOnNhd ℂ f (closedBall 0 R) ∧
        (∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) ∧ f 0 = 0 ∧ deriv f 0 = (c : ℂ)) :=
  propext ⟨fun h ↦ ⟨h.pos_R, h.pos_M, h.pos_c, h.analyticOnNhd, h.norm_le,
      h.map_zero, h.deriv_zero⟩,
    fun ⟨hR, hM, hc, ha, hn, h0, hd⟩ ↦ ⟨hR, hM, hc, ha, hn, h0, hd⟩⟩

/-- Characterization of `Complex.IsUniformLocalHolomorphic` as a conjunction of its fields. -/
@[simp, grind =]
theorem isUniformLocalHolomorphic_iff {f : ℂ → ℂ} {R M c : ℝ} :
    IsUniformLocalHolomorphic f R M c ↔
      0 < R ∧ 0 < M ∧ 0 < c ∧ AnalyticOnNhd ℂ f (closedBall 0 R) ∧
        (∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) ∧ f 0 = 0 ∧ deriv f 0 = (c : ℂ) :=
  ⟨fun h ↦ ⟨h.pos_R, h.pos_M, h.pos_c, h.analyticOnNhd, h.norm_le,
      h.map_zero, h.deriv_zero⟩,
    fun ⟨hR, hM, hc, ha, hn, h0, hd⟩ ↦ ⟨hR, hM, hc, ha, hn, h0, hd⟩⟩

private lemma diffContOnCl_ball_of_analyticOnNhd {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    DiffContOnCl ℂ f (ball 0 R) :=
  ⟨hf.differentiableOn.mono ball_subset_closedBall,
    hf.continuousOn.mono closure_ball_subset_closedBall⟩

private lemma norm_iteratedDeriv_le_of_analyticOnNhd {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hnorm : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * M / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (diffContOnCl_ball_of_analyticOnNhd hf) fun z hz ↦ hnorm z (sphere_subset_closedBall hz)

private lemma c_mul_R_le_M_of_analyticOnNhd {f : ℂ → ℂ} {R M c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hnorm : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (hderiv : deriv f 0 = c) :
    c * R ≤ M := by
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (diffContOnCl_ball_of_analyticOnNhd hf) fun z hz ↦ hnorm z (sphere_subset_closedBall hz)
  rw [hderiv, Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
  exact (le_div_iff₀ hR).mp h1

/-- Cauchy's estimate on the `n`-th derivative at `0` for `IsUniformLocalHolomorphic`. -/
theorem IsUniformLocalHolomorphic.norm_iteratedDeriv_le {f : ℂ → ℂ} {R M c : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * M / R ^ n :=
  norm_iteratedDeriv_le_of_analyticOnNhd hf.pos_R hf.analyticOnNhd hf.norm_le n

/-- Cauchy's first-derivative estimate `c * R ≤ M` for `IsUniformLocalHolomorphic`. -/
theorem IsUniformLocalHolomorphic.c_mul_R_le_M {f : ℂ → ℂ} {R M c : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) :
    c * R ≤ M :=
  c_mul_R_le_M_of_analyticOnNhd hf.pos_R hf.pos_c hf.analyticOnNhd hf.norm_le hf.deriv_zero

/-- Radius of quantitative local univalence and disk covering for `IsUniformLocalHolomorphic`:
`min (R / 2) (c * R ^ 2 / (4 * M))`. -/
noncomputable def localUnivalenceRadius (R M c : ℝ) : ℝ :=
  min (R / 2) (c * R ^ 2 / (4 * M))

/-- Definitional equality for `Complex.localUnivalenceRadius`. -/
theorem localUnivalenceRadius_def (R M c : ℝ) :
    localUnivalenceRadius R M c = min (R / 2) (c * R ^ 2 / (4 * M)) := rfl

/-- `localUnivalenceRadius R M c` is at most `R / 2`. -/
theorem localUnivalenceRadius_le_half (R M c : ℝ) :
    localUnivalenceRadius R M c ≤ R / 2 :=
  min_le_left _ _

/-- `localUnivalenceRadius R M c` is at most `c * R ^ 2 / (4 * M)`. -/
theorem localUnivalenceRadius_le_quad (R M c : ℝ) :
    localUnivalenceRadius R M c ≤ c * R ^ 2 / (4 * M) :=
  min_le_right _ _

/-- Positivity of `localUnivalenceRadius R M c` when `0 < R`, `0 < M`, and `0 < c`. -/
theorem localUnivalenceRadius_pos {R M c : ℝ} (hR : 0 < R) (hM : 0 < M) (hc : 0 < c) :
    0 < localUnivalenceRadius R M c := by
  rw [localUnivalenceRadius_def]
  exact lt_min (by positivity) (by positivity)

/-- `localUnivalenceRadius R M c` is strictly less than `R` when `0 < R`. -/
theorem localUnivalenceRadius_lt_self {R : ℝ} (hR : 0 < R) (M c : ℝ) :
    localUnivalenceRadius R M c < R :=
  (localUnivalenceRadius_le_half R M c).trans_lt (half_lt_self hR)

/-- Positivity of `localUnivalenceRadius R M c` for `IsUniformLocalHolomorphic`. -/
theorem IsUniformLocalHolomorphic.localUnivalenceRadius_pos {f : ℂ → ℂ} {R M c : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) :
    0 < localUnivalenceRadius R M c :=
  Complex.localUnivalenceRadius_pos hf.pos_R hf.pos_M hf.pos_c

/-- Radius on which `‖deriv f z‖ ≥ c / 2` holds for `IsUniformLocalHolomorphic`:
`min (R / 2) (c * R ^ 2 / (16 * M))`. -/
noncomputable def localDerivRadius (R M c : ℝ) : ℝ :=
  min (R / 2) (c * R ^ 2 / (16 * M))

/-- Definitional equality for `Complex.localDerivRadius`. -/
theorem localDerivRadius_def (R M c : ℝ) :
    localDerivRadius R M c = min (R / 2) (c * R ^ 2 / (16 * M)) := rfl

/-- `localDerivRadius R M c` is at most `R / 2`. -/
theorem localDerivRadius_le_half (R M c : ℝ) :
    localDerivRadius R M c ≤ R / 2 :=
  min_le_left _ _

/-- `localDerivRadius R M c` is at most `c * R ^ 2 / (16 * M)`. -/
theorem localDerivRadius_le_quad (R M c : ℝ) :
    localDerivRadius R M c ≤ c * R ^ 2 / (16 * M) :=
  min_le_right _ _

/-- Positivity of `localDerivRadius R M c` when `0 < R`, `0 < M`, and `0 < c`. -/
theorem localDerivRadius_pos {R M c : ℝ} (hR : 0 < R) (hM : 0 < M) (hc : 0 < c) :
    0 < localDerivRadius R M c := by
  rw [localDerivRadius_def]
  exact lt_min (by positivity) (by positivity)

/-- `localDerivRadius R M c` is strictly less than `R` when `0 < R`. -/
theorem localDerivRadius_lt_self {R : ℝ} (hR : 0 < R) (M c : ℝ) :
    localDerivRadius R M c < R :=
  (localDerivRadius_le_half R M c).trans_lt (half_lt_self hR)

/-- `localDerivRadius R M c` is at most `localUnivalenceRadius R M c` for `0 < M` and `0 ≤ c`. -/
theorem localDerivRadius_le_localUnivalenceRadius (R : ℝ) {M c : ℝ} (hM : 0 < M) (hc : 0 ≤ c) :
    localDerivRadius R M c ≤ localUnivalenceRadius R M c := by
  rw [localDerivRadius_def, localUnivalenceRadius_def]
  refine min_le_min_left _ ?_
  have hnum : 0 ≤ c * R ^ 2 := mul_nonneg hc (sq_nonneg R)
  exact div_le_div_of_nonneg_left hnum (by positivity) (by linarith)

/-- Positivity of `localDerivRadius R M c` for `IsUniformLocalHolomorphic`. -/
theorem IsUniformLocalHolomorphic.localDerivRadius_pos {f : ℂ → ℂ} {R M c : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) :
    0 < localDerivRadius R M c :=
  Complex.localDerivRadius_pos hf.pos_R hf.pos_M hf.pos_c

end ClassAndRadii

section LocalUnivalence

private lemma norm_taylorCoeff_le {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hnorm : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)‖ ≤ M / R ^ n := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
      ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * M / R ^ n) := by
        gcongr
        exact norm_iteratedDeriv_le_of_analyticOnNhd hR hf hnorm n
    _ = M / R ^ n := by field_simp

private lemma hasSum_sub_linear_tail {f : ℂ → ℂ} {R M c : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) {z : ℂ} (hz : z ∈ ball 0 R) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial (n + 2) : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0) *
      z ^ (n + 2)) (f z - c * z) := by
  have hdiff : DifferentiableOn ℂ f (ball 0 R) :=
    hf.analyticOnNhd.differentiableOn.mono ball_subset_closedBall
  have hsum := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have hsum' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * z ^ n)
      (f z) := by
    convert hsum using 2 with n
    simp only [sub_zero, smul_eq_mul]
    ring
  have hshift := (hasSum_nat_add_iff' 2).mpr hsum'
  have hprefix : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i f 0) * z ^ i =
      (c : ℂ) * z := by
    simp [Finset.sum_range_succ, hf.map_zero, hf.deriv_zero]
  simpa [hprefix] using hshift

private lemma norm_pow_sub_pow_le {z₁ z₂ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz₁ : ‖z₁‖ ≤ r) (hz₂ : ‖z₂‖ ≤ r) :
    ∀ m : ℕ, ‖z₁ ^ m - z₂ ^ m‖ ≤ m * r ^ (m - 1) * ‖z₁ - z₂‖
  | 0 => by simp
  | m + 1 => by
    rw [← geom_sum₂_mul z₁ z₂ (m + 1), norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖∑ i ∈ Finset.range (m + 1), z₁ ^ i * z₂ ^ (m - i)‖
        ≤ ∑ i ∈ Finset.range (m + 1), ‖z₁ ^ i * z₂ ^ (m - i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (m + 1), r ^ i * r ^ (m - i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_mul, norm_pow, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁ _)
            (pow_le_pow_left₀ (norm_nonneg _) hz₂ _) (by positivity) (pow_nonneg hr _)
      _ = ∑ _i ∈ Finset.range (m + 1), r ^ m := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      _ = ((m + 1 : ℕ) : ℝ) * r ^ ((m + 1) - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]

private lemma norm_tsum_le_of_hasSum_le {u : ℕ → ℂ} {s : ℂ} {v : ℕ → ℝ} {t : ℝ}
    (hu : HasSum u s) (hv : HasSum v t) (huv : ∀ n, ‖u n‖ ≤ v n) :
    ‖s‖ ≤ t := by
  have hsu : Summable (fun n ↦ ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) huv hv.summable
  calc ‖s‖ = ‖∑' n, u n‖ := by rw [hu.tsum_eq]
    _ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hsu
    _ ≤ ∑' n, v n := hsu.tsum_le_tsum huv hv.summable
    _ = t := hv.tsum_eq

private lemma div_R_le_quarter_of_le {R M c r : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hcR : c * R ≤ M) (hr : r ≤ localUnivalenceRadius R M c) :
    r / R ≤ 1 / 4 := by
  have h1 : r ≤ c * R ^ 2 / (4 * M) := hr.trans (localUnivalenceRadius_le_quad R M c)
  have h2 : c * R ^ 2 / (4 * M) ≤ R / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [div_le_iff₀ hR]
  linarith [h1.trans h2]

private lemma hasSum_shift_two_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) (1 / (1 - q) ^ 2 - 1) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hshift := (hasSum_nat_add_iff' 2).mpr h1
  have hprefix : ∑ i ∈ Finset.range 2, (i : ℝ) * q ^ i = q := by
    simp [Finset.sum_range_succ]
  rw [hprefix] at hshift
  by_cases hq : q = 0
  · subst hq
    simp at hshift ⊢
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    have hmul : HasSum (fun n : ℕ ↦ q⁻¹ * (((n + 2 : ℕ) : ℝ) * q ^ (n + 2)))
        (q⁻¹ * (q / (1 - q) ^ 2 - q)) := hshift.mul_left q⁻¹
    have heq : (fun n : ℕ ↦ q⁻¹ * (((n + 2 : ℕ) : ℝ) * q ^ (n + 2))) =
        fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * q ^ (n + 1) := by
      ext n
      rw [pow_succ']
      field_simp [hq]
    have hval : q⁻¹ * (q / (1 - q) ^ 2 - q) = 1 / (1 - q) ^ 2 - 1 := by
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
      field_simp [hq, h1q]
    rwa [heq, hval] at hmul

/-- On `Metric.closedBall 0 r` with `r ≤ localUnivalenceRadius R M c`, `f` satisfies the uniform
bi-Lipschitz lower bound `(c / 9) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖`. -/
theorem IsUniformLocalHolomorphic.mul_norm_sub_le_norm_sub {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localUnivalenceRadius R M c)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedBall 0 r) (hz₂ : z₂ ∈ closedBall 0 r) :
    (c / 9) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ := by
  by_cases hr0 : r ≤ 0
  · have hz₁0 : z₁ = 0 := by
      have hle : ‖z₁‖ ≤ 0 := (mem_closedBall_zero_iff.mp hz₁).trans hr0
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hz₂0 : z₂ = 0 := by
      have hle : ‖z₂‖ ≤ 0 := (mem_closedBall_zero_iff.mp hz₂).trans hr0
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simp [hz₁0, hz₂0]
  push Not at hr0
  have hR : 0 < R := hf.pos_R
  have hM : 0 < M := hf.pos_M
  have hc : 0 < c := hf.pos_c
  have hrR_lt : r < R := hr.trans_lt (localUnivalenceRadius_lt_self hR M c)
  have hz₁_ball : z₁ ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₁).trans_lt hrR_lt)
  have hz₂_ball : z₂ ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₂).trans_lt hrR_lt)
  have hsub := (hasSum_sub_linear_tail hf hz₁_ball).sub (hasSum_sub_linear_tail hf hz₂_ball)
  set q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0.le hR.le
  have hq_quarter : q ≤ 1 / 4 := div_R_le_quarter_of_le hR hM hf.c_mul_R_le_M hr
  have hq1 : q < 1 := hq_quarter.trans_lt (by norm_num)
  have hv : HasSum (fun n : ℕ ↦ (M / R * ‖z₁ - z₂‖) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)))
      ((M / R * ‖z₁ - z₂‖) * (1 / (1 - q) ^ 2 - 1)) :=
    (hasSum_shift_two_mul_geometric hq0 hq1).mul_left (M / R * ‖z₁ - z₂‖)
  have huv : ∀ n : ℕ,
      ‖((Nat.factorial (n + 2) : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0) * z₁ ^ (n + 2) -
        ((Nat.factorial (n + 2) : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0) * z₂ ^ (n + 2)‖ ≤
        (M / R * ‖z₁ - z₂‖) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) := by
    intro n
    rw [← mul_sub, norm_mul]
    have hcoeff := norm_taylorCoeff_le hR hf.analyticOnNhd hf.norm_le (n + 2)
    have hpow := norm_pow_sub_pow_le hr0.le
      (mem_closedBall_zero_iff.mp hz₁) (mem_closedBall_zero_iff.mp hz₂) (n + 2)
    calc ‖(Nat.factorial (n + 2) : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0‖ *
          ‖z₁ ^ (n + 2) - z₂ ^ (n + 2)‖
        ≤ (M / R ^ (n + 2)) * ((n + 2 : ℕ) * r ^ (n + 1) * ‖z₁ - z₂‖) :=
          mul_le_mul hcoeff hpow (norm_nonneg _) (by positivity)
      _ = (M / R * ‖z₁ - z₂‖) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) := by
          simp only [q, div_pow, pow_succ']
          field_simp [hR.ne']
  have htail_norm :
      ‖(f z₁ - c * z₁) - (f z₂ - c * z₂)‖ ≤
        (M / R * ‖z₁ - z₂‖) * (1 / (1 - q) ^ 2 - 1) :=
    norm_tsum_le_of_hasSum_le hsub hv huv
  have hseries_bound : M / R * (1 / (1 - q) ^ 2 - 1) ≤ (8 / 9 : ℝ) * c := by
    have h1q : (3 / 4 : ℝ) ≤ 1 - q := by linarith
    have hsq : (9 / 16 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
    have h2q : 2 - q ≤ 2 := by linarith
    have hnum : 1 / (1 - q) ^ 2 - 1 = q * (2 - q) / (1 - q) ^ 2 := by
      have hne : 1 - q ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hdiv : q * (2 - q) / (1 - q) ^ 2 ≤ (32 / 9 : ℝ) * q := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : q * (2 - q) ≤ 2 * q := by nlinarith
      have hmul2 : (32 / 9 : ℝ) * q * (9 / 16) ≤ (32 / 9 : ℝ) * q * (1 - q) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have hr_quad : r ≤ c * R ^ 2 / (4 * M) := hr.trans (localUnivalenceRadius_le_quad R M c)
    have hMq : M / R * q ≤ c / 4 := by
      have hstep : M * r ≤ c * R ^ 2 / 4 := by
        have h' := mul_le_mul_of_nonneg_left hr_quad hM.le
        have hEq : M * (c * R ^ 2 / (4 * M)) = c * R ^ 2 / 4 := by field_simp [hM.ne']
        linarith [h', hEq]
      calc M / R * q = M * r / R ^ 2 := by simp only [q]; ring
        _ ≤ (c * R ^ 2 / 4) / R ^ 2 := div_le_div_of_nonneg_right hstep (sq_nonneg R)
        _ = c / 4 := by field_simp [hR.ne']
    calc M / R * (1 / (1 - q) ^ 2 - 1)
        = M / R * (q * (2 - q) / (1 - q) ^ 2) := by rw [hnum]
      _ ≤ M / R * ((32 / 9 : ℝ) * q) := by gcongr
      _ = (32 / 9 : ℝ) * (M / R * q) := by ring
      _ ≤ (32 / 9 : ℝ) * (c / 4) := by gcongr
      _ = (8 / 9 : ℝ) * c := by ring
  have htail_le : ‖(f z₁ - c * z₁) - (f z₂ - c * z₂)‖ ≤ (8 / 9 : ℝ) * c * ‖z₁ - z₂‖ := by
    calc ‖(f z₁ - c * z₁) - (f z₂ - c * z₂)‖
        ≤ (M / R * (1 / (1 - q) ^ 2 - 1)) * ‖z₁ - z₂‖ := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using htail_norm
      _ ≤ ((8 / 9 : ℝ) * c) * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right hseries_bound (norm_nonneg _)
  have htri : ‖(c : ℂ) * (z₁ - z₂)‖ ≤ ‖f z₁ - f z₂‖ + ‖(f z₁ - c * z₁) - (f z₂ - c * z₂)‖ := by
    have heq : (c : ℂ) * (z₁ - z₂) = (f z₁ - f z₂) - ((f z₁ - c * z₁) - (f z₂ - c * z₂)) := by
      ring
    rw [heq]
    exact norm_sub_le _ _
  have hcz : ‖(c : ℂ) * (z₁ - z₂)‖ = c * ‖z₁ - z₂‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  linarith

/-- On `Metric.closedBall 0 r` with `r ≤ localUnivalenceRadius R M c`, `f` is injective. -/
theorem IsUniformLocalHolomorphic.injOn_closedBall {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localUnivalenceRadius R M c) :
    InjOn f (closedBall 0 r) := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  have hle := hf.mul_norm_sub_le_norm_sub hr hz₁ hz₂
  rw [hfeq, sub_self, norm_zero] at hle
  have hzero : ‖z₁ - z₂‖ ≤ 0 := by nlinarith [hf.pos_c]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

/-- On `Metric.ball 0 r` with `r ≤ localUnivalenceRadius R M c`, `f` is injective. -/
theorem IsUniformLocalHolomorphic.injOn_ball {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localUnivalenceRadius R M c) :
    InjOn f (ball 0 r) :=
  (hf.injOn_closedBall hr).mono ball_subset_closedBall

private lemma norm_sub_linear_le {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) {z : ℂ} (hz : z ∈ closedBall 0 r) :
    ‖f z - c * z‖ ≤ c * r / 3 := by
  have hR : 0 < R := hf.pos_R
  have hM : 0 < M := hf.pos_M
  have hrR_lt : r < R := hr.trans_lt (localUnivalenceRadius_lt_self hR M c)
  have hz_ball : z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hrR_lt)
  have hsum := hasSum_sub_linear_tail hf hz_ball
  set q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0.le hR.le
  have hq_quarter : q ≤ 1 / 4 := div_R_le_quarter_of_le hR hM hf.c_mul_R_le_M hr
  have hq1 : q < 1 := hq_quarter.trans_lt (by norm_num)
  have hv : HasSum (fun n : ℕ ↦ (M * q ^ 2) * q ^ n) ((M * q ^ 2) / (1 - q)) := by
    have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hnorm).mul_left (M * q ^ 2)
  have huv : ∀ n : ℕ,
      ‖((Nat.factorial (n + 2) : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0) * z ^ (n + 2)‖ ≤
        (M * q ^ 2) * q ^ n := by
    intro n
    rw [norm_mul, norm_pow]
    have hcoeff := norm_taylorCoeff_le hR hf.analyticOnNhd hf.norm_le (n + 2)
    have hzn : ‖z‖ ^ (n + 2) ≤ r ^ (n + 2) :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _
    calc ‖(Nat.factorial (n + 2) : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0‖ * ‖z‖ ^ (n + 2)
        ≤ (M / R ^ (n + 2)) * r ^ (n + 2) :=
          mul_le_mul hcoeff hzn (by positivity) (by positivity)
      _ = (M * q ^ 2) * q ^ n := by
          simp only [q, div_pow, pow_add]
          field_simp [hR.ne']
  have htail := norm_tsum_le_of_hasSum_le hsum hv huv
  have h1q : (3 / 4 : ℝ) ≤ 1 - q := by linarith
  have hdiv1 : M * q ^ 2 / (1 - q) ≤ (4 / 3 : ℝ) * (M * q ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hM.le (sq_nonneg q)]
  have hr_quad : r ≤ c * R ^ 2 / (4 * M) := hr.trans (localUnivalenceRadius_le_quad R M c)
  have hMq : 4 * M * r ≤ c * R ^ 2 := by
    have h' := mul_le_mul_of_nonneg_left hr_quad (by positivity : (0 : ℝ) ≤ 4 * M)
    have hEq : 4 * M * (c * R ^ 2 / (4 * M)) = c * R ^ 2 := by field_simp [hM.ne']
    linarith [h', hEq]
  have hfinal : (4 / 3 : ℝ) * (M * q ^ 2) ≤ c * r / 3 := by
    have h1 : (4 / 3 : ℝ) * (M * q ^ 2) = (4 * M * r) * r / (3 * R ^ 2) := by
      simp only [q]
      ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact htail.trans (hdiv1.trans hfinal)

/-- Covering of `Metric.closedBall 0 (c * r / 2)` by `f '' Metric.ball 0 r` for
`0 < r ≤ localUnivalenceRadius R M c`, proved via Rouché's theorem. -/
theorem IsUniformLocalHolomorphic.closedBall_subset_image_ball {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) :
    closedBall 0 (c * r / 2) ⊆ f '' ball 0 r := by
  intro w hw
  have hc : 0 < c := hf.pos_c
  have hrR : r < R := hr.trans_lt (localUnivalenceRadius_lt_self hf.pos_R M c)
  have hcr : closedBall (0 : ℂ) r ⊆ closedBall 0 R := closedBall_subset_closedBall hrR.le
  have hf_an : AnalyticOnNhd ℂ f (closedBall 0 r) := hf.analyticOnNhd.mono hcr
  have hlin_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (c : ℂ) * z - w) (closedBall 0 r) :=
    fun z _ ↦ ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
  have hpert_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z - (c : ℂ) * z) (closedBall 0 r) :=
    hf_an.sub fun z _ ↦ analyticAt_const.mul analyticAt_id
  have hdom : ∀ z ∈ sphere (0 : ℂ) r, ‖f z - (c : ℂ) * z‖ < ‖(c : ℂ) * z - w‖ := by
    intro z hz
    have hz_cl : z ∈ closedBall (0 : ℂ) r := sphere_subset_closedBall hz
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    have hw_le : ‖w‖ ≤ c * r / 2 := mem_closedBall_zero_iff.mp hw
    have hpert_le : ‖f z - (c : ℂ) * z‖ ≤ c * r / 3 := norm_sub_linear_le hf hr0 hr hz_cl
    have hpert_lt : ‖f z - (c : ℂ) * z‖ < c * r / 2 :=
      hpert_le.trans_lt (by linarith [mul_pos hc hr0])
    have hlin_ge : c * r / 2 ≤ ‖(c : ℂ) * z - w‖ := by
      have hrev := norm_sub_norm_le ((c : ℂ) * z) w
      have hcz : ‖(c : ℂ) * z‖ = c * r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hzn]
      linarith
    exact hpert_lt.trans_le hlin_ge
  have hex_lin : ∃ z ∈ ball (0 : ℂ) r, (c : ℂ) * z - w = 0 := by
    refine ⟨w / (c : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le,
        div_lt_iff₀ hc]
      have hw_le : ‖w‖ ≤ c * r / 2 := mem_closedBall_zero_iff.mp hw
      linarith [mul_pos hc hr0]
    · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      field_simp [hc0]
      ring
  obtain ⟨z, hz, hfz⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hlin_an hpert_an hdom).mp hex_lin
  refine ⟨z, hz, ?_⟩
  have hfz' : f z - w = 0 := by
    convert hfz using 1
    ring
  exact sub_eq_zero.mp hfz'

/-- Covering of `Metric.closedBall 0 (c * r / 2)` by `f '' Metric.closedBall 0 r` for
`r ≤ localUnivalenceRadius R M c`. -/
theorem IsUniformLocalHolomorphic.closedBall_subset_image {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localUnivalenceRadius R M c) :
    closedBall 0 (c * r / 2) ⊆ f '' closedBall 0 r := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · intro w hw
    exfalso
    have hw' : ‖w‖ ≤ c * r / 2 := mem_closedBall_zero_iff.mp hw
    have hcr_neg : c * r / 2 < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hf.pos_c hr_neg)
      (by positivity)
    linarith [norm_nonneg w]
  · intro w hw
    have hw0 : w = 0 := by
      have hle : ‖w‖ ≤ 0 := by simpa using mem_closedBall_zero_iff.mp hw
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    subst hw0
    exact ⟨0, mem_closedBall_self le_rfl, hf.map_zero⟩
  · exact (hf.closedBall_subset_image_ball hr_pos hr).trans
      (Set.image_mono ball_subset_closedBall)

/-- Covering of `Metric.ball 0 (c * r / 2)` by `f '' Metric.ball 0 r` for
`r ≤ localUnivalenceRadius R M c`. -/
theorem IsUniformLocalHolomorphic.ball_subset_image {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localUnivalenceRadius R M c) :
    ball 0 (c * r / 2) ⊆ f '' ball 0 r := by
  by_cases hr0 : 0 < r
  · exact ball_subset_closedBall.trans (hf.closedBall_subset_image_ball hr0 hr)
  · push Not at hr0
    intro w hw
    exfalso
    have hw' : ‖w‖ < c * r / 2 := mem_ball_zero_iff.mp hw
    have hcr_le : c * r / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf.pos_c.le hr0)
        (by positivity)
    linarith [norm_nonneg w]

/-- Every point `z ∈ Metric.closedBall 0 r` whose image `f z` lies in
`Metric.closedBall 0 (c * r / 2)` must lie in the open disk `Metric.ball 0 r`. -/
theorem IsUniformLocalHolomorphic.mem_ball_of_map_mem_closedBall {f : ℂ → ℂ}
    {R M c r : ℝ} (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) {z : ℂ} (hz : z ∈ closedBall 0 r)
    (hfz : f z ∈ closedBall 0 (c * r / 2)) :
    z ∈ ball 0 r := by
  rw [mem_ball_zero_iff]
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
  · exact hlt
  · exfalso
    have hpert := norm_sub_linear_le hf hr0 hr hz
    have hrev : ‖(c : ℂ) * z‖ - ‖f z - (c : ℂ) * z‖ ≤ ‖f z‖ := by
      have h4 := norm_sub_norm_le ((c : ℂ) * z) (-(f z - (c : ℂ) * z))
      have heq''' : (c : ℂ) * z - -(f z - (c : ℂ) * z) = f z := by ring
      rw [heq''', norm_neg] at h4
      exact h4
    have hcz : ‖(c : ℂ) * z‖ = c * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.pos_c.le, heq]
    have hfz_le : ‖f z‖ ≤ c * r / 2 := mem_closedBall_zero_iff.mp hfz
    linarith [mul_pos hf.pos_c hr0]

/-- On `Metric.closedBall 0 (c * r / 2)`, `Function.invFunOn f (Metric.closedBall 0 r)` agrees
with `Function.invFunOn f (Metric.ball 0 r)`. -/
theorem IsUniformLocalHolomorphic.invFunOn_closedBall_eq_invFunOn_ball {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) {ζ : ℂ} (hζ : ζ ∈ closedBall 0 (c * r / 2)) :
    Function.invFunOn f (closedBall 0 r) ζ = Function.invFunOn f (ball 0 r) ζ := by
  have him_ball : ζ ∈ f '' ball 0 r := hf.closedBall_subset_image_ball hr0 hr hζ
  have him_cl : ζ ∈ f '' closedBall 0 r := Set.image_mono ball_subset_closedBall him_ball
  refine hf.injOn_closedBall hr (Function.invFunOn_mem him_cl)
    (ball_subset_closedBall (Function.invFunOn_mem him_ball)) ?_
  rw [Function.invFunOn_eq him_cl, Function.invFunOn_eq him_ball]

/-- For `ζ ∈ Metric.closedBall 0 (c * r / 2)`, `Function.invFunOn f (Metric.ball 0 r) ζ` lies
in `Metric.ball 0 r`. -/
theorem IsUniformLocalHolomorphic.invFunOn_ball_mem {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) {ζ : ℂ} (hζ : ζ ∈ closedBall 0 (c * r / 2)) :
    Function.invFunOn f (ball 0 r) ζ ∈ ball 0 r :=
  Function.invFunOn_mem (hf.closedBall_subset_image_ball hr0 hr hζ)

/-- Right-inverse property of `Function.invFunOn f (Metric.ball 0 r)` on
`Metric.closedBall 0 (c * r / 2)`. -/
theorem IsUniformLocalHolomorphic.apply_invFunOn_ball {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) {ζ : ℂ} (hζ : ζ ∈ closedBall 0 (c * r / 2)) :
    f (Function.invFunOn f (ball 0 r) ζ) = ζ :=
  Function.invFunOn_eq (hf.closedBall_subset_image_ball hr0 hr hζ)

/-- Left-inverse property of `Function.invFunOn f (Metric.ball 0 r)` on `Metric.ball 0 r`. -/
theorem IsUniformLocalHolomorphic.invFunOn_ball_apply {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localUnivalenceRadius R M c)
    {z : ℂ} (hz : z ∈ ball 0 r) :
    Function.invFunOn f (ball 0 r) (f z) = z :=
  (hf.injOn_ball hr).leftInvOn_invFunOn hz

/-- The local inverse `Function.invFunOn f (Metric.ball 0 r)` fixes `0`. -/
theorem IsUniformLocalHolomorphic.invFunOn_ball_zero {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) :
    Function.invFunOn f (ball 0 r) 0 = 0 := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr0
  simpa [hf.map_zero] using hf.invFunOn_ball_apply hr h0

/-- `Function.invFunOn f (Metric.ball 0 r)` is complex-differentiable on
`Metric.ball 0 (c * r / 2)`. -/
theorem IsUniformLocalHolomorphic.differentiableOn_invFunOn {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c)
    (hr : r ≤ localUnivalenceRadius R M c) :
    DifferentiableOn ℂ (Function.invFunOn f (ball 0 r)) (ball 0 (c * r / 2)) := by
  have hrR : r < R := hr.trans_lt (localUnivalenceRadius_lt_self hf.pos_R M c)
  have hf_diff : DifferentiableOn ℂ f (ball 0 r) :=
    hf.analyticOnNhd.differentiableOn.mono ((ball_subset_closedBall).trans
      (closedBall_subset_closedBall hrR.le))
  exact (DifferentiableOn.invFunOn hf_diff isOpen_ball (hf.injOn_ball hr)).mono
    (hf.ball_subset_image hr)

/-- `Function.invFunOn f (Metric.ball 0 r)` is analytic on `Metric.ball 0 (c * r / 2)`. -/
theorem IsUniformLocalHolomorphic.analyticOnNhd_invFunOn {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c)
    (hr : r ≤ localUnivalenceRadius R M c) :
    AnalyticOnNhd ℂ (Function.invFunOn f (ball 0 r)) (ball 0 (c * r / 2)) :=
  (hf.differentiableOn_invFunOn hr).analyticOnNhd isOpen_ball

/-- Derivative formula for `Function.invFunOn f (Metric.ball 0 r)` on
`Metric.ball 0 (c * r / 2)`. -/
theorem IsUniformLocalHolomorphic.hasDerivAt_invFunOn {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr0 : 0 < r)
    (hr : r ≤ localUnivalenceRadius R M c) {ζ : ℂ} (hζ : ζ ∈ ball 0 (c * r / 2)) :
    HasDerivAt (Function.invFunOn f (ball 0 r))
      (deriv f (Function.invFunOn f (ball 0 r) ζ))⁻¹ ζ := by
  have hrR : r < R := hr.trans_lt (localUnivalenceRadius_lt_self hf.pos_R M c)
  have hf_diff : DifferentiableOn ℂ f (ball 0 r) :=
    hf.analyticOnNhd.differentiableOn.mono ((ball_subset_closedBall).trans
      (closedBall_subset_closedBall hrR.le))
  have hmem : Function.invFunOn f (ball 0 r) ζ ∈ ball 0 r :=
    hf.invFunOn_ball_mem hr0 hr (ball_subset_closedBall hζ)
  have hder := TauCeti.hasDerivAt_invFunOn hf_diff isOpen_ball (hf.injOn_ball hr) hmem
  rwa [hf.apply_invFunOn_ball hr0 hr (ball_subset_closedBall hζ)] at hder

end LocalUnivalence

section DerivLowerBound

/-- Lower bound `c / 2 ≤ ‖deriv f z‖` on `Metric.closedBall 0 r` (`r ≤ localDerivRadius R M c`)
for any holomorphic function bounded by `M` on `Metric.closedBall 0 R` with `deriv f 0 = c > 0`,
without requiring `f 0 = 0`. -/
theorem half_c_le_norm_deriv_of_analyticOnNhd {f : ℂ → ℂ} {R M c r : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hc : 0 < c)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hnorm : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (hderiv : deriv f 0 = c) (hr : r ≤ localDerivRadius R M c) {z : ℂ}
    (hz : z ∈ closedBall 0 r) :
    c / 2 ≤ ‖deriv f z‖ := by
  by_cases hr0 : r ≤ 0
  · have hz0 : z = 0 := by
      have hle : ‖z‖ ≤ 0 := (mem_closedBall_zero_iff.mp hz).trans hr0
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [hz0, hderiv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    linarith
  push Not at hr0
  have hr_half : r ≤ R / 2 := hr.trans (localDerivRadius_le_half R M c)
  have hrR_lt : r < R := hr_half.trans_lt (half_lt_self hR)
  have hz_ball : z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hrR_lt)
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball 0 R) :=
    hf.deriv.differentiableOn.mono ball_subset_closedBall
  have hsum := Complex.hasSum_taylorSeries_on_ball hderiv_diff hz_ball
  have hsum' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (deriv f) 0) * z ^ n)
      (deriv f z) := by
    convert hsum using 2 with n
    simp only [sub_zero, smul_eq_mul]
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum'
  have hprefix : ∑ i ∈ Finset.range 1, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i (deriv f) 0) * z ^ i =
      (c : ℂ) := by
    simp [hderiv]
  rw [hprefix] at hshift
  set q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0.le hR.le
  have hq_half : q ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]
    linarith
  have hq1 : q < 1 := hq_half.trans_lt (by norm_num)
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have hv0 : HasSum (fun n : ℕ ↦ (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hqnorm
  have hv1 := (hasSum_nat_add_iff' 1).mpr hv0
  have hvp : ∑ i ∈ Finset.range 1, (i : ℝ) * q ^ i = 0 := by simp
  rw [hvp, sub_zero] at hv1
  have hv := hv1.mul_left (2 * M / R)
  have huv : ∀ n : ℕ,
      ‖((Nat.factorial (n + 1) : ℂ)⁻¹ * iteratedDeriv (n + 1) (deriv f) 0) * z ^ (n + 1)‖ ≤
        (2 * M / R) * (((n + 1 : ℕ) : ℝ) * q ^ (n + 1)) := by
    intro n
    rw [norm_mul, norm_pow]
    have hit : iteratedDeriv (n + 1) (deriv f) 0 = iteratedDeriv (n + 2) f 0 :=
      congrFun (iteratedDeriv_succ' (f := f) (n := n + 1)).symm 0
    have hbd := norm_iteratedDeriv_le_of_analyticOnNhd hR hf hnorm (n + 2)
    have hcoeff : ‖(Nat.factorial (n + 1) : ℂ)⁻¹ * iteratedDeriv (n + 1) (deriv f) 0‖ ≤
        ((n + 2 : ℕ) : ℝ) * M / R ^ (n + 2) := by
      rw [hit, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
      calc ((Nat.factorial (n + 1) : ℝ))⁻¹ * ‖iteratedDeriv (n + 2) f 0‖
          ≤ ((Nat.factorial (n + 1) : ℝ))⁻¹ * ((Nat.factorial (n + 2) : ℝ) * M / R ^ (n + 2)) := by
            gcongr
        _ = ((n + 2 : ℕ) : ℝ) * M / R ^ (n + 2) := by
            rw [Nat.factorial_succ (n + 1)]
            push_cast
            field_simp [hfac.ne']
            ring
    have hzn : ‖z‖ ^ (n + 1) ≤ r ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _
    have hn2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    calc ‖(Nat.factorial (n + 1) : ℂ)⁻¹ * iteratedDeriv (n + 1) (deriv f) 0‖ * ‖z‖ ^ (n + 1)
        ≤ (((n + 2 : ℕ) : ℝ) * M / R ^ (n + 2)) * r ^ (n + 1) :=
          mul_le_mul hcoeff hzn (by positivity) (by positivity)
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ) * M / R ^ (n + 2)) * r ^ (n + 1) := by
          gcongr
      _ = (2 * M / R) * (((n + 1 : ℕ) : ℝ) * q ^ (n + 1)) := by
          simp only [q, div_pow, pow_succ']
          field_simp [hR.ne']
  have htail := norm_tsum_le_of_hasSum_le hshift hv huv
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - q) ^ 2 := by nlinarith
  have hr_quad : r ≤ c * R ^ 2 / (16 * M) := hr.trans (localDerivRadius_le_quad R M c)
  have htail_le : ‖deriv f z - (c : ℂ)‖ ≤ c / 2 := by
    calc ‖deriv f z - (c : ℂ)‖
        ≤ 2 * M / R * (q / (1 - q) ^ 2) := htail
      _ ≤ 2 * M / R * (4 * q) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * q)]
      _ = 8 * M * r / R ^ 2 := by
          simp only [q]
          ring
      _ ≤ 8 * M * (c * R ^ 2 / (16 * M)) / R ^ 2 := by gcongr
      _ = c / 2 := by
          field_simp [hM.ne', hR.ne']
          norm_num
  have hrev := norm_sub_norm_le (c : ℂ) (deriv f z)
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le, norm_sub_rev] at hrev
  linarith

/-- Lower bound `c / 2 ≤ ‖deriv f z‖` on `Metric.closedBall 0 r` for
`r ≤ localDerivRadius R M c`. -/
theorem IsUniformLocalHolomorphic.half_c_le_norm_deriv {f : ℂ → ℂ} {R M c r : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hr : r ≤ localDerivRadius R M c)
    {z : ℂ} (hz : z ∈ closedBall 0 r) :
    c / 2 ≤ ‖deriv f z‖ :=
  half_c_le_norm_deriv_of_analyticOnNhd hf.pos_R hf.pos_M hf.pos_c hf.analyticOnNhd
    hf.norm_le hf.deriv_zero hr hz

end DerivLowerBound

section InverseStability

private lemma norm_invFunOn_sub_le_mul_norm_sub {f g : ℂ → ℂ} {R M c : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hg : IsUniformLocalHolomorphic g R M c)
    {ζ : ℂ} (hζ : ζ ∈ closedBall 0 (c * localUnivalenceRadius R M c / 2)) :
    let r := localUnivalenceRadius R M c
    Function.invFunOn g (closedBall 0 r) ζ ∈ ball 0 R ∧
      ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖ ≤
        (9 / c) * ‖f (Function.invFunOn g (closedBall 0 r) ζ) -
          g (Function.invFunOn g (closedBall 0 r) ζ)‖ := by
  intro r
  have hrR : r < R := localUnivalenceRadius_lt_self hf.pos_R M c
  have him_f : ζ ∈ f '' closedBall 0 r := hf.closedBall_subset_image le_rfl hζ
  have him_g : ζ ∈ g '' closedBall 0 r := hg.closedBall_subset_image le_rfl hζ
  have hz₁ : Function.invFunOn f (closedBall 0 r) ζ ∈ closedBall 0 r :=
    Function.invFunOn_mem him_f
  have hz₂ : Function.invFunOn g (closedBall 0 r) ζ ∈ closedBall 0 r :=
    Function.invFunOn_mem him_g
  have hz₂_ball : Function.invFunOn g (closedBall 0 r) ζ ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₂).trans_lt hrR)
  refine ⟨hz₂_ball, ?_⟩
  have hbi : (c / 9) *
      ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖ ≤
      ‖f (Function.invFunOn g (closedBall 0 r) ζ) -
        g (Function.invFunOn g (closedBall 0 r) ζ)‖ := by
    calc (c / 9) *
          ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖
        ≤ ‖f (Function.invFunOn f (closedBall 0 r) ζ) -
            f (Function.invFunOn g (closedBall 0 r) ζ)‖ :=
          hf.mul_norm_sub_le_norm_sub le_rfl hz₁ hz₂
      _ = ‖g (Function.invFunOn g (closedBall 0 r) ζ) -
            f (Function.invFunOn g (closedBall 0 r) ζ)‖ := by
          rw [Function.invFunOn_eq him_f, Function.invFunOn_eq him_g]
      _ = ‖f (Function.invFunOn g (closedBall 0 r) ζ) -
            g (Function.invFunOn g (closedBall 0 r) ζ)‖ := norm_sub_rev _ _
  have hc : 0 < c := hf.pos_c
  calc ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖
      = (9 / c) * ((c / 9) *
          ‖Function.invFunOn f (closedBall 0 r) ζ -
            Function.invFunOn g (closedBall 0 r) ζ‖) := by
        field_simp [hc.ne']
    _ ≤ (9 / c) * ‖f (Function.invFunOn g (closedBall 0 r) ζ) -
          g (Function.invFunOn g (closedBall 0 r) ζ)‖ :=
        mul_le_mul_of_nonneg_left hbi (by positivity)

/-- Quantitative local inverse stability (strict inequality): if `f, g` belong to
`IsUniformLocalHolomorphic · R M c` and `‖f z - g z‖ < ε` on `Metric.ball 0 R`, then on
`Metric.closedBall 0 (c * r / 2)` for `r = localUnivalenceRadius R M c`, their local inverses
differ by strictly less than `(9 / c) * ε`. -/
theorem IsUniformLocalHolomorphic.norm_invFunOn_sub_lt {f g : ℂ → ℂ} {R M c ε : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hg : IsUniformLocalHolomorphic g R M c)
    (hfg : ∀ z ∈ ball 0 R, ‖f z - g z‖ < ε) :
    let r := localUnivalenceRadius R M c
    let ρ := c * r / 2
    ∀ ζ ∈ closedBall 0 ρ,
      ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖ <
        (9 / c) * ε := by
  intro r ρ ζ hζ
  obtain ⟨hz₂_ball, hle⟩ := norm_invFunOn_sub_le_mul_norm_sub hf hg hζ
  exact hle.trans_lt (mul_lt_mul_of_pos_left (hfg _ hz₂_ball) (div_pos (by positivity) hf.pos_c))

/-- Quantitative local inverse stability (non-strict inequality): if `f, g` belong to
`IsUniformLocalHolomorphic · R M c` and `‖f z - g z‖ ≤ ε` on `Metric.ball 0 R`, then on
`Metric.closedBall 0 (c * r / 2)` for `r = localUnivalenceRadius R M c`, their local inverses
differ by at most `(9 / c) * ε`. -/
theorem IsUniformLocalHolomorphic.norm_invFunOn_sub_le {f g : ℂ → ℂ} {R M c ε : ℝ}
    (hf : IsUniformLocalHolomorphic f R M c) (hg : IsUniformLocalHolomorphic g R M c)
    (hfg : ∀ z ∈ ball 0 R, ‖f z - g z‖ ≤ ε) :
    let r := localUnivalenceRadius R M c
    let ρ := c * r / 2
    ∀ ζ ∈ closedBall 0 ρ,
      ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖ ≤
        (9 / c) * ε := by
  intro r ρ ζ hζ
  obtain ⟨hz₂_ball, hle⟩ := norm_invFunOn_sub_le_mul_norm_sub hf hg hζ
  exact hle.trans (mul_le_mul_of_nonneg_left (hfg _ hz₂_ball)
    (div_nonneg (by positivity) hf.pos_c.le))

/-- Existential form of quantitative local inverse stability: there exist uniform positive
`r, ρ, C` depending only on `R, M, c` such that every pair `f, g` in
`IsUniformLocalHolomorphic · R M c` is univalent on `Metric.closedBall 0 r`, covers
`Metric.closedBall 0 ρ` by `f '' Metric.ball 0 r` and `g '' Metric.ball 0 r`, admits holomorphic
inverses on `Metric.ball 0 ρ`, and if `‖f - g‖ < ε` on `Metric.ball 0 R` then
`‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖ ≤ C * ε`
on `Metric.closedBall 0 ρ`. -/
theorem exists_localInverse_stability {R M c : ℝ} (hR : 0 < R) (hM : 0 < M) (hc : 0 < c) :
    ∃ r > 0, ∃ ρ > 0, ∃ C > 0,
      ∀ (f g : ℂ → ℂ),
        IsUniformLocalHolomorphic f R M c →
        IsUniformLocalHolomorphic g R M c →
        Set.InjOn f (closedBall 0 r) ∧
        Set.InjOn g (closedBall 0 r) ∧
        closedBall (0 : ℂ) ρ ⊆ f '' ball 0 r ∧
        closedBall (0 : ℂ) ρ ⊆ g '' ball 0 r ∧
        AnalyticOnNhd ℂ (Function.invFunOn f (ball 0 r)) (ball 0 ρ) ∧
        AnalyticOnNhd ℂ (Function.invFunOn g (ball 0 r)) (ball 0 ρ) ∧
        ∀ ε : ℝ, (∀ z ∈ ball 0 R, ‖f z - g z‖ < ε) →
        ∀ ζ ∈ closedBall 0 ρ,
          ‖Function.invFunOn f (closedBall 0 r) ζ - Function.invFunOn g (closedBall 0 r) ζ‖ ≤
            C * ε := by
  let r : ℝ := localUnivalenceRadius R M c
  have hr0 : 0 < r := localUnivalenceRadius_pos hR hM hc
  refine ⟨r, hr0, c * r / 2, by positivity, 9 / c, by positivity, fun f g hf hg ↦ ?_⟩
  refine ⟨hf.injOn_closedBall le_rfl, hg.injOn_closedBall le_rfl,
    hf.closedBall_subset_image_ball hr0 le_rfl, hg.closedBall_subset_image_ball hr0 le_rfl,
    hf.analyticOnNhd_invFunOn le_rfl, hg.analyticOnNhd_invFunOn le_rfl, fun ε hfg ζ hζ ↦ ?_⟩
  exact hf.norm_invFunOn_sub_le hg (fun z hz ↦ (hfg z hz).le) ζ hζ

end InverseStability

section Witnesses

/-- Active positive witness: the identity map belongs to `IsUniformLocalHolomorphic id R M 1`
whenever `0 < R ≤ M`. -/
theorem isUniformLocalHolomorphic_id {R M : ℝ} (hR : 0 < R) (hRM : R ≤ M) :
    IsUniformLocalHolomorphic id R M 1 where
  pos_R := hR
  pos_M := hR.trans_le hRM
  pos_c := one_pos
  analyticOnNhd := fun _ _ ↦ analyticAt_id
  norm_le z hz := (mem_closedBall_zero_iff.mp hz).trans hRM
  map_zero := rfl
  deriv_zero := by simp

/-- Active negative witness: `z ↦ 1 + z` fails `IsUniformLocalHolomorphic` because
`(1 : ℂ) + 0 ≠ 0`. -/
theorem not_isUniformLocalHolomorphic_one_add :
    ¬ IsUniformLocalHolomorphic (fun z : ℂ ↦ 1 + z) 1 2 1 := by
  intro h
  have h0 := h.map_zero
  norm_num at h0

/-- Sharpness witness for `f 0 = 0`: `z ↦ 1 + z` is analytic on `closedBall 0 1`, bounded by `2`
there, and has `deriv (fun z ↦ 1 + z) 0 = 1`, yet `0 ∉ (fun z ↦ 1 + z) '' closedBall 0 (1 / 8)`
where `1 / 8 = localUnivalenceRadius 1 2 1`, even though `0 ∈ closedBall 0 (1 * (1 / 8) / 2)`. -/
theorem zero_notMem_image_one_add_closedBall :
    (0 : ℂ) ∉ (fun z : ℂ ↦ 1 + z) '' closedBall 0 (1 / 8) := by
  rintro ⟨z, hz, hfz⟩
  have hz1 : z = -1 := by linear_combination hfz
  have hle : ‖z‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp hz
  rw [hz1, norm_neg, norm_one] at hle
  norm_num at hle

end Witnesses

end Complex
