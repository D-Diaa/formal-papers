/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Calculus.MalgrangeDivision.BorelFlat
import PaperLib.Analysis.Calculus.MalgrangeDivision.FiniteRegDivision
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Quantitative Single-Shell Flat Weierstrass Division

This module supplies the conical axis cutoff, parabolic root-avoidance cutoff, smooth cutoff
inverse scaling estimates, and single-shell quantitative Weierstrass division theorem used to
prove flat Weierstrass–Malgrange division (`MalgrangeDivision.FlatDivision`).

For any finite-dimensional real normed space `E` (without requiring an inner-product structure on
`E`), degree `k ≥ 1`, and target regularity `m : ℕ`, there exist regularity indices `M_of` and
`N_of` such that every smooth dyadic shell function `χ` supported in `ρ_hi / 8 ≤ ‖q‖ ≤ ρ_hi`
(`ρ_hi ≤ 1 / 4`) and every `C^{N_of}` function `f_cut` vanishing to order `N_of - 1` at `0` admit
globally `C^m` quotient `Q` and remainder coefficients `R_rem l` satisfying:
1. global `C^m` bounds `≤ K_const * A_f * ρ_hi`;
2. exact Weierstrass division on `t ∈ [-1, 1]`, `‖a‖ ≤ 1`;
3. identical vanishing on an open ball around the origin `0`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.exists_conical_axis_cutoff`: existence of a smooth scale-invariant conical
  cutoff separating `{x = 0}` from `{t = 0}` on `ℝ × E`.
* `MalgrangeDivision.exists_flat_shell_division`: quantitative single-shell Weierstrass division.
* `MalgrangeDivision.flat_shell_division_witness`: concrete degree-`1` shell division witness.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Real

namespace MalgrangeDivision

/-! ### 1. General Pointwise-on-Closed-Support Derivative Product Bound -/

private lemma norm_iteratedFDeriv_mul_le_of_closed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m : ℕ} {f g : X → ℝ} (hf : ContDiff ℝ (m : ℕ∞ω) f)
    (hg : ContDiff ℝ (m : ℕ∞ω) g) {K : Set X} (hK : IsClosed K)
    (hsupp : ∀ x ∉ K, f x * g x = 0) {C D : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hfC : ∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    (hgD : ∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ∀ i ≤ m, ∀ x : X, ‖iteratedFDeriv ℝ i (fun y ↦ f y * g y) x‖ ≤ 2 ^ m * (C * D) := by
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    simp [B]
  intro i hi x
  by_cases hx : x ∈ K
  · have hle := B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x
      (by exact_mod_cast hi) hB
    refine hle.trans ?_
    calc ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * ‖iteratedFDeriv ℝ r f x‖ *
          ‖iteratedFDeriv ℝ (i - r) g x‖
        ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * C * D := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_le : r ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          gcongr
          exacts [hfC r (hr_le.trans hi) x hx, hgD (i - r) ((Nat.sub_le i r).trans hi) x hx]
      _ = (2 : ℝ) ^ i * (C * D) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          push_cast [← Nat.cast_sum, Nat.sum_range_choose]
          ring
      _ ≤ (2 : ℝ) ^ m * (C * D) := by
          gcongr
          norm_num
  · have hev : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp y hy
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

private lemma norm_iteratedFDeriv_comp_proj_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    (hL : ‖L‖ ≤ 1) {m : ℕ} {f : Y → ℝ} (hf : ContDiff ℝ (m : ℕ∞ω) f)
    {i : ℕ} (hi : i ≤ m) (x : X) :
    ‖iteratedFDeriv ℝ i (fun z ↦ f (L z)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  change ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast hi)]
  have hle := (iteratedFDeriv ℝ i f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
  calc ‖(iteratedFDeriv ℝ i f (L x)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ∏ _j : Fin i, ‖L‖ := hle
    _ = ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hL) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i f (L x)‖ := mul_one _

/-! ### 2. Real Smooth Cutoff Inversion and Derivative Scaling -/

private def flatSafeInvDenom (η u : ℝ) : ℝ :=
  u ^ 2 + η * Real.smoothTransition (2 - 2 * u ^ 2 / η)

private def flatSafeInv (η u : ℝ) : ℝ :=
  u / flatSafeInvDenom η u

private lemma flatSafeInvDenom_ge_half {η : ℝ} (hη : 0 < η) (u : ℝ) :
    η / 2 ≤ flatSafeInvDenom η u := by
  unfold flatSafeInvDenom
  by_cases hu : η / 2 ≤ u ^ 2
  · linarith [mul_nonneg hη.le (Real.smoothTransition.nonneg (2 - 2 * u ^ 2 / η))]
  · rw [not_le] at hu
    have hge1 : 1 ≤ 2 - 2 * u ^ 2 / η := by
      have hdiv : 2 * u ^ 2 / η < 1 := (div_lt_one hη).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.one_of_one_le hge1, mul_one]
    linarith [sq_nonneg u]

private lemma flatSafeInvDenom_pos {η : ℝ} (hη : 0 < η) (u : ℝ) :
    0 < flatSafeInvDenom η u :=
  lt_of_lt_of_le (half_pos hη) (flatSafeInvDenom_ge_half hη u)

private lemma flatSafeInv_eq_inv_of_le_sq {η : ℝ} (hη : 0 < η) {u : ℝ} (hu : η ≤ u ^ 2) :
    flatSafeInv η u = u⁻¹ := by
  have hle0 : 2 - 2 * u ^ 2 / η ≤ 0 := by
    have h1 : 1 ≤ u ^ 2 / η := (one_le_div hη).mpr hu
    have h2 : 2 ≤ 2 * (u ^ 2 / η) := by linarith
    rw [← mul_div_assoc] at h2
    linarith
  have hden : flatSafeInvDenom η u = u ^ 2 := by
    simp [flatSafeInvDenom, Real.smoothTransition.zero_of_nonpos hle0]
  have hu_ne : u ≠ 0 := by
    intro h0
    subst h0
    linarith
  rw [flatSafeInv, hden, sq, div_mul_cancel_left₀ hu_ne, inv_eq_one_div]

private lemma contDiff_flatSafeInv {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (flatSafeInv η) := by
  have hden_cd : ContDiff ℝ ∞ (flatSafeInvDenom η) :=
    (contDiff_id.pow 2).add
      (contDiff_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const η))))
  exact contDiff_id.div hden_cd fun u ↦ (flatSafeInvDenom_pos hη u).ne'

private lemma flatSafeInv_scaling {η : ℝ} (hη : 0 < η) (u : ℝ) :
    flatSafeInv η u = (Real.sqrt η)⁻¹ * flatSafeInv 1 ((Real.sqrt η)⁻¹ * u) := by
  set lam : ℝ := Real.sqrt η
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hη
  have hlam_sq : lam ^ 2 = η := Real.sq_sqrt hη.le
  have hden : flatSafeInvDenom 1 (lam⁻¹ * u) = η⁻¹ * flatSafeInvDenom η u := by
    simp only [flatSafeInvDenom, one_mul, div_one]
    have harg : 2 - 2 * (lam⁻¹ * u) ^ 2 = 2 - 2 * u ^ 2 / η := by
      rw [mul_pow, inv_pow, hlam_sq, div_eq_mul_inv]
      ring
    rw [harg, mul_pow, inv_pow, hlam_sq]
    field_simp [hη.ne']
  rw [flatSafeInv, flatSafeInv, hden]
  have hden_ne : flatSafeInvDenom η u ≠ 0 := (flatSafeInvDenom_pos hη u).ne'
  field_simp [hlam_pos.ne', hη.ne', hden_ne]
  rw [hlam_sq]

private lemma norm_iteratedFDeriv_flatSafeInv_one_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ d (flatSafeInv 1) u‖ ≤ C := by
  have hinv_eq : ∀ i : ℕ, ∀ x : ℝ, x ≠ 0 →
      iteratedDeriv i (fun y : ℝ ↦ y⁻¹) x = (-1 : ℝ) ^ i * (i.factorial : ℝ) * x⁻¹ ^ (i + 1) := by
    intro i
    induction i with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (fun y : ℝ ↦ y⁻¹) =ᶠ[𝓝 x]
          fun y ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * y⁻¹ ^ (k + 1) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with z hz
        exact ih z hz
      rw [hev.deriv_eq]
      have hd_pow : HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * x⁻¹ ^ k * -(x ^ 2)⁻¹) x := by
        simpa only [Function.comp_def, Nat.add_sub_cancel] using
          (hasDerivAt_pow (k + 1) x⁻¹).comp x (hasDerivAt_inv hx)
      change deriv (fun y ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * (y⁻¹ ^ (k + 1))) x = _
      rw [(hd_pow.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))).deriv,
        pow_succ (-1 : ℝ), Nat.factorial_succ, pow_succ x⁻¹, sq, mul_inv]
      push_cast
      simp only [pow_succ]
      ring
  have hbd : ∀ i : ℕ, ∃ C : ℝ, ∀ u : ℝ, ‖iteratedFDeriv ℝ i (flatSafeInv 1) u‖ ≤ C := by
    intro i
    refine ((contDiff_flatSafeInv zero_lt_one).of_le
      (by simp : ((i : ℕ) : WithTop ℕ∞) ≤ ∞)).exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm
      (g := fun u : ℝ ↦ u⁻¹) (R := 1) (C := (i.factorial : ℝ)) ?_ ?_
    · intro u hu
      refine flatSafeInv_eq_inv_of_le_sq zero_lt_one ?_
      rw [Real.norm_eq_abs] at hu
      nlinarith [sq_abs u]
    · intro u hu
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hinv_eq i u hu0, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_pow, abs_inv]
      rw [Real.norm_eq_abs] at hu
      calc (i.factorial : ℝ) * |u|⁻¹ ^ (i + 1)
          = (i.factorial : ℝ) / |u| ^ (i + 1) := by rw [inv_pow, div_eq_mul_inv]
        _ ≤ (i.factorial : ℝ) := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hu.le)
  obtain ⟨C, hC⟩ := hbd d
  exact ⟨max C 0, le_max_right _ _, fun u ↦ (hC u).trans (le_max_left _ _)⟩

private lemma exists_flatSafeInv_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d ≤ m, ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ u : ℝ,
      ‖iteratedFDeriv ℝ d (flatSafeInv η) u‖ ≤ C * (Real.sqrt η)⁻¹ ^ (m + 1) := by
  have hmono : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ d ≤ n, ∀ u : ℝ,
      ‖iteratedFDeriv ℝ d (flatSafeInv 1) u‖ ≤ C := by
    intro n
    induction n with
    | zero =>
      obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_flatSafeInv_one_bound 0
      exact ⟨C, hC0, fun d hd u ↦ (Nat.le_zero.mp hd) ▸ hC u⟩
    | succ n ih =>
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih
      obtain ⟨C₂, hC₂0, hC₂⟩ := norm_iteratedFDeriv_flatSafeInv_one_bound (n + 1)
      refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun d hd u ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hd with hd | rfl
      · exact (hC₁ d (by omega) u).trans (le_max_left _ _)
      · exact (hC₂ u).trans (le_max_right _ _)
  obtain ⟨C, hC0, hC⟩ := hmono m
  refine ⟨C, hC0, fun d hd η hη0 hη1 u ↦ ?_⟩
  set lamInv : ℝ := (Real.sqrt η)⁻¹
  have hlam1 : 1 ≤ lamInv := by
    rw [one_le_inv₀ (Real.sqrt_pos.mpr hη0)]
    exact Real.sqrt_le_one.mpr hη1
  have heq : flatSafeInv η = lamInv • fun x : ℝ ↦ flatSafeInv 1 (lamInv * x) := by
    ext x
    exact flatSafeInv_scaling hη0 x
  rw [heq]
  have hcd_comp : ContDiff ℝ (d : ℕ∞) (fun x : ℝ ↦ flatSafeInv 1 (lamInv * x)) :=
    ((contDiff_flatSafeInv zero_lt_one).of_le (by simp)).comp
      (contDiff_const.mul contDiff_id)
  rw [iteratedFDeriv_const_smul_apply hcd_comp.contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hinner : ‖iteratedFDeriv ℝ d (fun x : ℝ ↦ flatSafeInv 1 (lamInv • x)) u‖ ≤
      lamInv ^ d * C := by
    rw [TauCeti.norm_iteratedFDeriv_comp_const_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC d hd _) (by positivity)
  have hpow : lamInv * (lamInv ^ d * C) ≤ C * lamInv ^ (m + 1) := by
    have hpow_le : lamInv ^ d ≤ lamInv ^ m := pow_le_pow_right₀ hlam1 hd
    calc lamInv * (lamInv ^ d * C) = C * (lamInv * lamInv ^ d) := by ring
      _ ≤ C * (lamInv * lamInv ^ m) := by gcongr
      _ = C * lamInv ^ (m + 1) := by rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans hpow

/-! ### 3. Conical Axis Cutoff and Parabolic Root-Avoidance Cutoff -/

private structure ConeCutoffData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  fn : ℝ × E → ℝ
  cd_on : ContDiffOn ℝ ∞ fn {q : ℝ × E | q ≠ 0}
  bounds : ∀ q : ℝ × E, 0 ≤ fn q ∧ fn q ≤ 1
  eq_one : ∀ (t : ℝ) (x : E), t ≠ 0 → ‖x‖ ≤ |t| / 4 → fn (t, x) = 1
  support_cone : ∀ (t : ℝ) (x : E), fn (t, x) ≠ 0 → t ≠ 0 ∧ ‖x‖ < |t| / 2
  deriv_bd : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × E, q ≠ 0 →
    ‖iteratedFDeriv ℝ d fn q‖ ≤ C * ‖q‖⁻¹ ^ d

private lemma exists_coneCutoffData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Nonempty (ConeCutoffData E) := by
  obtain ⟨η, hη_cd, hη_range, hη_one, _hη_supp, hη_tsupp⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_closedBall (0 : E) (1 / 4)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  let Φ : ℝ × E → ℝ := fun q ↦ if q.1 = 0 then 0 else η (q.1⁻¹ • q.2)
  have hΦ_bd : ∀ q : ℝ × E, 0 ≤ Φ q ∧ Φ q ≤ 1 := fun q ↦ by
    by_cases hq1 : q.1 = 0
    · simp [Φ, hq1]
    · simp only [Φ, hq1, ↓reduceIte]
      exact hη_range ⟨_, rfl⟩
  have hΦ_one : ∀ (t : ℝ) (x : E), t ≠ 0 → ‖x‖ ≤ |t| / 4 → Φ (t, x) = 1 :=
    fun t x ht hx ↦ by
      simp only [Φ, ht, ↓reduceIte]
      refine interior_subset (hη_one ?_)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ (abs_pos.mpr ht)]
      linarith
  have hΦ_supp : ∀ (t : ℝ) (x : E), Φ (t, x) ≠ 0 → t ≠ 0 ∧ ‖x‖ < |t| / 2 := fun t x hx ↦ by
    by_cases ht : t = 0
    · exfalso
      exact hx (by simp [Φ, ht])
    · simp only [Φ, ht, ↓reduceIte] at hx
      have hmem : t⁻¹ • x ∈ Metric.ball (0 : E) (1 / 2) := hη_tsupp (subset_tsupport _ hx)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_lt_iff₀ (abs_pos.mpr ht)] at hmem
      exact ⟨ht, by linarith⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ {q : ℝ × E | q ≠ 0} := by
    intro q hq
    by_cases hq1 : q.1 ≠ 0
    · have hopen : IsOpen {p : ℝ × E | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have h_eq : Φ =ᶠ[𝓝 q] fun p ↦ η (p.1⁻¹ • p.2) := by
        filter_upwards [hopen.mem_nhds hq1] with p hp
        simp [Φ, hp]
      have hcd_at : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ η (p.1⁻¹ • p.2)) q :=
        hη_cd.contDiffAt.comp q ((contDiffAt_fst.inv hq1).smul contDiffAt_snd)
      exact (hcd_at.congr_of_eventuallyEq h_eq).contDiffWithinAt
    · push Not at hq1
      have hq2 : q.2 ≠ 0 := fun h0 ↦ hq (Prod.ext hq1 h0)
      have hpos : 0 < ‖q.2‖ := norm_pos_iff.mpr hq2
      have h_eq : Φ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds q (half_pos hpos)] with p hp
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hp
        have h1 : |p.1| < ‖q.2‖ / 2 := by
          have hp1 : ‖p.1 - q.1‖ < ‖q.2‖ / 2 := (le_max_left _ _).trans_lt hp
          simpa [hq1, Real.norm_eq_abs] using hp1
        have h2 : ‖q.2‖ / 2 < ‖p.2‖ := by
          have hp2 : ‖p.2 - q.2‖ < ‖q.2‖ / 2 := (le_max_right _ _).trans_lt hp
          rw [norm_sub_rev] at hp2
          linarith [norm_sub_norm_le q.2 p.2]
        by_contra hne
        have hs := (hΦ_supp p.1 p.2 hne).2
        linarith
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h_eq).contDiffWithinAt
  have hΦ_smul : ∀ (c : ℝ), c ≠ 0 → ∀ q : ℝ × E, Φ (c • q) = Φ q := fun c hc q ↦ by
    by_cases hq1 : q.1 = 0
    · simp [Φ, hq1]
    · have hcq1 : (c • q).1 ≠ 0 := mul_ne_zero hc hq1
      have hcq1' : c * q.1 ≠ 0 := hcq1
      simp only [Φ, hq1, hcq1', ↓reduceIte, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv,
        mul_smul]
      rw [smul_comm q.1⁻¹ c q.2, inv_smul_smul₀ hc]
  have hΦ_deriv_bd : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × E, q ≠ 0 →
      ‖iteratedFDeriv ℝ d Φ q‖ ≤ C * ‖q‖⁻¹ ^ d := by
    intro d
    obtain ⟨C, hC0, hC⟩ :=
      (hΦ_cd.of_le (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
        isClosed_singleton.isOpen_compl (isCompact_sphere (0 : ℝ × E) 1)
        fun u hu ↦ by
          intro h0
          rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu
          norm_num at hu
    refine ⟨C, hC0, fun q hq ↦ ?_⟩
    set r : ℝ := ‖q‖
    have hr0 : 0 < r := norm_pos_iff.mpr hq
    have hev : Φ =ᶠ[𝓝 q] fun y ↦ Φ (r⁻¹ • y) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hq] with y hy
      exact (hΦ_smul r⁻¹ (inv_ne_zero hr0.ne') y).symm
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, TauCeti.norm_iteratedFDeriv_comp_const_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    have hu : r⁻¹ • q ∈ Metric.sphere (0 : ℝ × E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
        inv_mul_cancel₀ hr0.ne']
    calc r⁻¹ ^ d * ‖iteratedFDeriv ℝ d Φ (r⁻¹ • q)‖
        ≤ r⁻¹ ^ d * C := mul_le_mul_of_nonneg_left (hC d le_rfl _ hu) (by positivity)
      _ = C * ‖q‖⁻¹ ^ d := by ring
  exact ⟨⟨Φ, hΦ_cd, hΦ_bd, hΦ_one, hΦ_supp, hΦ_deriv_bd⟩⟩

private lemma coneCutoff_mul_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ConeCutoffData E) {χ : ℝ × E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hχ_zero : ∀ q : ℝ × E, ‖q‖ < r₀ → χ q = 0) :
    ContDiff ℝ ∞ (fun q ↦ Φ.fn q * χ q) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq0 : q = 0
  · subst hq0
    have hev : (fun y ↦ Φ.fn y * χ y) =ᶠ[𝓝 (0 : ℝ × E)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) hr₀] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp [hχ_zero y hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact ((Φ.cd_on.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hq0))).mul
      hχ_cd.contDiffAt

private lemma norm_iteratedFDeriv_coneCutoff_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ConeCutoffData E) {χ : ℝ × E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hχ_zero : ∀ q : ℝ × E, ‖q‖ < r₀ → χ q = 0) (m : ℕ)
    {C_Φ C_χ : ℝ} (hC_Φ0 : 0 ≤ C_Φ) (hC_χ0 : 0 ≤ C_χ)
    (hΦ_bd : ∀ d ≤ m, ∀ q : ℝ × E, q ≠ 0 → ‖iteratedFDeriv ℝ d Φ.fn q‖ ≤ C_Φ * ‖q‖⁻¹ ^ d)
    (hχ_bd : ∀ d ≤ m, ∀ q : ℝ × E, q ≠ 0 → ‖iteratedFDeriv ℝ d χ q‖ ≤ C_χ * ‖q‖⁻¹ ^ d) :
    ∀ d ≤ m, ∀ q : ℝ × E,
      ‖iteratedFDeriv ℝ d (fun y ↦ Φ.fn y * χ y) q‖ ≤
        2 ^ m * (C_Φ * C_χ) * (max (r₀⁻¹) 1) ^ m := by
  intro d hd q
  by_cases hq : ‖q‖ < r₀
  · have hev : (fun y ↦ Φ.fn y * χ y) =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hq] with y hy
      simp [hχ_zero y hy]
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity
  · rw [not_lt] at hq
    have hq_ne : q ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr₀ hq).ne'
    have hU : IsOpen {p : ℝ × E | p ≠ 0} := isClosed_singleton.isOpen_compl
    have hΦ_at : ContDiffAt ℝ d Φ.fn q := (Φ.cd_on.contDiffAt (hU.mem_nhds hq_ne)).of_le (by simp)
    have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      simp
    obtain ⟨U₀, hU₀_mem, hU₀_cd⟩ := hΦ_at.contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU₀, hV_open, hqV⟩ := _root_.mem_nhds_iff.mp hU₀_mem
    have hΦ_on : ContDiffOn ℝ (d : ℕ∞ω) Φ.fn V := hU₀_cd.mono hVU₀
    have hχ_on : ContDiffOn ℝ (d : ℕ∞ω) χ V := hχ_cd.contDiffOn.of_le (by simp)
    have hle := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hΦ_on hχ_on hV_open.uniqueDiffOn hqV le_rfl hB
    rw [iteratedFDerivWithin_of_isOpen d hV_open hqV] at hle
    have hr_inv : ‖q‖⁻¹ ≤ max (r₀⁻¹) 1 :=
      (inv_anti₀ hr₀ hq).trans (le_max_left _ _)
    have hpow_max (l : ℕ) (hl : l ≤ m) : ‖q‖⁻¹ ^ l ≤ (max (r₀⁻¹) 1) ^ m :=
      (pow_le_pow_left₀ (by positivity) hr_inv l).trans
        (pow_le_pow_right₀ (le_max_right _ _) hl)
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i Φ.fn V q‖ * ‖iteratedFDerivWithin ℝ (d - i) χ V q‖
        = ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i Φ.fn q‖ * ‖iteratedFDeriv ℝ (d - i) χ q‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedFDerivWithin_of_isOpen i hV_open hqV,
            iteratedFDerivWithin_of_isOpen (d - i) hV_open hqV]
      _ ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            (C_Φ * ‖q‖⁻¹ ^ i) * (C_χ * ‖q‖⁻¹ ^ (d - i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          gcongr
          exacts [hΦ_bd i (hi_le.trans hd) q hq_ne,
            hχ_bd (d - i) ((Nat.sub_le d i).trans hd) q hq_ne]
      _ ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            (C_Φ * C_χ * (max (r₀⁻¹) 1) ^ m) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hmul_eq : (d.choose i : ℝ) * (C_Φ * ‖q‖⁻¹ ^ i) * (C_χ * ‖q‖⁻¹ ^ (d - i)) =
              (d.choose i : ℝ) * (C_Φ * C_χ * ‖q‖⁻¹ ^ d) := by
            have hid : i + (d - i) = d := Nat.add_sub_of_le hi_le
            calc (d.choose i : ℝ) * (C_Φ * ‖q‖⁻¹ ^ i) * (C_χ * ‖q‖⁻¹ ^ (d - i))
                = (d.choose i : ℝ) * (C_Φ * C_χ * (‖q‖⁻¹ ^ i * ‖q‖⁻¹ ^ (d - i))) := by ring
              _ = (d.choose i : ℝ) * (C_Φ * C_χ * ‖q‖⁻¹ ^ d) := by
                  rw [← pow_add, hid]
          rw [hmul_eq]
          gcongr
          exact hpow_max d hd
      _ = 2 ^ d * (C_Φ * C_χ * (max (r₀⁻¹) 1) ^ m) := by
          rw [← Finset.sum_mul]
          push_cast [← Nat.cast_sum, Nat.sum_range_choose]
          ring
      _ ≤ 2 ^ m * (C_Φ * C_χ) * (max (r₀⁻¹) 1) ^ m := by
          have h2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hd
          calc (2 : ℝ) ^ d * (C_Φ * C_χ * (max (r₀⁻¹) 1) ^ m)
              ≤ (2 : ℝ) ^ m * (C_Φ * C_χ * (max (r₀⁻¹) 1) ^ m) := by gcongr
            _ = 2 ^ m * (C_Φ * C_χ) * (max (r₀⁻¹) 1) ^ m := by ring

/-- Existence of a smooth scale-invariant conical cutoff separating `{x = 0}` from `{t = 0}`
on `ℝ × E` without an inner product on `E`. -/
theorem exists_conical_axis_cutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ Φ : ℝ × E → ℝ,
      ContDiffOn ℝ ∞ Φ {q : ℝ × E | q ≠ 0} ∧
      (∀ q : ℝ × E, 0 ≤ Φ q ∧ Φ q ≤ 1) ∧
      (∀ (t : ℝ) (x : E), t ≠ 0 → ‖x‖ ≤ |t| / 4 → Φ (t, x) = 1) ∧
      (∀ (t : ℝ) (x : E), Φ (t, x) ≠ 0 → t ≠ 0 ∧ ‖x‖ < |t| / 2) ∧
      (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × E, q ≠ 0 →
        ‖iteratedFDeriv ℝ d Φ q‖ ≤ C * ‖q‖⁻¹ ^ d) := by
  obtain ⟨Φ⟩ := exists_coneCutoffData E
  exact ⟨Φ.fn, Φ.cd_on, Φ.bounds, Φ.eq_one, Φ.support_cone, Φ.deriv_bd⟩

private def parCk (k : ℕ) : ℝ :=
  (2 * ((k : ℝ) + 1))⁻¹

private def parTau (u : ℝ) : ℝ :=
  Real.smoothTransition (8 * u ^ 2 - 1)

private def parGamma (k : ℕ) (v : Fin k → ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * ∑ j : Fin k, v j ^ 2)

private def parabolicCutoff (k : ℕ) (r : ℝ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  parTau (r⁻¹ * p.1) * parGamma k ((parCk k * r ^ k)⁻¹ • p.2)

private lemma parCk_pos (k : ℕ) : 0 < parCk k := by
  unfold parCk
  positivity

private lemma parCk_le_half (k : ℕ) : parCk k ≤ 1 / 2 := by
  unfold parCk
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma contDiff_parTau : ContDiff ℝ ∞ parTau :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

private lemma contDiff_parGamma (k : ℕ) : ContDiff ℝ ∞ (parGamma k) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul
      (ContDiff.sum fun j _ ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).pow 2)))

private lemma contDiff_parabolicCutoff (k : ℕ) (r : ℝ) : ContDiff ℝ ∞ (parabolicCutoff k r) :=
  (contDiff_parTau.comp (contDiff_const.mul contDiff_fst)).mul
    ((contDiff_parGamma k).comp ((contDiff_const (c := (parCk k * r ^ k)⁻¹)).smul contDiff_snd))

private lemma parabolicCutoff_eq_one {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : r / 2 ≤ |t|) {a : Fin k → ℝ} (ha : ‖a‖ ≤ parCk k ^ 2 * r ^ k) :
    parabolicCutoff k r (t, a) = 1 := by
  have hτ : parTau (r⁻¹ * t) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (r⁻¹ * t) ^ 2 := by
      have habs : 1 / 2 ≤ |r⁻¹ * t| := by
        rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_eq_div, le_div_iff₀ hr]
        linarith
      nlinarith [sq_abs (r⁻¹ * t)]
    linarith
  have hγ : parGamma k ((parCk k * r ^ k)⁻¹ • a) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have hck := parCk_pos k
    have hterm : ∀ j : Fin k, ((parCk k * r ^ k)⁻¹ * a j) ^ 2 ≤ parCk k ^ 2 := fun j ↦ by
      have haj : |a j| ≤ parCk k ^ 2 * r ^ k := (norm_le_pi_norm a j).trans ha
      have hden : 0 < parCk k * r ^ k := mul_pos hck (pow_pos hr k)
      have habs : |(parCk k * r ^ k)⁻¹ * a j| ≤ parCk k := by
        rw [abs_mul, abs_inv, abs_of_pos hden, inv_mul_le_iff₀ hden]
        calc |a j| ≤ parCk k ^ 2 * r ^ k := haj
          _ = (parCk k * r ^ k) * parCk k := by ring
      rw [← sq_abs ((parCk k * r ^ k)⁻¹ * a j)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ j : Fin k, ((parCk k * r ^ k)⁻¹ * a j) ^ 2 ≤ 1 / 2 := by
      calc ∑ j : Fin k, ((parCk k * r ^ k)⁻¹ * a j) ^ 2
          ≤ ∑ _j : Fin k, parCk k ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (k : ℝ) * parCk k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / 2 := by
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
            have hck_sq : parCk k ^ 2 = (4 * ((k : ℝ) + 1) ^ 2)⁻¹ := by
              rw [parCk, inv_pow]; ring
            rw [hck_sq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            nlinarith
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  simp only [parabolicCutoff, hτ, hγ, mul_one]

private lemma parabolicCutoff_eq_zero_of_norm_gt (k : ℕ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) {a : Fin k → ℝ} (ha : parCk k * r ^ k < ‖a‖) :
    parabolicCutoff k r (t, a) = 0 := by
  have hγ : parGamma k ((parCk k * r ^ k)⁻¹ • a) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    obtain ⟨j, hj⟩ : ∃ j : Fin k, 1 < |(parCk k * r ^ k)⁻¹ * a j| := by
      by_contra! hle
      have hden : 0 < parCk k * r ^ k := mul_pos (parCk_pos k) (pow_pos hr k)
      have hnorm : ‖a‖ ≤ parCk k * r ^ k :=
        (pi_norm_le_iff_of_nonneg hden.le).mpr fun j ↦ by
          have h1 : |(parCk k * r ^ k)⁻¹ * a j| ≤ 1 := hle j
          rwa [abs_mul, abs_inv, abs_of_pos hden, inv_mul_le_one₀ hden] at h1
      linarith
    have hj_sq : 1 ≤ ((parCk k * r ^ k)⁻¹ * a j) ^ 2 := by
      nlinarith [sq_abs ((parCk k * r ^ k)⁻¹ * a j)]
    have hsum : 1 ≤ ∑ i : Fin k, ((parCk k * r ^ k)⁻¹ * a i) ^ 2 :=
      hj_sq.trans (Finset.single_le_sum (f := fun i : Fin k ↦ ((parCk k * r ^ k)⁻¹ * a i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  simp only [parabolicCutoff, hγ, mul_zero]

private lemma parabolicCutoff_norm_a_le {k : ℕ} {r : ℝ} (hr0 : 0 < r) {t : ℝ} {a : Fin k → ℝ}
    (hpa : parabolicCutoff k r (t, a) ≠ 0) : ‖a‖ ≤ parCk k * r ^ k := by
  have hγ_ne : parGamma k ((parCk k * r ^ k)⁻¹ • a) ≠ 0 := fun h0 ↦ by
    apply hpa
    simp only [parabolicCutoff, h0, mul_zero]
  have hsum_lt : ∑ j : Fin k, ((parCk k * r ^ k)⁻¹ * a j) ^ 2 < 1 := by
    by_contra! hge
    exact hγ_ne (Real.smoothTransition.zero_of_nonpos (by
      simp only [Pi.smul_apply, smul_eq_mul]; linarith))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (parCk_pos k).le (pow_nonneg hr0.le k))).mpr
    fun j ↦ ?_
  have hsingle : ((parCk k * r ^ k)⁻¹ * a j) ^ 2 ≤
      ∑ i : Fin k, ((parCk k * r ^ k)⁻¹ * a i) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin k ↦ ((parCk k * r ^ k)⁻¹ * a i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsq_le : ((parCk k * r ^ k)⁻¹ * a j) ^ 2 ≤ 1 := hsingle.trans hsum_lt.le
  have habs_le : |(parCk k * r ^ k)⁻¹ * a j| ≤ 1 := by
    nlinarith [sq_abs ((parCk k * r ^ k)⁻¹ * a j)]
  have hden : 0 < parCk k * r ^ k := mul_pos (parCk_pos k) (pow_pos hr0 k)
  rw [abs_mul, abs_inv, abs_of_pos hden, inv_mul_le_one₀ hden] at habs_le
  exact habs_le

private lemma sq_weierstrassPolyReal_ge_of_parabolicCutoff {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {t : ℝ} (ht : r ≤ |t|) {a : Fin k → ℝ}
    (hpa : parabolicCutoff k r (t, a) ≠ 0) :
    (1 / 4 : ℝ) * r ^ (2 * k) ≤ (weierstrassPolyReal k t a) ^ 2 := by
  have ha_le : ∀ j : Fin k, |a j| ≤ parCk k * r ^ k := fun j ↦ by
    have := (norm_le_pi_norm a j).trans (parabolicCutoff_norm_a_le hr0 hpa)
    simpa [Real.norm_eq_abs] using this
  have hterm_le : ∀ j : Fin k, |a j * t ^ (j : ℕ)| ≤ parCk k * |t| ^ k := fun j ↦ by
    have hrk : r ^ k ≤ |t| ^ (k - (j : ℕ)) := by
      have hsplit : r ^ k = r ^ (k - (j : ℕ)) * r ^ (j : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
      rw [hsplit]
      calc r ^ (k - (j : ℕ)) * r ^ (j : ℕ)
          ≤ r ^ (k - (j : ℕ)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1) (by positivity)
        _ = r ^ (k - (j : ℕ)) := mul_one _
        _ ≤ |t| ^ (k - (j : ℕ)) := pow_le_pow_left₀ hr0.le ht _
    calc |a j * t ^ (j : ℕ)| = |a j| * |t| ^ (j : ℕ) := by rw [abs_mul, abs_pow]
      _ ≤ (parCk k * r ^ k) * |t| ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right (ha_le j) (by positivity)
      _ ≤ (parCk k * |t| ^ (k - (j : ℕ))) * |t| ^ (j : ℕ) := by
          gcongr; exact (parCk_pos k).le
      _ = parCk k * (|t| ^ (k - (j : ℕ)) * |t| ^ (j : ℕ)) := by ring
      _ = parCk k * |t| ^ k := by rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  have hsum_tail : |∑ j : Fin k, a j * t ^ (j : ℕ)| ≤ (1 / 2 : ℝ) * |t| ^ k := by
    calc |∑ j : Fin k, a j * t ^ (j : ℕ)|
        ≤ ∑ j : Fin k, |a j * t ^ (j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, parCk k * |t| ^ k := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ((k : ℝ) * parCk k) * |t| ^ k := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (1 / 2 : ℝ) * |t| ^ k := by
          gcongr
          unfold parCk
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
  have hpoly_abs : (1 / 2 : ℝ) * r ^ k ≤ |weierstrassPolyReal k t a| := by
    rw [weierstrassPolyReal_apply]
    have htri : |t| ^ k - |∑ j : Fin k, a j * t ^ (j : ℕ)| ≤
        |t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ)| := by
      simpa [sub_neg_eq_add, abs_pow] using
        abs_sub_abs_le_abs_sub (t ^ k) (-(∑ j : Fin k, a j * t ^ (j : ℕ)))
    have htk : (1 / 2 : ℝ) * |t| ^ k ≤ |t| ^ k - |∑ j : Fin k, a j * t ^ (j : ℕ)| := by
      linarith
    have hrk : (1 / 2 : ℝ) * r ^ k ≤ (1 / 2 : ℝ) * |t| ^ k := by gcongr
    linarith
  have hpow2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hpow2]
  nlinarith [sq_abs (weierstrassPolyReal k t a), pow_nonneg hr0.le k]

private lemma exists_parabolicCutoff_bound (k m : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ d ≤ m, ∀ p : ℝ × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ d (parabolicCutoff k r) p‖ ≤ C * (r⁻¹) ^ ((k + 1) * m) := by
  have hτ_bd : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ d ≤ n, ∀ u : ℝ,
      ‖iteratedFDeriv ℝ d parTau u‖ ≤ C := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, zero_le_one, fun d hd u ↦ ?_⟩
      rw [Nat.le_zero.mp hd, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      dsimp [parTau]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    | succ n ih =>
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih
      have hτ_cd : ContDiff ℝ (n + 1 : ℕ) parTau := contDiff_parTau.of_le (by simp)
      obtain ⟨C₂, hC₂⟩ :=
        hτ_cd.exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm
          (g := fun _ : ℝ ↦ (1 : ℝ)) (R := 1) (C := 0)
          (fun u hu ↦ Real.smoothTransition.one_of_one_le (by
            rw [Real.norm_eq_abs] at hu
            nlinarith [sq_abs u]))
          (fun u _ ↦ by
            simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) (1 : ℝ)])
      refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun d hd u ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hd with hd | rfl
      · exact (hC₁ d (by omega) u).trans (le_max_left _ _)
      · exact (hC₂ u).trans (le_max_right _ _)
  have hγ_supp : HasCompactSupport (parGamma k) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin k → ℝ) 1)
      fun v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hnorm
    obtain ⟨j, hj⟩ : ∃ j : Fin k, 1 < |v j| := by
      by_contra! hle
      exact absurd ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hle) (not_le.mpr hnorm)
    have hj_sq : 1 ≤ v j ^ 2 := by nlinarith [sq_abs (v j)]
    have hsum : 1 ≤ ∑ i : Fin k, v i ^ 2 :=
      hj_sq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
    exact hv (Real.smoothTransition.zero_of_nonpos (by linarith))
  obtain ⟨C_τ, hC_τ0, hC_τ⟩ := hτ_bd m
  obtain ⟨C_γ, hC_γ0, hC_γ⟩ := hγ_supp.exists_bound_iteratedFDeriv_of_contDiff
    ((contDiff_parGamma k).of_le (by simp) : ContDiff ℝ (m : ℕ∞ω) (parGamma k))
  let B_mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hB_mul : ‖B_mul‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    simp [B_mul]
  let proj₁ : ℝ × (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)
  let proj₂ : ℝ × (Fin k → ℝ) →L[ℝ] Fin k → ℝ := ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)
  have hp1 : ‖proj₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [proj₁, one_mul] using norm_fst_le p
  have hp2 : ‖proj₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [proj₂, one_mul] using norm_snd_le p
  let C_total : ℝ := 2 ^ m * ((parCk k)⁻¹ ^ m * (C_τ * C_γ))
  refine ⟨C_total, by dsimp [C_total, parCk]; positivity, fun {r} hr0 hr1 d hd p ↦ ?_⟩
  have hck_inv : 1 ≤ (parCk k)⁻¹ := by unfold parCk; rw [inv_inv]; linarith
  have hrk_inv : 1 ≤ (r ^ k)⁻¹ := (one_le_inv₀ (pow_pos hr0 k)).mpr (pow_le_one₀ hr0.le hr1)
  have hscale_a : 1 ≤ (parCk k * r ^ k)⁻¹ := by
    rw [mul_inv]; exact one_le_mul_of_one_le_of_one_le hck_inv hrk_inv
  have h_tau_comp : ContDiff ℝ (m : ℕ∞ω) (fun q : ℝ × (Fin k → ℝ) ↦ parTau (r⁻¹ * proj₁ q)) :=
    (contDiff_parTau.of_le (by simp)).comp (contDiff_const.mul proj₁.contDiff)
  have h_gam_comp : ContDiff ℝ (m : ℕ∞ω)
      (fun q : ℝ × (Fin k → ℝ) ↦ parGamma k ((parCk k * r ^ k)⁻¹ • proj₂ q)) :=
    ((contDiff_parGamma k).of_le (by simp)).comp
      ((contDiff_const (c := (parCk k * r ^ k)⁻¹)).smul proj₂.contDiff)
  have h_tau_bd : ∀ i ≤ m, ∀ q : ℝ × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ i (fun q' : ℝ × (Fin k → ℝ) ↦ parTau (r⁻¹ * proj₁ q')) q‖ ≤
        r⁻¹ ^ m * C_τ := fun i hi q ↦ by
    have hsm : ContDiff ℝ (m : ℕ∞ω) (fun u : ℝ ↦ parTau (r⁻¹ • u)) :=
      (contDiff_parTau.of_le (by simp)).comp ((contDiff_const (c := r⁻¹)).smul contDiff_id)
    refine (norm_iteratedFDeriv_comp_proj_le proj₁ hp1 hsm hi q).trans ?_
    have hle := (contDiff_parTau.of_le (by simp)).norm_iteratedFDeriv_comp_const_smul_le hC_τ
      (c := r⁻¹) (by rw [Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
                     exact (one_le_inv₀ hr0).mpr hr1) hi (proj₁ q)
    rwa [Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)] at hle
  have h_gam_bd : ∀ i ≤ m, ∀ q : ℝ × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ i
        (fun q' : ℝ × (Fin k → ℝ) ↦ parGamma k ((parCk k * r ^ k)⁻¹ • proj₂ q')) q‖ ≤
        (parCk k * r ^ k)⁻¹ ^ m * C_γ := fun i hi q ↦ by
    have hsm : ContDiff ℝ (m : ℕ∞ω) (fun v : Fin k → ℝ ↦ parGamma k ((parCk k * r ^ k)⁻¹ • v)) :=
      ((contDiff_parGamma k).of_le (by simp)).comp
        ((contDiff_const (c := (parCk k * r ^ k)⁻¹)).smul contDiff_id)
    refine (norm_iteratedFDeriv_comp_proj_le proj₂ hp2 hsm hi q).trans ?_
    have hle := ((contDiff_parGamma k).of_le (by simp)).norm_iteratedFDeriv_comp_const_smul_le hC_γ
      (c := (parCk k * r ^ k)⁻¹)
      (by rw [Real.norm_of_nonneg (by positivity)]; exact hscale_a) hi (proj₂ q)
    rwa [Real.norm_of_nonneg (by positivity)] at hle
  have hprod := B_mul.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB_mul
    (h_tau_comp.of_le (by simp)) (h_gam_comp.of_le (by simp)) h_tau_bd h_gam_bd hd p
  have hr_pow : r⁻¹ ^ m * (parCk k * r ^ k)⁻¹ ^ m = (parCk k)⁻¹ ^ m * (r⁻¹) ^ ((k + 1) * m) := by
    rw [mul_inv, mul_pow, ← inv_pow r k, ← pow_mul]
    calc r⁻¹ ^ m * ((parCk k)⁻¹ ^ m * r⁻¹ ^ (k * m))
        = (parCk k)⁻¹ ^ m * (r⁻¹ ^ m * r⁻¹ ^ (k * m)) := by ring
      _ = (parCk k)⁻¹ ^ m * r⁻¹ ^ (m + k * m) := by rw [← pow_add]
      _ = (parCk k)⁻¹ ^ m * r⁻¹ ^ ((k + 1) * m) := by congr 2; ring
  have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hd
  refine hprod.trans ?_
  calc (2 : ℝ) ^ d * (r⁻¹ ^ m * C_τ * ((parCk k * r ^ k)⁻¹ ^ m * C_γ))
      = (2 : ℝ) ^ d * ((r⁻¹ ^ m * (parCk k * r ^ k)⁻¹ ^ m) * (C_τ * C_γ)) := by ring
    _ = (2 : ℝ) ^ d * ((parCk k)⁻¹ ^ m * (r⁻¹) ^ ((k + 1) * m) * (C_τ * C_γ)) := by
        rw [hr_pow]
    _ ≤ (2 : ℝ) ^ m * ((parCk k)⁻¹ ^ m * (r⁻¹) ^ ((k + 1) * m) * (C_τ * C_γ)) := by
        gcongr
    _ = C_total * (r⁻¹) ^ ((k + 1) * m) := by
        dsimp only [C_total]
        ring

/-! ### 4. Single-Shell Quantitative Flat Division -/

/-- **Single-shell quantitative flat Weierstrass division.**
For any finite-dimensional real normed space `E`, degree `k ≥ 1`, and target regularity `m : ℕ`,
there exist derivative orders `M_of` and `N_of` (`m ≤ M_of < N_of`) depending only on `(E, k, m)`
such that for any shell derivative bound `C_χ ≥ 0`, there is a constant `K_const ≥ 0` giving
`C^m` division on any dyadic shell `χ` (`ρ_hi / 8 ≤ ‖q‖ ≤ ρ_hi`, `0 < ρ_hi ≤ 1 / 4`) with
norm gain `ρ_hi` and vanishing on a neighborhood of `0`. -/
theorem exists_flat_shell_division {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k m : ℕ} (hk : 1 ≤ k) :
    ∃ M_of N_of : ℕ, m ≤ M_of ∧ M_of < N_of ∧
      ∀ {C_χ : ℝ}, 0 ≤ C_χ →
      ∃ K_const : ℝ, 0 ≤ K_const ∧
        ∀ {ρ_hi : ℝ}, 0 < ρ_hi → ρ_hi ≤ 1 / 4 →
        ∀ (χ : ℝ × E → ℝ), ContDiff ℝ ∞ χ →
          (∀ q : ℝ × E, χ q ≠ 0 → ρ_hi / 8 ≤ ‖q‖ ∧ ‖q‖ ≤ ρ_hi) →
          (∀ d ≤ M_of, ∀ q : ℝ × E, q ≠ 0 → ‖iteratedFDeriv ℝ d χ q‖ ≤ C_χ * ‖q‖⁻¹ ^ d) →
        ∀ (f_cut : ℝ × E → ℝ) (A_f : ℝ), ContDiff ℝ (N_of : ℕ∞ω) f_cut →
          (∀ i < N_of, iteratedFDeriv ℝ i f_cut 0 = 0) →
          (∀ q ∈ Metric.ball (0 : ℝ × E) 1, ‖iteratedFDeriv ℝ N_of f_cut q‖ ≤ A_f) →
          0 ≤ A_f →
          ∃ (Q : ℝ × E × (Fin k → ℝ) → ℝ) (R_rem : Fin k → E × (Fin k → ℝ) → ℝ),
            ContDiff ℝ (m : ℕ∞ω) Q ∧ (∀ l : Fin k, ContDiff ℝ (m : ℕ∞ω) (R_rem l)) ∧
            (∀ d ≤ m, ∀ y : ℝ × E × (Fin k → ℝ),
              ‖iteratedFDeriv ℝ d Q y‖ ≤ K_const * A_f * ρ_hi) ∧
            (∀ l : Fin k, ∀ d ≤ m, ∀ z : E × (Fin k → ℝ),
              ‖iteratedFDeriv ℝ d (R_rem l) z‖ ≤ K_const * A_f * ρ_hi) ∧
            (∀ (t : ℝ) (x : E) (a : Fin k → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
              χ (t, x) * f_cut (t, x) = weierstrassPolyReal k t a * Q (t, x, a) +
                ∑ l : Fin k, R_rem l (x, a) * t ^ (l : ℕ)) ∧
            (∃ ε > 0, (∀ y ∈ Metric.ball (0 : ℝ × E × (Fin k → ℝ)) ε, Q y = 0) ∧
              (∀ l : Fin k, ∀ z ∈ Metric.ball (0 : E × (Fin k → ℝ)) ε, R_rem l z = 0)) := by
  obtain ⟨M₁, B₁, hB₁0, hdiv₁⟩ := exists_finiteReg_fourier_division (E := E) k m 1
  obtain ⟨M₂, B₂, hB₂0, hdiv₂⟩ :=
    exists_finiteReg_fourier_division (E := E × (Fin k → ℝ)) k m 1
  obtain ⟨Φ⟩ := exists_coneCutoffData E
  let M_of : ℕ := max m (max M₁ M₂)
  let E_exp : ℕ := (3 * k + 2) * (M_of + 1)
  let N_of : ℕ := M_of + E_exp + 1
  have hm_le : m ≤ M_of := le_max_left _ _
  have hM₁_le : M₁ ≤ M_of := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂_le : M₂ ≤ M_of := (le_max_right _ _).trans (le_max_right _ _)
  have hE_sum₁ : M_of + (k + 1) * M_of + k * (m + 1) ≤ E_exp := by
    have hkm : k * (m + 1) ≤ k * (M_of + 1) := Nat.mul_le_mul_left k (Nat.succ_le_succ hm_le)
    have hE_mul : M_of + (k + 1) * M_of + k * (M_of + 1) ≤ (3 * k + 2) * (M_of + 1) := by
      calc M_of + (k + 1) * M_of + k * (M_of + 1)
          ≤ (M_of + 1) + (k + 1) * (M_of + 1) + k * (M_of + 1) := by
            gcongr <;> omega
        _ = (2 * k + 2) * (M_of + 1) := by ring
        _ ≤ (3 * k + 2) * (M_of + 1) := by gcongr; omega
    dsimp only [E_exp]
    omega
  have hE_sum₂ : (k + 2) * M_of ≤ E_exp := by
    calc (k + 2) * M_of ≤ (k + 2) * (M_of + 1) := by gcongr; omega
      _ ≤ (3 * k + 2) * (M_of + 1) := by gcongr; omega
  obtain ⟨C_inv, hC_inv0, hC_inv⟩ := exists_flatSafeInv_bound m
  obtain ⟨C_α, hC_α0, hC_α⟩ := exists_parabolicCutoff_bound k M_of hk
  let P_fn : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ weierstrassPolyReal k p.1 p.2
  have hP_cd : ContDiff ℝ ∞ P_fn := by
    have hP_eq : P_fn = fun p : ℝ × (Fin k → ℝ) ↦
        p.1 ^ k + ∑ j : Fin k, p.2 j * p.1 ^ (j : ℕ) := by
      ext p; simp [P_fn]
    rw [hP_eq]
    exact (contDiff_fst.pow k).add (ContDiff.sum fun l _ ↦
      ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) l).comp contDiff_snd).mul
        (contDiff_fst.pow (l : ℕ)))
  have hP_cd_m : ContDiff ℝ (m : ℕ∞ω) P_fn := hP_cd.of_le (by simp)
  obtain ⟨C_P, hC_P0, hC_P⟩ :=
    hP_cd_m.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
      isOpen_univ ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : Fin k → ℝ) 1))
      (Set.subset_univ _)
  let D_P : ℝ := max C_P 1
  have hD_P1 : 1 ≤ D_P := le_max_right _ _
  have hΦ_mono : ∃ C_Φ : ℝ, 0 ≤ C_Φ ∧ ∀ d ≤ M_of, ∀ q : ℝ × E, q ≠ 0 →
      ‖iteratedFDeriv ℝ d Φ.fn q‖ ≤ C_Φ * ‖q‖⁻¹ ^ d := by
    clear hdiv₁ hdiv₂ hC_inv hC_α hC_P
    induction M_of with
    | zero =>
      obtain ⟨C, hC0, hC⟩ := Φ.deriv_bd 0
      exact ⟨C, hC0, fun d hd q hq ↦ (Nat.le_zero.mp hd) ▸ hC q hq⟩
    | succ n ih =>
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih
      obtain ⟨C₂, hC₂0, hC₂⟩ := Φ.deriv_bd (n + 1)
      refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun d hd q hq ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hd with hd | rfl
      · exact (hC₁ d (by omega) q hq).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (hC₂ q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨C_Φ, hC_Φ0, hΦ_bd⟩ := hΦ_mono
  refine ⟨M_of, N_of, hm_le, by dsimp [N_of]; omega, fun {C_χ} hC_χ0 ↦ ?_⟩
  let C_Φχ : ℝ := 2 ^ M_of * (C_Φ * C_χ) * 8 ^ M_of
  let C_1χ : ℝ := (C_χ + C_Φχ) * 8 ^ M_of
  let K₁ : ℝ := 2 ^ M_of * C_1χ
  let K₂ : ℝ := 2 ^ M_of * C_Φχ
  let C_invP : ℝ := (m.factorial : ℝ) * C_inv * (2 * 8 ^ k) ^ (m + 1) * D_P ^ m
  let C_α8 : ℝ := (C_α + 1) * 8 ^ ((k + 1) * M_of)
  let K_2a : ℝ := 2 ^ m * (C_invP * (2 ^ m * (C_α8 * K₂)))
  let K_2b_g : ℝ := 2 ^ M_of * (C_α8 * K₂)
  let K_const : ℝ := B₁ * K₁ + K_2a + B₂ * K_2b_g
  refine ⟨K_const, by positivity, fun {ρ_hi} hρ_pos hρ_le χ hχ_cd hχ_supp hχ_bd f_cut A_f
      hf_cd hf_jet hf_bd hA_f0 ↦ ?_⟩
  let r : ℝ := ρ_hi / 8
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
  have hρ_le1 : ρ_hi ≤ 1 := by linarith
  have hr_inv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le1
  have hρ_inv1 : 1 ≤ ρ_hi⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le1
  have hr_inv_eq : r⁻¹ = 8 * ρ_hi⁻¹ := by dsimp [r]; field_simp
  have hmax_r : max (r⁻¹) 1 = 8 * ρ_hi⁻¹ := by rw [max_eq_left hr_inv1, hr_inv_eq]
  have hf_tay : ∀ d ≤ M_of, ∀ q ∈ Metric.closedBall (0 : ℝ × E) ρ_hi,
      ‖iteratedFDeriv ℝ d f_cut q‖ ≤ A_f * ρ_hi ^ (E_exp + 1) := by
    intro d hd q hq
    have hq_ball : q ∈ Metric.ball (0 : ℝ × E) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      linarith
    have hf_on : ContDiffOn ℝ ((M_of + E_exp + 1 : ℕ) : ℕ∞ω) f_cut (Metric.ball (0 : ℝ × E) 1) :=
      hf_cd.contDiffOn
    have hle := ContDiffOn.norm_iteratedFDeriv_le_of_zeroJet (k := M_of + E_exp) zero_lt_one
      hf_on (fun y hy ↦ hf_bd y hy) (fun i hi ↦ hf_jet i (by dsimp [N_of]; omega))
      d (hd.trans (Nat.le_add_right _ _)) q hq_ball
    refine hle.trans ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    have hexp : E_exp + 1 ≤ M_of + E_exp + 1 - d := by omega
    calc A_f * ‖q‖ ^ (M_of + E_exp + 1 - d)
        ≤ A_f * ρ_hi ^ (M_of + E_exp + 1 - d) := by gcongr
      _ ≤ A_f * ρ_hi ^ (E_exp + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ_pos.le hρ_le1 hexp) hA_f0
  have hχ_zero_lt : ∀ q : ℝ × E, ‖q‖ < r → χ q = 0 := fun q hq ↦ by
    by_contra hne
    have hs := (hχ_supp q hne).1
    dsimp [r] at hq; linarith
  have hχ_zero_gt : ∀ q : ℝ × E, ρ_hi < ‖q‖ → χ q = 0 := fun q hq ↦ by
    by_contra hne
    have hs := (hχ_supp q hne).2
    linarith
  let χ₁ : ℝ × E → ℝ := fun q ↦ Φ.fn q * χ q
  let χ₂ : ℝ × E → ℝ := fun q ↦ χ q - χ₁ q
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := coneCutoff_mul_smooth Φ hχ_cd hr_pos hχ_zero_lt
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ := hχ_cd.sub hχ₁_cd
  have hχ₁_bd : ∀ d ≤ M_of, ∀ q : ℝ × E,
      ‖iteratedFDeriv ℝ d χ₁ q‖ ≤ C_Φχ * ρ_hi⁻¹ ^ M_of := fun d hd q ↦ by
    have hraw := norm_iteratedFDeriv_coneCutoff_mul_le Φ hχ_cd hr_pos hχ_zero_lt M_of
      hC_Φ0 hC_χ0 hΦ_bd hχ_bd d hd q
    rwa [hmax_r, mul_pow, ← mul_assoc] at hraw
  have hχ_all_bd : ∀ d ≤ M_of, ∀ q : ℝ × E,
      ‖iteratedFDeriv ℝ d χ q‖ ≤ C_χ * 8 ^ M_of * ρ_hi⁻¹ ^ M_of := fun d hd q ↦ by
    by_cases hlt : ‖q‖ < r
    · have hev : χ =ᶠ[𝓝 q] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        exact hχ_zero_lt y hy
      rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
    · rw [not_lt] at hlt
      have hq_ne : q ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr_pos hlt).ne'
      have hq_inv : ‖q‖⁻¹ ≤ 8 * ρ_hi⁻¹ := by
        rw [← hr_inv_eq]
        exact inv_anti₀ hr_pos hlt
      have hpow : ‖q‖⁻¹ ^ d ≤ (8 * ρ_hi⁻¹) ^ M_of :=
        (pow_le_pow_left₀ (by positivity) hq_inv d).trans
          (pow_le_pow_right₀ (by rw [← hr_inv_eq]; exact hr_inv1) hd)
      refine (hχ_bd d hd q hq_ne).trans ?_
      calc C_χ * ‖q‖⁻¹ ^ d ≤ C_χ * (8 * ρ_hi⁻¹) ^ M_of := by gcongr
        _ = C_χ * 8 ^ M_of * ρ_hi⁻¹ ^ M_of := by rw [mul_pow]; ring
  have hχ₂_bd : ∀ d ≤ M_of, ∀ q : ℝ × E,
      ‖iteratedFDeriv ℝ d χ₂ q‖ ≤ C_1χ * ρ_hi⁻¹ ^ M_of := fun d hd q ↦ by
    have hsub : iteratedFDeriv ℝ d χ₂ q = iteratedFDeriv ℝ d χ q - iteratedFDeriv ℝ d χ₁ q := by
      have heq := iteratedFDeriv_sub (𝕜 := ℝ) (i := d)
        (hχ_cd.of_le (by simp)) (hχ₁_cd.of_le (by simp))
      exact congrFun heq q
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ d χ q‖ + ‖iteratedFDeriv ℝ d χ₁ q‖
        ≤ C_χ * 8 ^ M_of * ρ_hi⁻¹ ^ M_of + C_Φχ * ρ_hi⁻¹ ^ M_of :=
          add_le_add (hχ_all_bd d hd q) (hχ₁_bd d hd q)
      _ ≤ C_χ * 8 ^ M_of * ρ_hi⁻¹ ^ M_of + C_Φχ * 8 ^ M_of * ρ_hi⁻¹ ^ M_of := by
          have h1 : C_Φχ * ρ_hi⁻¹ ^ M_of = C_Φχ * (1 : ℝ) * ρ_hi⁻¹ ^ M_of := by ring
          rw [h1]; gcongr; exact one_le_pow₀ (by norm_num)
      _ = C_1χ * ρ_hi⁻¹ ^ M_of := by dsimp [C_1χ]; ring
  have hf_cd_M : ContDiff ℝ (M_of : ℕ∞ω) f_cut :=
    hf_cd.of_le (by exact_mod_cast (by omega : M_of ≤ N_of))
  let g₁ : ℝ × E → ℝ := fun q ↦ χ₁ q * f_cut q
  let g₂ : ℝ × E → ℝ := fun q ↦ χ₂ q * f_cut q
  have hg₁_cd : ContDiff ℝ (M_of : ℕ∞ω) g₁ := (hχ₁_cd.of_le (by simp)).mul hf_cd_M
  have hg₂_cd : ContDiff ℝ (M_of : ℕ∞ω) g₂ := (hχ₂_cd.of_le (by simp)).mul hf_cd_M
  have hχ₁_out : ∀ q ∉ Metric.closedBall (0 : ℝ × E) ρ_hi, χ₁ q = 0 := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    simp [χ₁, hχ_zero_gt q hq]
  have hχ₂_out : ∀ q ∉ Metric.closedBall (0 : ℝ × E) ρ_hi, χ₂ q = 0 := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    simp [χ₂, χ₁, hχ_zero_gt q hq]
  have hg₁_bd : ∀ i ≤ M_of, ∀ q : ℝ × E,
      ‖iteratedFDeriv ℝ i g₁ q‖ ≤ K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of) := by
    intro i hi q
    have hmul := norm_iteratedFDeriv_mul_le_of_closed (hχ₁_cd.of_le (by simp)) hf_cd_M
      Metric.isClosed_closedBall (fun y hy ↦ by rw [hχ₁_out y hy, zero_mul])
      (by positivity) (by positivity) (fun j hj y _ ↦ hχ₁_bd j hj y) hf_tay i hi q
    refine hmul.trans_eq ?_
    have hexp_eq : ρ_hi⁻¹ ^ M_of * ρ_hi ^ (E_exp + 1) = ρ_hi ^ (E_exp + 1 - M_of) := by
      have hadd : E_exp + 1 = M_of + (E_exp + 1 - M_of) := by omega
      conv_lhs => rhs; rw [hadd, pow_add]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero M_of hρ_pos.ne'), one_mul]
    calc 2 ^ M_of * (C_Φχ * ρ_hi⁻¹ ^ M_of * (A_f * ρ_hi ^ (E_exp + 1)))
        = K₂ * A_f * (ρ_hi⁻¹ ^ M_of * ρ_hi ^ (E_exp + 1)) := by dsimp [K₂]; ring
      _ = K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of) := by rw [hexp_eq]
  have hg₂_bd : ∀ i ≤ M_of, ∀ q : ℝ × E,
      ‖iteratedFDeriv ℝ i g₂ q‖ ≤ K₁ * A_f * ρ_hi := by
    intro i hi q
    have hmul := norm_iteratedFDeriv_mul_le_of_closed (hχ₂_cd.of_le (by simp)) hf_cd_M
      Metric.isClosed_closedBall (fun y hy ↦ by rw [hχ₂_out y hy, zero_mul])
      (by positivity) (by positivity) (fun j hj y _ ↦ hχ₂_bd j hj y) hf_tay i hi q
    have hexp_eq : ρ_hi⁻¹ ^ M_of * ρ_hi ^ (E_exp + 1) = ρ_hi ^ (E_exp + 1 - M_of) := by
      have hadd : E_exp + 1 = M_of + (E_exp + 1 - M_of) := by omega
      conv_lhs => rhs; rw [hadd, pow_add]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero M_of hρ_pos.ne'), one_mul]
    have hpow_le : ρ_hi ^ (E_exp + 1 - M_of) ≤ ρ_hi := by
      simpa only [pow_one] using pow_le_pow_of_le_one hρ_pos.le hρ_le1
        (show 1 ≤ E_exp + 1 - M_of by omega)
    calc ‖iteratedFDeriv ℝ i g₂ q‖
        ≤ 2 ^ M_of * (C_1χ * ρ_hi⁻¹ ^ M_of * (A_f * ρ_hi ^ (E_exp + 1))) := hmul
      _ = K₁ * A_f * (ρ_hi⁻¹ ^ M_of * ρ_hi ^ (E_exp + 1)) := by dsimp [K₁]; ring
      _ = K₁ * A_f * ρ_hi ^ (E_exp + 1 - M_of) := by rw [hexp_eq]
      _ ≤ K₁ * A_f * ρ_hi := by gcongr
  have hg₁_t : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → g₁ (t, x) = 0 := fun t x ht ↦ by
    have hgt : ρ_hi < ‖(t, x)‖ := lt_of_le_of_lt (by linarith) (ht.trans_le (norm_fst_le (t, x)))
    simp [g₁, χ₁, hχ_zero_gt (t, x) hgt]
  have hg₂_t : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → g₂ (t, x) = 0 := fun t x ht ↦ by
    have hgt : ρ_hi < ‖(t, x)‖ := lt_of_le_of_lt (by linarith) (ht.trans_le (norm_fst_le (t, x)))
    simp [g₂, χ₂, χ₁, hχ_zero_gt (t, x) hgt]
  -- Piece 1: `g₂` via `hdiv₁`, vanishing for `‖x‖ < r / 4`
  obtain ⟨Q₂, R₂, hQ₂_cd, hR₂_cd, hQ₂_bd, hR₂_bd, hdiv_g₂, hzero_g₂, _⟩ :=
    hdiv₁ g₂ (K₁ * A_f * ρ_hi) (hg₂_cd.of_le (by exact_mod_cast hM₁_le)) hg₂_t
      fun i hi y ↦ hg₂_bd i (hi.trans hM₁_le) y
  have hzero_x_g₂ : ∀ x : E, ‖x‖ < r / 4 → ∀ t : ℝ, g₂ (t, x) = 0 := fun x hx t ↦ by
    by_cases hχ0 : χ (t, x) = 0
    · simp [g₂, χ₂, χ₁, hχ0]
    · have hnorm_ge : r ≤ ‖(t, x)‖ := (hχ_supp (t, x) hχ0).1
      have ht_ge : r ≤ |t| := by
        rw [Prod.norm_def, Real.norm_eq_abs] at hnorm_ge
        rcases le_max_iff.mp hnorm_ge with h1 | h2
        · exact h1
        · exact absurd h2 (not_le.mpr (by linarith))
      have ht_ne : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le hr_pos ht_ge)
      have hΦ1 : Φ.fn (t, x) = 1 := Φ.eq_one t x ht_ne (by linarith)
      simp [g₂, χ₂, χ₁, hΦ1]
  -- Piece 2a: explicit near-axis quotient `u` via `flatSafeInv`
  let η : ℝ := (1 / 4 : ℝ) * r ^ (2 * k)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    have hrk_le : r ^ (2 * k) ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
    dsimp [η]; linarith
  have hsqrt_η : (Real.sqrt η)⁻¹ = 2 * 8 ^ k * ρ_hi⁻¹ ^ k := by
    have hη_sq : η = ((1 / 2 : ℝ) * r ^ k) ^ 2 := by
      have hk2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      dsimp [η]; rw [hk2]; ring
    rw [hη_sq, Real.sqrt_sq (by positivity), mul_inv, ← inv_pow r k, hr_inv_eq, mul_pow]
    norm_num; ring
  let h_inv : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ flatSafeInv η (P_fn (y.1, y.2.2))
  let h_pg : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ parabolicCutoff k r (y.1, y.2.2) * g₁ (y.1, y.2.1)
  let u : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ h_inv y * h_pg y
  let proj_ta : ℝ × E × (Fin k → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin k → ℝ)))
      ((ContinuousLinearMap.snd ℝ E (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ))))
  let proj_tx : ℝ × E × (Fin k → ℝ) →L[ℝ] ℝ × E :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin k → ℝ)))
      ((ContinuousLinearMap.fst ℝ E (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ))))
  have hproj_ta_norm : ‖proj_ta‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    have h1 : |y.1| ≤ ‖y‖ := (Real.norm_eq_abs y.1) ▸ norm_fst_le y
    have h2 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
    simpa [proj_ta, Prod.norm_def, Real.norm_eq_abs, one_mul] using max_le h1 h2
  have hproj_tx_norm : ‖proj_tx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    have h1 : |y.1| ≤ ‖y‖ := (Real.norm_eq_abs y.1) ▸ norm_fst_le y
    have h2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
    simpa [proj_tx, Prod.norm_def, Real.norm_eq_abs, one_mul] using max_le h1 h2
  have hh_inv_cd : ContDiff ℝ ∞ h_inv :=
    (contDiff_flatSafeInv hη_pos).comp (hP_cd.comp proj_ta.contDiff)
  have hh_pg_cd : ContDiff ℝ (m : ℕ∞ω) h_pg :=
    ((contDiff_parabolicCutoff k r).of_le (by simp)).comp proj_ta.contDiff |>.mul
      ((hg₁_cd.of_le (by exact_mod_cast hm_le)).comp proj_tx.contDiff)
  have hu_cd : ContDiff ℝ (m : ℕ∞ω) u := (hh_inv_cd.of_le (by simp)).mul hh_pg_cd
  let K_u : Set (ℝ × E × (Fin k → ℝ)) :=
    {y | y.1 ∈ Metric.closedBall (0 : ℝ) 1 ∧ y.2.2 ∈ Metric.closedBall (0 : Fin k → ℝ) 1}
  have hK_u : IsClosed K_u :=
    (Metric.isClosed_closedBall.preimage continuous_fst).inter
      (Metric.isClosed_closedBall.preimage (continuous_snd.comp continuous_snd))
  have hK_u_supp : ∀ y ∉ K_u, h_inv y * h_pg y = 0 := fun y hy ↦ by
    have hpg0 : h_pg y = 0 := by
      change ¬(y.1 ∈ Metric.closedBall (0 : ℝ) 1 ∧
        y.2.2 ∈ Metric.closedBall (0 : Fin k → ℝ) 1) at hy
      rw [not_and_or] at hy
      rcases hy with hy1 | hy2
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy1
        have hg0 : g₁ (y.1, y.2.1) = 0 := hg₁_t y.1 y.2.1 (by linarith)
        simp [h_pg, hg0]
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy2
        have hp0 : parabolicCutoff k r (y.1, y.2.2) = 0 := by
          refine parabolicCutoff_eq_zero_of_norm_gt k hr_pos y.1 ?_
          have hck : parCk k * r ^ k ≤ 1 / 2 :=
            (mul_le_mul (parCk_le_half k) (pow_le_one₀ hr_pos.le hr_le1)
              (by positivity) (by norm_num)).trans_eq (mul_one _)
          linarith
        simp [h_pg, hp0]
    simp [hpg0]
  have hh_inv_bd : ∀ i ≤ m, ∀ y ∈ K_u,
      ‖iteratedFDeriv ℝ i h_inv y‖ ≤ C_invP * ρ_hi⁻¹ ^ (k * (m + 1)) := fun i hi y hy ↦ by
    have hp_mem : proj_ta y ∈
        Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin k → ℝ) 1 := ⟨hy.1, hy.2⟩
    have hcomp_eq : h_inv = (fun p ↦ flatSafeInv η (P_fn p)) ∘ proj_ta := rfl
    rw [hcomp_eq]
    have hcd_invP : ContDiff ℝ (m : ℕ∞ω) (fun p ↦ flatSafeInv η (P_fn p)) :=
      ((contDiff_flatSafeInv hη_pos).of_le (by simp)).comp (hP_cd.of_le (by simp))
    refine (norm_iteratedFDeriv_comp_proj_le proj_ta hproj_ta_norm hcd_invP hi y).trans ?_
    have hle := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
      (𝕜 := ℝ) (n := i)
      (((contDiff_flatSafeInv hη_pos).of_le (by simp)).contDiffAt)
      ((hP_cd.of_le (by simp)).contDiffAt)
      (fun j hj ↦ hC_inv j (hj.trans hi) hη_pos hη_le1 _)
      (fun j _ hj ↦ by
        refine (hC_P j (hj.trans hi) (proj_ta y) hp_mem).trans ?_
        exact (le_max_left C_P 1).trans (le_self_pow₀ hD_P1 (by omega)))
    refine hle.trans ?_
    have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hi
    have hD_pow : D_P ^ i ≤ D_P ^ m := pow_le_pow_right₀ hD_P1 hi
    have hsqrt_pow : (Real.sqrt η)⁻¹ ^ (m + 1) =
        (2 * 8 ^ k) ^ (m + 1) * ρ_hi⁻¹ ^ (k * (m + 1)) := by
      rw [hsqrt_η, mul_pow, ← pow_mul]
    rw [hsqrt_pow]
    calc (i.factorial : ℝ) * (C_inv * ((2 * 8 ^ k) ^ (m + 1) * ρ_hi⁻¹ ^ (k * (m + 1)))) * D_P ^ i
        ≤ (m.factorial : ℝ) * (C_inv * ((2 * 8 ^ k) ^ (m + 1) * ρ_hi⁻¹ ^ (k * (m + 1)))) *
            D_P ^ m := by gcongr
      _ = C_invP * ρ_hi⁻¹ ^ (k * (m + 1)) := by dsimp [C_invP]; ring
  have hpar_bd : ∀ i ≤ m, ∀ y : ℝ × E × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ i (fun z ↦ parabolicCutoff k r (z.1, z.2.2)) y‖ ≤
        C_α * 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) := fun i hi y ↦ by
    have hcd_p : ContDiff ℝ (m : ℕ∞ω) (parabolicCutoff k r) :=
      (contDiff_parabolicCutoff k r).of_le (by simp)
    refine (norm_iteratedFDeriv_comp_proj_le proj_ta hproj_ta_norm hcd_p hi y).trans ?_
    have hα := hC_α hr_pos hr_le1 i (hi.trans hm_le) (proj_ta y)
    rw [hr_inv_eq, mul_pow, ← mul_assoc] at hα
    exact hα
  have hg₁_proj_bd : ∀ i ≤ m, ∀ y : ℝ × E × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ i (fun z ↦ g₁ (z.1, z.2.1)) y‖ ≤
        K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of) := fun i hi y ↦
    (norm_iteratedFDeriv_comp_proj_le proj_tx hproj_tx_norm
      (hg₁_cd.of_le (by exact_mod_cast hm_le)) hi y).trans (hg₁_bd i (hi.trans hm_le) (proj_tx y))
  have hh_pg_bd : ∀ i ≤ m, ∀ y : ℝ × E × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ i h_pg y‖ ≤
        2 ^ m * (C_α8 * K₂) * A_f * ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of) := fun i hi y ↦ by
    have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      simp
    have hprod := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB
      (((contDiff_parabolicCutoff k r).of_le (by simp)).comp proj_ta.contDiff)
      ((hg₁_cd.of_le (by exact_mod_cast hm_le)).comp proj_tx.contDiff)
      hpar_bd hg₁_proj_bd hi y
    have hCα_le : C_α * 8 ^ ((k + 1) * M_of) ≤ C_α8 := by
      dsimp [C_α8]; gcongr; linarith
    have hexp_eq : ρ_hi⁻¹ ^ ((k + 1) * M_of) * ρ_hi ^ (E_exp + 1 - M_of) =
        ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of) := by
      have hadd : E_exp + 1 - M_of = (k + 1) * M_of + (E_exp + 1 - M_of - (k + 1) * M_of) := by
        omega
      conv_lhs => rhs; rw [hadd, pow_add]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hρ_pos.ne'), one_mul]
    have h2le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
    refine hprod.trans ?_
    calc 2 ^ i * (C_α * 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) *
          (K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of)))
        ≤ 2 ^ m * (C_α8 * ρ_hi⁻¹ ^ ((k + 1) * M_of) *
            (K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of))) := by gcongr
      _ = 2 ^ m * (C_α8 * K₂) * A_f *
            (ρ_hi⁻¹ ^ ((k + 1) * M_of) * ρ_hi ^ (E_exp + 1 - M_of)) := by ring
      _ = 2 ^ m * (C_α8 * K₂) * A_f * ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of) := by
          rw [hexp_eq]
  have hu_bd : ∀ d ≤ m, ∀ y : ℝ × E × (Fin k → ℝ),
      ‖iteratedFDeriv ℝ d u y‖ ≤ K_2a * A_f * ρ_hi := fun d hd y ↦ by
    have hmul := norm_iteratedFDeriv_mul_le_of_closed (hh_inv_cd.of_le (by simp)) hh_pg_cd hK_u
      hK_u_supp (by positivity) (by positivity) hh_inv_bd (fun i hi z _ ↦ hh_pg_bd i hi z) d hd y
    have hexp_eq : ρ_hi⁻¹ ^ (k * (m + 1)) * ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of) =
        ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of - k * (m + 1)) := by
      have hadd : E_exp + 1 - M_of - (k + 1) * M_of =
          k * (m + 1) + (E_exp + 1 - M_of - (k + 1) * M_of - k * (m + 1)) := by omega
      conv_lhs => rhs; rw [hadd, pow_add]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hρ_pos.ne'), one_mul]
    have hpow_le : ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of - k * (m + 1)) ≤ ρ_hi :=
      (pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by omega)).trans_eq (pow_one ρ_hi)
    refine hmul.trans ?_
    calc 2 ^ m * (C_invP * ρ_hi⁻¹ ^ (k * (m + 1)) *
          (2 ^ m * (C_α8 * K₂) * A_f * ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of)))
        = K_2a * A_f * (ρ_hi⁻¹ ^ (k * (m + 1)) *
            ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of)) := by dsimp [K_2a]; ring
      _ = K_2a * A_f * ρ_hi ^ (E_exp + 1 - M_of - (k + 1) * M_of - k * (m + 1)) := by
          rw [hexp_eq]
      _ ≤ K_2a * A_f * ρ_hi := by gcongr
  have hu_eq : ∀ (t : ℝ) (x : E) (a : Fin k → ℝ),
      P_fn (t, a) * u (t, x, a) = parabolicCutoff k r (t, a) * g₁ (t, x) := fun t x a ↦ by
    by_cases hpa : parabolicCutoff k r (t, a) * g₁ (t, x) = 0
    · simp only [u, h_pg, hpa, mul_zero]
    · have hg₁_ne : g₁ (t, x) ≠ 0 := fun h0 ↦ hpa (by simp [h0])
      have hpa_ne : parabolicCutoff k r (t, a) ≠ 0 := fun h0 ↦ hpa (by simp [h0])
      have hΦ_ne : Φ.fn (t, x) ≠ 0 := fun h0 ↦ hg₁_ne (by simp [g₁, χ₁, h0])
      have hχ_ne : χ (t, x) ≠ 0 := fun h0 ↦ hg₁_ne (by simp [g₁, χ₁, h0])
      have hxt : t ≠ 0 ∧ ‖x‖ < |t| / 2 := Φ.support_cone t x hΦ_ne
      have hr_le_norm : r ≤ ‖(t, x)‖ := (hχ_supp (t, x) hχ_ne).1
      have hnorm_tx : ‖(t, x)‖ = |t| := by
        rw [Prod.norm_def, Real.norm_eq_abs, max_eq_left (by linarith [norm_nonneg x])]
      have ht_ge : r ≤ |t| := hnorm_tx ▸ hr_le_norm
      have hsq_ge : η ≤ (weierstrassPolyReal k t a) ^ 2 :=
        sq_weierstrassPolyReal_ge_of_parabolicCutoff hk hr_pos hr_le1 ht_ge hpa_ne
      have hinv_eq : flatSafeInv η (weierstrassPolyReal k t a) = (weierstrassPolyReal k t a)⁻¹ :=
        flatSafeInv_eq_inv_of_le_sq hη_pos hsq_ge
      have hP_ne : weierstrassPolyReal k t a ≠ 0 := fun h0 ↦ by
        rw [h0, sq, mul_zero] at hsq_ge
        linarith
      change P_fn (t, a) * (h_inv (t, x, a) * h_pg (t, x, a)) = h_pg (t, x, a)
      dsimp only [h_inv, P_fn]
      rw [hinv_eq, ← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul]
  -- Piece 2b: away-from-axis remainder via `hdiv₂`
  let g₂b : ℝ × (E × (Fin k → ℝ)) → ℝ :=
    fun p ↦ (1 - parabolicCutoff k r (p.1, p.2.2)) * g₁ (p.1, p.2.1)
  let proj₂_ta : ℝ × (E × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin k → ℝ)))
      ((ContinuousLinearMap.snd ℝ E (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ))))
  let proj₂_tx : ℝ × (E × (Fin k → ℝ)) →L[ℝ] ℝ × E :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin k → ℝ)))
      ((ContinuousLinearMap.fst ℝ E (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ))))
  have hproj₂_ta_norm : ‖proj₂_ta‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      have h1 : |p.1| ≤ ‖p‖ := (Real.norm_eq_abs p.1) ▸ norm_fst_le p
      have h2 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
      simpa [proj₂_ta, Prod.norm_def, Real.norm_eq_abs, one_mul] using max_le h1 h2
  have hproj₂_tx_norm : ‖proj₂_tx‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      have h1 : |p.1| ≤ ‖p‖ := (Real.norm_eq_abs p.1) ▸ norm_fst_le p
      have h2 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
      simpa [proj₂_tx, Prod.norm_def, Real.norm_eq_abs, one_mul] using max_le h1 h2
  have hg₂b_cd : ContDiff ℝ (M_of : ℕ∞ω) g₂b :=
    (contDiff_const.sub ((contDiff_parabolicCutoff k r).comp proj₂_ta.contDiff)).of_le
      (by simp) |>.mul (hg₁_cd.comp proj₂_tx.contDiff)
  have h1mp_bd : ∀ i ≤ M_of, ∀ p : ℝ × (E × (Fin k → ℝ)),
      ‖iteratedFDeriv ℝ i (fun q ↦ 1 - parabolicCutoff k r (q.1, q.2.2)) p‖ ≤
        C_α8 * ρ_hi⁻¹ ^ ((k + 1) * M_of) := fun i hi p ↦ by
    have hcd_p : ContDiff ℝ (M_of : ℕ∞ω) (parabolicCutoff k r) :=
      (contDiff_parabolicCutoff k r).of_le (by simp)
    have hcomp_cd : ContDiff ℝ (i : ℕ∞ω) (fun q : ℝ × (E × (Fin k → ℝ)) ↦
        parabolicCutoff k r (q.1, q.2.2)) :=
      (hcd_p.comp proj₂_ta.contDiff).of_le (by exact_mod_cast hi)
    have hsub : iteratedFDeriv ℝ i (fun q : ℝ × (E × (Fin k → ℝ)) ↦
          1 - parabolicCutoff k r (q.1, q.2.2)) p =
        iteratedFDeriv ℝ i (fun _ ↦ (1 : ℝ)) p -
          iteratedFDeriv ℝ i (fun q ↦ parabolicCutoff k r (q.1, q.2.2)) p := by
      have heq := iteratedFDeriv_sub (𝕜 := ℝ) (i := i)
        (contDiff_const (c := (1 : ℝ))) hcomp_cd
      exact congrFun heq p
    have hpar : ‖iteratedFDeriv ℝ i (fun q ↦ parabolicCutoff k r (q.1, q.2.2)) p‖ ≤
        C_α * 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) := by
      refine (norm_iteratedFDeriv_comp_proj_le proj₂_ta hproj₂_ta_norm hcd_p hi p).trans ?_
      have hα := hC_α hr_pos hr_le1 i hi (proj₂_ta p)
      rw [hr_inv_eq, mul_pow, ← mul_assoc] at hα
      exact hα
    rw [hsub]
    have h1_bd : ‖iteratedFDeriv ℝ i (fun _ : ℝ × (E × (Fin k → ℝ)) ↦ (1 : ℝ)) p‖ ≤ 1 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [iteratedFDeriv_const_of_ne hi0 (1 : ℝ)]
    refine (norm_sub_le _ _).trans ?_
    have hpow_ge1 : 1 ≤ ρ_hi⁻¹ ^ ((k + 1) * M_of) := one_le_pow₀ hρ_inv1
    have h8_ge1 : (1 : ℝ) ≤ 8 ^ ((k + 1) * M_of) := one_le_pow₀ (by norm_num)
    calc ‖iteratedFDeriv ℝ i (fun _ ↦ (1 : ℝ)) p‖ +
          ‖iteratedFDeriv ℝ i (fun q ↦ parabolicCutoff k r (q.1, q.2.2)) p‖
        ≤ 1 + C_α * 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) :=
          add_le_add h1_bd hpar
      _ ≤ 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) +
            C_α * 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) := by
          gcongr
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ 8 ^ ((k + 1) * M_of) * ρ_hi⁻¹ ^ ((k + 1) * M_of) := by gcongr
      _ = C_α8 * ρ_hi⁻¹ ^ ((k + 1) * M_of) := by dsimp [C_α8]; ring
  have hg₂b_bd : ∀ i ≤ M_of, ∀ p : ℝ × (E × (Fin k → ℝ)),
      ‖iteratedFDeriv ℝ i g₂b p‖ ≤ K_2b_g * A_f * ρ_hi := fun i hi p ↦ by
    have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      simp
    have hprod := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB
      ((contDiff_const.sub ((contDiff_parabolicCutoff k r).comp proj₂_ta.contDiff)).of_le (by simp))
      (hg₁_cd.comp proj₂_tx.contDiff) h1mp_bd
      (fun j hj q ↦ (norm_iteratedFDeriv_comp_proj_le proj₂_tx hproj₂_tx_norm hg₁_cd hj q).trans
        (hg₁_bd j hj (proj₂_tx q)))
      hi p
    have hexp_eq : ρ_hi⁻¹ ^ ((k + 1) * M_of) * ρ_hi ^ (E_exp + 1 - M_of) =
        ρ_hi ^ (E_exp + 1 - (k + 2) * M_of) := by
      have hadd : E_exp + 1 - M_of = (k + 1) * M_of + (E_exp + 1 - (k + 2) * M_of) := by
        have hk2 : (k + 2) * M_of = M_of + (k + 1) * M_of := by ring
        omega
      conv_lhs => rhs; rw [hadd, pow_add]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hρ_pos.ne'), one_mul]
    have hpow_le : ρ_hi ^ (E_exp + 1 - (k + 2) * M_of) ≤ ρ_hi :=
      (pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by omega)).trans_eq (pow_one ρ_hi)
    have h2le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ M_of := pow_le_pow_right₀ (by norm_num) hi
    refine hprod.trans ?_
    calc 2 ^ i * (C_α8 * ρ_hi⁻¹ ^ ((k + 1) * M_of) * (K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of)))
        ≤ 2 ^ M_of * (C_α8 * ρ_hi⁻¹ ^ ((k + 1) * M_of) * (K₂ * A_f * ρ_hi ^ (E_exp + 1 - M_of))) :=
          by gcongr
      _ = K_2b_g * A_f * (ρ_hi⁻¹ ^ ((k + 1) * M_of) * ρ_hi ^ (E_exp + 1 - M_of)) := by
          dsimp [K_2b_g]; ring
      _ = K_2b_g * A_f * ρ_hi ^ (E_exp + 1 - (k + 2) * M_of) := by rw [hexp_eq]
      _ ≤ K_2b_g * A_f * ρ_hi := by gcongr
  have hg₂b_t : ∀ (t : ℝ) (z : E × (Fin k → ℝ)), 3 / 4 < |t| → g₂b (t, z) = 0 := fun t z ht ↦ by
    simp [g₂b, hg₁_t t z.1 ht]
  obtain ⟨Q₂b, R₂b, hQ₂b_cd, hR₂b_cd, hQ₂b_bd, hR₂b_bd, hdiv_g₂b, hzero_g₂b, _⟩ :=
    hdiv₂ g₂b (K_2b_g * A_f * ρ_hi) (hg₂b_cd.of_le (by exact_mod_cast hM₂_le)) hg₂b_t
      fun i hi y ↦ hg₂b_bd i (hi.trans hM₂_le) y
  let L_Q : ℝ × E × (Fin k → ℝ) →L[ℝ] ℝ × (E × (Fin k → ℝ)) × (Fin k → ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin k → ℝ)))
      (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ)))
        ((ContinuousLinearMap.snd ℝ E (Fin k → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ)))))
  let L_R : E × (Fin k → ℝ) →L[ℝ] (E × (Fin k → ℝ)) × (Fin k → ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (E × (Fin k → ℝ)))
      (ContinuousLinearMap.snd ℝ E (Fin k → ℝ))
  have hLQ_norm : ‖L_Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simp [L_Q, Prod.norm_def, Real.norm_eq_abs]
  have hLR_norm : ‖L_R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simp [L_R, Prod.norm_def]
  let Q₂b' : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ Q₂b (L_Q y)
  let R₂b' : Fin k → E × (Fin k → ℝ) → ℝ := fun l z ↦ R₂b l (L_R z)
  have hQ₂b'_cd : ContDiff ℝ (m : ℕ∞ω) Q₂b' := hQ₂b_cd.comp L_Q.contDiff
  have hR₂b'_cd : ∀ l, ContDiff ℝ (m : ℕ∞ω) (R₂b' l) := fun l ↦ (hR₂b_cd l).comp L_R.contDiff
  have hQ₂b'_bd : ∀ d ≤ m, ∀ y, ‖iteratedFDeriv ℝ d Q₂b' y‖ ≤ B₂ * (K_2b_g * A_f * ρ_hi) :=
    fun d hd y ↦
      (norm_iteratedFDeriv_comp_proj_le L_Q hLQ_norm hQ₂b_cd hd y).trans (hQ₂b_bd d hd (L_Q y))
  have hR₂b'_bd : ∀ l, ∀ d ≤ m, ∀ z,
      ‖iteratedFDeriv ℝ d (R₂b' l) z‖ ≤ B₂ * (K_2b_g * A_f * ρ_hi) := fun l d hd z ↦
    (norm_iteratedFDeriv_comp_proj_le L_R hLR_norm (hR₂b_cd l) hd z).trans
      (hR₂b_bd l d hd (L_R z))
  let δ_b : ℝ := parCk k ^ 2 * r ^ k
  have hδ_b_pos : 0 < δ_b := mul_pos (pow_pos (parCk_pos k) 2) (pow_pos hr_pos k)
  have hzero_a_g₂b : ∀ z : E × (Fin k → ℝ), ‖z.2‖ < δ_b → ∀ t : ℝ, g₂b (t, z) = 0 := by
    intro z hz t
    by_cases ht_lt : |t| < r / 2
    · have hg₁0 : g₁ (t, z.1) = 0 := by
        by_contra hg1
        have hΦ_ne : Φ.fn (t, z.1) ≠ 0 := fun h0 ↦ hg1 (by simp [g₁, χ₁, h0])
        have hχ_ne : χ (t, z.1) ≠ 0 := fun h0 ↦ hg1 (by simp [g₁, χ₁, h0])
        have hxt := Φ.support_cone t z.1 hΦ_ne
        have hr_le := (hχ_supp (t, z.1) hχ_ne).1
        have hnorm_tx : ‖(t, z.1)‖ = |t| := by
          rw [Prod.norm_def, Real.norm_eq_abs, max_eq_left (by linarith [norm_nonneg z.1])]
        dsimp [r] at ht_lt
        linarith
      simp [g₂b, hg₁0]
    · rw [not_lt] at ht_lt
      have hp1 : parabolicCutoff k r (t, z.2) = 1 :=
        parabolicCutoff_eq_one hk hr_pos ht_lt hz.le
      simp [g₂b, hp1]
  let Q : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ Q₂ y + u y + Q₂b' y
  let R_rem : Fin k → E × (Fin k → ℝ) → ℝ := fun l z ↦ R₂ l z + R₂b' l z
  refine ⟨Q, R_rem, (hQ₂_cd.add hu_cd).add hQ₂b'_cd, fun l ↦ (hR₂_cd l).add (hR₂b'_cd l),
    ?_, ?_, ?_, ?_⟩
  · intro d hd y
    have h1 := congrFun (iteratedFDeriv_add (hQ₂_cd.of_le (by exact_mod_cast hd))
      (hu_cd.of_le (by exact_mod_cast hd))) y
    have h2 := congrFun (iteratedFDeriv_add ((hQ₂_cd.add hu_cd).of_le (by exact_mod_cast hd))
      (hQ₂b'_cd.of_le (by exact_mod_cast hd))) y
    have hsum_d : iteratedFDeriv ℝ d Q y =
        (iteratedFDeriv ℝ d Q₂ y + iteratedFDeriv ℝ d u y) + iteratedFDeriv ℝ d Q₂b' y :=
      h2.trans (congrArg (· + iteratedFDeriv ℝ d Q₂b' y) h1)
    rw [hsum_d]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have hb1 := hQ₂_bd d hd y
    have hb2 := hu_bd d hd y
    have hb3 := hQ₂b'_bd d hd y
    calc ‖iteratedFDeriv ℝ d Q₂ y‖ + ‖iteratedFDeriv ℝ d u y‖ + ‖iteratedFDeriv ℝ d Q₂b' y‖
        ≤ B₁ * (K₁ * A_f * ρ_hi) + K_2a * A_f * ρ_hi + B₂ * (K_2b_g * A_f * ρ_hi) := by gcongr
      _ = K_const * A_f * ρ_hi := by dsimp [K_const]; ring
  · intro l d hd z
    have hsum_d : iteratedFDeriv ℝ d (R_rem l) z =
        iteratedFDeriv ℝ d (R₂ l) z + iteratedFDeriv ℝ d (R₂b' l) z :=
      congrFun (iteratedFDeriv_add ((hR₂_cd l).of_le (by exact_mod_cast hd))
        ((hR₂b'_cd l).of_le (by exact_mod_cast hd))) z
    rw [hsum_d]
    refine (norm_add_le _ _).trans ?_
    have hb1 := hR₂_bd l d hd z
    have hb3 := hR₂b'_bd l d hd z
    have h2_nn : 0 ≤ K_2a * A_f * ρ_hi := by positivity
    calc ‖iteratedFDeriv ℝ d (R₂ l) z‖ + ‖iteratedFDeriv ℝ d (R₂b' l) z‖
        ≤ B₁ * (K₁ * A_f * ρ_hi) + B₂ * (K_2b_g * A_f * ρ_hi) := by gcongr
      _ ≤ B₁ * (K₁ * A_f * ρ_hi) + K_2a * A_f * ρ_hi + B₂ * (K_2b_g * A_f * ρ_hi) := by
          linarith
      _ = K_const * A_f * ρ_hi := by dsimp [K_const]; ring
  · intro t x a ht ha
    have heq₂ := hdiv_g₂ t x a ht ha
    have heq₂b := hdiv_g₂b t (x, a) a ht ha
    have hu_id := hu_eq t x a
    change χ (t, x) * f_cut (t, x) = weierstrassPolyReal k t a * (Q₂ (t, x, a) + u (t, x, a) +
        Q₂b (t, (x, a), a)) + ∑ l : Fin k, (R₂ l (x, a) + R₂b l ((x, a), a)) * t ^ (l : ℕ)
    have hsplit_χ : χ (t, x) * f_cut (t, x) = g₂ (t, x) +
        (parabolicCutoff k r (t, a) * g₁ (t, x) + g₂b (t, (x, a))) := by
      dsimp [g₁, g₂, g₂b, χ₂, χ₁]
      ring
    rw [hsplit_χ, heq₂, ← hu_id, heq₂b]
    simp only [P_fn, Finset.sum_add_distrib, add_mul, mul_add]
    ring
  · refine ⟨min (r / 4) δ_b, lt_min (by positivity) hδ_b_pos, ?_, ?_⟩
    · intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy_r : ‖y‖ < r / 4 := lt_of_lt_of_le hy (min_le_left _ _)
      have hy_δ : ‖y‖ < δ_b := lt_of_lt_of_le hy (min_le_right _ _)
      have hx_r : ‖y.2.1‖ < r / 4 := (norm_fst_le y.2).trans_lt ((norm_snd_le y).trans_lt hy_r)
      have ha_δ : ‖y.2.2‖ < δ_b := (norm_snd_le y.2).trans_lt ((norm_snd_le y).trans_lt hy_δ)
      have h1 : Q₂ y = 0 := (hzero_g₂ y.2.1 (hzero_x_g₂ y.2.1 hx_r)).1 y.1 y.2.2
      have h2 : u y = 0 := by
        have hlt_r : ‖(y.1, y.2.1)‖ < r := by
          have hy1 : |y.1| < r / 4 := (Real.norm_eq_abs y.1) ▸ (norm_fst_le y).trans_lt hy_r
          rw [Prod.norm_def, Real.norm_eq_abs]
          exact lt_of_lt_of_le (max_lt hy1 hx_r) (by linarith)
        simp [u, h_pg, g₁, χ₁, hχ_zero_lt (y.1, y.2.1) hlt_r]
      have h3 : Q₂b' y = 0 := (hzero_g₂b y.2 (hzero_a_g₂b y.2 ha_δ)).1 y.1 y.2.2
      simp [Q, h1, h2, h3]
    · intro l z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz_r : ‖z‖ < r / 4 := lt_of_lt_of_le hz (min_le_left _ _)
      have hz_δ : ‖z‖ < δ_b := lt_of_lt_of_le hz (min_le_right _ _)
      have hx_r : ‖z.1‖ < r / 4 := (norm_fst_le z).trans_lt hz_r
      have ha_δ : ‖z.2‖ < δ_b := (norm_snd_le z).trans_lt hz_δ
      have h1 : R₂ l z = 0 := (hzero_g₂ z.1 (hzero_x_g₂ z.1 hx_r)).2 l z.2
      have h3 : R₂b' l z = 0 := (hzero_g₂b z (hzero_a_g₂b z ha_δ)).2 l z.2
      simp [R_rem, h1, h3]

/-! ### 5. Non-Vacuity Shell Division Witness -/

/-- **Non-vacuity degree-1 witness** for `exists_flat_shell_division`: on `E := ℝ` with `k = 1`,
an explicit smooth annulus cutoff `χ` (`1/32 ≤ ‖q‖ ≤ 1/4`) and monomial-type flat-at-origin test
function `f_cut (t, x) = t ^ N_of` produce `C^1` shell quotient and remainder vanishing
near `0` with `R_rem 0 (0, ![-1/8]) = (1/8) ^ N_of > 0`. -/
theorem flat_shell_division_witness :
    ∃ (N_of : ℕ) (A_f K : ℝ) (χ f_cut : ℝ × ℝ → ℝ)
      (Q : ℝ × ℝ × (Fin 1 → ℝ) → ℝ) (R_rem : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ),
      0 ≤ A_f ∧ 0 ≤ K ∧ ContDiff ℝ ∞ χ ∧
      (∀ q : ℝ × ℝ, χ q ≠ 0 → 1 / 32 ≤ ‖q‖ ∧ ‖q‖ ≤ 1 / 4) ∧ χ (1 / 8, 0) = 1 ∧
      ContDiff ℝ ∞ f_cut ∧ (∀ i < N_of, iteratedFDeriv ℝ i f_cut 0 = 0) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℝ) 1, ‖iteratedFDeriv ℝ N_of f_cut q‖ ≤ A_f) ∧
      ContDiff ℝ 1 Q ∧ ContDiff ℝ 1 (R_rem 0) ∧
      (∀ d ≤ 1, ∀ y : ℝ × ℝ × (Fin 1 → ℝ), ‖iteratedFDeriv ℝ d Q y‖ ≤ K * A_f * (1 / 4)) ∧
      (∀ d ≤ 1, ∀ z : ℝ × (Fin 1 → ℝ), ‖iteratedFDeriv ℝ d (R_rem 0) z‖ ≤ K * A_f * (1 / 4)) ∧
      (∀ (t x : ℝ) (a : Fin 1 → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
        χ (t, x) * f_cut (t, x) = weierstrassPolyReal 1 t a * Q (t, x, a) + R_rem 0 (x, a)) ∧
      (∃ ε > 0, (∀ y ∈ Metric.ball (0 : ℝ × ℝ × (Fin 1 → ℝ)) ε, Q y = 0) ∧
        (∀ z ∈ Metric.ball (0 : ℝ × (Fin 1 → ℝ)) ε, R_rem 0 z = 0)) ∧
      R_rem 0 (0, ![- (1 / 8 : ℝ)]) = (1 / 8 : ℝ) ^ N_of ∧
      0 < R_rem 0 (0, ![- (1 / 8 : ℝ)]) := by
  obtain ⟨M_of, N_of, _hm, _hMN, hShell⟩ :=
    exists_flat_shell_division (E := ℝ) (k := 1) (m := 1) le_rfl
  obtain ⟨η_hi, hη_hi_cd, _, hη_hi_one, _, hη_hi_ts⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_closedBall (0 : ℝ × ℝ) (1 / 8)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  obtain ⟨η_lo, hη_lo_cd, _, hη_lo_one, _, hη_lo_ts⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_closedBall (0 : ℝ × ℝ) (1 / 32)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 32 : ℝ) < 1 / 16))
  let χ : ℝ × ℝ → ℝ := fun q ↦ η_hi q * (1 - η_lo q)
  have hχ_cd : ContDiff ℝ ∞ χ := hη_hi_cd.mul (contDiff_const.sub hη_lo_cd)
  have hχ_supp : ∀ q : ℝ × ℝ, χ q ≠ 0 → (1 / 4 : ℝ) / 8 ≤ ‖q‖ ∧ ‖q‖ ≤ 1 / 4 := by
    intro q hq
    have h1 : η_hi q ≠ 0 := fun h0 ↦ hq (by simp [χ, h0])
    have h2 : 1 - η_lo q ≠ 0 := fun h0 ↦ hq (by simp [χ, h0])
    have hhi : q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 4) := hη_hi_ts (subset_tsupport _ h1)
    rw [Metric.mem_ball, dist_zero_right] at hhi
    refine ⟨?_, hhi.le⟩
    by_contra! hlt
    have hlo1 : η_lo q = 1 := interior_subset
      (hη_lo_one (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))
    exact h2 (by linarith)
  have hχ_cs : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (1 / 4)) fun q hq ↦
      (Metric.mem_closedBall.mpr ((dist_zero_right q).symm ▸ (hχ_supp q hq).2))
  obtain ⟨C_χ, hC_χ0, hC_χ⟩ := hχ_cs.exists_bound_iteratedFDeriv_of_contDiff
    (hχ_cd.of_le (by simp) : ContDiff ℝ (M_of : ℕ∞ω) χ)
  have hχ_bd : ∀ d ≤ M_of, ∀ q : ℝ × ℝ, q ≠ 0 → ‖iteratedFDeriv ℝ d χ q‖ ≤ C_χ * ‖q‖⁻¹ ^ d := by
    intro d hd q hq
    by_cases h0 : ‖q‖ < 1 / 32
    · have hev : χ =ᶠ[𝓝 q] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h0] with y hy
        by_contra hne; linarith [(hχ_supp y hne).1]
      rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
    · by_cases h1 : 1 / 4 < ‖q‖
      · have hev : χ =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with y hy
          by_contra hne; linarith [(hχ_supp y hne).2]
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        positivity
      · rw [not_lt] at h1
        have hq_inv : 1 ≤ ‖q‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hq)).mpr (by linarith)
        calc ‖iteratedFDeriv ℝ d χ q‖ ≤ C_χ := hC_χ d hd q
          _ = C_χ * 1 := (mul_one _).symm
          _ ≤ C_χ * ‖q‖⁻¹ ^ d := mul_le_mul_of_nonneg_left (one_le_pow₀ hq_inv) hC_χ0
  obtain ⟨K, hK0, hShell_bd⟩ := hShell hC_χ0
  let f_cut : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ N_of
  have hf_cd : ContDiff ℝ ∞ f_cut := contDiff_fst.pow N_of
  have hf_jet : ∀ i < N_of, iteratedFDeriv ℝ i f_cut 0 = 0 := fun i hi ↦ by
    have heq : f_cut = (fun t : ℝ ↦ t ^ N_of) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ := rfl
    have hpow_i : ContDiff ℝ (i : ℕ∞ω) (fun t : ℝ ↦ t ^ N_of) :=
      (contDiff_id : ContDiff ℝ (i : ℕ∞ω) _).pow N_of
    rw [heq, (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hpow_i 0 le_rfl]
    have hd_pow : iteratedFDeriv ℝ i (fun t : ℝ ↦ t ^ N_of) 0 = 0 := norm_eq_zero.mp (by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_pow,
        zero_pow (by omega : N_of - i ≠ 0), mul_zero, norm_zero])
    rw [map_zero, hd_pow]; ext v; simp
  have hf_cd_N : ContDiff ℝ (N_of : ℕ∞ω) f_cut := hf_cd.of_le (by simp)
  obtain ⟨A_f, hA_f0, hA_f⟩ := hf_cd_N.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ (isCompact_closedBall (0 : ℝ × ℝ) 1) (Set.subset_univ _)
  have hAf_bd : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) 1, ‖iteratedFDeriv ℝ N_of f_cut q‖ ≤ A_f :=
    fun q hq ↦ hA_f N_of le_rfl q (Metric.ball_subset_closedBall hq)
  obtain ⟨Q, R_rem, hQ_cd, hR_cd, hQ_bd, hR_bd, hdiv, ε, hε, hQz, hRz⟩ := hShell_bd
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl χ hχ_cd hχ_supp hχ_bd f_cut A_f hf_cd_N hf_jet
    hAf_bd hA_f0
  have hχ1 : χ (1 / 8, 0) = 1 := by
    have hhi : η_hi (1 / 8, 0) = 1 := interior_subset (hη_hi_one (by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]; norm_num))
    have hlo : η_lo (1 / 8, 0) = 0 := by
      have hball : ((1 / 8 : ℝ), (0 : ℝ)) ∉ Metric.ball (0 : ℝ × ℝ) (1 / 16) := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]; norm_num
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hball (hη_lo_ts h)
    dsimp only [χ]; rw [hhi, hlo]; ring
  have hid := hdiv (1 / 8) 0 ![- (1 / 8 : ℝ)] (by norm_num) (by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i; norm_num)
  have hP0 : weierstrassPolyReal 1 (1 / 8) ![- (1 / 8 : ℝ)] = 0 := by
    simp [weierstrassPolyReal_apply]
  rw [hP0, zero_mul, zero_add] at hid
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, hχ1, one_mul, f_cut] at hid
  exact ⟨N_of, A_f, K, χ, f_cut, Q, R_rem, hA_f0, hK0, hχ_cd,
    fun q hq ↦ ⟨by linarith [(hχ_supp q hq).1], (hχ_supp q hq).2⟩, hχ1, hf_cd, hf_jet, hAf_bd,
    hQ_cd, hR_cd 0, hQ_bd, hR_bd 0, fun t x a ht ha ↦ by simpa using hdiv t x a ht ha,
    ⟨ε, hε, hQz, hRz 0⟩, hid.symm, by rw [← hid]; positivity⟩

end MalgrangeDivision
