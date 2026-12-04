module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NormalForm
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Lowest Homogeneous PSH Blowup and Bumping Reduction Lemmas

This module proves:
1. Boundary PSH blowup (`Complex.isPlurisubharmonicOn_lowestHomogeneous`) for the lowest nonzero
   homogeneous term of a real-analytic pseudoconvex graph defining function.
2. Core reduction lemmas: affine-isometry invariance of pseudoconvexity, norm-power Levi form
   estimates, outward-bumping criterion for `IsLocallyBumpableAt`, and normal-remainder bounds.
-/

open Set Filter Topology Metric Real Complex
open scoped ComplexInnerProductSpace ComplexConjugate

namespace Complex

@[expose] public section
/-! ### Lowest Nonzero Homogeneous Term, Boundary PSH Blowup, and Evenness -/

section LowestHomogBlowupSec

/-- Canonical `ℂ`-linear tangential inclusion `z' ↦ (0, z') : ℂ^{m+1} →L[ℂ] ℂ^{m+2}`. -/
noncomputable def tangInc (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2)) :=
  (normalSplitCLE (m + 1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ ℂ (EuclideanSpace ℂ (Fin (m + 1))))

/-- Coordinate formulas for `Complex.tangInc`. -/
@[simp] theorem tangInc_ofLp_zero (m : ℕ) (z' : EuclideanSpace ℂ (Fin (m + 1))) :
    (tangInc m z').ofLp 0 = 0 := rfl

/-- Tail coordinate of `Complex.tangInc`. -/
@[simp] theorem euclideanTail_tangInc (m : ℕ) (z' : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (tangInc m z') = z' := by
  simp [tangInc]

/-- First-derivative homogeneity of a real-homogeneous `C¹` function of degree `d ≥ 1`. -/
private lemma fderiv_realHomog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {d : ℕ} (hd : 1 ≤ d) (hH_diff : Differentiable ℝ H)
    (hH_hom : ∀ t : ℝ, 0 < t → ∀ z : E, H (t • z) = t ^ d * H z)
    {t : ℝ} (ht : 0 < t) (z v : E) :
    fderiv ℝ H (t • z) v = t ^ (d - 1) * fderiv ℝ H z v := by
  have h1 : HasFDerivAt (fun u : E ↦ H (t • u))
      ((fderiv ℝ H (t • z)).comp (t • ContinuousLinearMap.id ℝ E)) z :=
    (hH_diff (t • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul t)
  have h2 : HasFDerivAt (fun u : E ↦ t ^ d * H u) ((t ^ d) • fderiv ℝ H z) z :=
    (hH_diff z).hasFDerivAt.const_mul (t ^ d)
  have heq : (fun u : E ↦ H (t • u)) = fun u : E ↦ t ^ d * H u := funext (hH_hom t ht)
  rw [heq] at h1
  have huniq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul] at huniq
  have hpow : t ^ d = t * t ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow] at huniq
  exact mul_left_cancel₀ (ne_of_gt ht) (by linarith)

/-- Levi-form homogeneity of a real-homogeneous `C²` function of degree `d ≥ 2`. -/
private lemma re_leviForm_realHomog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E → ℝ} {d : ℕ} (hd : 2 ≤ d) (hH_cd : ContDiff ℝ 2 H)
    (hH_hom : ∀ t : ℝ, 0 < t → ∀ z : E, H (t • z) = t ^ d * H z)
    {t : ℝ} (ht : 0 < t) (z v : E) :
    (TauCeti.leviForm H (t • z) v v).re = t ^ (d - 2) * (TauCeti.leviForm H z v v).re := by
  let S : E →L[ℂ] E := (t : ℂ) • ContinuousLinearMap.id ℂ E
  have hS_apply : ∀ u : E, S u = t • u := fun u ↦ by simp [S]
  have hcomp := TauCeti.leviForm_comp_apply (f := H) (g := S) (b := z)
    (hH_cd.contDiffAt) (S.contDiff.contDiffAt) v v
  rw [S.fderiv] at hcomp
  have heq : H ∘ S = (t ^ d) • H := funext fun u ↦ by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hS_apply]
    exact hH_hom t ht u
  rw [heq, TauCeti.leviForm_smul] at hcomp
  simp only [LinearMap.smul_apply, hS_apply, smul_eq_mul] at hcomp
  have hsmul : TauCeti.leviForm H (t • z) (t • v) (t • v) =
      ((t : ℂ) * (t : ℂ)) * TauCeti.leviForm H (t • z) v v := by
    have ht' : t • v = (t : ℂ) • v := (Complex.coe_smul t v).symm
    rw [ht', map_smul, map_smulₛₗ, LinearMap.smul_apply,
      Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsmul] at hcomp
  have hre := congrArg Complex.re hcomp
  rw [show (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring] at hre
  simp only [Complex.re_ofReal_mul] at hre
  have hpow : t ^ d = t ^ 2 * t ^ (d - 2) := by
    have h1 : d = 2 + (d - 2) := by omega
    conv_lhs => rw [h1, pow_add]
  rw [hpow, mul_assoc] at hre
  exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos ht)) hre.symm

/-- Pointwise blowup step: bounds `0 ≤ (leviForm H_low z₀ v' v').re + K_err * t` for a single
small `t ∈ (0, 1]` using Levi pseudoconvexity at `ξ(t) = (-φ₁(0, t•z₀), t•z₀)`. -/
private lemma blowup_step_nonneg {m d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} {φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hlevi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ, graphDefFn φ₁ w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ₁) w v v).re)
    {H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hH_an : AnalyticOnNhd ℝ H_low univ) (hH_cd : ContDiff ℝ 2 H_low)
    (hH_hom : ∀ t : ℝ, 0 < t → ∀ z', H_low (t • z') = t ^ d * H_low z')
    (z₀ v' : EuclideanSpace ℂ (Fin (m + 1)))
    (hr₁_cd : ContDiffOn ℝ 2 (graphDefFn φ₁) (ball 0 ρ))
    {C₁ C₂ M₂ t : ℝ} (hM₂_nn : 0 ≤ M₂) (ht_pos : 0 < t) (ht_le1 : t ≤ 1)
    (hξB : (normalSplitCLE (m + 1)).symm (((-φ₁ (0, t • z₀) : ℝ) : ℂ), t • z₀) ∈ ball 0 ρ)
    (htzB : t • z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ)
    (hD2 : ‖fderiv ℝ (fderiv ℝ (graphDefFn φ₁))
      ((normalSplitCLE (m + 1)).symm (((-φ₁ (0, t • z₀) : ℝ) : ℂ), t • z₀))‖ ≤ M₂)
    (hE1 : ‖fderiv ℝ (fun z' ↦ φ₁ (0, z') - H_low z') (t • z₀)‖ ≤ C₁ * ‖t • z₀‖ ^ d)
    (hE2 : ‖fderiv ℝ (fderiv ℝ (fun z' ↦ φ₁ (0, z') - H_low z')) (t • z₀)‖ ≤
      C₂ * ‖t • z₀‖ ^ (d - 1)) :
    let B_lam : ℝ := ‖fderiv ℝ H_low z₀ v'‖ + ‖fderiv ℝ H_low z₀ (I • v')‖ +
      max C₁ 0 * ‖z₀‖ ^ d * (2 * ‖v'‖)
    0 ≤ (TauCeti.leviForm H_low z₀ v' v').re +
      (max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 +
        M₂ * (2 * B_lam * ‖v'‖ + B_lam ^ 2 / 2)) * t := by
  intro B_lam
  set r₁ := graphDefFn φ₁
  set g : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ φ₁ (0, z')
  set E : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ g z' - H_low z'
  set e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  set ξt : EuclideanSpace ℂ (Fin (m + 2)) :=
    (normalSplitCLE (m + 1)).symm (((-g (t • z₀) : ℝ) : ℂ), t • z₀)
  have hξ_r1 : r₁ ξt = 0 := by simp [r₁, ξt, g]
  let ι_t : EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun z' ↦ ((normalSplitCLE (m + 1)).symm (((-g (t • z₀) : ℝ) : ℂ), z'))
  have hι_t_at : ι_t (t • z₀) = ξt := rfl
  have hι_t_eq : ∀ z', ι_t z' = ((-g (t • z₀) : ℝ) : ℂ) • e₀ + tangInc m z' := fun z' ↦ by
    apply (normalSplitCLE (m + 1)).injective
    apply Prod.ext
    · simp [ι_t, e₀, tangInc, PiLp.add_apply, PiLp.smul_apply]
    · ext i
      simp [ι_t, e₀, tangInc]
  have hι_t_fd_c : HasFDerivAt ι_t (tangInc m) (t • z₀) := by
    have h1 : ι_t = fun z' ↦ ((-g (t • z₀) : ℝ) : ℂ) • e₀ + tangInc m z' := funext hι_t_eq
    rw [h1]
    simpa using (tangInc m).hasFDerivAt.const_add (((-g (t • z₀) : ℝ) : ℂ) • e₀)
  have hr₁_comp_ι : r₁ ∘ ι_t = fun z' ↦ -g (t • z₀) + g z' := funext fun z' ↦ by
    simp [r₁, graphDefFn_apply, ι_t, g]
  have hg_an_tz : AnalyticAt ℝ g (t • z₀) :=
    (hφ₁_an (0, t • z₀) (by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact mem_ball_zero_iff.mp htzB)).comp_of_eq
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℝ) (z := t • z₀))) rfl
  have hfd_tang : ∀ w' : EuclideanSpace ℂ (Fin (m + 1)),
      fderiv ℝ r₁ ξt (tangInc m w') = fderiv ℝ g (t • z₀) w' := fun w' ↦ by
    have h1 : HasFDerivAt r₁ (fderiv ℝ r₁ ξt) (ι_t (t • z₀)) :=
      (analyticOnNhd_graphDefFn hφ₁_an ξt hξB).differentiableAt.hasFDerivAt
    have hcomp := h1.comp (t • z₀) (hι_t_fd_c.restrictScalars ℝ)
    rw [hr₁_comp_ι] at hcomp
    have h2 : HasFDerivAt (fun z' ↦ -g (t • z₀) + g z') (fderiv ℝ g (t • z₀)) (t • z₀) :=
      hg_an_tz.differentiableAt.hasFDerivAt.const_add _
    exact congrArg (fun L : EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℝ ↦ L w') (hcomp.unique h2)
  have hlevi_tang : TauCeti.leviForm r₁ ξt (tangInc m v') (tangInc m v') =
      TauCeti.leviForm g (t • z₀) v' v' := by
    have hι_cd : ContDiffAt ℂ 2 ι_t (t • z₀) := by
      have h1 : ι_t = fun z' ↦ ((-g (t • z₀) : ℝ) : ℂ) • e₀ + tangInc m z' := funext hι_t_eq
      rw [h1]
      exact (contDiff_const.add (tangInc m).contDiff).contDiffAt
    have hcomp := TauCeti.leviForm_comp_apply (g := ι_t) (b := t • z₀)
      (hr₁_cd.contDiffAt (isOpen_ball.mem_nhds hξB)) hι_cd v' v'
    rw [hι_t_at, hι_t_fd_c.fderiv, hr₁_comp_ι] at hcomp
    have hconst : TauCeti.leviForm (fun z' ↦ -g (t • z₀) + g z') (t • z₀) =
        TauCeti.leviForm g (t • z₀) := by
      rw [show (fun z' ↦ -g (t • z₀) + g z') = (fun _ ↦ -g (t • z₀)) + g from rfl,
        TauCeti.leviForm_add contDiffAt_const hg_an_tz.contDiffAt]
      ext u w
      apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
    rw [hconst] at hcomp
    exact hcomp.symm
  let a : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r₁ ξt) e₀
  let b : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r₁ ξt) (tangInc m v')
  have ha_re : a.re = 1 := by
    have h1 := fderiv_graphDefFn_single_zero hφ₁_an hξB
    simpa [a, StrongDual.extendRCLike_apply, r₁, e₀] using h1
  have ha_norm : 1 ≤ ‖a‖ := by
    have h := Complex.abs_re_le_norm a; rw [ha_re, abs_one] at h; exact h
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha_norm; linarith
  let lam : ℂ := -b / a
  let V : EuclideanSpace ℂ (Fin (m + 2)) := lam • e₀ + tangInc m v'
  have hV_tan : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r₁ ξt) V = 0 := by
    simp only [V, map_add, map_smul, smul_eq_mul, lam]
    change (-b / a) * a + b = 0
    rw [div_mul_cancel₀ _ ha_ne]; ring
  have hlevi_V : 0 ≤ (TauCeti.leviForm r₁ ξt V V).re := hlevi ξt hξB hξ_r1 V hV_tan
  have hg_fd_eq : ∀ w', fderiv ℝ g (t • z₀) w' =
      fderiv ℝ H_low (t • z₀) w' + fderiv ℝ E (t • z₀) w' := fun w' ↦ by
    have hg_sum : g = H_low + E := funext fun z' ↦ by simp [E]
    have hH_d := (hH_an (t • z₀) (mem_univ _)).differentiableAt
    have hE_d : DifferentiableAt ℝ E (t • z₀) := hg_an_tz.differentiableAt.sub hH_d
    rw [hg_sum, fderiv_add hH_d hE_d, add_apply]
  have hE1_norm : ‖fderiv ℝ E (t • z₀)‖ ≤ max C₁ 0 * ‖z₀‖ ^ d * t ^ (d - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow] at hE1
    have ht_pow : t ^ d ≤ t ^ (d - 1) := by
      rw [show d = (d - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ht_pos.le _) ht_le1
    calc ‖fderiv ℝ E (t • z₀)‖
        ≤ C₁ * (t ^ d * ‖z₀‖ ^ d) := hE1
      _ ≤ max C₁ 0 * (t ^ d * ‖z₀‖ ^ d) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₁ 0 * (t ^ (d - 1) * ‖z₀‖ ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_pow (by positivity))
            (le_max_right _ _)
      _ = max C₁ 0 * ‖z₀‖ ^ d * t ^ (d - 1) := by ring
  have hb_norm : ‖b‖ ≤ B_lam * t ^ (d - 1) := by
    have hb_eq : b = (fderiv ℝ g (t • z₀) v' : ℂ) - I * (fderiv ℝ g (t • z₀) (I • v') : ℂ) := by
      dsimp only [b]
      rw [StrongDual.extendRCLike_apply, RCLike.I_to_complex, ← map_smul,
        hfd_tang v', hfd_tang (I • v')]
      rfl
    have hbound_w : ∀ w' : EuclideanSpace ℂ (Fin (m + 1)), ‖w'‖ = ‖v'‖ →
        |fderiv ℝ g (t • z₀) w'| ≤
          (‖fderiv ℝ H_low z₀ w'‖ + max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖) * t ^ (d - 1) := fun w' hw' ↦ by
      rw [hg_fd_eq w', fderiv_realHomog (by omega)
        (fun z ↦ (hH_an z (mem_univ _)).differentiableAt) hH_hom ht_pos z₀ w']
      have h1 : |t ^ (d - 1) * fderiv ℝ H_low z₀ w'| =
          ‖fderiv ℝ H_low z₀ w'‖ * t ^ (d - 1) := by
        rw [abs_mul, abs_of_pos (pow_pos ht_pos _), Real.norm_eq_abs, mul_comm]
      have h2 : |fderiv ℝ E (t • z₀) w'| ≤ max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖ * t ^ (d - 1) := by
        have hle := (fderiv ℝ E (t • z₀)).le_opNorm w'
        rw [Real.norm_eq_abs, hw'] at hle
        calc |fderiv ℝ E (t • z₀) w'| ≤ ‖fderiv ℝ E (t • z₀)‖ * ‖v'‖ := hle
          _ ≤ (max C₁ 0 * ‖z₀‖ ^ d * t ^ (d - 1)) * ‖v'‖ :=
              mul_le_mul_of_nonneg_right hE1_norm (norm_nonneg v')
          _ = max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖ * t ^ (d - 1) := by ring
      calc |t ^ (d - 1) * fderiv ℝ H_low z₀ w' + fderiv ℝ E (t • z₀) w'|
          ≤ |t ^ (d - 1) * fderiv ℝ H_low z₀ w'| + |fderiv ℝ E (t • z₀) w'| := abs_add_le _ _
        _ ≤ ‖fderiv ℝ H_low z₀ w'‖ * t ^ (d - 1) +
              max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖ * t ^ (d - 1) := add_le_add h1.le h2
        _ = (‖fderiv ℝ H_low z₀ w'‖ + max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖) * t ^ (d - 1) := by ring
    have hb1 := hbound_w v' rfl
    have hb2 := hbound_w (I • v') (by rw [norm_smul, Complex.norm_I, one_mul])
    calc ‖b‖ = ‖(fderiv ℝ g (t • z₀) v' : ℂ) - I * (fderiv ℝ g (t • z₀) (I • v') : ℂ)‖ := by
            rw [hb_eq]
      _ ≤ ‖(fderiv ℝ g (t • z₀) v' : ℂ)‖ + ‖I * (fderiv ℝ g (t • z₀) (I • v') : ℂ)‖ :=
            norm_sub_le _ _
      _ = |fderiv ℝ g (t • z₀) v'| + |fderiv ℝ g (t • z₀) (I • v')| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖fderiv ℝ H_low z₀ v'‖ + max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖) * t ^ (d - 1) +
          (‖fderiv ℝ H_low z₀ (I • v')‖ + max C₁ 0 * ‖z₀‖ ^ d * ‖v'‖) * t ^ (d - 1) :=
            add_le_add hb1 hb2
      _ = B_lam * t ^ (d - 1) := by dsimp only [B_lam]; ring
  have hlam_norm : ‖lam‖ ≤ B_lam * t ^ (d - 1) := by
    rw [norm_div, norm_neg]
    exact (div_le_self (norm_nonneg b) ha_norm).trans hb_norm
  have hL_symm := TauCeti.isSymm_leviForm (hr₁_cd.contDiffAt (isOpen_ball.mem_nhds hξB))
  have hV_exp : (TauCeti.leviForm r₁ ξt V V).re =
      (TauCeti.leviForm r₁ ξt (tangInc m v') (tangInc m v')).re +
      2 * (conj lam * TauCeti.leviForm r₁ ξt e₀ (tangInc m v')).re +
      ‖lam‖ ^ 2 * (TauCeti.leviForm r₁ ξt e₀ e₀).re := by
    let L := TauCeti.leviForm r₁ ξt
    have h1 : L (lam • e₀ + tangInc m v') (lam • e₀ + tangInc m v') =
        (conj lam * lam) * L e₀ e₀ + conj lam * L e₀ (tangInc m v') +
        lam * L (tangInc m v') e₀ + L (tangInc m v') (tangInc m v') := by
      simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      ring
    have hconj_cross : (lam * L (tangInc m v') e₀).re =
        (conj lam * L e₀ (tangInc m v')).re := by
      have hsym : L (tangInc m v') e₀ = conj (L e₀ (tangInc m v')) := by
        simpa [L] using (hL_symm.eq e₀ (tangInc m v')).symm
      rw [hsym, ← Complex.conj_re (lam * conj (L e₀ (tangInc m v'))), map_mul, Complex.conj_conj]
    have hlam_sq : conj lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, hlam_sq, Complex.re_ofReal_mul, hconj_cross] at hre
    change (L (lam • e₀ + tangInc m v') (lam • e₀ + tangInc m v')).re = _
    linarith
  have hB_le : ∀ u w : EuclideanSpace ℂ (Fin (m + 2)),
      ‖TauCeti.leviForm r₁ ξt u w‖ ≤ M₂ * ‖u‖ * ‖w‖ := fun u w ↦ by
    let B := fderiv ℝ (fderiv ℝ r₁) ξt
    have hle_B : ∀ x y, |B x y| ≤ M₂ * ‖x‖ * ‖y‖ := fun x y ↦ by
      have h1 := B.le_opNorm₂ x y; rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD2 (norm_nonneg x)) (norm_nonneg y))
    have hre_le : |(TauCeti.leviForm r₁ ξt u w).re| ≤ M₂ * ‖u‖ * ‖w‖ / 2 := by
      rw [TauCeti.re_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 := hle_B u w
      have h2 := hle_B (I • u) (I • w)
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul] at h2
      linarith [abs_add_le (B u w) (B (I • u) (I • w))]
    have him_le : |(TauCeti.leviForm r₁ ξt u w).im| ≤ M₂ * ‖u‖ * ‖w‖ / 2 := by
      rw [TauCeti.im_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 := hle_B u (I • w)
      have h2 := hle_B (I • u) w
      rw [norm_smul, Complex.norm_I, one_mul] at h1 h2
      linarith [abs_sub (B (I • u) w) (B u (I • w))]
    linarith [Complex.norm_le_abs_re_add_abs_im (TauCeti.leviForm r₁ ξt u w)]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hinc_norm : ‖tangInc m v'‖ = ‖v'‖ := by
    have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (tangInc m v')
    simp only [tangInc_ofLp_zero, norm_zero, sq, zero_mul, zero_add, euclideanTail_tangInc] at hsq
    nlinarith [norm_nonneg (tangInc m v'), norm_nonneg v']
  have hcross_le : |2 * (conj lam * TauCeti.leviForm r₁ ξt e₀ (tangInc m v')).re| ≤
      2 * M₂ * ‖lam‖ * ‖v'‖ := by
    have h1 := Complex.abs_re_le_norm (conj lam * TauCeti.leviForm r₁ ξt e₀ (tangInc m v'))
    rw [norm_mul, Complex.norm_conj] at h1
    have h2 := hB_le e₀ (tangInc m v'); rw [he₀_norm, hinc_norm, mul_one] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [norm_nonneg lam]
  have hdiag_le : |‖lam‖ ^ 2 * (TauCeti.leviForm r₁ ξt e₀ e₀).re| ≤ M₂ * ‖lam‖ ^ 2 / 2 := by
    have h1 := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
      (fderiv ℝ (fderiv ℝ r₁) ξt) e₀
    rw [← TauCeti.leviForm_def, he₀_norm, one_pow, mul_one] at h1
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖lam‖)]
    have h2 : |(TauCeti.leviForm r₁ ξt e₀ e₀).re| ≤ M₂ / 2 := h1.trans (by linarith)
    nlinarith [sq_nonneg ‖lam‖]
  have hg_levi_split : (TauCeti.leviForm g (t • z₀) v' v').re =
      t ^ (d - 2) * (TauCeti.leviForm H_low z₀ v' v').re +
      (TauCeti.leviForm E (t • z₀) v' v').re := by
    have hg_sum : g = H_low + E := funext fun z' ↦ by simp [E]
    have hE_cd_tz := hg_an_tz.contDiffAt.sub hH_cd.contDiffAt
    rw [hg_sum, TauCeti.leviForm_add hH_cd.contDiffAt hE_cd_tz]
    simp only [LinearMap.add_apply, Complex.add_re]
    rw [re_leviForm_realHomog hd hH_cd hH_hom ht_pos z₀ v']
  have hE2_levi : |(TauCeti.leviForm E (t • z₀) v' v').re| ≤
      max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 * t ^ (d - 1) := by
    have h1 := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
      (fderiv ℝ (fderiv ℝ E) (t • z₀)) v'
    rw [← TauCeti.leviForm_def] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow] at hE2
    have h2 : ‖fderiv ℝ (fderiv ℝ E) (t • z₀)‖ ≤ max C₂ 0 * ‖z₀‖ ^ (d - 1) * t ^ (d - 1) := by
      calc ‖fderiv ℝ (fderiv ℝ E) (t • z₀)‖
          ≤ C₂ * (t ^ (d - 1) * ‖z₀‖ ^ (d - 1)) := hE2
        _ ≤ max C₂ 0 * (t ^ (d - 1) * ‖z₀‖ ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = max C₂ 0 * ‖z₀‖ ^ (d - 1) * t ^ (d - 1) := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v'‖)
    linarith
  have ht_d1 : t ^ (d - 1) = t ^ (d - 2) * t := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  have hlam_sq_le : ‖lam‖ ^ 2 ≤ B_lam ^ 2 * t ^ (d - 1) := by
    have h1 : ‖lam‖ ^ 2 ≤ (B_lam * t ^ (d - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlam_norm 2
    have h2 : (t ^ (d - 1)) ^ 2 ≤ t ^ (d - 1) := by
      rw [sq]
      exact mul_le_of_le_one_left (pow_nonneg ht_pos.le _) (pow_le_one₀ ht_pos.le ht_le1)
    calc ‖lam‖ ^ 2 ≤ B_lam ^ 2 * (t ^ (d - 1)) ^ 2 := by simpa [mul_pow] using h1
      _ ≤ B_lam ^ 2 * t ^ (d - 1) := mul_le_mul_of_nonneg_left h2 (sq_nonneg B_lam)
  have hcomb : 0 ≤ t ^ (d - 2) * ((TauCeti.leviForm H_low z₀ v' v').re +
      (max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 +
        M₂ * (2 * B_lam * ‖v'‖ + B_lam ^ 2 / 2)) * t) := by
    rw [hV_exp, hlevi_tang, hg_levi_split] at hlevi_V
    have hcross_bnd : 2 * (conj lam * TauCeti.leviForm r₁ ξt e₀ (tangInc m v')).re ≤
        2 * M₂ * B_lam * ‖v'‖ * t ^ (d - 1) := by
      have hc := (abs_le.mp hcross_le).2
      have hstep : 2 * M₂ * ‖lam‖ * ‖v'‖ ≤ 2 * M₂ * (B_lam * t ^ (d - 1)) * ‖v'‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlam_norm (by linarith)) (norm_nonneg v')
      linarith
    have hdiag_bnd : ‖lam‖ ^ 2 * (TauCeti.leviForm r₁ ξt e₀ e₀).re ≤
        M₂ * (B_lam ^ 2 / 2) * t ^ (d - 1) := by
      have hd' := (abs_le.mp hdiag_le).2
      have hstep := mul_le_mul_of_nonneg_left hlam_sq_le hM₂_nn
      linarith
    have hE_bnd := (abs_le.mp hE2_levi).2
    have hK_eq : t ^ (d - 2) * ((max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 +
        M₂ * (2 * B_lam * ‖v'‖ + B_lam ^ 2 / 2)) * t) =
        max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 * t ^ (d - 1) +
        2 * M₂ * B_lam * ‖v'‖ * t ^ (d - 1) + M₂ * (B_lam ^ 2 / 2) * t ^ (d - 1) := by
      rw [show t ^ (d - 2) * ((max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 +
          M₂ * (2 * B_lam * ‖v'‖ + B_lam ^ 2 / 2)) * t) =
          (max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 +
          M₂ * (2 * B_lam * ‖v'‖ + B_lam ^ 2 / 2)) * (t ^ (d - 2) * t) by ring, ← ht_d1]
      ring
    linarith
  exact nonneg_of_mul_nonneg_right hcomb (pow_pos ht_pos (d - 2))

/-- **Boundary PSH blowup lemma.** If `φ₁` is real-analytic on `ball 0 ρ` (`ρ > 0`),
`φ₁ (0, 0) = 0`, `fderiv ℝ φ₁ (0, 0) = 0`, `graphDefFn φ₁` is Levi-pseudoconvex on
`{graphDefFn φ₁ = 0} ∩ ball 0 ρ`, and `φ₁ (0, z') = H_low z' + O(‖z'‖ ^ (d + 1))` for a
real-analytic homogeneous function `H_low` of degree `d ≥ 2`, then `H_low` is plurisubharmonic on
all of `ℂ^{m+1}`. -/
theorem isPlurisubharmonicOn_lowestHomogeneous {m d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 < ρ) {φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hφ₁0 : φ₁ (0, 0) = 0)
    (hlevi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ, graphDefFn φ₁ w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ₁) w v v).re)
    {H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hH_an : AnalyticOnNhd ℝ H_low univ)
    (hH_hom : ∀ t : ℝ, 0 < t → ∀ z', H_low (t • z') = t ^ d * H_low z')
    (hO : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      (fun z' ↦ φ₁ (0, z') - H_low z') (fun z' ↦ ‖z'‖ ^ (d + 1))) :
    IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ := by
  have hH_cd : ContDiff ℝ 2 H_low :=
    contDiffOn_univ.mp (hH_an.contDiffOn uniqueDiffOn_univ)
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hH_cd.contDiffOn).2 ?_
  intro z₀ _ v'
  let r₁ := graphDefFn φ₁
  let g : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ φ₁ (0, z')
  let E : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ g z' - H_low z'
  have hg_an0 : AnalyticAt ℝ g 0 :=
    (hφ₁_an (0, 0) (mem_ball_self hρ)).comp_of_eq
      (analyticAt_const.prod
        (analyticAt_id (𝕜 := ℝ) (z := (0 : EuclideanSpace ℂ (Fin (m + 1)))))) rfl
  have hE_an0 : AnalyticAt ℝ E 0 := hg_an0.sub (hH_an 0 (mem_univ _))
  obtain ⟨hE_d1, hE_d2⟩ := analyticAt_deriv_isBigO_of_isBigO hE_an0 (by omega : 2 ≤ d + 1) hO
  have hE_d1' : fderiv ℝ E =O[𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1)))] (fun z' ↦ ‖z'‖ ^ d) := by
    simpa using hE_d1
  have hE_d2' : fderiv ℝ (fderiv ℝ E) =O[𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1)))]
      (fun z' ↦ ‖z'‖ ^ (d - 1)) := by
    simpa using hE_d2
  let ξ : ℝ → EuclideanSpace ℂ (Fin (m + 2)) := fun t ↦
    (normalSplitCLE (m + 1)).symm (((-g (t • z₀) : ℝ) : ℂ), t • z₀)
  have hξ_cont0 : ContinuousAt ξ 0 := by
    have hg_c : ContinuousAt (fun t : ℝ ↦ g (t • z₀)) 0 :=
      hg_an0.continuousAt.comp_of_eq (continuousAt_id.smul continuousAt_const) (by simp)
    exact ((normalSplitCLE (m + 1)).symm.continuous.continuousAt).comp
      ((Complex.continuous_ofReal.continuousAt.comp hg_c.neg).prodMk
        (continuousAt_id.smul continuousAt_const))
  have hξ0 : ξ 0 = 0 := by
    apply (normalSplitCLE (m + 1)).injective
    apply Prod.ext <;> simp [ξ, g, hφ₁0]
  have hξ_tendsto : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 2)))) := by
    simpa [hξ0] using hξ_cont0.tendsto.mono_left nhdsWithin_le_nhds
  have htz_tendsto : Tendsto (fun t : ℝ ↦ t • z₀) (𝓝[>] (0 : ℝ))
      (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1)))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t • z₀) 0 := continuousAt_id.smul continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hr₁_cd : ContDiffOn ℝ 2 r₁ (ball 0 ρ) :=
    (analyticOnNhd_graphDefFn hφ₁_an).contDiffOn isOpen_ball.uniqueDiffOn
  have hD2_cont0 : ContinuousAt (fderiv ℝ (fderiv ℝ r₁)) 0 :=
    ((hr₁_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen
      isOpen_ball (m := 0) le_rfl).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hD2_bdd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖fderiv ℝ (fderiv ℝ r₁) (ξ t)‖ ≤ ‖fderiv ℝ (fderiv ℝ r₁) 0‖ + 1 := by
    have h1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℂ (Fin (m + 2))),
        ‖fderiv ℝ (fderiv ℝ r₁) w‖ < ‖fderiv ℝ (fderiv ℝ r₁) 0‖ + 1 :=
      (hD2_cont0.norm).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hξ_tendsto.eventually h1] with t ht
    exact ht.le
  have hEd1_t := hE_d1'.comp_tendsto htz_tendsto
  have hEd2_t := hE_d2'.comp_tendsto htz_tendsto
  rw [Asymptotics.isBigO_iff] at hEd1_t hEd2_t
  obtain ⟨C₁, hC₁⟩ := hEd1_t
  obtain ⟨C₂, hC₂⟩ := hEd2_t
  have hξ_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ξ t ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ :=
    hξ_tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have htz_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t • z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ :=
    htz_tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hpos_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ r₁) 0‖ + 1
  let B_lam : ℝ := ‖fderiv ℝ H_low z₀ v'‖ + ‖fderiv ℝ H_low z₀ (I • v')‖ +
    max C₁ 0 * ‖z₀‖ ^ d * (2 * ‖v'‖)
  let K_err : ℝ := max C₂ 0 * ‖z₀‖ ^ (d - 1) * ‖v'‖ ^ 2 / 2 +
    M₂ * (2 * B_lam * ‖v'‖ + B_lam ^ 2 / 2)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (TauCeti.leviForm H_low z₀ v' v').re + K_err * t := by
    filter_upwards [hξ_ball, htz_ball, hD2_bdd, hC₁, hC₂, hpos_small] with
      t hξB htzB hD2 hE1 hE2 ⟨ht_pos, ht_le1⟩
    dsimp only [Function.comp_apply] at hE1 hE2
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hE1 hE2
    exact blowup_step_nonneg hd hφ₁_an hlevi hH_an hH_cd hH_hom z₀ v' hr₁_cd
      (by positivity : (0 : ℝ) ≤ M₂) ht_pos ht_le1 hξB htzB hD2 hE1 hE2
  have htend : Tendsto (fun t : ℝ ↦ (TauCeti.leviForm H_low z₀ v' v').re + K_err * t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((TauCeti.leviForm H_low z₀ v' v').re + K_err * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto htend hbound

end LowestHomogBlowupSec

/-! ### Master Reduction from Outward Bumping to Local Bumpability and Model Containment -/

section MasterReductionSec

/-- Pulling back a pseudoconvex domain by a unitary affine map `z ↦ U (z - p)` preserves
pseudoconvexity. -/
theorem isPseudoconvex_preimage_affine_isometry {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (p : EuclideanSpace ℂ (Fin n)) {Ω_b : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsPseudoconvex Ω_b) :
    IsPseudoconvex ((fun z ↦ U (z - p)) ⁻¹' Ω_b) := by
  let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ U (z - p)
  let A_inv : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ U.symm w + p
  have hA_eq : A = fun z ↦ U z - U p := funext fun z ↦ map_sub U z p
  have hA_cont : Continuous A := by
    rw [hA_eq]; exact U.continuous.sub continuous_const
  have hA_inv_cont : Continuous A_inv := U.symm.continuous.add continuous_const
  have hA_cd : ContDiff ℂ 2 A := by
    rw [hA_eq]; exact U.toContinuousLinearEquiv.contDiff.sub contDiff_const
  obtain ⟨hopen, ψ, hcont, hpsh, hexh⟩ := isPseudoconvex_iff.mp hΩ
  have hpre_open : IsOpen (A ⁻¹' Ω_b) := hopen.preimage hA_cont
  refine isPseudoconvex_iff.mpr ⟨hpre_open, ψ ∘ A,
    hcont.comp hA_cont.continuousOn (mapsTo_preimage A Ω_b),
    isPlurisubharmonicOn_comp_contDiffOn hpre_open hopen hA_cd.contDiffOn
      (mapsTo_preimage A Ω_b) hcont hpsh, fun c ↦ ?_⟩
  have hset : {z ∈ A ⁻¹' Ω_b | (ψ ∘ A) z ≤ c} = A_inv '' {w ∈ Ω_b | ψ w ≤ c} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_image]
    constructor
    · rintro ⟨hzΩ, hzψ⟩
      exact ⟨A z, ⟨hzΩ, hzψ⟩, by simp [A, A_inv]⟩
    · rintro ⟨w, ⟨hwΩ, hwψ⟩, rfl⟩
      have hAw : A (A_inv w) = w := by simp [A, A_inv]
      rw [hAw]
      exact ⟨hwΩ, hwψ⟩
  rw [hset]
  exact (hexh c).image hA_inv_cont

/-- Squared norm on `ℂ^{m+1}` expanded in real and imaginary coordinates. -/
private lemma norm_sq_eq_sum_re_im {m : ℕ} (z' : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖z'‖ ^ 2 = ∑ i : Fin (m + 1), ((z'.ofLp i).re ^ 2 + (z'.ofLp i).im ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `z' ↦ ‖z'‖ ^ (2 * M)` is globally real-analytic on `ℂ^{m+1}`. -/
theorem analyticOnNhd_norm_pow_two_mul {m : ℕ} (M : ℕ) :
    AnalyticOnNhd ℝ (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖z'‖ ^ (2 * M)) univ := by
  have heq : (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖z'‖ ^ (2 * M)) =
      fun z' ↦ (∑ i : Fin (m + 1), ((z'.ofLp i).re ^ 2 + (z'.ofLp i).im ^ 2)) ^ M := by
    funext z'; rw [pow_mul, norm_sq_eq_sum_re_im]
  rw [heq]
  refine (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ ?_).pow M
  have hcoord : AnalyticOnNhd ℝ (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ z'.ofLp i) univ :=
    fun z' _ ↦ ((EuclideanSpace.proj i).restrictScalars ℝ).analyticAt z'
  have hre : AnalyticOnNhd ℝ (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ (z'.ofLp i).re) univ :=
    fun z' _ ↦ (Complex.reCLM.analyticAt _).comp (hcoord z' (mem_univ _))
  have him : AnalyticOnNhd ℝ (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ (z'.ofLp i).im) univ :=
    fun z' _ ↦ (Complex.imCLM.analyticAt _).comp (hcoord z' (mem_univ _))
  exact (hre.pow 2).add (him.pow 2)

/-- Explicit real Fréchet derivative of `z' ↦ ‖z'‖ ^ 2` on `ℂ^{m+1}`. -/
private lemma hasFDerivAt_norm_sq_euclidean {m : ℕ} (z' : EuclideanSpace ℂ (Fin (m + 1))) :
    HasFDerivAt (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2)
      ((2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ z').restrictScalars ℝ))) z' := by
  have heq : (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2) =
      fun u ↦ ∑ i : Fin (m + 1), ((u.ofLp i).re ^ 2 + (u.ofLp i).im ^ 2) :=
    funext norm_sq_eq_sum_re_im
  rw [heq]
  let L_i : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℝ := fun i ↦
    (2 * (z'.ofLp i).re) • (Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)) +
    (2 * (z'.ofLp i).im) • (Complex.imCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ))
  have hsum : HasFDerivAt
      (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦
        ∑ i : Fin (m + 1), ((u.ofLp i).re ^ 2 + (u.ofLp i).im ^ 2))
      (∑ i : Fin (m + 1), L_i i) z' := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    let r_i : EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℝ :=
      Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
    let im_i : EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℝ :=
      Complex.imCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
    have hr := (hasDerivAt_pow 2 (r_i z')).comp_hasFDerivAt z' r_i.hasFDerivAt
    have him := (hasDerivAt_pow 2 (im_i z')).comp_hasFDerivAt z' im_i.hasFDerivAt
    refine (hr.add him).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [L_i, r_i, im_i]
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, L_i,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
  change ∑ i : Fin (m + 1),
      (2 * (z'.ofLp i).re * (v.ofLp i).re + 2 * (z'.ofLp i).im * (v.ofLp i).im) =
    2 * (⟪z', v⟫).re
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Operator-norm bound `‖Df(z')‖ ≤ 2 * M * ‖z'‖ ^ (2 * M - 1)` for `f(z') = ‖z'‖ ^ (2 * M)`. -/
theorem norm_fderiv_norm_pow_two_mul_le {m M : ℕ} (hM : 1 ≤ M)
    (z' : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖fderiv ℝ (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) z'‖ ≤
      2 * (M : ℝ) * ‖z'‖ ^ (2 * M - 1) := by
  have heq : (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) =
      (fun t : ℝ ↦ t ^ M) ∘ (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2) := by
    funext u; simp [pow_mul]
  rw [heq]
  have hfd := (hasDerivAt_pow M (‖z'‖ ^ 2)).comp_hasFDerivAt z' (hasFDerivAt_norm_sq_euclidean z')
  rw [hfd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs]
  change |((M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1)) * (2 * (⟪z', v⟫).re)| ≤
    2 * (M : ℝ) * ‖z'‖ ^ (2 * M - 1) * ‖v‖
  have hinner : |(⟪z', v⟫).re| ≤ ‖z'‖ * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm z' v)
  have hpow : (‖z'‖ ^ 2) ^ (M - 1) * ‖z'‖ = ‖z'‖ ^ (2 * M - 1) := by
    rw [← pow_mul, ← pow_succ]
    congr 1; omega
  have hnn : 0 ≤ (M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1) * 2 := by positivity
  calc |((M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1)) * (2 * (⟪z', v⟫).re)|
      = ((M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1) * 2) * |(⟪z', v⟫).re| := by
        rw [show ((M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1)) * (2 * (⟪z', v⟫).re) =
            ((M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1) * 2) * (⟪z', v⟫).re by ring,
          abs_mul, abs_of_nonneg hnn]
    _ ≤ ((M : ℝ) * (‖z'‖ ^ 2) ^ (M - 1) * 2) * (‖z'‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hinner hnn
    _ = 2 * (M : ℝ) * ((‖z'‖ ^ 2) ^ (M - 1) * ‖z'‖) * ‖v‖ := by ring
    _ = 2 * (M : ℝ) * ‖z'‖ ^ (2 * M - 1) * ‖v‖ := by rw [hpow]

/-- Lower bound on the Levi form of `z' ↦ ‖z'‖ ^ (2 * M)` on `ℂ^{m+1}`. -/
theorem re_leviForm_norm_pow_two_mul {m M : ℕ} (hM : 1 ≤ M)
    (z' v' : EuclideanSpace ℂ (Fin (m + 1))) :
    (M : ℝ) * ‖z'‖ ^ (2 * M - 2) * ‖v'‖ ^ 2 ≤
      (TauCeti.leviForm (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) z' v' v').re := by
  have heq : (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) =
      (fun t : ℝ ↦ t ^ M) ∘ (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2) := by
    funext u; simp [pow_mul]
  rw [heq]
  have hφ_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ M) (‖z'‖ ^ 2) :=
    (contDiff_id.pow M).contDiffAt
  have hf_cd : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2) z' :=
    ((analyticOnNhd_norm_pow_two_mul 1) z' (mem_univ _)).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp)
  have hd1 : deriv (fun t : ℝ ↦ t ^ M) = fun t : ℝ ↦ (M : ℝ) * t ^ (M - 1) := by
    funext t; exact (hasDerivAt_pow M t).deriv
  have hφ2 : 0 ≤ iteratedDeriv 2 (fun t : ℝ ↦ t ^ M) (‖z'‖ ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    rcases eq_or_lt_of_le hM with rfl | hM2
    · simp
    · have hd2 : HasDerivAt (fun t : ℝ ↦ (M : ℝ) * t ^ (M - 1))
          ((M : ℝ) * ((M - 1 : ℕ) * (‖z'‖ ^ 2) ^ (M - 1 - 1))) (‖z'‖ ^ 2) :=
        (hasDerivAt_pow (M - 1) (‖z'‖ ^ 2)).const_mul (M : ℝ)
      rw [hd2.deriv]
      positivity
  have hmain := TauCeti.le_re_leviForm_scalar_comp_apply_self
    (φ := fun t : ℝ ↦ t ^ M) (f := fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2)
    hφ_cd hf_cd hφ2 v'
  rw [hd1, TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K] at hmain
  have hre : ((RCLike.ofReal (K := ℂ) ‖v'‖) ^ 2).re = ‖v'‖ ^ 2 := by
    rw [← map_pow]; exact RCLike.ofReal_re (K := ℂ) _
  dsimp only at hmain
  rw [hre] at hmain
  have hpow : (‖z'‖ ^ 2) ^ (M - 1) = ‖z'‖ ^ (2 * M - 2) := by
    rw [← pow_mul]
    congr 1; omega
  rwa [hpow] at hmain

/-- Helper: given a `GraphNormalForm` and a real-analytic Levi-pseudoconvex outward bumping `φ₁`,
produces `Complex.IsLocallyBumpableAt Ω p`. -/
theorem isLocallyBumpableAt_of_outward_bumping {m L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (G : GraphNormalForm m L Ω p) (hp : p ∈ frontier Ω)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ G.ρ)
    {φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁))
    (hφ₁0 : φ₁ (0, 0) = 0)
    (hφ₁_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
      graphDefFn φ₁ w = 0 → ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ₁) w v v).re)
    (hdom : ∃ (c₀ : ℝ) (N_b : ℕ), 0 < c₀ ∧
      ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁,
        c₀ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ N_b ≤ G.φ q - φ₁ q) :
    IsLocallyBumpableAt Ω p := by
  obtain ⟨c₀, N_b, hc₀, hdom_q⟩ := hdom
  let r₁ := graphDefFn φ₁
  have hr₁_an : AnalyticOnNhd ℝ r₁ (ball 0 ρ₁) := analyticOnNhd_graphDefFn hφ₁_an
  have hr₁0 : r₁ 0 = 0 := by simp [r₁, hφ₁0]
  have hr₁_cont0 : ContinuousAt r₁ 0 := (hr₁_an 0 (mem_ball_self hρ₁)).continuousAt
  obtain ⟨ρ_s, hρ_s_pos, hρ_s_small⟩ := Metric.eventually_nhds_iff_ball.mp
    (hr₁_cont0.tendsto.eventually (by rw [hr₁0]; exact Metric.ball_mem_nhds (0 : ℝ) (half_pos hρ₁)))
  let ρ_b : ℝ := min (ρ₁ / 3) ρ_s
  have hρ_b_pos : 0 < ρ_b := lt_min (by linarith) hρ_s_pos
  have hsub_b : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_b ⊆ ball 0 ρ₁ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have hproj_b : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_b, r₁ w < 0 →
      w + ((-r₁ w : ℝ) : ℂ) • EuclideanSpace.single 0 1 ∈ ball 0 ρ₁ := by
    intro w hw _
    have hw_lt : ‖w‖ < ρ₁ / 3 := (mem_ball_zero_iff.mp hw).trans_le (min_le_left _ _)
    have hw_s : w ∈ ball 0 ρ_s :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _))
    have hrw_lt : |r₁ w| < ρ₁ / 2 := by
      simpa [Real.dist_eq, sub_zero] using hρ_s_small w hw_s
    rw [mem_ball_zero_iff]
    calc ‖w + ((-r₁ w : ℝ) : ℂ) • EuclideanSpace.single 0 1‖
        ≤ ‖w‖ + ‖((-r₁ w : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)‖ :=
          norm_add_le _ _
      _ = ‖w‖ + |r₁ w| := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            show ‖(EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ))‖ = 1 by simp, mul_one]
      _ < ρ₁ / 3 + ρ₁ / 2 := add_lt_add hw_lt hrw_lt
      _ < ρ₁ := by linarith
  let Ω_b : Set (EuclideanSpace ℂ (Fin (m + 2))) := {w ∈ ball 0 ρ_b | r₁ w < 0}
  have hΩ_b_psc : IsPseudoconvex Ω_b :=
    isPseudoconvex_graph_sublevel hρ_b_pos (hr₁_an.contDiffOn isOpen_ball.uniqueDiffOn) hsub_b
      (fun w _ t _ ↦ graphDefFn_add_real_single_zero φ₁ w t) hproj_b hφ₁_levi
  have h0_front : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier Ω_b :=
    zero_mem_frontier_graph_sublevel hρ_b_pos
      (hr₁_an.continuousOn.mono (ball_subset_closedBall.trans hsub_b))
      (fun t _ ↦ by
        have h := graphDefFn_add_real_single_zero φ₁ 0 t
        simpa [r₁, graphDefFn_apply, hφ₁0] using h)
  let A : EuclideanSpace ℂ (Fin (m + 2)) ≃ₜ EuclideanSpace ℂ (Fin (m + 2)) :=
    (Homeomorph.subRight p).trans G.U.toHomeomorph
  have hA_apply : ∀ z, A z = G.U (z - p) := fun _ ↦ rfl
  have hA_symm : ∀ w, A.symm w = G.U.symm w + p := fun w ↦ by
    simp [A]
  refine ⟨A ⁻¹' ball 0 ρ_b, A ⁻¹' Ω_b, hp, isOpen_ball.preimage A.continuous, ?_, ?_, ?_, ?_⟩
  · simpa [hA_apply] using mem_ball_self (x := (0 : EuclideanSpace ℂ (Fin (m + 2)))) hρ_b_pos
  · exact isPseudoconvex_preimage_affine_isometry G.U p hΩ_b_psc
  · rw [← A.preimage_frontier]
    simpa [hA_apply] using h0_front
  · rintro z ⟨⟨hz_cl, hzp⟩, hzU⟩
    have hw_b : A z ∈ ball 0 ρ_b := hzU
    have hw_ρ₁ : A z ∈ ball 0 ρ₁ := hsub_b (ball_subset_closedBall hw_b)
    have hw_G : A z ∈ ball 0 G.ρ :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw_ρ₁).trans_le hρ₁_le)
    have hw_ne : A z ≠ 0 := by
      intro h0
      apply hzp
      have h1 : A.symm (A z) = A.symm 0 := congrArg A.symm h0
      rw [Homeomorph.symm_apply_apply, hA_symm, map_zero, zero_add] at h1
      exact h1
    -- By continuity of `graphDefFn G.φ` and `G.hcut`, `z ∈ closure Ω` implies
    -- `graphDefFn G.φ (A z) ≤ 0`.
    have hrG_le : graphDefFn G.φ (A z) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hcont_z : ContinuousAt (fun x ↦ graphDefFn G.φ (A x)) z :=
        ((analyticOnNhd_graphDefFn G.hφ_an (A z) hw_G).continuousAt).comp A.continuous.continuousAt
      have hopen_pos : ∀ᶠ x in 𝓝 z, A x ∈ ball 0 G.ρ ∧ 0 < graphDefFn G.φ (A x) :=
        Filter.Eventually.and
          (A.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw_G))
          (hcont_z.eventually (Ioi_mem_nhds hpos))
      have hdisj : {x | A x ∈ ball 0 G.ρ ∧ 0 < graphDefFn G.φ (A x)} ∈ 𝓝 z := hopen_pos
      obtain ⟨y, hy_pos, hyΩ⟩ := mem_closure_iff_nhds.mp hz_cl _ hdisj
      have hlt := (G.hcut (A y) hy_pos.1).mp (by simpa [hA_apply] using hyΩ)
      exact not_lt_of_ge (le_of_lt hy_pos.2) hlt
    refine ⟨hw_b, ?_⟩
    let q : ℝ × EuclideanSpace ℂ (Fin (m + 1)) := ((A z).ofLp 0 |>.im, euclideanTail (A z))
    have hq_ball : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁ :=
      imTail_mem_ball hw_ρ₁
    by_cases hq0 : q = 0
    · have hq1 : ((A z).ofLp 0).im = 0 := congrArg Prod.fst hq0
      have hq2 : euclideanTail (A z) = 0 := congrArg Prod.snd hq0
      have hre_ne : ((A z).ofLp 0).re ≠ 0 := by
        intro hre0
        apply hw_ne
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact Complex.ext hre0 hq1
        · have := congrArg (fun v : EuclideanSpace ℂ (Fin (m + 1)) ↦ v.ofLp j) hq2
          simpa [euclideanTail_def] using this
      have hre_le : ((A z).ofLp 0).re ≤ 0 := by
        have h1 : graphDefFn G.φ (A z) = ((A z).ofLp 0).re := by
          change ((A z).ofLp 0).re + G.φ q = _
          rw [hq0]
          change ((A z).ofLp 0).re + G.φ (0, 0) = _
          rw [G.hφ_zero, add_zero]
        linarith
      have hre_lt : ((A z).ofLp 0).re < 0 := lt_of_le_of_ne hre_le hre_ne
      change ((A z).ofLp 0).re + φ₁ q < 0
      rw [hq0]
      change ((A z).ofLp 0).re + φ₁ (0, 0) < 0
      rw [hφ₁0, add_zero]
      exact hre_lt
    · have hsq_pos : 0 < q.1 ^ 2 + ‖q.2‖ ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg ‖q.2‖]
        have h2 : q.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg q.1, sq_nonneg ‖q.2‖])
        exact hq0 (Prod.ext h1 h2)
      have hdiff_pos : 0 < G.φ q - φ₁ q :=
        lt_of_lt_of_le (mul_pos hc₀ (pow_pos hsq_pos N_b)) (hdom_q q hq_ball)
      change ((A z).ofLp 0).re + φ₁ q < 0
      have hrG_eq : graphDefFn G.φ (A z) = ((A z).ofLp 0).re + G.φ q := rfl
      linarith

/-- Finite-sum additivity of `Complex.hermitianPart`. -/
theorem hermitianPart_finset_sum {ι : Type*} (s : Finset ι) (Q : ι → BivarMixedPoly)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (∑ j ∈ s, Q j) z = ∑ j ∈ s, hermitianPart (Q j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hermitianPart_add, ih, Finset.sum_insert ha]

/-- Finite sums of pluriharmonic-free bivariate mixed polynomials are pluriharmonic-free. -/
theorem isPluriharmonicFreeBivarPoly_finset_sum {ι : Type*} (s : Finset ι)
    {Q : ι → BivarMixedPoly} (hQ : ∀ j ∈ s, IsPluriharmonicFreeBivarPoly (Q j)) :
    IsPluriharmonicFreeBivarPoly (∑ j ∈ s, Q j) := by
  classical
  intro a ha
  rw [Finsupp.mem_support_iff] at ha
  rw [show (∑ j ∈ s, Q j) a = ∑ j ∈ s, Q j a by simp] at ha
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact hQ j hj a (Finsupp.mem_support_iff.mpr hjne)

/-- Normal-remainder estimate for `s w = phiT ((w₀).im, tail w) - phiT (0, tail w)`
when `DphiT(0) = 0`. -/
theorem isNormalRemainder_graph_slice {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {phiT : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hphiT_an : AnalyticOnNhd ℝ phiT (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hphiTd : fderiv ℝ phiT (0, 0) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 2)) in 𝓝 0,
      |phiT ((w.ofLp 0).im, euclideanTail w) - phiT (0, euclideanTail w)| ≤
        C * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖) := by
  let r₀ : ℝ := ρ / 2
  have hr₀_pos : 0 < r₀ := half_pos hρ
  have hsub : closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ ⊆ ball 0 ρ :=
    closedBall_subset_ball (half_lt_self hρ)
  have hcd2 : ContDiffOn ℝ 2 phiT (ball 0 ρ) := hphiT_an.contDiffOn isOpen_ball.uniqueDiffOn
  have hd2_cont : ContinuousOn (fun q ↦ ‖fderiv ℝ (fderiv ℝ phiT) q‖) (closedBall 0 r₀) :=
    ((hcd2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen isOpen_ball
      (m := 0) le_rfl).continuousOn.norm.mono hsub
  obtain ⟨qM, _, hqM⟩ :=
    (isCompact_closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀).exists_isMaxOn
      ⟨0, mem_closedBall_self hr₀_pos.le⟩ hd2_cont
  let M₂ : ℝ := max 1 ‖fderiv ℝ (fderiv ℝ phiT) qM‖
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- First, `‖fderiv ℝ phiT q‖ ≤ M₂ * ‖q‖` on `closedBall 0 r₀`.
  have hfd_bnd : ∀ q ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
      ‖fderiv ℝ phiT q‖ ≤ M₂ * ‖q‖ := by
    intro q hq
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ phiT) (C := M₂) (s := closedBall 0 r₀) (x := 0) (y := q)
      (fun x hx ↦ ((hcd2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero x (hsub hx)).differentiableAt (isOpen_ball.mem_nhds (hsub hx)))
      (fun x hx ↦ (hqM hx).trans (le_max_right _ _))
      (convex_closedBall _ r₀) (mem_closedBall_self hr₀_pos.le) hq
    have h0 : fderiv ℝ phiT (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) = 0 := hphiTd
    simpa [h0] using hmvt
  refine ⟨M₂, hM₂_pos, Metric.eventually_nhds_iff_ball.mpr ⟨r₀, hr₀_pos, fun w hw ↦ ?_⟩⟩
  let y : ℝ := (w.ofLp 0).im
  let z' : EuclideanSpace ℂ (Fin (m + 1)) := euclideanTail w
  have hq1_cb : (y, z') ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ :=
    ball_subset_closedBall (imTail_mem_ball hw)
  have hq0_cb : ((0 : ℝ), z') ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ := by
    rw [mem_closedBall_zero_iff] at hq1_cb ⊢
    calc ‖((0 : ℝ), z')‖ = max ‖(0 : ℝ)‖ ‖z'‖ := rfl
      _ = ‖z'‖ := by simp
      _ ≤ max ‖y‖ ‖z'‖ := le_max_right _ _
      _ = ‖(y, z')‖ := rfl
      _ ≤ r₀ := hq1_cb
  let g : ℝ → ℝ := fun t ↦ phiT (t * y, z')
  have hg_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ phiT (t * y, z') (y, 0)) t := fun t ht ↦ by
    have hpt_cb : (t * y, z') ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ := by
      rw [mem_closedBall_zero_iff] at hq1_cb ⊢
      have ht_abs : |t * y| ≤ |y| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg y) ht.2
      calc ‖(t * y, z')‖ = max |t * y| ‖z'‖ := rfl
        _ ≤ max |y| ‖z'‖ := max_le_max_right _ ht_abs
        _ = ‖(y, z')‖ := rfl
        _ ≤ r₀ := hq1_cb
    have hφ_fd := (hphiT_an _ (hsub hpt_cb)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (s * y, z')) (y, (0 : EuclideanSpace ℂ (Fin (m + 1)))) t :=
      ((hasDerivAt_id t).mul_const y |>.congr_deriv (one_mul y)).prodMk (hasDerivAt_const t z')
    exact hφ_fd.comp_hasDerivAt t hline
  have hg_bnd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ M₂ * (|y| + ‖z'‖) * |y| := fun t ht ↦ by
    have hpt_cb : (t * y, z') ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ := by
      rw [mem_closedBall_zero_iff] at hq1_cb ⊢
      have ht_abs : |t * y| ≤ |y| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg y) ht.2
      calc ‖(t * y, z')‖ = max |t * y| ‖z'‖ := rfl
        _ ≤ max |y| ‖z'‖ := max_le_max_right _ ht_abs
        _ = ‖(y, z')‖ := rfl
        _ ≤ r₀ := hq1_cb
    rw [(hg_diff t ht).deriv]
    have h1 := (fderiv ℝ phiT (t * y, z')).le_opNorm (y, (0 : EuclideanSpace ℂ (Fin (m + 1))))
    have h2 : ‖(y, (0 : EuclideanSpace ℂ (Fin (m + 1))))‖ = |y| := by simp [Prod.norm_def]
    have h3 : ‖(t * y, z')‖ ≤ |y| + ‖z'‖ := by
      have ht_abs : |t * y| ≤ |y| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg y) ht.2
      exact max_le (ht_abs.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left (abs_nonneg _))
    calc ‖fderiv ℝ phiT (t * y, z') (y, 0)‖
        ≤ ‖fderiv ℝ phiT (t * y, z')‖ * ‖(y, (0 : EuclideanSpace ℂ (Fin (m + 1))))‖ := h1
      _ ≤ (M₂ * ‖(t * y, z')‖) * |y| := by
          rw [h2]; exact mul_le_mul_of_nonneg_right (hfd_bnd _ hpt_cb) (abs_nonneg y)
      _ ≤ (M₂ * (|y| + ‖z'‖)) * |y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hM₂_pos.le) (abs_nonneg y)
      _ = M₂ * (|y| + ‖z'‖) * |y| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (x := 0) (y := 1)
    (C := M₂ * (|y| + ‖z'‖) * |y|) (fun t ht ↦ (hg_diff t ht).differentiableAt) hg_bnd
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hnorm_g : |phiT (y, z') - phiT (0, z')| ≤ M₂ * (|y| + ‖z'‖) * |y| := by
    simpa [g, Real.norm_eq_abs] using hmvt
  have hy_le : |y| ≤ ‖w.ofLp 0‖ := Complex.abs_im_le_norm (w.ofLp 0)
  have hy_sq : |y| ^ 2 ≤ ‖w.ofLp 0‖ ^ 2 := by
    nlinarith [abs_nonneg y, norm_nonneg (w.ofLp 0)]
  calc |phiT (y, z') - phiT (0, z')|
      ≤ M₂ * (|y| + ‖z'‖) * |y| := hnorm_g
    _ = M₂ * (|y| ^ 2 + |y| * ‖z'‖) := by ring
    _ ≤ M₂ * (‖w.ofLp 0‖ ^ 2 + |y| * ‖z'‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hM₂_pos.le


end MasterReductionSec

end

end Complex
