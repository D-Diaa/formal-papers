module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.WeakStrongDiff
public import Mathlib.Analysis.Calculus.DSlope

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Removable Singularities and Grothendieck--Schwartz Differentiability in Dimension One

This module proves the one-dimensional removable singularity theorem for vector-valued maps into
Hausdorff quasi-complete locally convex spaces over `𝕜 ∈ {ℝ, ℂ}` (with domain in `k ∈ {ℝ, ℂ}`,
`[NormedAlgebra k 𝕜]`), together with the resulting one-dimensional weak-to-strong differentiability
theorems of Grothendieck and Schwartz.

## Main declarations

- `LocallyConvex.tendsto_nhdsNE_of_weaklyContDiffOn_compl_singleton`: if `f : k → E` into a
  Hausdorff quasi-complete locally convex space has the property that `φ ∘ f` extends to a `C¹`
  function across `ξ₀ ∈ Ω` for every `φ : StrongDual 𝕜 E`, then `f` converges along `𝓝[≠] ξ₀`.
- `LocallyConvex.weaklyContDiffOn_update_of_weaklyContDiffOn_compl_singleton`,
  `LocallyConvex.existsUnique_continuousOn_extend_of_weaklyContDiffOn_compl_singleton`,
  `LocallyConvex.existsUnique_continuous_extend_subtype_of_weaklyContDiffOn`: existence and
  uniqueness of the continuous extension across an isolated point `ξ₀ ∈ Ω`, and proof that this
  extension is weakly continuously differentiable over `Ω`.
- `LocallyConvex.contDiffOn_one_dslope_of_contDiffOn_two`: scalar `C²` regularity on an open set
  `Ω ⊆ k` implies `C¹` regularity of the divided difference `dslope g ξ₀` on `Ω`.
- `LocallyConvex.lcsContDiffOn_of_weaklyContDiffTwo_one`: every weakly `C²` function from an open
  subset of `k ∈ {ℝ, ℂ}` into a Hausdorff quasi-complete locally convex space is strongly `C¹`.
- `LocallyConvex.lcsContDiffOn_of_weaklyHolomorphic`: Grothendieck's weak-holomorphy theorem —
  every weakly holomorphic function on an open subset of `ℂ` into a Hausdorff quasi-complete
  locally convex `ℂ`-space is strongly continuously complex differentiable.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped Pointwise

namespace LocallyConvex

/-! ### Scalar one-dimensional mean value inequality and `C² → C¹` divided difference -/

section ScalarOneDim

variable {k 𝕜 : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]

/-- Mean value bound on a closed ball in `k ∈ {ℝ, ℂ}` for a scalar `C¹` map `g : k → 𝕜`. -/
private lemma norm_sub_le_of_contDiffOn_one_closedBall {g : k → 𝕜} {Ω : Set k} (hΩ : IsOpen Ω)
    (hg : ContDiffOn k 1 g Ω) {ξ₀ : k} {r : ℝ} (hr : Metric.closedBall ξ₀ r ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ Metric.closedBall ξ₀ r, ∀ η ∈ Metric.closedBall ξ₀ r,
      ‖g ξ - g η‖ ≤ M * ‖ξ - η‖ := by
  have hdiff : ∀ z ∈ Ω, DifferentiableAt k g z := fun z hz ↦
    (hg.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hderiv_cont : ContinuousOn (deriv g) Ω := by
    have h1 := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).mp hg).2.2
    rw [contDiffOn_zero] at h1
    have h2 : ContinuousOn (fun z : k ↦ fderiv k g z 1) Ω := h1.clm_apply continuousOn_const
    exact h2.congr fun z _ ↦ (fderiv_apply_one_eq_deriv (𝕜 := k)).symm
  have hcomp : IsCompact (Metric.closedBall ξ₀ r) := isCompact_closedBall ξ₀ r
  have hnorm_cont : ContinuousOn (fun z ↦ ‖deriv g z‖) (Metric.closedBall ξ₀ r) :=
    (hderiv_cont.mono hr).norm
  by_cases hne : (Metric.closedBall ξ₀ r).Nonempty
  · obtain ⟨z₀, hz₀, hz₀_max⟩ := hcomp.exists_isMaxOn hne hnorm_cont
    refine ⟨‖deriv g z₀‖, norm_nonneg _, fun ξ hξ η hη ↦ ?_⟩
    let φ : ℝ → 𝕜 := fun s ↦ g (η + (s : k) * (ξ - η))
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, η + (s : k) * (ξ - η) ∈ Metric.closedBall ξ₀ r := by
      intro s hs
      have hconv := convex_closedBall ξ₀ r
      have hmem := hconv hη hξ (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have heq : (1 - s) • η + s • ξ = η + (s : k) * (ξ - η) := by
        rw [RCLike.real_smul_eq_coe_smul (K := k), RCLike.real_smul_eq_coe_smul (K := k),
          smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      rwa [← heq]
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((ξ - η) • deriv g (η + (s : k) * (ξ - η))) s := by
      intro s hs
      have hzΩ : η + (s : k) * (ξ - η) ∈ Ω := hr (hseg s hs)
      have hcurve : HasDerivAt (fun t : ℝ ↦ η + (t : k) * (ξ - η)) (ξ - η) s := by
        have hofReal : HasDerivAt (fun t : ℝ ↦ (t : k)) (1 : k) s := by
          simpa using (RCLike.ofRealCLM (K := k)).hasFDerivAt.hasDerivAt
        simpa using (hasDerivAt_const s η).fun_add (hofReal.mul_const (ξ - η))
      have hg_fderiv : HasFDerivAt g
          ((ContinuousLinearMap.id k k).smulRight (deriv g (η + (s : k) * (ξ - η))))
          (η + (s : k) * (ξ - η)) :=
        (hdiff _ hzΩ).hasDerivAt.hasFDerivAt
      exact (hg_fderiv.restrictScalars ℝ).comp_hasDerivAt s hcurve
    have hφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(ξ - η) • deriv g (η + (s : k) * (ξ - η))‖ ≤ ‖deriv g z₀‖ * ‖ξ - η‖ := by
      intro s hs
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hz₀_max (hseg s hs)) (norm_nonneg _)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hφ_deriv s hs).hasDerivWithinAt) hφ_bound
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hdiff_eq : φ 1 - φ 0 = g ξ - g η := by
      simp [φ]
    simpa [hdiff_eq, Real.norm_eq_abs] using hmvt
  · refine ⟨0, le_rfl, fun ξ hξ _ _ ↦ (hne ⟨ξ, hξ⟩).elim⟩

/-- If `g : k → 𝕜` is twice continuously differentiable on an open set `Ω ⊆ k` and `ξ₀ ∈ Ω`, then
its divided difference `dslope g ξ₀` is continuously differentiable on `Ω`. -/
theorem contDiffOn_one_dslope_of_contDiffOn_two {g : k → 𝕜} {Ω : Set k} (hΩ : IsOpen Ω)
    {ξ₀ : k} (hξ₀ : ξ₀ ∈ Ω) (hg : ContDiffOn k 2 g Ω) :
    ContDiffOn k 1 (dslope g ξ₀) Ω := by
  have hg_diff : ∀ z ∈ Ω, DifferentiableAt k g z := fun z hz ↦
    (hg.differentiableOn (by decide)).differentiableAt (hΩ.mem_nhds hz)
  have hg1 : ContDiffOn k 1 (deriv g) Ω := by
    have h := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).mp hg).2.2
    have heval : ContDiffOn k 1 (fun z : k ↦ fderiv k g z 1) Ω :=
      h.clm_apply contDiffOn_const
    exact heval.congr fun z _ ↦ (fderiv_apply_one_eq_deriv (𝕜 := k)).symm
  have hg'_diff : ∀ z ∈ Ω, DifferentiableAt k (deriv g) z := fun z hz ↦
    (hg1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  have hslope_ne : ∀ z ∈ Ω, z ≠ ξ₀ →
      HasDerivAt (dslope g ξ₀) ((z - ξ₀)⁻¹ • (deriv g z - dslope g ξ₀ z)) z := by
    intro z hz hne
    have hsub : HasDerivAt (fun w : k ↦ g w - g ξ₀) (deriv g z) z :=
      (hg_diff z hz).hasDerivAt.sub_const (g ξ₀)
    have hinv : HasDerivAt (fun w : k ↦ (w - ξ₀)⁻¹) (-1 / (z - ξ₀) ^ 2) z := by
      have h1 : HasDerivAt (fun w : k ↦ w - ξ₀) (1 : k) z :=
        (hasDerivAt_id z).sub_const ξ₀
      exact h1.inv (sub_ne_zero.mpr hne)
    have hsmul := hinv.smul hsub
    have heq : (fun w : k ↦ (w - ξ₀)⁻¹ • (g w - g ξ₀)) =ᶠ[𝓝 z] dslope g ξ₀ :=
      (dslope_eventuallyEq_slope_of_ne g hne).symm.mono fun w hw ↦ by
        simpa [slope_def_module] using hw
    have hval : (z - ξ₀)⁻¹ • deriv g z + (-1 / (z - ξ₀) ^ 2) • (g z - g ξ₀) =
        (z - ξ₀)⁻¹ • (deriv g z - dslope g ξ₀ z) := by
      rw [dslope_of_ne g hne, slope_def_module, smul_sub (z - ξ₀)⁻¹, smul_smul]
      have hne' : z - ξ₀ ≠ 0 := sub_ne_zero.mpr hne
      have hcoeff : (-1 / (z - ξ₀) ^ 2 : k) = -((z - ξ₀)⁻¹ * (z - ξ₀)⁻¹) := by
        field_simp [hne']
      rw [hcoeff, neg_smul, ← sub_eq_add_neg]
    rw [hval] at hsmul
    exact hsmul.congr_of_eventuallyEq heq.symm
  have hslope_at : HasDerivAt (dslope g ξ₀) ((2 : k)⁻¹ • deriv (deriv g) ξ₀) ξ₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    have hg'' := hasDerivAt_iff_isLittleO_nhds_zero.mp (hg'_diff ξ₀ hξ₀).hasDerivAt
    rw [Asymptotics.isLittleO_iff] at hg''
    have hshift : Tendsto (fun z : k ↦ z - ξ₀) (𝓝 ξ₀) (𝓝 0) := by
      have h1 : Tendsto (fun z : k ↦ z - ξ₀) (𝓝 ξ₀) (𝓝 (ξ₀ - ξ₀)) :=
        tendsto_id.sub (tendsto_const_nhds (x := ξ₀))
      simpa using h1
    have hev := Filter.Eventually.and (hΩ.mem_nhds hξ₀) (hshift.eventually (hg'' (half_pos hε)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hmem : Metric.ball (0 : k) δ \ {0} ∈ 𝓝[≠] (0 : k) :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun h hh ↦ ?_
    have hh0 : h ≠ 0 := hh.2
    have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh.1
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let φ : ℝ → 𝕜 := fun s ↦
      g (ξ₀ + (s : k) * h) - g ξ₀ - ((s : k) * h) • deriv g ξ₀ -
        ((2 : k)⁻¹ * ((s : k) * h) ^ 2) • deriv (deriv g) ξ₀
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ
          (h • (deriv g (ξ₀ + (s : k) * h) - deriv g ξ₀ -
            ((s : k) * h) • deriv (deriv g) ξ₀)) s := by
      intro s hs
      have hzs_ball : ξ₀ + (s : k) * h ∈ Metric.ball ξ₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left hh_pos.le hs.2).trans_lt hh_lt
      have hzsΩ : ξ₀ + (s : k) * h ∈ Ω := (hδ _ hzs_ball).1
      have hofReal : HasDerivAt (fun t : ℝ ↦ (t : k)) (1 : k) s := by
        simpa using (RCLike.ofRealCLM (K := k)).hasFDerivAt.hasDerivAt
      have hcurve : HasDerivAt (fun t : ℝ ↦ ξ₀ + (t : k) * h) h s := by
        simpa using (hasDerivAt_const s ξ₀).fun_add (hofReal.mul_const h)
      have h1 : HasDerivAt (fun t : ℝ ↦ g (ξ₀ + (t : k) * h))
          (h • deriv g (ξ₀ + (s : k) * h)) s := by
        have hgf := (hg_diff _ hzsΩ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
        exact hgf.comp_hasDerivAt s hcurve
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t : k) * h) • deriv g ξ₀) (h • deriv g ξ₀) s := by
        have hmul : HasDerivAt (fun t : ℝ ↦ (t : k) * h) h s := by
          simpa using hofReal.mul_const h
        let hl : k →L[ℝ] 𝕜 :=
          ((ContinuousLinearMap.id k k).smulRight (deriv g ξ₀)).restrictScalars ℝ
        exact hl.hasFDerivAt.comp_hasDerivAt s hmul
      have h3 : HasDerivAt (fun t : ℝ ↦ ((2 : k)⁻¹ * ((t : k) * h) ^ 2) • deriv (deriv g) ξ₀)
          ((h * ((s : k) * h)) • deriv (deriv g) ξ₀) s := by
        have hmul : HasDerivAt (fun t : ℝ ↦ (t : k) * h) h s := by
          simpa using hofReal.mul_const h
        have hpow : HasDerivAt (fun t : ℝ ↦ ((t : k) * h) ^ 2)
            ((2 : k) * ((s : k) * h) * h) s := by
          have hp := hmul.fun_mul hmul
          have hsq : (fun t : ℝ ↦ ((t : k) * h) * ((t : k) * h)) =
              fun t : ℝ ↦ ((t : k) * h) ^ 2 := by
            funext t; ring
          have hd_eq : h * ((s : k) * h) + ((s : k) * h) * h = (2 : k) * ((s : k) * h) * h := by
            ring
          rw [hsq, hd_eq] at hp
          exact hp
        have hcoef : HasDerivAt (fun t : ℝ ↦ (2 : k)⁻¹ * ((t : k) * h) ^ 2)
            (h * ((s : k) * h)) s := by
          have hcm := hpow.const_mul (2 : k)⁻¹
          have heq_c : (2 : k)⁻¹ * ((2 : k) * ((s : k) * h) * h) = h * ((s : k) * h) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, mul_comm]
          rwa [heq_c] at hcm
        let hl : k →L[ℝ] 𝕜 :=
          ((ContinuousLinearMap.id k k).smulRight (deriv (deriv g) ξ₀)).restrictScalars ℝ
        exact hl.hasFDerivAt.comp_hasDerivAt s hcoef
      have hcomb := ((h1.sub_const (g ξ₀)).fun_sub h2).fun_sub h3
      have hval : h • deriv g (ξ₀ + (s : k) * h) - h • deriv g ξ₀ -
            (h * ((s : k) * h)) • deriv (deriv g) ξ₀ =
          h • (deriv g (ξ₀ + (s : k) * h) - deriv g ξ₀ -
            ((s : k) * h) • deriv (deriv g) ξ₀) := by
        rw [smul_sub, smul_sub, mul_smul]
      rwa [hval] at hcomb
    have hφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖h • (deriv g (ξ₀ + (s : k) * h) - deriv g ξ₀ -
          ((s : k) * h) • deriv (deriv g) ξ₀)‖ ≤ (ε / 2) * ‖h‖ ^ 2 := by
      intro s hs
      have hzs_ball : ξ₀ + (s : k) * h ∈ Metric.ball ξ₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left hh_pos.le hs.2).trans_lt hh_lt
      have hlo := (hδ _ hzs_ball).2
      simp only [add_sub_cancel_left] at hlo
      have hnorm_sh : ‖(s : k) * h‖ ≤ ‖h‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left hh_pos.le hs.2
      rw [norm_smul]
      calc ‖h‖ * ‖deriv g (ξ₀ + (s : k) * h) - deriv g ξ₀ - ((s : k) * h) • deriv (deriv g) ξ₀‖
          ≤ ‖h‖ * (ε / 2 * ‖(s : k) * h‖) := mul_le_mul_of_nonneg_left hlo hh_pos.le
        _ ≤ ‖h‖ * (ε / 2 * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_sh (half_pos hε).le) hh_pos.le
        _ = (ε / 2) * ‖h‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hφ_deriv s hs).hasDerivWithinAt) hφ_bound
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ_diff : φ 1 - φ 0 =
        g (ξ₀ + h) - g ξ₀ - h • deriv g ξ₀ - ((2 : k)⁻¹ * h ^ 2) • deriv (deriv g) ξ₀ := by
      simp [φ]
    rw [hφ_diff, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
    have hdist_eq : h⁻¹ • (dslope g ξ₀ (ξ₀ + h) - dslope g ξ₀ ξ₀) -
          (2 : k)⁻¹ • deriv (deriv g) ξ₀ =
        (h ^ 2)⁻¹ • (g (ξ₀ + h) - g ξ₀ - h • deriv g ξ₀ -
          ((2 : k)⁻¹ * h ^ 2) • deriv (deriv g) ξ₀) := by
      rw [dslope_same, dslope_of_ne g (by simp [hh0]), slope_def_module, add_sub_cancel_left]
      have h1 : h⁻¹ * h⁻¹ = (h ^ 2)⁻¹ := by field_simp [hh0]
      have h2 : (h ^ 2)⁻¹ * h = h⁻¹ := by field_simp [hh0]
      have h3 : (h ^ 2)⁻¹ * ((2 : k)⁻¹ * h ^ 2) = (2 : k)⁻¹ := by field_simp [hh0, h2ne]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul,
        smul_smul, smul_smul, h1, h2, h3]
    change dist (h⁻¹ • (dslope g ξ₀ (ξ₀ + h) - dslope g ξ₀ ξ₀))
      ((2 : k)⁻¹ • deriv (deriv g) ξ₀) < ε
    rw [dist_eq_norm, hdist_eq, norm_smul, norm_inv, norm_pow]
    calc (‖h‖ ^ 2)⁻¹ * ‖g (ξ₀ + h) - g ξ₀ - h • deriv g ξ₀ -
          ((2 : k)⁻¹ * h ^ 2) • deriv (deriv g) ξ₀‖
        ≤ (‖h‖ ^ 2)⁻¹ * ((ε / 2) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (sq_nonneg _))
      _ = ε / 2 := by field_simp [hh_pos.ne']
      _ < ε := half_lt_self hε
  have hderiv_all : ∀ z ∈ Ω, DifferentiableAt k (dslope g ξ₀) z := by
    intro z hz
    by_cases hne : z = ξ₀
    · subst hne
      exact hslope_at.differentiableAt
    · exact (hslope_ne z hz hne).differentiableAt
  have hderiv_cont : ContinuousOn (deriv (dslope g ξ₀)) Ω := by
    intro z hz
    rcases eq_or_ne z ξ₀ with rfl | hne
    · rw [continuousWithinAt_iff_continuousAt (hΩ.mem_nhds hξ₀),
        ← continuousWithinAt_compl_self, ContinuousWithinAt, hslope_at.deriv]
      have hlim1 : Tendsto (fun w : k ↦ (w - z)⁻¹ • (deriv g w - deriv g z))
          (𝓝[≠] z) (𝓝 (deriv (deriv g) z)) :=
        hasDerivAt_iff_tendsto_slope.mp (hg'_diff z hξ₀).hasDerivAt
      have hlim2 : Tendsto (fun w : k ↦ (w - z)⁻¹ • (dslope g z w - dslope g z z))
          (𝓝[≠] z) (𝓝 ((2 : k)⁻¹ • deriv (deriv g) z)) :=
        hasDerivAt_iff_tendsto_slope.mp hslope_at
      have hsub := hlim1.sub hlim2
      have hhalf : deriv (deriv g) z - (2 : k)⁻¹ • deriv (deriv g) z =
          (2 : k)⁻¹ • deriv (deriv g) z := by
        have h1 : (1 : k) - (2 : k)⁻¹ = (2 : k)⁻¹ := by
          have : (2 : k) * ((1 : k) - (2 : k)⁻¹) = (2 : k) * (2 : k)⁻¹ := by
            rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]
            ring
          exact mul_left_cancel₀ h2ne this
        calc deriv (deriv g) z - (2 : k)⁻¹ • deriv (deriv g) z
            = (1 : k) • deriv (deriv g) z - (2 : k)⁻¹ • deriv (deriv g) z := by rw [one_smul]
          _ = ((1 : k) - (2 : k)⁻¹) • deriv (deriv g) z := (sub_smul _ _ _).symm
          _ = (2 : k)⁻¹ • deriv (deriv g) z := by rw [h1]
      rw [hhalf] at hsub
      refine hsub.congr' ?_
      have hmem : Ω \ {z} ∈ 𝓝[≠] z :=
        Filter.inter_mem (nhdsWithin_le_nhds (hΩ.mem_nhds hξ₀)) self_mem_nhdsWithin
      filter_upwards [hmem] with w hw
      rw [(hslope_ne w hw.1 hw.2).deriv, dslope_same, ← smul_sub]
      congr 1
      abel
    · have hcont_expr : ContinuousAt (fun w : k ↦ (w - ξ₀)⁻¹ • (deriv g w - dslope g ξ₀ w)) z := by
        have hc1 : ContinuousAt (fun w : k ↦ (w - ξ₀)⁻¹) z :=
          (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne)
        have hc2 : ContinuousAt (deriv g) z := (hg'_diff z hz).continuousAt
        have hc3 : ContinuousAt (dslope g ξ₀) z := (hderiv_all z hz).continuousAt
        exact hc1.smul (hc2.sub hc3)
      have heq : (fun w : k ↦ (w - ξ₀)⁻¹ • (deriv g w - dslope g ξ₀ w)) =ᶠ[𝓝 z]
          deriv (dslope g ξ₀) := by
        have hmem : Ω \ {ξ₀} ∈ 𝓝 z := (hΩ.sdiff isClosed_singleton).mem_nhds ⟨hz, hne⟩
        filter_upwards [hmem] with w hw
        exact (hslope_ne w hw.1 hw.2).deriv.symm
      exact (hcont_expr.congr heq).continuousWithinAt
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun z hz ↦ (hderiv_all z hz).differentiableWithinAt, by simp, ?_⟩
  change ContDiffOn k 0 (fderiv k (dslope g ξ₀)) Ω
  rw [contDiffOn_clm_apply (n := 0)]
  intro v
  rw [contDiffOn_zero]
  have hv_cont : ContinuousOn (fun z : k ↦ v • deriv (dslope g ξ₀) z) Ω :=
    continuousOn_const.smul hderiv_cont
  refine hv_cont.congr fun z _ ↦ ?_
  have h1 : fderiv k (dslope g ξ₀) z v = fderiv k (dslope g ξ₀) z (v • (1 : k)) := by simp
  rw [h1, map_smul, fderiv_apply_one_eq_deriv]

end ScalarOneDim

/-! ### One-dimensional removable singularities into quasi-complete locally convex spaces -/

section RemovableSingularity

variable {k 𝕜 E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]

private lemma nhdsNE_neBot_rclike (ξ₀ : k) : (𝓝[≠] ξ₀).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ξ₀ + ((ρ / 2 : ℝ) : k), hρ ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, RCLike.norm_ofReal,
      abs_of_pos (half_pos hρ_pos)]
    exact half_lt_self hρ_pos
  · intro heq
    have h0 : ((ρ / 2 : ℝ) : k) = 0 := by simpa using congrArg (· - ξ₀) heq
    have h0' : ρ / 2 = 0 := by exact_mod_cast h0
    linarith

omit [T2Space E] in
/-- **Existence of a strong limit at an isolated point:** if `f : k → E` maps into a Hausdorff
quasi-complete locally convex space and `φ ∘ f` agrees on `Ω \ {ξ₀}` with a `C¹` scalar function on
`Ω` for every `φ : StrongDual 𝕜 E`, then `f` converges along `𝓝[≠] ξ₀` in `E`. -/
theorem tendsto_nhdsNE_of_weaklyContDiffOn_compl_singleton {f : k → E} {Ω : Set k}
    (hΩ : IsOpen Ω) {ξ₀ : k} (hξ₀ : ξ₀ ∈ Ω)
    (hweak : ∀ φ : StrongDual 𝕜 E,
      ∃ gφ : k → 𝕜, ContDiffOn k 1 gφ Ω ∧ Set.EqOn (fun ξ ↦ φ (f ξ)) gφ (Ω \ {ξ₀})) :
    ∃ y : E, Tendsto f (𝓝[≠] ξ₀) (𝓝 y) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hξ₀)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_sub : Metric.closedBall ξ₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀
  let B : Set k := Metric.ball ξ₀ r
  let Q : Set E :=
    { w : E | ∃ ξ ∈ B \ {ξ₀}, ∃ η ∈ B \ {ξ₀}, ξ ≠ η ∧ w = (‖ξ - η‖⁻¹ : ℝ) • (f ξ - f η) }
  have hQ_bdd : IsVonNBounded 𝕜 Q := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    obtain ⟨gφ, hgφ_C1, hgφ_eq⟩ := hweak φ
    obtain ⟨M, hM_nonneg, hM⟩ := norm_sub_le_of_contDiffOn_one_closedBall hΩ hgφ_C1 hcb_sub
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, ?_⟩
    rintro _ ⟨_, ⟨ξ, hξ, η, hη, hne, rfl⟩, rfl⟩
    have hξ_cb : ξ ∈ Metric.closedBall ξ₀ r := Metric.ball_subset_closedBall hξ.1
    have hη_cb : η ∈ Metric.closedBall ξ₀ r := Metric.ball_subset_closedBall hη.1
    have hξΩ : ξ ∈ Ω \ {ξ₀} := ⟨hcb_sub hξ_cb, hξ.2⟩
    have hηΩ : η ∈ Ω \ {ξ₀} := ⟨hcb_sub hη_cb, hη.2⟩
    have hpos : 0 < ‖ξ - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hξ_eq : φ (f ξ) = gφ ξ := hgφ_eq hξΩ
    have hη_eq : φ (f η) = gφ η := hgφ_eq hηΩ
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_sub, hξ_eq, hη_eq,
      norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
    exact (hM ξ hξ_cb η hη_cb).trans_eq (mul_comm _ _)
  have hQ_real : IsVonNBounded ℝ Q := Bornology.isVonNBounded_iff_real.mp hQ_bdd
  have hImg_bdd : IsVonNBounded 𝕜 (f '' (B \ {ξ₀})) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    obtain ⟨gφ, hgφ_C1, hgφ_eq⟩ := hweak φ
    have hsub : φ '' (f '' (B \ {ξ₀})) ⊆ gφ '' Metric.closedBall ξ₀ r := by
      rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      have hξ_cb : ξ ∈ Metric.closedBall ξ₀ r := Metric.ball_subset_closedBall hξ.1
      exact ⟨ξ, hξ_cb, (hgφ_eq ⟨hcb_sub hξ_cb, hξ.2⟩).symm⟩
    exact ((isCompact_closedBall ξ₀ r).image_of_continuousOn
      (hgφ_C1.continuousOn.mono hcb_sub)).isBounded.subset hsub
  have hneBot : (𝓝[≠] ξ₀).NeBot := by
    rw [nhdsWithin_neBot]
    intro U hU
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ξ₀ + ((ρ / 2 : ℝ) : k), hρ ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, RCLike.norm_ofReal,
        abs_of_pos (half_pos hρ_pos)]
      exact half_lt_self hρ_pos
    · intro heq
      have h0 : ((ρ / 2 : ℝ) : k) = 0 := by simpa using congrArg (· - ξ₀) heq
      have h0' : ρ / 2 = 0 := by exact_mod_cast h0
      linarith
  have hCauchy : Cauchy (Filter.map f (𝓝[≠] ξ₀)) := by
    rw [cauchy_map_iff']
    intro U hU
    rw [uniformity_eq_comap_nhds_zero_swapped] at hU
    rcases hU with ⟨V, hV_nhds, hVU⟩
    obtain ⟨R, hR_pos, hR⟩ := (hQ_real hV_nhds).exists_pos
    let δ : ℝ := min r (R⁻¹ / 2)
    have hδ_pos : 0 < δ := lt_min hr_pos (half_pos (inv_pos.mpr hR_pos))
    have hmem_nhds : Metric.ball ξ₀ δ \ {ξ₀} ∈ 𝓝[≠] ξ₀ :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ₀ hδ_pos)) self_mem_nhdsWithin
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hmem_nhds hmem_nhds) ?_
    rintro ⟨η, ξ⟩ ⟨hη, hξ⟩
    apply hVU
    change f η - f ξ ∈ V
    by_cases hEq : η = ξ
    · subst hEq
      simpa using mem_of_mem_nhds hV_nhds
    · have hξB : ξ ∈ B \ {ξ₀} := ⟨Metric.ball_subset_ball (min_le_left _ _) hξ.1, hξ.2⟩
      have hηB : η ∈ B \ {ξ₀} := ⟨Metric.ball_subset_ball (min_le_left _ _) hη.1, hη.2⟩
      have hq_mem : (‖η - ξ‖⁻¹ : ℝ) • (f η - f ξ) ∈ Q := ⟨η, hηB, ξ, hξB, hEq, rfl⟩
      have hdist : ‖η - ξ‖ < R⁻¹ := by
        have h1 : dist η ξ₀ < δ := hη.1
        have h2 : dist ξ ξ₀ < δ := hξ.1
        have htri : dist η ξ < 2 * δ := by
          calc dist η ξ ≤ dist η ξ₀ + dist ξ₀ ξ := dist_triangle _ _ _
            _ = dist η ξ₀ + dist ξ ξ₀ := by rw [dist_comm ξ₀ ξ]
            _ < δ + δ := add_lt_add h1 h2
            _ = 2 * δ := by ring
        rw [dist_eq_norm] at htri
        have h2δ : 2 * δ ≤ R⁻¹ := by
          have := min_le_right r (R⁻¹ / 2)
          linarith
        exact htri.trans_le h2δ
      have hpos : 0 < ‖η - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      have hinv_ge : R ≤ ‖(‖η - ξ‖⁻¹ : ℝ)‖ := by
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos, ← one_div]
        exact (le_div_iff₀ hpos).mpr (by
          have := mul_lt_mul_of_pos_left hdist hR_pos
          rw [mul_inv_cancel₀ hR_pos.ne'] at this
          linarith)
      obtain ⟨v, hvV, hv_eq⟩ := hR (‖η - ξ‖⁻¹ : ℝ) hinv_ge hq_mem
      have hfeq : f η - f ξ = v := by
        have hscaled := congrArg ((‖η - ξ‖ : ℝ) • ·) hv_eq
        dsimp only at hscaled
        rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hpos.ne', one_smul,
          ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hpos.ne', one_smul] at hscaled
        exact hscaled.symm
      rwa [hfeq]
  have hB_mem : f '' (B \ {ξ₀}) ∈ Filter.map f (𝓝[≠] ξ₀) := by
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ₀ hr_pos)) self_mem_nhdsWithin)
      fun ξ hξ ↦ ⟨ξ, hξ, rfl⟩
  obtain ⟨y, _, hy⟩ :=
    QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded (𝕜 := 𝕜) hCauchy hB_mem hImg_bdd
  exact ⟨y, hy⟩

omit [T2Space E] [QuasiCompleteSpace 𝕜 E] in
/-- If `f : k → E` converges to `y` along `𝓝[≠] ξ₀` and `φ ∘ f` agrees on `Ω \ {ξ₀}` with a `C¹`
function on `Ω` for every `φ : StrongDual 𝕜 E`, then `Function.update f ξ₀ y` is continuous on `Ω`
and weakly continuously differentiable over `Ω`. -/
theorem weaklyContDiffOn_update_of_weaklyContDiffOn_compl_singleton {f : k → E} {Ω : Set k}
    (hΩ : IsOpen Ω) {ξ₀ : k} (hξ₀ : ξ₀ ∈ Ω)
    (hweak : ∀ φ : StrongDual 𝕜 E,
      ∃ gφ : k → 𝕜, ContDiffOn k 1 gφ Ω ∧ Set.EqOn (fun ξ ↦ φ (f ξ)) gφ (Ω \ {ξ₀}))
    {y : E} (hy : Tendsto f (𝓝[≠] ξ₀) (𝓝 y)) :
    ContinuousOn (Function.update f ξ₀ y) Ω ∧
      WeaklyContDiffOn k 𝕜 (Function.update f ξ₀ y) Ω := by
  classical
  let F : k → E := Function.update f ξ₀ y
  have hneBot : (𝓝[≠] ξ₀).NeBot := nhdsNE_neBot_rclike ξ₀
  have hF_weak_punct : WeaklyDiffOn k 𝕜 f (Ω \ {ξ₀}) := by
    intro ξ hξ φ
    obtain ⟨gφ, hgφ_C1, hgφ_eq⟩ := hweak φ
    have hopen : IsOpen (Ω \ {ξ₀}) := hΩ.sdiff isClosed_singleton
    have hdiff_g : DifferentiableAt k gφ ξ :=
      (hgφ_C1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hξ.1)
    have hev : (fun z ↦ φ (f z)) =ᶠ[𝓝 ξ] gφ :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hξ) hgφ_eq
    exact hdiff_g.congr_of_eventuallyEq hev
  have hF_cont : ContinuousOn F Ω := by
    intro ξ hξ
    by_cases hEq : ξ = ξ₀
    · subst hEq
      have hF_tend : Tendsto F (𝓝[≠] ξ) (𝓝 (F ξ)) := by
        have hcongr : Tendsto F (𝓝[≠] ξ) (𝓝 y) :=
          hy.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
            simp [F, Function.update_of_ne hz])
        simpa [F] using hcongr
      rw [continuousWithinAt_iff_continuousAt (hΩ.mem_nhds hξ), ← continuousWithinAt_compl_self]
      exact hF_tend
    · have hf_cont : ContinuousAt f ξ := (hF_weak_punct ξ ⟨hξ, hEq⟩).continuousAt
      have hev : F =ᶠ[𝓝 ξ] f :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hEq) fun z hz ↦ by
          simp [F, Function.update_of_ne hz]
      exact (hf_cont.congr hev.symm).continuousWithinAt
  have hF_wC1 : WeaklyContDiffOn k 𝕜 F Ω := by
    rw [weaklyContDiffOn_iff_forall_contDiffOn hΩ]
    intro φ
    obtain ⟨gφ, hgφ_C1, hgφ_eq⟩ := hweak φ
    have hEq_all : Set.EqOn (fun ξ ↦ φ (F ξ)) gφ Ω := by
      intro ξ hξ
      by_cases hEq : ξ = ξ₀
      · subst hEq
        have hlim1 : Tendsto (fun z ↦ φ (f z)) (𝓝[≠] ξ) (𝓝 (φ y)) :=
          (φ.continuous.continuousAt (x := y)).tendsto.comp hy
        have hlim2 : Tendsto gφ (𝓝[≠] ξ) (𝓝 (gφ ξ)) :=
          ((hgφ_C1.continuousOn.continuousAt (hΩ.mem_nhds hξ)).tendsto).mono_left
            nhdsWithin_le_nhds
        have hlim1' : Tendsto gφ (𝓝[≠] ξ) (𝓝 (φ y)) := by
          refine hlim1.congr' ?_
          have hmem : Ω \ {ξ} ∈ 𝓝[≠] ξ :=
            Filter.inter_mem (nhdsWithin_le_nhds (hΩ.mem_nhds hξ)) self_mem_nhdsWithin
          exact Filter.eventually_of_mem hmem fun z hz ↦ hgφ_eq hz
        have hyeq : φ y = gφ ξ := tendsto_nhds_unique hlim1' hlim2
        simpa [F] using hyeq
      · simp only [F, Function.update_of_ne hEq]
        exact hgφ_eq ⟨hξ, hEq⟩
    exact hgφ_C1.congr hEq_all
  exact ⟨hF_cont, hF_wC1⟩

/-- **Removable singularities in dimension one (total-function formulation):** if `f : k → E` into a
Hausdorff quasi-complete locally convex space has the property that `φ ∘ f` agrees on `Ω \ {ξ₀}`
with a `C¹` function on `Ω` for every `φ : StrongDual 𝕜 E`, then there exists a continuous
extension `F : k → E` of `f` across `ξ₀` which is weakly continuously differentiable over `Ω`,
unique on `Ω` among all continuous extensions of `f` from `Ω \ {ξ₀}`. -/
theorem existsUnique_continuousOn_extend_of_weaklyContDiffOn_compl_singleton
    {f : k → E} {Ω : Set k} (hΩ : IsOpen Ω) {ξ₀ : k} (hξ₀ : ξ₀ ∈ Ω)
    (hweak : ∀ φ : StrongDual 𝕜 E,
      ∃ gφ : k → 𝕜, ContDiffOn k 1 gφ Ω ∧ Set.EqOn (fun ξ ↦ φ (f ξ)) gφ (Ω \ {ξ₀})) :
    ∃ F : k → E,
      Set.EqOn F f (Ω \ {ξ₀}) ∧ ContinuousOn F Ω ∧ WeaklyContDiffOn k 𝕜 F Ω ∧
        ∀ F' : k → E, Set.EqOn F' f (Ω \ {ξ₀}) → ContinuousOn F' Ω → Set.EqOn F' F Ω := by
  classical
  obtain ⟨y, hy⟩ := tendsto_nhdsNE_of_weaklyContDiffOn_compl_singleton hΩ hξ₀ hweak
  obtain ⟨hF_cont, hF_wC1⟩ :=
    weaklyContDiffOn_update_of_weaklyContDiffOn_compl_singleton hΩ hξ₀ hweak hy
  refine ⟨Function.update f ξ₀ y, fun ξ hξ ↦ Function.update_of_ne hξ.2 y f, hF_cont, hF_wC1, ?_⟩
  intro F' hF'_eq hF'_cont ξ hξ
  by_cases hEq : ξ = ξ₀
  · subst hEq
    have hneBot : (𝓝[≠] ξ).NeBot := nhdsNE_neBot_rclike ξ
    have hlimF' : Tendsto F' (𝓝[≠] ξ) (𝓝 (F' ξ)) :=
      ((hF'_cont.continuousAt (hΩ.mem_nhds hξ)).tendsto).mono_left nhdsWithin_le_nhds
    have hlimf : Tendsto f (𝓝[≠] ξ) (𝓝 (F' ξ)) := by
      refine hlimF'.congr' ?_
      have hmem : Ω \ {ξ} ∈ 𝓝[≠] ξ :=
        Filter.inter_mem (nhdsWithin_le_nhds (hΩ.mem_nhds hξ)) self_mem_nhdsWithin
      exact Filter.eventually_of_mem hmem fun z hz ↦ hF'_eq hz
    have heq_y : F' ξ = y := tendsto_nhds_unique hlimf hy
    simp [heq_y]
  · rw [Function.update_of_ne hEq]
    exact hF'_eq ⟨hξ, hEq⟩

/-- **Removable singularities in dimension one (subtype-domain formulation):** for
`f : ↥(Ω \ {ξ₀}) → E` into a Hausdorff quasi-complete locally convex space, if for every
`φ : StrongDual 𝕜 E` the scalar map `φ ∘ f` extends to a `C¹` function on `Ω`, then there exists a
unique continuous extension `F : ↥Ω → E` of `f`, and every ambient extension `G : k → E` of `F` is
weakly continuously differentiable over `Ω`. -/
theorem existsUnique_continuous_extend_subtype_of_weaklyContDiffOn
    {Ω : Set k} (hΩ : IsOpen Ω) {ξ₀ : k} (hξ₀ : ξ₀ ∈ Ω)
    (f : ↥(Ω \ {ξ₀}) → E)
    (hweak : ∀ φ : StrongDual 𝕜 E,
      ∃ gφ : k → 𝕜, ContDiffOn k 1 gφ Ω ∧ ∀ x : ↥(Ω \ {ξ₀}), φ (f x) = gφ x.1) :
    (∃! F : ↥Ω → E, Continuous F ∧ ∀ x : ↥(Ω \ {ξ₀}), F ⟨x.1, x.2.1⟩ = f x) ∧
      ∀ F : ↥Ω → E, Continuous F → (∀ x : ↥(Ω \ {ξ₀}), F ⟨x.1, x.2.1⟩ = f x) →
        ∀ G : k → E, (∀ x : ↥Ω, G x.1 = F x) → WeaklyContDiffOn k 𝕜 G Ω := by
  classical
  let fAmb : k → E := fun z ↦ if hz : z ∈ Ω \ {ξ₀} then f ⟨z, hz⟩ else 0
  have hweakAmb : ∀ φ : StrongDual 𝕜 E,
      ∃ gφ : k → 𝕜, ContDiffOn k 1 gφ Ω ∧ Set.EqOn (fun ξ ↦ φ (fAmb ξ)) gφ (Ω \ {ξ₀}) := by
    intro φ
    obtain ⟨gφ, hgφ_C1, hgφ_eq⟩ := hweak φ
    exact ⟨gφ, hgφ_C1, fun z hz ↦ by simp only [fAmb, dite_eq_left hz]; exact hgφ_eq ⟨z, hz⟩⟩
  obtain ⟨F₀, hF₀_eq, hF₀_cont, hF₀_wC1, hF₀_uniq⟩ :=
    existsUnique_continuousOn_extend_of_weaklyContDiffOn_compl_singleton hΩ hξ₀ hweakAmb
  let Fsub : ↥Ω → E := fun x ↦ F₀ x.1
  have hFsub_cont : Continuous Fsub := continuousOn_iff_continuous_domRestrict.mp hF₀_cont
  have hFsub_ext : ∀ x : ↥(Ω \ {ξ₀}), Fsub ⟨x.1, x.2.1⟩ = f x := by
    intro x
    change F₀ x.1 = f x
    rw [hF₀_eq x.2]
    dsimp only [fAmb]
    rw [dite_eq_left x.2]
  have huniq : ∀ F : ↥Ω → E, Continuous F → (∀ x : ↥(Ω \ {ξ₀}), F ⟨x.1, x.2.1⟩ = f x) →
      F = Fsub := by
    intro F hF_cont hF_ext
    let FAmb : k → E := fun z ↦ if hz : z ∈ Ω then F ⟨z, hz⟩ else 0
    have hFAmb_cont : ContinuousOn FAmb Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hF_cont.congr fun x ↦ by
        change F x = FAmb x.1
        dsimp only [FAmb]
        rw [dite_eq_left x.2]
    have hFAmb_eq : Set.EqOn FAmb fAmb (Ω \ {ξ₀}) := by
      intro z hz
      simp only [FAmb, fAmb, dite_eq_left hz.1, dite_eq_left hz]
      exact hF_ext ⟨z, hz⟩
    have heq := hF₀_uniq FAmb hFAmb_eq hFAmb_cont
    funext x
    have hx := heq x.2
    simpa [FAmb, Fsub, dite_eq_left x.2] using hx
  refine ⟨⟨Fsub, ⟨hFsub_cont, hFsub_ext⟩, fun F ⟨hFc, hFe⟩ ↦ huniq F hFc hFe⟩, ?_⟩
  intro F hF_cont hF_ext G hG
  have hFeq : F = Fsub := huniq F hF_cont hF_ext
  have hG_eq : Set.EqOn G F₀ Ω := fun z hz ↦ by
    rw [hG ⟨z, hz⟩, hFeq]
  rw [weaklyContDiffOn_iff_forall_contDiffOn hΩ] at hF₀_wC1 ⊢
  intro φ
  exact (hF₀_wC1 φ).congr fun z hz ↦ congrArg φ (hG_eq hz)

end RemovableSingularity

/-! ### Grothendieck--Schwartz one-dimensional weak-to-strong differentiability -/

section GrothendieckSchwartzOneDim

/-- **One-dimensional Grothendieck--Schwartz criterion:** if `f : k → E` maps an open set `Ω ⊆ k`
into a quasi-complete locally convex space `E` and `φ ∘ f` is twice continuously differentiable on
`Ω` for every `φ : StrongDual 𝕜 E`, then `f` is strongly continuously differentiable over `Ω`. -/
theorem lcsContDiffOn_of_weaklyContDiffTwo_one {k 𝕜 E : Type*} [RCLike k] [RCLike 𝕜]
    [NormedAlgebra k 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [Module k E] [IsScalarTower k 𝕜 E] [IsScalarTower ℝ k E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace 𝕜 E]
    {f : k → E} {Ω : Set k} (hΩ : IsOpen Ω)
    (hweak : ∀ φ : StrongDual 𝕜 E, ContDiffOn k 2 (fun ξ ↦ φ (f ξ)) Ω) :
    LcsContDiffOn k f Ω := by
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  have hex : ∀ ξ₀ ∈ Ω, ∃ v : E,
      Tendsto (fun ξ : k ↦ (ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) (𝓝[≠] ξ₀) (𝓝 v) := by
    intro ξ₀ hξ₀
    refine tendsto_nhdsNE_of_weaklyContDiffOn_compl_singleton (𝕜 := 𝕜) hΩ hξ₀ fun φ ↦ ?_
    refine ⟨dslope (fun ξ ↦ φ (f ξ)) ξ₀,
      contDiffOn_one_dslope_of_contDiffOn_two hΩ hξ₀ (hweak φ), fun ξ hξ ↦ ?_⟩
    rw [dslope_of_ne _ hξ.2, slope_def_module]
    change φ ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) = (ξ - ξ₀)⁻¹ • (φ (f ξ) - φ (f ξ₀))
    have hsc : φ ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) = (ξ - ξ₀)⁻¹ • φ (f ξ - f ξ₀) :=
      (φ.restrictScalars k).map_smul (ξ - ξ₀)⁻¹ (f ξ - f ξ₀)
    rw [hsc, map_sub]
  classical
  let v : k → E := fun ξ₀ ↦ if h : ξ₀ ∈ Ω then Classical.choose (hex ξ₀ h) else 0
  have hv_tend : ∀ ξ₀ ∈ Ω,
      Tendsto (fun ξ : k ↦ (ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) (𝓝[≠] ξ₀) (𝓝 (v ξ₀)) := fun ξ₀ hξ₀ ↦ by
    simpa [v, dite_eq_left hξ₀] using Classical.choose_spec (hex ξ₀ hξ₀)
  have hneBot : ∀ ξ₀ : k, (𝓝[≠] ξ₀).NeBot := nhdsNE_neBot_rclike
  have hv_apply : ∀ ξ₀ ∈ Ω, ∀ φ : StrongDual 𝕜 E,
      φ (v ξ₀) = deriv (fun ξ ↦ φ (f ξ)) ξ₀ := by
    intro ξ₀ hξ₀ φ
    have : (𝓝[≠] ξ₀).NeBot := hneBot ξ₀
    have hlim1 : Tendsto (fun ξ : k ↦ φ ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀))) (𝓝[≠] ξ₀) (𝓝 (φ (v ξ₀))) :=
      (φ.continuous.continuousAt (x := v ξ₀)).tendsto.comp (hv_tend ξ₀ hξ₀)
    have hlim1' : Tendsto (fun ξ : k ↦ (ξ - ξ₀)⁻¹ • (φ (f ξ) - φ (f ξ₀)))
        (𝓝[≠] ξ₀) (𝓝 (φ (v ξ₀))) := by
      refine hlim1.congr fun ξ ↦ ?_
      have hsc : φ ((ξ - ξ₀)⁻¹ • (f ξ - f ξ₀)) = (ξ - ξ₀)⁻¹ • φ (f ξ - f ξ₀) :=
        (φ.restrictScalars k).map_smul (ξ - ξ₀)⁻¹ (f ξ - f ξ₀)
      rw [hsc, map_sub]
    have hdiff_φ : DifferentiableAt k (fun ξ ↦ φ (f ξ)) ξ₀ :=
      ((hweak φ).differentiableOn (by decide)).differentiableAt (hΩ.mem_nhds hξ₀)
    have hlim2 : Tendsto (fun ξ : k ↦ (ξ - ξ₀)⁻¹ • (φ (f ξ) - φ (f ξ₀)))
        (𝓝[≠] ξ₀) (𝓝 (deriv (fun ξ ↦ φ (f ξ)) ξ₀)) :=
      hasDerivAt_iff_tendsto_slope.mp hdiff_φ.hasDerivAt
    exact tendsto_nhds_unique hlim1' hlim2
  have hv_wdiff : WeaklyDiffOn k 𝕜 v Ω := by
    intro ξ₀ hξ₀ φ
    have hg1 : ContDiffOn k 1 (deriv (fun ξ ↦ φ (f ξ))) Ω := by
      have h := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).mp (hweak φ)).2.2
      exact (h.clm_apply contDiffOn_const).congr fun z _ ↦
        (fderiv_apply_one_eq_deriv (𝕜 := k)).symm
    have hd : DifferentiableAt k (deriv (fun ξ ↦ φ (f ξ))) ξ₀ :=
      (hg1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hξ₀)
    have hev : (fun ξ ↦ φ (v ξ)) =ᶠ[𝓝 ξ₀] deriv (fun ξ ↦ φ (f ξ)) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hξ₀) fun ξ hξ ↦ hv_apply ξ hξ φ
    exact hd.congr_of_eventuallyEq hev
  have hv_cont : ContinuousOn v Ω := hv_wdiff.continuousOn
  have hf_wdiff : WeaklyDiffOn k 𝕜 f Ω := fun ξ₀ hξ₀ φ ↦
    ((hweak φ).differentiableOn (by decide)).differentiableAt (hΩ.mem_nhds hξ₀)
  let D : k → (k →L[k] E) := fun ξ ↦ (ContinuousLinearMap.id k k).smulRight (v ξ)
  have hD_eq : ∀ ξ ∈ Ω, ∀ h : k, evalAlgBidual 𝕜 E (D ξ h) = weakFDeriv k 𝕜 f ξ h := by
    intro ξ hξ h
    ext φ
    rw [(hf_wdiff ξ hξ).weakFDeriv_apply]
    have hsc : φ (h • v ξ) = h • φ (v ξ) := (φ.restrictScalars k).map_smul h (v ξ)
    have hsmul_fderiv : fderiv k (fun z ↦ φ (f z)) ξ h = h • deriv (fun z ↦ φ (f z)) ξ := by
      have h1 : fderiv k (fun z ↦ φ (f z)) ξ h =
          fderiv k (fun z ↦ φ (f z)) ξ (h • (1 : k)) := by simp
      rw [h1, map_smul, fderiv_apply_one_eq_deriv]
    rw [evalAlgBidual_apply, hsmul_fderiv]
    simp [D, ContinuousLinearMap.smulRight_apply, hsc, hv_apply ξ hξ φ]
  have hD_cont : ContinuousOn (fun p : k × k ↦ D p.1 p.2) (Ω ×ˢ Set.univ) := by
    have hsm : ContinuousOn (fun p : k × k ↦ p.2 • v p.1) (Ω ×ˢ Set.univ) :=
      continuousOn_snd.smul (hv_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
    exact hsm.congr fun _ _ ↦ rfl
  exact (lcsContDiffOn_iff_weaklyDiffOn_continuousOn_evalAlgBidual (𝕜 := 𝕜) hΩ).mpr
    ⟨hf_wdiff, D, hD_eq, hD_cont⟩

/-- **Grothendieck's weak-holomorphy theorem:** if `f : ℂ → E` maps an open set `Ω ⊆ ℂ` into a
quasi-complete locally convex `ℂ`-vector space `E` and `φ ∘ f` is complex differentiable on `Ω` for
every `φ : StrongDual ℂ E`, then `f` is strongly continuously complex differentiable over `Ω`. -/
theorem lcsContDiffOn_of_weaklyHolomorphic {E : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hhol : ∀ φ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω) :
    LcsContDiffOn ℂ f Ω :=
  lcsContDiffOn_of_weaklyContDiffTwo_one (k := ℂ) (𝕜 := ℂ) hΩ fun φ ↦ (hhol φ).contDiffOn hΩ

end GrothendieckSchwartzOneDim

end LocallyConvex
