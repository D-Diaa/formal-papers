/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FisherInformation.Variational.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Attainment of Variational Fisher Information via Radial Bogovskii Transport

This module proves the equality-attainment direction of the Artstein–Ball–Barthe–Naor variational
characterization of hyperplane marginal Fisher information (`sliceDensity w e`):

- **One-Dimensional Smooth Attainment (`Module.finrank ℝ ↥(orthogonalHyperplane e) = 0`, `n = 1`)**:
  - `InformationTheory.sliceDensity_eq_of_finrank_orthogonalHyperplane_zero`: when `H_e` is
    `0`-dimensional, `sliceDensity w e t = w (t • e)` for every `t : ℝ`.
  - `InformationTheory.constant_field_attains_of_finrank_orthogonalHyperplane_zero`: the smooth
    constant field `p := fun _ ↦ e` attains exact variational equality without a second-moment
    hypothesis.
  - `InformationTheory.exists_contDiff_locationFisherInfo_sliceDensity_eq_of_dim_one`: smooth `C^∞`
    equality attainment on `EuclideanSpace ℝ (Fin 1)`.
- **Multidimensional Radial Bogovskii Attainment**
  (`1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e)`):
  - `InformationTheory.sliceScoreDiscrepancy`, `InformationTheory.sliceRadialRemainder`,
    `InformationTheory.sliceOptimalField`: explicit Bogovskii-type radial transport vector field
    satisfying `⟪sliceOptimalField w e x, e⟫ = 1` everywhere.
  - `InformationTheory.hasWeakDivergence_sliceOptimalField`: under finite second moment
    `∫ ‖x‖² w(x) dx < ∞`, `w • sliceOptimalField w e` is integrable and admits weak divergence
    `(h'/h ∘ ⟪·, e⟫) * w`.
  - `InformationTheory.exists_weakField_locationFisherInfo_sliceDensity_eq`,
    `InformationTheory.toReal_exists_weakField_locationFisherInfo_sliceDensity_eq`: dimension-free
    weak-divergence attainment theorem across all `n : ℕ`.

See `PaperLib.InformationTheory.FisherInformation.Variational.CorrelatedGaussian` for the
explicit non-product correlated 2D Gaussian separating suboptimal `C¹` fields from exact
attainment.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace InformationTheory

section ZeroDimAttainment

private lemma integrable_of_integral_eq_one_attain {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hni; rw [integral_undef hni] at hf; exact zero_ne_one hf

private lemma integrable_fderiv_dir_attain {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (fun x ↦ fderiv ℝ w x e) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ fderiv ℝ w x e) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp
      (measurable_fderiv ℝ w)).aestronglyMeasurable
  refine (integrable_norm_fderiv_of_fisherInfo hw_pos hw_int hw_info).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  simpa [he] using ContinuousLinearMap.le_opNorm (fderiv ℝ w x) e

private noncomputable def unitSpanIso {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (hfin : Module.finrank ℝ ↥(orthogonalHyperplane e) = 0) :
    ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun t := t • e
  map_add' a b := add_smul a b e
  map_smul' c a := mul_smul c a e
  invFun x := ⟪x, e⟫_ℝ
  left_inv t := by
    dsimp only
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  right_inv x := by
    have _ : Subsingleton ↥(orthogonalHyperplane e) := Module.finrank_zero_iff.mp hfin
    have hmem : x - ⟪x, e⟫_ℝ • e ∈ orthogonalHyperplane e :=
      sub_inner_smul_mem_orthogonalHyperplane e he x
    have hsub : (⟨x - ⟪x, e⟫_ℝ • e, hmem⟩ : ↥(orthogonalHyperplane e)) = 0 :=
      Subsingleton.elim _ _
    have h0 : x - ⟪x, e⟫_ℝ • e = 0 := congrArg Subtype.val hsub
    exact (sub_eq_zero.mp h0).symm
  norm_map' t := by
    change ‖t • e‖ = ‖t‖
    rw [norm_smul, he, mul_one]

private lemma volume_real_orthogonalHyperplane_eq_one_of_finrank_zero {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (hfin : Module.finrank ℝ ↥(orthogonalHyperplane e) = 0) :
    (volume : Measure ↥(orthogonalHyperplane e)).real Set.univ = 1 := by
  have _ : Subsingleton ↥(orthogonalHyperplane e) := Module.finrank_zero_iff.mp hfin
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  let uIso : ℝ ≃ᵐ EuclideanSpace ℝ (Fin n) := (unitSpanIso e he hfin).toHomeomorph.toMeasurableEquiv
  have hu_apply (t : ℝ) : uIso t = t • e := rfl
  have hg_iso : g ∘ uIso = fun t : ℝ ↦ Real.exp (-1 * t ^ 2) := by
    ext t
    dsimp only [g, Function.comp_apply]
    rw [hu_apply, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, neg_one_mul]
  have h1_int : Integrable (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq one_pos
  have hmp : MeasurePreserving uIso volume volume := (unitSpanIso e he hfin).measurePreserving
  have hg_int : Integrable g volume :=
    (hmp.integrable_comp_emb uIso.measurableEmbedding).mp (hg_iso ▸ h1_int)
  have hL : ∫ x, g x = Real.sqrt Real.pi := by
    have hcomp : (fun t : ℝ ↦ g (uIso t)) = fun t : ℝ ↦ Real.exp (-1 * t ^ 2) := hg_iso
    rw [← hmp.integral_comp' g, hcomp, integral_gaussian 1, div_one]
  have hR : ∫ x, g x =
      (volume : Measure ↥(orthogonalHyperplane e)).real Set.univ * Real.sqrt Real.pi := by
    rw [integral_comp_orthogonalSlice e he hg_int]
    have hslice : ∀ t : ℝ, (∫ y : ↥(orthogonalHyperplane e), g (t • e + y.1)) =
        (volume : Measure ↥(orthogonalHyperplane e)).real Set.univ * Real.exp (-1 * t ^ 2) := by
      intro t
      have hconst : (fun y : ↥(orthogonalHyperplane e) ↦ g (t • e + y.1)) =
          fun _ ↦ g (t • e) := funext fun y ↦ by
        rw [Subsingleton.eq_zero y, Submodule.coe_zero, add_zero]
      rw [hconst, integral_const, smul_eq_mul]
      dsimp only [g]
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, neg_one_mul]
    simp_rw [hslice, integral_const_mul]
    have hgauss : ∫ t : ℝ, Real.exp (-1 * t ^ 2) = Real.sqrt Real.pi := by
      simpa [div_one] using integral_gaussian (1 : ℝ)
    rw [hgauss]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact mul_right_cancel₀ hpi (by linarith)

/-- When the orthogonal hyperplane `H_e = (ℝ ∙ e)ᗮ` is `0`-dimensional, `sliceDensity w e t`
reduces identically to `w (t • e)`. -/
theorem sliceDensity_eq_of_finrank_orthogonalHyperplane_zero {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n) → ℝ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hfin : Module.finrank ℝ ↥(orthogonalHyperplane e) = 0) (t : ℝ) :
    sliceDensity w e t = w (t • e) := by
  have _ : Subsingleton ↥(orthogonalHyperplane e) := Module.finrank_zero_iff.mp hfin
  have hconst : (fun y : ↥(orthogonalHyperplane e) ↦ w (t • e + y.1)) = fun _ ↦ w (t • e) :=
    funext fun y ↦ by rw [Subsingleton.eq_zero y, Submodule.coe_zero, add_zero]
  rw [sliceDensity_apply, hconst, integral_const, smul_eq_mul,
    volume_real_orthogonalHyperplane_eq_one_of_finrank_zero e he hfin, one_mul]

/-- Smooth attainment in the `0`-dimensional hyperplane case (`n = 1`): the constant field
`p = fun _ ↦ e` is `C^∞` and attains exact equality in both `toReal` and `ℝ≥0∞` variational
Fisher information without needing a second-moment assumption. -/
theorem constant_field_attains_of_finrank_orthogonalHyperplane_zero {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hfin : Module.finrank ℝ ↥(orthogonalHyperplane e) = 0) :
    let p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun _ ↦ e
    ContDiff ℝ ∞ p ∧ (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
      Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
      Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)
        volume ∧
      (locationFisherInfo (volume.withDensity fun t ↦
          ENNReal.ofReal (sliceDensity w e t))).toReal =
        ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x ∧
      locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) =
        ∫⁻ x, ENNReal.ofReal
          ((TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) := by
  have hx_eq (x : EuclideanSpace ℝ (Fin n)) : ⟪x, e⟫_ℝ • e = x :=
    ((unitSpanIso e he hfin).right_inv x)
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int : Integrable w volume := integrable_of_integral_eq_one_attain hw_mass
  have hp_orth : ∀ x : EuclideanSpace ℝ (Fin n), ⟪e, e⟫_ℝ = 1 := fun _ ↦ by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hp_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖e‖ * w x) volume := by
    simpa [he] using hw_int
  have hdiv_pt : ∀ x : EuclideanSpace ℝ (Fin n),
      TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) x / w x =
        deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ := by
    intro x
    have hpd : TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) x = fderiv ℝ w x e :=
      MeasureTheory.pointwiseDiv_smul_const (hw_c1.differentiable one_ne_zero x)
    have hslice_eq : sliceDensity w e = fun t : ℝ ↦ w (t • e) :=
      funext (sliceDensity_eq_of_finrank_orthogonalHyperplane_zero w he hfin)
    have hder : deriv (sliceDensity w e) ⟪x, e⟫_ℝ = fderiv ℝ w x e := by
      have hl : HasDerivAt (fun s : ℝ ↦ s • e) e ⟪x, e⟫_ℝ := by
        simpa using (hasDerivAt_id ⟪x, e⟫_ℝ).smul_const e
      have hc : HasDerivAt (fun s : ℝ ↦ w (s • e)) (fderiv ℝ w (⟪x, e⟫_ℝ • e) e) ⟪x, e⟫_ℝ :=
        (hw_c1.differentiable one_ne_zero (⟪x, e⟫_ℝ • e)).hasFDerivAt.comp_hasDerivAt _ hl
      rw [hslice_eq, hc.deriv, hx_eq x]
    rw [hpd, hder, sliceDensity_eq_of_finrank_orthogonalHyperplane_zero w he hfin, hx_eq x]
  have hfish := (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_attain hw_pos hw_int hw_info he
  have ha2_int : Integrable (fun x ↦
      (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x) volume := by
    let uIso : ℝ ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      (unitSpanIso e he hfin).toHomeomorph.toMeasurableEquiv
    have hu_apply (t : ℝ) : uIso t = t • e := rfl
    have hmp : MeasurePreserving uIso volume volume := (unitSpanIso e he hfin).measurePreserving
    rw [← hmp.integrable_comp_emb uIso.measurableEmbedding]
    refine hfish.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hu_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      ← sliceDensity_eq_of_finrank_orthogonalHyperplane_zero w he hfin t]
    have hpt := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
    field_simp [hpt.ne']
  have hJ_int : Integrable
      (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) x / w x) ^ 2 * w x) volume :=
    ha2_int.congr (ae_of_all _ fun x ↦ by dsimp only; rw [hdiv_pt x])
  have hdef := integral_sub_sliceScore_sq_eq_of_hasWeakDivergence hw_c2 hw_pos hw_mass hw_info
    hw_hess he hp_orth hp_int ((hw_c1.smul contDiff_const).hasWeakDivergence) hJ_int
  have hpi : (w • fun _ : EuclideanSpace ℝ (Fin n) ↦ e) = fun y ↦ w y • e := rfl
  rw [hpi] at hdef
  have hzero : ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) x / w x -
      deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x = 0 := by
    simp_rw [hdiv_pt, sub_self, sq, zero_mul, integral_zero]
  have htoReal : (locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity w e t))).toReal =
      ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) x / w x) ^ 2 * w x := by
    linarith
  have hne_top : locationFisherInfo (volume.withDensity fun t ↦
      ENNReal.ofReal (sliceDensity w e t)) ≠ ⊤ :=
    (hasLocationScore_sliceDensity hw_c2 hw_pos hw_mass hw_info
      hw_hess he).locationFisherInfo_ne_top
  have hnn : ∀ᵐ x ∂volume, 0 ≤
      (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) x / w x) ^ 2 * w x :=
    ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos x).le
  refine ⟨contDiff_const, hp_orth, hp_int, hJ_int, htoReal, ?_⟩
  rw [← ENNReal.ofReal_toReal hne_top, htoReal, ofReal_integral_eq_lintegral_ofReal hJ_int hnn]

private lemma finrank_orthogonalHyperplane_add_one {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    1 + Module.finrank ℝ ↥(orthogonalHyperplane e) = n := by
  have hiso : (ℝ × ↥(orthogonalHyperplane e)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (orthogonalSliceEquiv e he).toLinearEquiv
  have h1 : Module.finrank ℝ (ℝ × ↥(orthogonalHyperplane e)) =
      1 + Module.finrank ℝ ↥(orthogonalHyperplane e) := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [← h1, hiso.finrank_eq, finrank_euclideanSpace_fin]

/-- On `EuclideanSpace ℝ (Fin 1)`, the orthogonal hyperplane `H_e` has dimension `0`, so the
constant unit field `fun _ ↦ e` is `C^∞` and attains exact variational Fisher equality without a
second-moment hypothesis. -/
theorem exists_contDiff_locationFisherInfo_sliceDensity_eq_of_dim_one
    {w : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1) :
    ∃ p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ ∞ p ∧ (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
        Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
        Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)
          volume ∧
        (locationFisherInfo (volume.withDensity fun t ↦
            ENNReal.ofReal (sliceDensity w e t))).toReal =
          ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x ∧
        locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) =
          ∫⁻ x, ENNReal.ofReal
            ((TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) := by
  have hfin : Module.finrank ℝ ↥(orthogonalHyperplane e) = 0 := by
    have hsum := finrank_orthogonalHyperplane_add_one he
    omega
  exact ⟨fun _ ↦ e, constant_field_attains_of_finrank_orthogonalHyperplane_zero hw_c2 hw_pos hw_mass
    hw_info hw_hess he hfin⟩

end ZeroDimAttainment

section RadialBogovskii

/-- Pointwise slice-score discrepancy `F(x) := (h'(⟪x, e⟫) / h(⟪x, e⟫)) * w(x) - ∂_e w(x)`. -/
noncomputable def sliceScoreDiscrepancy {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x - fderiv ℝ w x e

/-- Definitional unfolding of `InformationTheory.sliceScoreDiscrepancy`. -/
lemma sliceScoreDiscrepancy_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) :
    sliceScoreDiscrepancy w e x =
      (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x - fderiv ℝ w x e := by
  rfl

/-- Pointwise evaluation of `InformationTheory.sliceScoreDiscrepancy`. -/
theorem sliceScoreDiscrepancy_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) :
    sliceScoreDiscrepancy w e x =
      (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x - fderiv ℝ w x e := by
  rfl

/-- Radial Bogovskii transport remainder
`R(x) := -(∫ s in Ioi 1, s^(d - 1) * F(⟪x, e⟫ e + s (x - ⟪x, e⟫ e))) • (x - ⟪x, e⟫ e)`
where `d = Module.finrank ℝ ↥(orthogonalHyperplane e)`. -/
noncomputable def sliceRadialRemainder {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let d : ℕ := Module.finrank ℝ ↥(orthogonalHyperplane e)
  let y : EuclideanSpace ℝ (Fin n) := x - ⟪x, e⟫_ℝ • e
  (-(∫ (s : ℝ) in Set.Ioi (1 : ℝ),
    s ^ (d - 1) * sliceScoreDiscrepancy w e (⟪x, e⟫_ℝ • e + s • y))) • y

/-- Definitional unfolding of `InformationTheory.sliceRadialRemainder`. -/
lemma sliceRadialRemainder_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) :
    sliceRadialRemainder w e x =
      (-(∫ (s : ℝ) in Set.Ioi (1 : ℝ),
        s ^ (Module.finrank ℝ ↥(orthogonalHyperplane e) - 1) *
          sliceScoreDiscrepancy w e (⟪x, e⟫_ℝ • e + s • (x - ⟪x, e⟫_ℝ • e)))) •
        (x - ⟪x, e⟫_ℝ • e) := by rfl

/-- Explicit Bogovskii variational equalizer vector field `p(x) := e` when `dim(e^⊥) = 0`, and
`p(x) := e + (w x)⁻¹ • sliceRadialRemainder w e x` when `dim(e^⊥) ≥ 1`. -/
noncomputable def sliceOptimalField {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if Module.finrank ℝ ↥(orthogonalHyperplane e) = 0 then e
  else e + (w x)⁻¹ • sliceRadialRemainder w e x

/-- Definitional unfolding of `InformationTheory.sliceOptimalField`. -/
lemma sliceOptimalField_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) :
    sliceOptimalField w e x =
      if Module.finrank ℝ ↥(orthogonalHyperplane e) = 0 then e
      else e + (w x)⁻¹ • sliceRadialRemainder w e x := by rfl

/-- Unconditional unit-direction normalization `⟪sliceOptimalField w e x, e⟫ = 1` at every point
`x : EuclideanSpace ℝ (Fin n)` for every unit vector `e`. -/
theorem sliceOptimalField_inner_self {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪sliceOptimalField w e x, e⟫_ℝ = 1 := by
  rw [sliceOptimalField_def]
  split_ifs
  · rw [real_inner_self_eq_norm_sq, he, one_pow]
  · rw [inner_add_left, real_inner_self_eq_norm_sq, he, one_pow,
      sliceRadialRemainder_def, smul_smul, inner_smul_left, RCLike.conj_to_real,
      (mem_orthogonalHyperplane_iff e _).mp (sub_inner_smul_mem_orthogonalHyperplane e he x),
      mul_zero, add_zero]

private lemma integrable_inv_sq_Ioi_one :
    IntegrableOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) volume ∧
      ∫ s : ℝ in Set.Ioi (1 : ℝ), (s ^ 2)⁻¹ = 1 := by
  have hd : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt (fun t : ℝ ↦ -t⁻¹) (s ^ 2)⁻¹ s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    exact ((hasDerivAt_inv hs0).neg).congr_deriv (by ring)
  have hlim : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd
    (fun s _ ↦ inv_nonneg.mpr (sq_nonneg s)) hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun s _ ↦ inv_nonneg.mpr (sq_nonneg s)) hlim
  rw [inv_one, zero_sub, neg_neg] at heq
  exact ⟨hint, heq⟩

private lemma sliceScoreDiscrepancy_data {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Continuous (sliceScoreDiscrepancy w e) ∧
      Integrable (sliceScoreDiscrepancy w e) volume ∧
      Integrable (fun x ↦ ‖x - ⟪x, e⟫_ℝ • e‖ * |sliceScoreDiscrepancy w e x|) volume ∧
      Integrable (fun x ↦
        (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x) volume ∧
      Integrable (fun x ↦
        (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x) volume := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int : Integrable w volume := integrable_of_integral_eq_one_attain hw_mass
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_attain hw_pos hw_int hw_info he
  have hc1_h := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hfish := (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hc_h : Continuous (sliceDensity w e) := continuous_sliceDensity hw_c1 hw_int he hw_e
  have ha_cont : Continuous fun t : ℝ ↦ deriv (sliceDensity w e) t / sliceDensity w e t :=
    (hc1_h.continuous_deriv le_rfl).div hc_h fun t ↦
      (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  have hF_cont : Continuous (sliceScoreDiscrepancy w e) := by
    have heq : sliceScoreDiscrepancy w e = fun x ↦
        (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x -
          fderiv ℝ w x e := rfl
    rw [heq]
    exact ((ha_cont.comp (continuous_id.inner continuous_const)).mul hw_c1.continuous).sub
      ((hw_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have ha2w_int : Integrable (fun x ↦
      (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x) volume := by
    have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
    rw [← hmp.integrable_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding]
    change Integrable (fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
      (deriv (sliceDensity w e) ⟪orthogonalSliceMeasurableEquiv e he sy, e⟫_ℝ /
        sliceDensity w e ⟪orthogonalSliceMeasurableEquiv e he sy, e⟫_ℝ) ^ 2 *
        w (orthogonalSliceMeasurableEquiv e he sy)) (volume.prod volume)
    simp_rw [orthogonalSliceMeasurableEquiv_apply, inner_smul_add_orthogonalHyperplane e he]
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · exact (((ha_cont.comp continuous_fst).pow 2).mul
        (hw_c1.continuous.comp ((continuous_fst.smul continuous_const).add
          (continuous_subtype_val.comp continuous_snd)))).aestronglyMeasurable
    · dsimp only
      exact ((continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1 t).const_mul _
    · refine hfish.congr (ae_of_all _ fun t ↦ ?_)
      have hnn (y : ↥(orthogonalHyperplane e)) :
          0 ≤ (deriv (sliceDensity w e) t / sliceDensity w e t) ^ 2 * w (t • e + y.1) :=
        mul_nonneg (sq_nonneg _) (hw_pos _).le
      simp_rw [Real.norm_of_nonneg (hnn _), integral_const_mul]
      rw [← sliceDensity_apply w e t]
      have hht := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
      field_simp [hht.ne']
  have haw_int : Integrable (fun x ↦
      (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x) volume := by
    refine ((ha2w_int.add hw_int).const_mul 2⁻¹).mono'
      (((ha_cont.comp (continuous_id.inner continuous_const)).mul
        hw_c1.continuous).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hwx := (hw_pos x).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwx]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg
      (|deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ| - 1),
      sq_abs (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ)]
  have hF_int : Integrable (sliceScoreDiscrepancy w e) volume := haw_int.sub hw_e
  have hy_norm (x : EuclideanSpace ℝ (Fin n)) : ‖x - ⟪x, e⟫_ℝ • e‖ ≤ ‖x‖ := by
    have h_orth : ⟪x - ⟪x, e⟫_ℝ • e, ⟪x, e⟫_ℝ • e⟫_ℝ = 0 := by
      rw [inner_smul_right, (mem_orthogonalHyperplane_iff e _).mp
        (sub_inner_smul_mem_orthogonalHyperplane e he x), mul_zero]
    have hpyth : ‖x‖ ^ 2 = ‖x - ⟪x, e⟫_ℝ • e‖ ^ 2 + ‖⟪x, e⟫_ℝ • e‖ ^ 2 := by
      have hx : x = (x - ⟪x, e⟫_ℝ • e) + ⟪x, e⟫_ℝ • e := by abel
      conv_lhs => rw [hx]
      rw [norm_add_sq_real, h_orth, mul_zero, add_zero]
    have hsq : ‖x - ⟪x, e⟫_ℝ • e‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖⟪x, e⟫_ℝ • e‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hdom : Integrable (fun x ↦
      2⁻¹ * (2 * ‖x‖ ^ 2 * w x +
        (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x +
        ‖∇ w x‖ ^ 2 / w x)) volume :=
    ((((hw_sq.const_mul 2).add ha2w_int).add hw_info).const_mul 2⁻¹).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hyF_int :
      Integrable (fun x ↦ ‖x - ⟪x, e⟫_ℝ • e‖ * |sliceScoreDiscrepancy w e x|) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ‖x - ⟪x, e⟫_ℝ • e‖ * |sliceScoreDiscrepancy w e x|) volume := by
      have h_in : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ :=
        continuous_id.inner continuous_const
      have hdiff_c : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x - ⟪x, e⟫_ℝ • e :=
        continuous_id.sub (h_in.smul continuous_const)
      exact (hdiff_c.norm.mul hF_cont.abs).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    set a_x := deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ
    have h1 : ‖x‖ * |a_x * w x| ≤ 2⁻¹ * (‖x‖ ^ 2 * w x + a_x ^ 2 * w x) := by
      rw [abs_mul, abs_of_pos hwx]
      nlinarith [sq_nonneg (‖x‖ - |a_x|), sq_abs a_x]
    have hde : |fderiv ℝ w x e| ≤ ‖∇ w x‖ := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      simpa [Real.norm_eq_abs, he] using ContinuousLinearMap.le_opNorm (fderiv ℝ w x) e
    have hsne : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr hwx).ne'
    have hsqw : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt hwx.le
    have h2 : ‖x‖ * |fderiv ℝ w x e| ≤ 2⁻¹ * (‖x‖ ^ 2 * w x + ‖∇ w x‖ ^ 2 / w x) := by
      have hquad : 0 ≤ (‖x‖ * Real.sqrt (w x) - |fderiv ℝ w x e| / Real.sqrt (w x)) ^ 2 :=
        sq_nonneg _
      have hsplit : (‖x‖ * Real.sqrt (w x) - |fderiv ℝ w x e| / Real.sqrt (w x)) ^ 2 =
          ‖x‖ ^ 2 * w x - 2 * (‖x‖ * |fderiv ℝ w x e|) + fderiv ℝ w x e ^ 2 / w x := by
        rw [sub_sq, mul_pow, div_pow, hsqw]
        have hcancel : 2 * (‖x‖ * Real.sqrt (w x)) * (|fderiv ℝ w x e| / Real.sqrt (w x)) =
            2 * (‖x‖ * |fderiv ℝ w x e|) := by
          field_simp [hsne]
        rw [hcancel, sq_abs]
      have hde_sq0 : fderiv ℝ w x e ^ 2 ≤ ‖∇ w x‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hde)
      have hde_sq : fderiv ℝ w x e ^ 2 / w x ≤ ‖∇ w x‖ ^ 2 / w x :=
        div_le_div_of_nonneg_right hde_sq0 hwx.le
      linarith
    have hnorm : ‖‖x - ⟪x, e⟫_ℝ • e‖ * |sliceScoreDiscrepancy w e x|‖ =
        ‖x - ⟪x, e⟫_ℝ • e‖ * |sliceScoreDiscrepancy w e x| :=
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    have htri : |sliceScoreDiscrepancy w e x| ≤ |a_x * w x| + |fderiv ℝ w x e| := by
      rw [sliceScoreDiscrepancy_apply]
      exact abs_sub _ _
    rw [hnorm]
    calc ‖x - ⟪x, e⟫_ℝ • e‖ * |sliceScoreDiscrepancy w e x|
        ≤ ‖x‖ * (|a_x * w x| + |fderiv ℝ w x e|) :=
          mul_le_mul (hy_norm x) htri (abs_nonneg _) (norm_nonneg _)
      _ = ‖x‖ * |a_x * w x| + ‖x‖ * |fderiv ℝ w x e| := mul_add _ _ _
      _ ≤ 2⁻¹ * (2 * ‖x‖ ^ 2 * w x + a_x ^ 2 * w x + ‖∇ w x‖ ^ 2 / w x) := by linarith
  exact ⟨hF_cont, hF_int, hyF_int, ha2w_int, haw_int⟩

private lemma integral_sliceScoreDiscrepancy_slice_eq_zero {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (t : ℝ) :
    ∫ y : ↥(orthogonalHyperplane e), sliceScoreDiscrepancy w e (t • e + y.1) = 0 := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int : Integrable w volume := integrable_of_integral_eq_one_attain hw_mass
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_attain hw_pos hw_int hw_info he
  have hw_sl := (continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1 t
  have hdw_sl := (continuous_sliceIntegral_of_deriv_integrable
    ((hw_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const) hw_e he
    (by
      have hdiff : ∀ x, DifferentiableAt ℝ (fderiv ℝ w) x :=
        (hw_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      refine hw_hess.mono' (((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp
        (measurable_fderiv ℝ (fun y ↦ fderiv ℝ w y e))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      have heq : fderiv ℝ (fun y ↦ fderiv ℝ w y e) x =
          (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ w) x) :=
        ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
      rw [heq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      calc ‖fderiv ℝ (fderiv ℝ w) x e e‖
          ≤ ‖fderiv ℝ (fderiv ℝ w) x e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ w) x‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ w) x‖ := by rw [he, mul_one, mul_one])).1 t
  have hfun : (fun y : ↥(orthogonalHyperplane e) ↦ sliceScoreDiscrepancy w e (t • e + y.1)) =
      fun y ↦ (deriv (sliceDensity w e) t / sliceDensity w e t) * w (t • e + y.1) -
        fderiv ℝ w (t • e + y.1) e := by
    ext y
    rw [sliceScoreDiscrepancy_apply, inner_smul_add_orthogonalHyperplane e he]
  rw [hfun, integral_sub (hw_sl.const_mul _) hdw_sl, integral_const_mul, ← sliceDensity_apply w e t,
    ← (hasDerivAt_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he t).deriv]
  have hht := (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  field_simp [hht]
  ring

private lemma integrable_radialKernel_sliceDiscrepancy {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hd : 1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e)) :
    Integrable
      (fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        tys.2 ^ (Module.finrank ℝ ↥(orthogonalHyperplane e) - 1) *
          ‖tys.1.2.1‖ * |sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)|)
      ((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
  set d : ℕ := Module.finrank ℝ ↥(orthogonalHyperplane e)
  obtain ⟨hF_cont, _, hyF_int, _, _⟩ :=
    sliceScoreDiscrepancy_data hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  set φ : (ℝ × ↥(orthogonalHyperplane e)) × ℝ → ℝ := fun tys ↦
    tys.2 ^ (d - 1) * ‖tys.1.2.1‖ * |sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)|
  have hφ_cont : Continuous φ := by
    have h1 : Continuous fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        tys.2 ^ (d - 1) * ‖tys.1.2.1‖ :=
      (continuous_snd.pow (d - 1)).mul
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm)
    have h2 : Continuous fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        |sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)| :=
      (hF_cont.comp (((continuous_fst.comp continuous_fst).smul continuous_const).add
        (continuous_snd.smul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))))).abs
    exact h1.mul h2
  have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
  have hyF_prod : Integrable (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      ‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|) (volume.prod volume) := by
    have h_eq : (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
          ‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|) =
        fun ty ↦ ‖orthogonalSliceMeasurableEquiv e he ty -
            ⟪orthogonalSliceMeasurableEquiv e he ty, e⟫_ℝ • e‖ *
          |sliceScoreDiscrepancy w e (orthogonalSliceMeasurableEquiv e he ty)| := by
      ext ty
      rw [orthogonalSliceMeasurableEquiv_apply, inner_smul_add_orthogonalHyperplane e he,
        add_sub_cancel_left]
    rw [h_eq]
    exact (hmp.integrable_comp_emb
      (orthogonalSliceMeasurableEquiv e he).measurableEmbedding).mpr hyF_int
  have hlin : ∫⁻ p : (ℝ × ↥(orthogonalHyperplane e)) × ℝ, ENNReal.ofReal (φ p)
      ∂((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))) < ⊤ := by
    rw [lintegral_prod_symm _ hφ_cont.measurable.ennreal_ofReal.aemeasurable]
    have hstep : ∀ s ∈ Set.Ioi (1 : ℝ),
        (∫⁻ ty : ℝ × ↥(orthogonalHyperplane e),
          ENNReal.ofReal (φ (ty, s)) ∂(volume.prod volume)) =
          ENNReal.ofReal (s ^ 2)⁻¹ *
            ∫⁻ ty : ℝ × ↥(orthogonalHyperplane e),
              ENNReal.ofReal (‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|)
                ∂(volume.prod volume) := by
      intro s hs
      have hs0 : 0 < s := lt_trans zero_lt_one (Set.mem_Ioi.mp hs)
      have hφs_m : AEMeasurable
          (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦ ENNReal.ofReal (φ (ty, s)))
          (volume.prod volume) :=
        (hφ_cont.comp
          (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hφs_m]
      have h_inner (t : ℝ) :
          (∫⁻ y : ↥(orthogonalHyperplane e), ENNReal.ofReal (φ ((t, y), s))) =
            ENNReal.ofReal (s ^ 2)⁻¹ *
              ∫⁻ z : ↥(orthogonalHyperplane e),
                ENNReal.ofReal (‖z.1‖ * |sliceScoreDiscrepancy w e (t • e + z.1)|) := by
        let g : ↥(orthogonalHyperplane e) → ℝ≥0∞ := fun z ↦
          ENNReal.ofReal ((s ^ 2)⁻¹ * (‖z.1‖ * |sliceScoreDiscrepancy w e (t • e + z.1)|) *
            s ^ d)
        have hcomp_g : (fun y : ↥(orthogonalHyperplane e) ↦ ENNReal.ofReal (φ ((t, y), s))) =
            fun y ↦ g (s • y) := by
          ext y
          dsimp only [φ, g]
          have hnorm : ‖s • y.1‖ = s * ‖y.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]
          have hpow : s ^ (d - 1) * ‖y.1‖ = (s ^ 2)⁻¹ * ‖s • y.1‖ * s ^ d := by
            rw [hnorm]
            have hpd : s ^ d = s ^ (d - 1) * s := by
              conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
            rw [hpd]
            field_simp [hs0.ne']
          congr 1
          change s ^ (d - 1) * ‖y.1‖ * |sliceScoreDiscrepancy w e (t • e + s • y.1)| =
            (s ^ 2)⁻¹ * (‖s • y.1‖ * |sliceScoreDiscrepancy w e (t • e + s • y.1)|) * s ^ d
          rw [hpow]
          ring
        have hg_m : Measurable g :=
          ((measurable_const.mul ((continuous_subtype_val.norm.measurable).mul
            (hF_cont.comp (continuous_const.add continuous_subtype_val)).abs.measurable)).mul
            measurable_const).ennreal_ofReal
        rw [hcomp_g, ← lintegral_map hg_m (measurable_const_smul s),
          Measure.map_addHaar_smul _ hs0.ne', lintegral_smul_measure]
        have hsd_ne : s ^ d ≠ 0 := pow_ne_zero d hs0.ne'
        have habs_sd : |(s ^ Module.finrank ℝ ↥(orthogonalHyperplane e))⁻¹| = (s ^ d)⁻¹ :=
          abs_of_pos (inv_pos.mpr (pow_pos hs0 d))
        rw [habs_sd]
        have hpull : g = fun z ↦
            ENNReal.ofReal ((s ^ 2)⁻¹ * s ^ d) *
              ENNReal.ofReal (‖z.1‖ * |sliceScoreDiscrepancy w e (t • e + z.1)|) := by
          ext z
          dsimp only [g]
          rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (pow_pos hs0 d).le)]
          congr 1
          ring
        have hf_m : Measurable fun z : ↥(orthogonalHyperplane e) ↦
            ENNReal.ofReal (‖z.1‖ * |sliceScoreDiscrepancy w e (t • e + z.1)|) :=
          ((continuous_subtype_val.norm.measurable).mul
            (hF_cont.comp
              (continuous_const.add continuous_subtype_val)).abs.measurable).ennreal_ofReal
        rw [hpull, lintegral_const_mul _ hf_m, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hs0 d).le)]
        congr 2
        field_simp [hsd_ne]
      simp_rw [h_inner]
      have hprod_m : Measurable fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
          ENNReal.ofReal (‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|) :=
        ((continuous_subtype_val.comp continuous_snd).norm.mul
          (hF_cont.comp ((continuous_fst.smul continuous_const).add
            (continuous_subtype_val.comp continuous_snd))).abs).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hprod_m.lintegral_prod_right']
      congr 1
      exact (lintegral_prod _ hprod_m.aemeasurable).symm
    have hcongr : ∫⁻ s : ℝ in Set.Ioi (1 : ℝ),
        ∫⁻ ty : ℝ × ↥(orthogonalHyperplane e),
          ENNReal.ofReal (φ (ty, s)) ∂(volume.prod volume) =
        (∫⁻ s : ℝ in Set.Ioi (1 : ℝ), ENNReal.ofReal (s ^ 2)⁻¹) *
          ∫⁻ ty : ℝ × ↥(orthogonalHyperplane e),
            ENNReal.ofReal (‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|)
              ∂(volume.prod volume) := by
      have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioi (1 : ℝ))),
          (∫⁻ ty : ℝ × ↥(orthogonalHyperplane e),
            ENNReal.ofReal (φ (ty, s)) ∂(volume.prod volume)) =
            ENNReal.ofReal (s ^ 2)⁻¹ *
              ∫⁻ ty : ℝ × ↥(orthogonalHyperplane e),
                ENNReal.ofReal (‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|)
                  ∂(volume.prod volume) :=
        (ae_restrict_mem measurableSet_Ioi).mono hstep
      have hm : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ 2)⁻¹) :=
        (measurable_id.pow_const 2).inv.ennreal_ofReal
      rw [lintegral_congr_ae hae, lintegral_mul_const _ hm]
    rw [hcongr]
    have h_Ioi : ∫⁻ s : ℝ in Set.Ioi (1 : ℝ), ENNReal.ofReal (s ^ 2)⁻¹ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_sq_Ioi_one.1
        (ae_of_all _ fun s ↦ inv_nonneg.mpr (sq_nonneg s)), integrable_inv_sq_Ioi_one.2,
        ENNReal.ofReal_one]
    rw [h_Ioi, one_mul]
    have hfin := hyF_prod.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin
    simpa [Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), Real.norm_eq_abs,
      abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)] using hfin
  refine ⟨hφ_cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlin
  have hae_nonneg : ∀ᵐ p : (ℝ × ↥(orthogonalHyperplane e)) × ℝ
      ∂((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))), 1 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ))))
  filter_upwards [hae_nonneg] with p hp
  have hp0 : 0 ≤ φ p := by
    have hlt : 0 < p.2 := lt_trans zero_lt_one hp
    exact mul_nonneg (mul_nonneg (pow_nonneg hlt.le _) (norm_nonneg _)) (abs_nonneg _)
  rw [Real.eNorm_of_nonneg hp0]

private lemma integrable_sliceRadialRemainder {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hd : 1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e)) :
    Integrable (sliceRadialRemainder w e) volume := by
  set d : ℕ := Module.finrank ℝ ↥(orthogonalHyperplane e)
  obtain ⟨hF_cont, _, _, _, _⟩ :=
    sliceScoreDiscrepancy_data hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  have hker :=
    integrable_radialKernel_sliceDiscrepancy hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he hd
  let Φ : (ℝ × ↥(orthogonalHyperplane e)) × ℝ → EuclideanSpace ℝ (Fin n) := fun tys ↦
    -(tys.2 ^ (d - 1) * sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) • tys.1.2.1
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        -(tys.2 ^ (d - 1) * sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) :=
      ((continuous_snd.pow (d - 1)).mul (hF_cont.comp
        (((continuous_fst.comp continuous_fst).smul continuous_const).add
          (continuous_snd.smul (continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst)))))).neg
    exact h1.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hΦ_int : Integrable Φ ((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    refine hker.mono' hΦ_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : (ℝ × ↥(orthogonalHyperplane e)) × ℝ
        ∂((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))), 1 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ))))
    filter_upwards [hae] with p hp
    have hs0 : 0 ≤ p.2 ^ (d - 1) := pow_nonneg (lt_trans zero_lt_one hp).le _
    dsimp only [Φ]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs0]
    exact le_of_eq (by ring)
  have hint_prod : Integrable (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      sliceRadialRemainder w e (ty.1 • e + ty.2.1)) (volume.prod volume) := by
    refine hΦ_int.integral_prod_left.congr (ae_of_all _ fun ty ↦ ?_)
    dsimp only [Φ]
    rw [sliceRadialRemainder_def, inner_smul_add_orthogonalHyperplane e he, add_sub_cancel_left]
    simp_rw [neg_smul, integral_neg, integral_smul_const]
    dsimp only [d]
  have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
  have h_eq : (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      sliceRadialRemainder w e (ty.1 • e + ty.2.1)) =
      sliceRadialRemainder w e ∘ orthogonalSliceMeasurableEquiv e he := rfl
  rw [h_eq] at hint_prod
  exact (hmp.integrable_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding).mp
    hint_prod

private lemma sliceRadialRemainder_lhs_eq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hd : 1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {B : ℝ} (hB' : ∀ x, ‖∇ φ x‖ ≤ B) :
    let d : ℕ := Module.finrank ℝ ↥(orthogonalHyperplane e)
    let G₁ : (ℝ × ↥(orthogonalHyperplane e)) × ℝ → ℝ := fun tys ↦
      -(tys.2 ^ (d - 1) * sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) *
        ⟪∇ φ (tys.1.1 • e + tys.1.2.1), tys.1.2.1⟫_ℝ
    Integrable G₁ ((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))) ∧
      ∫ x, ⟪∇ φ x, sliceRadialRemainder w e x⟫_ℝ =
        ∫ s : ℝ in Set.Ioi (1 : ℝ),
          ∫ ty : ℝ × ↥(orthogonalHyperplane e), G₁ (ty, s) ∂(volume.prod volume) := by
  set d : ℕ := Module.finrank ℝ ↥(orthogonalHyperplane e)
  obtain ⟨hF_cont, _, _, _, _⟩ :=
    sliceScoreDiscrepancy_data hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  have hker :=
    integrable_radialKernel_sliceDiscrepancy hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he hd
  let G₁ : (ℝ × ↥(orthogonalHyperplane e)) × ℝ → ℝ := fun tys ↦
    -(tys.2 ^ (d - 1) * sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) *
      ⟪∇ φ (tys.1.1 • e + tys.1.2.1), tys.1.2.1⟫_ℝ
  have hG₁_cont : Continuous G₁ := by
    have h1 : Continuous fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        -(tys.2 ^ (d - 1) * sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) :=
      ((continuous_snd.pow (d - 1)).mul (hF_cont.comp
        (((continuous_fst.comp continuous_fst).smul continuous_const).add
          (continuous_snd.smul (continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst)))))).neg
    have h2 : Continuous fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        ⟪∇ φ (tys.1.1 • e + tys.1.2.1), tys.1.2.1⟫_ℝ :=
      ((hφ.continuous_gradient one_ne_zero).comp
        (((continuous_fst.comp continuous_fst).smul continuous_const).add
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).inner
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    exact h1.mul h2
  have hG₁_int : Integrable G₁ ((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    refine (hker.const_mul B).mono' hG₁_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : (ℝ × ↥(orthogonalHyperplane e)) × ℝ
        ∂((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))), 1 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with p hp
    have hs0 : 0 ≤ p.2 ^ (d - 1) := pow_nonneg (lt_trans zero_lt_one hp).le _
    dsimp only [G₁]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg hs0]
    have hcs : |⟪∇ φ (p.1.1 • e + p.1.2.1), p.1.2.1⟫_ℝ| ≤ B * ‖p.1.2.1‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB' _) (norm_nonneg _))
    calc p.2 ^ (d - 1) * |sliceScoreDiscrepancy w e (p.1.1 • e + p.2 • p.1.2.1)| *
          |⟪∇ φ (p.1.1 • e + p.1.2.1), p.1.2.1⟫_ℝ|
        ≤ p.2 ^ (d - 1) * |sliceScoreDiscrepancy w e (p.1.1 • e + p.2 • p.1.2.1)| *
            (B * ‖p.1.2.1‖) := by gcongr
      _ = B * (p.2 ^ (d - 1) * ‖p.1.2.1‖ *
            |sliceScoreDiscrepancy w e (p.1.1 • e + p.2 • p.1.2.1)|) := by ring
  refine ⟨hG₁_int, ?_⟩
  have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
  have hcomp : ∫ x, ⟪∇ φ x, sliceRadialRemainder w e x⟫_ℝ =
      ∫ ty : ℝ × ↥(orthogonalHyperplane e),
        ⟪∇ φ (ty.1 • e + ty.2.1), sliceRadialRemainder w e (ty.1 • e + ty.2.1)⟫_ℝ
        ∂(volume.prod volume) :=
    (hmp.integral_comp' (fun x ↦ ⟪∇ φ x, sliceRadialRemainder w e x⟫_ℝ)).symm
  rw [hcomp]
  have hinner_eq : (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      ⟪∇ φ (ty.1 • e + ty.2.1), sliceRadialRemainder w e (ty.1 • e + ty.2.1)⟫_ℝ) =ᵐ[
        volume.prod volume]
      fun ty ↦ ∫ s : ℝ in Set.Ioi (1 : ℝ), G₁ (ty, s) := by
    filter_upwards [hG₁_int.prod_right_ae] with ty _
    rw [sliceRadialRemainder_def, inner_smul_add_orthogonalHyperplane e he, add_sub_cancel_left]
    have hcomm : ⟪∇ φ (ty.1 • e + ty.2.1),
        (-(∫ (s : ℝ) in Set.Ioi (1 : ℝ),
          s ^ (d - 1) * sliceScoreDiscrepancy w e (ty.1 • e + s • ty.2.1))) • ty.2.1⟫_ℝ =
        -(∫ (s : ℝ) in Set.Ioi (1 : ℝ),
          s ^ (d - 1) * sliceScoreDiscrepancy w e (ty.1 • e + s • ty.2.1)) *
          ⟪∇ φ (ty.1 • e + ty.2.1), ty.2.1⟫_ℝ := by
      rw [inner_smul_right]
    rw [hcomm, ← integral_neg, ← integral_mul_const]
  rw [integral_congr_ae hinner_eq]
  exact integral_integral_swap hG₁_int

private lemma sliceRadialRemainder_scale_swap {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hd : 1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {B : ℝ} (hB' : ∀ x, ‖∇ φ x‖ ≤ B)
    (hG₁_int : Integrable (fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
      -(tys.2 ^ (Module.finrank ℝ ↥(orthogonalHyperplane e) - 1) *
        sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) *
        ⟪∇ φ (tys.1.1 • e + tys.1.2.1), tys.1.2.1⟫_ℝ)
      ((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ))))) :
    (∫ s : ℝ in Set.Ioi (1 : ℝ),
      ∫ ty : ℝ × ↥(orthogonalHyperplane e),
        -(s ^ (Module.finrank ℝ ↥(orthogonalHyperplane e) - 1) *
          sliceScoreDiscrepancy w e (ty.1 • e + s • ty.2.1)) *
          ⟪∇ φ (ty.1 • e + ty.2.1), ty.2.1⟫_ℝ ∂(volume.prod volume)) =
      ∫ ty : ℝ × ↥(orthogonalHyperplane e),
        (∫ s : ℝ in Set.Ioi (1 : ℝ),
          -((s ^ 2)⁻¹ * ⟪∇ φ (ty.1 • e + s⁻¹ • ty.2.1), ty.2.1⟫_ℝ) *
            sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)) ∂(volume.prod volume) := by
  set d : ℕ := Module.finrank ℝ ↥(orthogonalHyperplane e)
  obtain ⟨hF_cont, _, hyF_int, _, _⟩ :=
    sliceScoreDiscrepancy_data hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  let G₁ : (ℝ × ↥(orthogonalHyperplane e)) × ℝ → ℝ := fun tys ↦
    -(tys.2 ^ (d - 1) * sliceScoreDiscrepancy w e (tys.1.1 • e + tys.2 • tys.1.2.1)) *
      ⟪∇ φ (tys.1.1 • e + tys.1.2.1), tys.1.2.1⟫_ℝ
  let G₂ : (ℝ × ↥(orthogonalHyperplane e)) × ℝ → ℝ := fun tys ↦
    -((tys.2 ^ 2)⁻¹ * ⟪∇ φ (tys.1.1 • e + tys.2⁻¹ • tys.1.2.1), tys.1.2.1⟫_ℝ) *
      sliceScoreDiscrepancy w e (tys.1.1 • e + tys.1.2.1)
  have hG₂_meas : Measurable G₂ := by
    have hgrad_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∇ φ x) :=
      (hφ.continuous_gradient one_ne_zero).measurable
    have harg_m : Measurable fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        tys.1.1 • e + tys.2⁻¹ • tys.1.2.1 :=
      ((continuous_fst.comp continuous_fst).measurable.smul measurable_const).add
        ((measurable_snd.inv).smul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)).measurable)
    have hF_m : Measurable fun tys : (ℝ × ↥(orthogonalHyperplane e)) × ℝ ↦
        sliceScoreDiscrepancy w e (tys.1.1 • e + tys.1.2.1) :=
      hF_cont.measurable.comp (((continuous_fst.comp continuous_fst).smul continuous_const).add
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).measurable
    exact ((((measurable_snd.pow_const 2).inv).mul
      (continuous_inner.measurable.comp ((hgrad_m.comp harg_m).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).measurable))).neg).mul
      hF_m
  have hyF_prod : Integrable (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      ‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|) (volume.prod volume) := by
    have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
    have h_eq : (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
          ‖ty.2.1‖ * |sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)|) =
        fun ty ↦ ‖orthogonalSliceMeasurableEquiv e he ty -
            ⟪orthogonalSliceMeasurableEquiv e he ty, e⟫_ℝ • e‖ *
          |sliceScoreDiscrepancy w e (orthogonalSliceMeasurableEquiv e he ty)| := by
      ext ty
      rw [orthogonalSliceMeasurableEquiv_apply, inner_smul_add_orthogonalHyperplane e he,
        add_sub_cancel_left]
    rw [h_eq]
    exact (hmp.integrable_comp_emb
      (orthogonalSliceMeasurableEquiv e he).measurableEmbedding).mpr hyF_int
  have hG₂_int : Integrable G₂ ((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hmul := hyF_prod.mul_prod (integrable_inv_sq_Ioi_one.1.const_mul B)
    refine hmul.mono' hG₂_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : (ℝ × ↥(orthogonalHyperplane e)) × ℝ
        ∂((volume.prod volume).prod (volume.restrict (Set.Ioi (1 : ℝ)))), 1 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with p _
    dsimp only [G₂]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg p.2))]
    have hcs : |⟪∇ φ (p.1.1 • e + p.2⁻¹ • p.1.2.1), p.1.2.1⟫_ℝ| ≤ B * ‖p.1.2.1‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB' _) (norm_nonneg _))
    calc (p.2 ^ 2)⁻¹ * |⟪∇ φ (p.1.1 • e + p.2⁻¹ • p.1.2.1), p.1.2.1⟫_ℝ| *
          |sliceScoreDiscrepancy w e (p.1.1 • e + p.1.2.1)|
        ≤ (p.2 ^ 2)⁻¹ * (B * ‖p.1.2.1‖) *
            |sliceScoreDiscrepancy w e (p.1.1 • e + p.1.2.1)| := by gcongr
      _ = (‖p.1.2.1‖ * |sliceScoreDiscrepancy w e (p.1.1 • e + p.1.2.1)|) *
            (B * (p.2 ^ 2)⁻¹) := by ring
  have hscale : ∀ᵐ s ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      (∫ ty : ℝ × ↥(orthogonalHyperplane e), G₁ (ty, s) ∂(volume.prod volume)) =
        ∫ ty : ℝ × ↥(orthogonalHyperplane e), G₂ (ty, s) ∂(volume.prod volume) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hG₁_int.prod_left_ae,
      hG₂_int.prod_left_ae] with s hs hG₁s hG₂s
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [integral_prod _ hG₁s, integral_prod _ hG₂s]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    let k : ↥(orthogonalHyperplane e) → ℝ := fun z ↦
      -(s ^ (d - 1) * sliceScoreDiscrepancy w e (t • e + z.1)) *
        ⟪∇ φ (t • e + s⁻¹ • z.1), s⁻¹ • z.1⟫_ℝ
    have hk_comp : (fun y : ↥(orthogonalHyperplane e) ↦ G₁ ((t, y), s)) = fun y ↦ k (s • y) := by
      ext y
      dsimp only [G₁, k, Submodule.coe_smul]
      rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    have hk_cont : Continuous k := by
      have h1 : Continuous fun z : ↥(orthogonalHyperplane e) ↦
          -(s ^ (d - 1) * sliceScoreDiscrepancy w e (t • e + z.1)) :=
        (continuous_const.mul (hF_cont.comp (continuous_const.add continuous_subtype_val))).neg
      have hsm : Continuous fun z : ↥(orthogonalHyperplane e) ↦ s⁻¹ • z.1 :=
        (continuous_const : Continuous fun _ : ↥(orthogonalHyperplane e) ↦ s⁻¹).smul
          continuous_subtype_val
      have harg : Continuous fun z : ↥(orthogonalHyperplane e) ↦ t • e + s⁻¹ • z.1 :=
        continuous_const.add hsm
      have hgrad : Continuous fun z : ↥(orthogonalHyperplane e) ↦
          ∇ φ (t • e + s⁻¹ • z.1) :=
        (hφ.continuous_gradient one_ne_zero).comp harg
      exact h1.mul (hgrad.inner hsm)
    have hk_meas : Measurable k := hk_cont.measurable
    rw [hk_comp, ← integral_map (measurable_const_smul s).aemeasurable hk_meas.aestronglyMeasurable,
      Measure.map_addHaar_smul _ hs0.ne', integral_smul_measure]
    have habs_sd : |(s ^ Module.finrank ℝ ↥(orthogonalHyperplane e))⁻¹| = (s ^ d)⁻¹ :=
      abs_of_pos (inv_pos.mpr (pow_pos hs0 d))
    rw [ENNReal.toReal_ofReal (abs_nonneg _), habs_sd, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [k, G₂]
    have hpd : s ^ d = s ^ (d - 1) * s := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [inner_smul_right, hpd]
    field_simp [hs0.ne']
  rw [integral_congr_ae hscale, ← integral_integral_swap hG₂_int]

private lemma sliceRadialRemainder_ftc {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {B : ℝ} (hB' : ∀ x, ‖∇ φ x‖ ≤ B) (ty : ℝ × ↥(orthogonalHyperplane e)) :
    (∫ s : ℝ in Set.Ioi (1 : ℝ),
      -((s ^ 2)⁻¹ * ⟪∇ φ (ty.1 • e + s⁻¹ • ty.2.1), ty.2.1⟫_ℝ) *
        sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)) =
      (φ (ty.1 • e) - φ (ty.1 • e + ty.2.1)) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1) := by
  simp_rw [integral_mul_const]
  have hder : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun r : ℝ ↦ φ (ty.1 • e + r⁻¹ • ty.2.1))
        (-((s ^ 2)⁻¹ * ⟪∇ φ (ty.1 • e + s⁻¹ • ty.2.1), ty.2.1⟫_ℝ)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    have hl : HasDerivAt (fun r : ℝ ↦ ty.1 • e + r⁻¹ • ty.2.1)
        ((-(s ^ 2)⁻¹) • ty.2.1) s := by
      simpa [neg_div, one_div] using ((hasDerivAt_inv hs0).smul_const ty.2.1).const_add (ty.1 • e)
    have hf : HasFDerivAt φ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∇ φ (ty.1 • e + s⁻¹ • ty.2.1)))
        (ty.1 • e + s⁻¹ • ty.2.1) := by
      simpa [toDual_gradient] using (hφ.differentiable one_ne_zero _).hasFDerivAt
    refine (hf.comp_hasDerivAt s hl).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_right]
    ring
  have hint : IntegrableOn
      (fun s : ℝ ↦ -((s ^ 2)⁻¹ * ⟪∇ φ (ty.1 • e + s⁻¹ • ty.2.1), ty.2.1⟫_ℝ))
      (Set.Ioi (1 : ℝ)) volume := by
    refine (integrable_inv_sq_Ioi_one.1.const_mul (B * ‖ty.2.1‖)).mono' ?_ ?_
    · refine ((measurable_id.pow_const 2).inv.mul
        (continuous_inner.measurable.comp
          (((hφ.continuous_gradient one_ne_zero).measurable.comp
            (measurable_const.add ((measurable_id.inv).smul measurable_const))).prodMk
            measurable_const))).neg.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
      have hcs : |⟪∇ φ (ty.1 • e + s⁻¹ • ty.2.1), ty.2.1⟫_ℝ| ≤ B * ‖ty.2.1‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB' _) (norm_nonneg _))
      calc (s ^ 2)⁻¹ * |⟪∇ φ (ty.1 • e + s⁻¹ • ty.2.1), ty.2.1⟫_ℝ|
          ≤ (s ^ 2)⁻¹ * (B * ‖ty.2.1‖) := by gcongr
        _ = B * ‖ty.2.1‖ * (s ^ 2)⁻¹ := by ring
  have hlim : Tendsto (fun r : ℝ ↦ φ (ty.1 • e + r⁻¹ • ty.2.1)) atTop (𝓝 (φ (ty.1 • e))) := by
    have harg : Tendsto (fun r : ℝ ↦ ty.1 • e + r⁻¹ • ty.2.1) atTop (𝓝 (ty.1 • e)) := by
      have h0 : Tendsto (fun r : ℝ ↦ ty.1 • e + r⁻¹ • ty.2.1) atTop
          (𝓝 (ty.1 • e + (0 : ℝ) • ty.2.1)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.smul tendsto_const_nhds)
      rwa [zero_smul, add_zero] at h0
    exact (hφ.continuous.tendsto _).comp harg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hint hlim, inv_one, one_smul]

private lemma hasWeakDivergence_sliceRadialRemainder {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hd : 1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e)) :
    MeasureTheory.HasWeakDivergence volume
      (sliceRadialRemainder w e) (sliceScoreDiscrepancy w e) := by
  obtain ⟨_, hF_int, _, _, _⟩ :=
    sliceScoreDiscrepancy_data hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  have hR_int :=
    integrable_sliceRadialRemainder hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he hd
  rw [MeasureTheory.hasWeakDivergence_iff]
  refine ⟨hR_int.locallyIntegrable, hF_int.locallyIntegrable, fun ψ ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := ψ
  have hφ : ContDiff ℝ 1 φ := ψ.contDiff.of_le (by simp)
  have hφ_cs : HasCompactSupport φ := ψ.hasCompactSupport
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp
    (hφ_cs.isCompact_range hφ.continuous).isBounded
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (hφ_cs.gradient.isCompact_range (hφ.continuous_gradient one_ne_zero)).isBounded
  have hA' : ∀ x, |φ x| ≤ A := fun x ↦ by simpa [Real.norm_eq_abs] using hA _ ⟨x, rfl⟩
  have hB' : ∀ x, ‖∇ φ x‖ ≤ B := fun x ↦ hB _ ⟨x, rfl⟩
  obtain ⟨hG₁_int, hLHS⟩ :=
    sliceRadialRemainder_lhs_eq hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he hd hφ hB'
  have hswap := sliceRadialRemainder_scale_swap hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq
    he hd hφ hB' hG₁_int
  rw [hLHS, hswap]
  simp_rw [sliceRadialRemainder_ftc w e hφ hB']
  have hF_prod : Integrable (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)) (volume.prod volume) := by
    have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
    exact ((hmp.integrable_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding).mpr
      hF_int)
  have h1_int : Integrable (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      φ (ty.1 • e) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)) (volume.prod volume) := by
    refine (hF_prod.norm.const_mul A).mono' ?_ (ae_of_all _ fun ty ↦ ?_)
    · exact ((hφ.continuous.comp (continuous_fst.smul continuous_const)).aestronglyMeasurable).mul
        hF_prod.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (sliceScoreDiscrepancy w e _)]
      exact mul_le_mul_of_nonneg_right (hA' _) (norm_nonneg _)
  have h2_int : Integrable (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      φ (ty.1 • e + ty.2.1) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1))
      (volume.prod volume) := by
    refine (hF_prod.norm.const_mul A).mono' ?_ (ae_of_all _ fun ty ↦ ?_)
    · exact ((hφ.continuous.comp ((continuous_fst.smul continuous_const).add
        (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable).mul
        hF_prod.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (sliceScoreDiscrepancy w e _)]
      exact mul_le_mul_of_nonneg_right (hA' _) (norm_nonneg _)
  have hsplit : (fun ty : ℝ × ↥(orthogonalHyperplane e) ↦
      (φ (ty.1 • e) - φ (ty.1 • e + ty.2.1)) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)) =
      fun ty ↦ φ (ty.1 • e) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1) -
        φ (ty.1 • e + ty.2.1) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1) := by
    ext ty; ring
  rw [hsplit, integral_sub h1_int h2_int]
  have hvan : ∫ ty : ℝ × ↥(orthogonalHyperplane e),
      φ (ty.1 • e) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1) ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ h1_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [integral_const_mul,
      integral_sliceScoreDiscrepancy_slice_eq_zero hw_c2 hw_pos hw_mass hw_info hw_hess he t,
      mul_zero]
    rfl
  have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
  have hRHS : ∫ ty : ℝ × ↥(orthogonalHyperplane e),
      φ (ty.1 • e + ty.2.1) * sliceScoreDiscrepancy w e (ty.1 • e + ty.2.1)
        ∂(volume.prod volume) =
      ∫ x, φ x * sliceScoreDiscrepancy w e x :=
    hmp.integral_comp' (fun x ↦ φ x * sliceScoreDiscrepancy w e x)
  rw [hvan, zero_sub, hRHS]

/-- Under `hw_c2`, `hw_pos`, `hw_mass`, `hw_info`, `hw_hess`, and finite second moment
`∫ ‖x‖² * w x < ∞`, the explicit Bogovskii field `sliceOptimalField w e` satisfies
`Integrable (fun x ↦ ‖sliceOptimalField w e x‖ * w x) volume` and weak divergence
`HasWeakDivergence volume (fun x ↦ w x • sliceOptimalField w e x) ((h'/h ∘ ⟪·, e⟫) * w)`. -/
theorem hasWeakDivergence_sliceOptimalField {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let D : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x
    Integrable (fun x ↦ ‖sliceOptimalField w e x‖ * w x) volume ∧
      Integrable (fun x ↦ (D x / w x) ^ 2 * w x) volume ∧
      MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • sliceOptimalField w e x) D := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int : Integrable w volume := integrable_of_integral_eq_one_attain hw_mass
  obtain ⟨_, _, _, ha2w_int, _⟩ :=
    sliceScoreDiscrepancy_data hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  set D : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x
  have hD_sq : Integrable (fun x ↦ (D x / w x) ^ 2 * w x) volume :=
    ha2w_int.congr (ae_of_all _ fun x ↦ by
      dsimp only [D]; rw [mul_div_cancel_right₀ _ (hw_pos x).ne'])
  by_cases hfin : Module.finrank ℝ ↥(orthogonalHyperplane e) = 0
  · have _ : Subsingleton ↥(orthogonalHyperplane e) := Module.finrank_zero_iff.mp hfin
    have hx_eq (x : EuclideanSpace ℝ (Fin n)) : ⟪x, e⟫_ℝ • e = x :=
      ((unitSpanIso e he hfin).right_inv x)
    have hp_eq : sliceOptimalField w e = fun _ ↦ e := by
      ext x; rw [sliceOptimalField_def]; simp [hfin]
    have hp_int : Integrable (fun x ↦ ‖sliceOptimalField w e x‖ * w x) volume := by
      rw [hp_eq]; simpa [he] using hw_int
    have hdiv_e : MeasureTheory.HasWeakDivergence volume
        (fun y : EuclideanSpace ℝ (Fin n) ↦ w y • e)
        (TauCeti.PDE.pointwiseDiv fun y ↦ w y • e) :=
      (hw_c1.smul (contDiff_const (c := e))).hasWeakDivergence
        (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    have hDeq : TauCeti.PDE.pointwiseDiv (fun y : EuclideanSpace ℝ (Fin n) ↦ w y • e) = D := by
      ext x
      rw [MeasureTheory.pointwiseDiv_smul_const (hw_c1.differentiable one_ne_zero x)]
      have hslice_eq : sliceDensity w e = fun t : ℝ ↦ w (t • e) :=
        funext (sliceDensity_eq_of_finrank_orthogonalHyperplane_zero w he hfin)
      have hl : HasDerivAt (fun s : ℝ ↦ s • e) e ⟪x, e⟫_ℝ := by
        simpa using (hasDerivAt_id ⟪x, e⟫_ℝ).smul_const e
      have hc : HasDerivAt (fun s : ℝ ↦ w (s • e)) (fderiv ℝ w (⟪x, e⟫_ℝ • e) e) ⟪x, e⟫_ℝ :=
        (hw_c1.differentiable one_ne_zero (⟪x, e⟫_ℝ • e)).hasFDerivAt.comp_hasDerivAt _ hl
      dsimp only [D]
      rw [hslice_eq]
      dsimp only
      rw [hc.deriv, hx_eq x, div_mul_cancel₀ _ (hw_pos x).ne']
    have hwp_opt : (fun y : EuclideanSpace ℝ (Fin n) ↦ w y • e) =
        fun x ↦ w x • sliceOptimalField w e x := by
      ext x; simp [hp_eq]
    rw [hDeq] at hdiv_e
    rw [hwp_opt] at hdiv_e
    exact ⟨hp_int, hD_sq, hdiv_e⟩
  · have hd : 1 ≤ Module.finrank ℝ ↥(orthogonalHyperplane e) := Nat.pos_of_ne_zero hfin
    have hR_int := integrable_sliceRadialRemainder hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he hd
    have hR_div := hasWeakDivergence_sliceRadialRemainder hw_c2 hw_pos hw_mass hw_info hw_hess
      hw_sq he hd
    have hwp_eq : (fun x ↦ w x • sliceOptimalField w e x) =
        (fun x ↦ w x • e) + sliceRadialRemainder w e := by
      ext x
      rw [sliceOptimalField_def, Pi.add_apply]
      simp [hfin, smul_add, smul_smul, mul_inv_cancel₀ (hw_pos x).ne', one_smul]
    have hp_int : Integrable (fun x ↦ ‖sliceOptimalField w e x‖ * w x) volume := by
      have hV_int : Integrable (fun x ↦ w x • sliceOptimalField w e x) volume := by
        rw [hwp_eq]
        exact (hw_int.smul_const e).add hR_int
      refine hV_int.norm.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hw_pos x).le, mul_comm]
    have hdiv_e : MeasureTheory.HasWeakDivergence volume (fun y ↦ w y • e)
        (TauCeti.PDE.pointwiseDiv fun y ↦ w y • e) :=
      (hw_c1.smul (contDiff_const (c := e))).hasWeakDivergence
        (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    have hDeq : TauCeti.PDE.pointwiseDiv (fun y ↦ w y • e) +
        sliceScoreDiscrepancy w e = D := by
      ext x
      rw [Pi.add_apply, MeasureTheory.pointwiseDiv_smul_const (hw_c1.differentiable one_ne_zero x),
        sliceScoreDiscrepancy_apply]
      dsimp only [D]; ring
    refine ⟨hp_int, hD_sq, ?_⟩
    rw [hwp_eq, ← hDeq]
    exact hdiv_e.add hR_div

end RadialBogovskii

section CombinedAttainment

/-- **Real-valued variational Fisher attainment (all dimensions `n : ℕ`)**: for a strictly
positive `C²` probability density `w` with finite Fisher information, integrable Hessian, and finite
second moment `∫ ‖x‖² w < ∞`, the explicit Bogovskii field `sliceOptimalField w e` satisfies
`⟪p x, e⟫ = 1`, `∫ ‖p‖ w < ∞`, admits weak divergence `D = (h'/h ∘ ⟪·, e⟫) w`, and attains exact
equality `(locationFisherInfo (h dt)).toReal = ∫ (D / w)² * w`. -/
theorem toReal_exists_weakField_locationFisherInfo_sliceDensity_eq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (D : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
        Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
        MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • p x) D ∧
        Integrable (fun x ↦ (D x / w x) ^ 2 * w x) volume ∧
        (locationFisherInfo (volume.withDensity fun t ↦
            ENNReal.ofReal (sliceDensity w e t))).toReal =
          ∫ x, (D x / w x) ^ 2 * w x := by
  set D : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * w x
  obtain ⟨hp_int, hD_sq, hdiv⟩ :=
    hasWeakDivergence_sliceOptimalField hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  have hdef := integral_sub_sliceScore_sq_eq_of_hasWeakDivergence hw_c2 hw_pos hw_mass hw_info
    hw_hess he (sliceOptimalField_inner_self w he) hp_int hdiv hD_sq
  have hzero_fun : (fun x ↦ (D x / w x -
      deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x) =
      fun _ ↦ 0 := funext fun x ↦ by
    dsimp only [D]
    rw [mul_div_cancel_right₀ _ (hw_pos x).ne', sub_self, zero_pow two_ne_zero, zero_mul]
  have hzero : ∫ x, (D x / w x -
      deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x = 0 := by
    rw [hzero_fun, integral_zero]
  exact ⟨sliceOptimalField w e, D, sliceOptimalField_inner_self w he, hp_int, hdiv, hD_sq,
    by linarith⟩

/-- **Extended-real variational Fisher attainment (all dimensions `n : ℕ`)**: for a strictly
positive `C²` probability density `w` with finite Fisher information, integrable Hessian, and finite
second moment `∫ ‖x‖² w < ∞`, there exists `p` admitting weak divergence `div(w p) = D` with
`⟪p x, e⟫ = 1`, `∫ ‖p‖ w < ∞`, and exact equality
`locationFisherInfo (h dt) = ∫⁻ ENNReal.ofReal ((D / w)² * w)`. -/
theorem exists_weakField_locationFisherInfo_sliceDensity_eq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    (hw_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (D : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
        Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
        MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • p x) D ∧
        locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) =
          ∫⁻ x, ENNReal.ofReal ((D x / w x) ^ 2 * w x) := by
  obtain ⟨p, D, hp_orth, hp_int, hdiv, hD_sq, htoReal⟩ :=
    toReal_exists_weakField_locationFisherInfo_sliceDensity_eq
      hw_c2 hw_pos hw_mass hw_info hw_hess hw_sq he
  have hne_top :=
    (hasLocationScore_sliceDensity hw_c2 hw_pos hw_mass hw_info
      hw_hess he).locationFisherInfo_ne_top
  have hnn : ∀ᵐ x ∂volume, 0 ≤ (D x / w x) ^ 2 * w x :=
    ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos x).le
  refine ⟨p, D, hp_orth, hp_int, hdiv, ?_⟩
  rw [← ENNReal.ofReal_toReal hne_top, htoReal, ofReal_integral_eq_lintegral_ofReal hD_sq hnn]

end CombinedAttainment

end InformationTheory


