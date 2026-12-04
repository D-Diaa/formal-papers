/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Analysis.BoundedVariation.Radial.Basic
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.BoundedVariation.VariationMeasure
import PaperLib.Analysis.BoundedVariation.EssentialVariation.WholeLine
import PaperLib.Optimization.FirstOrder.BallSmoothing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
/-!
# Radial Disintegration of Distributional Total Variation

This module develops radial disintegration formulas for distributional total variation
(`TauCeti.totalVariationOn`) on Euclidean spaces `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), building
on `TauCeti.openAnnulus` and `TauCeti.openExterior` from
`PaperLib.Analysis.BoundedVariation.Radial.Basic`:

1. **Bundled open intervals, rays, and Euclidean radial domains**: `TauCeti.openIoo`,
   `TauCeti.openIoi`, `TauCeti.radialAnnulus`, and `TauCeti.radialExterior` with `@[simp]`
   membership and monotonicity lemmas, plus `TauCeti.openAnnulus_le_openExterior`.
2. **Weak radial disintegration**: equivalence of local integrability on annuli and intervals
   (`TauCeti.locallyIntegrableOn_radialAnnulus_iff`) and the weak radial supremum identities on
   annuli (`TauCeti.totalVariationOn_radialAnnulus_eq_iSup`,
   `TauCeti.totalVariationOn_radialAnnulus_eq_iSup_contDiff_one`) and exteriors
   (`TauCeti.totalVariationOn_radialExterior_eq_iSup`), proved via the spherical divergence
   theorem uniformly for all `d ≥ 1`.
3. **Weighted variation disintegration and subinterval bounds**: equivalence of finite/locally
   finite variation (`TauCeti.totalVariationOn_radialAnnulus_lt_top_iff`,
   `TauCeti.locallyFiniteVariation_radialAnnulus_iff`), weighted variation-measure integration
   (`TauCeti.iSup_weighted_eq_lintegral_variationMeasure_Ioo`,
   `TauCeti.totalVariationOn_radialAnnulus_eq_lintegral_variationMeasure`,
   `TauCeti.totalVariationOn_radialExterior_eq_lintegral_variationMeasure`), the `C¹` derivative
   specialization (`TauCeti.totalVariationOn_radialAnnulus_eq_lintegral_deriv_of_contDiff`),
   compact subinterval bounds (`TauCeti.setLIntegral_pow_variationMeasure_Icc_le`,
   `TauCeti.variationMeasure_Icc_eq_totalVariationOn_of_eqOn_const`), and concrete ball/exterior
   witnesses (`TauCeti.totalVariationOn_indicator_ball_zero`,
   `TauCeti.totalVariationOn_indicator_compl_ball_zero`).
-/
public section

noncomputable section

open MeasureTheory Metric Module Set Filter TopologicalSpace TestFunction Function
open scoped ENNReal NNReal ContDiff Distributions Topology InnerProductSpace

namespace TauCeti

/-! ### 1. Bundled open intervals, rays, and Euclidean radial domains -/

/-- Every bounded open annulus `openAnnulus a b` is contained in `openExterior a`. -/
theorem openAnnulus_le_openExterior {E : Type*} [SeminormedAddCommGroup E] (a b : ℝ) :
    openAnnulus (E := E) a b ≤ openExterior a :=
  fun _ hx ↦ mem_openExterior.mpr (mem_openAnnulus.mp hx).1

/-- The Euclidean open annulus `{x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ < b}`. -/
abbrev radialAnnulus (d : ℕ) (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openAnnulus (E := EuclideanSpace ℝ (Fin d)) a b

theorem radialAnnulus_def (d : ℕ) (a b : ℝ) :
    (radialAnnulus d a b : Set (EuclideanSpace ℝ (Fin d))) = {x | a < ‖x‖ ∧ ‖x‖ < b} :=
  openAnnulus_def a b

theorem mem_radialAnnulus {d : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ radialAnnulus d a b ↔ a < ‖x‖ ∧ ‖x‖ < b := mem_openAnnulus

theorem radialAnnulus_mono {d : ℕ} {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    radialAnnulus d a₁ b₁ ≤ radialAnnulus d a₂ b₂ := openAnnulus_mono ha hb

theorem radialAnnulus_eq_bot {d : ℕ} {a b : ℝ} (h : b ≤ a) : radialAnnulus d a b = ⊥ :=
  openAnnulus_eq_bot h

/-- The Euclidean open exterior `{x : EuclideanSpace ℝ (Fin d) | a < ‖x‖}`. -/
abbrev radialExterior (d : ℕ) (a : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openExterior (E := EuclideanSpace ℝ (Fin d)) a

theorem radialExterior_def (d : ℕ) (a : ℝ) :
    (radialExterior d a : Set (EuclideanSpace ℝ (Fin d))) = {x | a < ‖x‖} :=
  openExterior_def a

theorem mem_radialExterior {d : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ radialExterior d a ↔ a < ‖x‖ := mem_openExterior

theorem radialExterior_anti {d : ℕ} {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) :
    radialExterior d a₂ ≤ radialExterior d a₁ := openExterior_anti h

theorem radialAnnulus_le_radialExterior {d : ℕ} (a b : ℝ) :
    radialAnnulus d a b ≤ radialExterior d a := openAnnulus_le_openExterior a b

/-- The open interval `(a, b) ⊆ ℝ` bundled as `TopologicalSpace.Opens ℝ`. -/
def openIoo (a b : ℝ) : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- Unfolding lemma for the underlying set of `TauCeti.openIoo`. -/
@[simp, grind =]
theorem openIoo_def (a b : ℝ) : (openIoo a b : Set ℝ) = Set.Ioo a b := (rfl)

@[simp, grind =]
theorem mem_openIoo {a b x : ℝ} : x ∈ openIoo a b ↔ a < x ∧ x < b := Iff.rfl

/-- `openIoo` is antitone in the left endpoint and monotone in the right endpoint. -/
theorem openIoo_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    openIoo a₁ b₁ ≤ openIoo a₂ b₂ := Ioo_subset_Ioo ha hb

/-- The open ray `(a, ∞) ⊆ ℝ` bundled as `TopologicalSpace.Opens ℝ`. -/
def openIoi (a : ℝ) : Opens ℝ := ⟨Set.Ioi a, isOpen_Ioi⟩

/-- Unfolding lemma for the underlying set of `TauCeti.openIoi`. -/
@[simp, grind =]
theorem openIoi_def (a : ℝ) : (openIoi a : Set ℝ) = Set.Ioi a := (rfl)

@[simp, grind =]
theorem mem_openIoi {a x : ℝ} : x ∈ openIoi a ↔ a < x := Iff.rfl

/-- `openIoi` is antitone in the left endpoint. -/
theorem openIoi_anti {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) :
    openIoi a₂ ≤ openIoi a₁ := Ioi_subset_Ioi h

/-! ### 2. Radial vector fields and weak radial disintegration -/

section RadialDisintegrationHelpers

local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

private lemma divergenceCLM_real_eq_deriv {Ω : Opens ℝ} (ψ : 𝓓(Ω, ℝ)) (x : ℝ) :
    divergenceCLM ψ x = deriv (ψ : ℝ → ℝ) x := by
  rw [divergenceCLM_apply, ((ψ.contDiff.differentiable (by simp) x).hasDerivAt).hasFDerivAt.fderiv]
  exact LinearMap.trace_smulRight ((1 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) _

private lemma sphereArea_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (d : ℝ) * volume.real (ball (0 : Euc d) 1) := by
  have : NeZero d := ⟨by omega⟩
  have h : 0 < volume.real (ball (0 : Euc d) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  positivity

private lemma isCompact_preimage_norm {d : ℕ} {K : Set ℝ} (hK : IsCompact K) :
    IsCompact (norm ⁻¹' K : Set (Euc d)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : Euc d) R).of_isClosed_subset
    (hK.isClosed.preimage continuous_norm) fun x hx ↦ ?_
  simpa [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg x)] using hR hx

private lemma radialExterior_eq_iSup_radialAnnulus {d : ℕ} (a : ℝ) :
    radialExterior d a = ⨆ n : ℕ, radialAnnulus d a (a + (n : ℝ) + 1) := by
  ext x
  simp only [SetLike.mem_coe, mem_openExterior, Opens.coe_iSup, mem_iUnion, mem_openAnnulus]
  exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt (‖x‖ - a); ⟨n, hx, by linarith⟩,
    fun ⟨_, hx, _⟩ ↦ hx⟩

private lemma hasFDerivAt_norm_euclidean {d : ℕ} {x : Euc d} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Euc d ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (((hasFDerivAt_id x).norm_sq.sqrt (pow_ne_zero 2 hpos.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
  ext v; simp [nsmul_eq_mul, Real.sqrt_sq hpos.le]; field_simp

private lemma trace_fderiv_radialVec {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ} {ψ' : ℝ}
    {x : Euc d} (hx : x ≠ 0) (hψ : HasDerivAt ψ ψ' ‖x‖) :
    LinearMap.trace ℝ (Euc d) (fderiv ℝ (fun y : Euc d ↦ (ψ ‖y‖ / ‖y‖ ^ d) • y) x :
      Euc d →ₗ[ℝ] Euc d) = ψ' / ‖x‖ ^ (d - 1) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℝ := (ψ' * ‖x‖ ^ d - ψ ‖x‖ * ((d : ℝ) * ‖x‖ ^ (d - 1))) / (‖x‖ ^ d) ^ 2 * ‖x‖⁻¹
  have hcomp : HasFDerivAt (fun y : Euc d ↦ ψ ‖y‖ / ‖y‖ ^ d) (c • innerSL ℝ x) x :=
    ((hψ.div (hasDerivAt_pow d ‖x‖) (pow_ne_zero d hr.ne')).comp_hasFDerivAt x
      (hasFDerivAt_norm_euclidean hx)).congr_fderiv (by ext v; simp [c, smul_eq_mul]; ring)
  have hvec : HasFDerivAt (fun y : Euc d ↦ (ψ ‖y‖ / ‖y‖ ^ d) • y)
      ((ψ ‖x‖ / ‖x‖ ^ d) • ContinuousLinearMap.id ℝ (Euc d) +
        c • (innerSL ℝ x).smulRight x) x :=
    (hcomp.smul (hasFDerivAt_id x)).congr_fderiv (by ext v; simp [smul_smul])
  have htr : LinearMap.trace ℝ (Euc d)
      (((innerSL ℝ x).smulRight x : Euc d →L[ℝ] Euc d) : Euc d →ₗ[ℝ] Euc d) = ⟪x, x⟫_ℝ :=
    LinearMap.trace_smulRight ((innerSL ℝ x) : Euc d →ₗ[ℝ] ℝ) x
  rw [hvec.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin,
    smul_eq_mul, htr, real_inner_self_eq_norm_sq, c]
  rw [show ‖x‖ ^ d = ‖x‖ ^ (d - 1) * ‖x‖ by rw [← pow_succ, Nat.sub_add_cancel hd]]
  field_simp [hr.ne', pow_ne_zero (d - 1) hr.ne']; ring

private lemma integral_radial_div_eq {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    {f : Euc d → ℝ} {f_rad : ℝ → ℝ} (hf_rad : ∀ x, f x = f_rad ‖x‖)
    {D : Euc d → ℝ} {ψ : ℝ → ℝ} (hint : Integrable (fun x ↦ D x * f x) volume)
    (hD : ∀ x : Euc d, x ≠ 0 → D x = deriv ψ ‖x‖ / ‖x‖ ^ (d - 1))
    (hsupp : tsupport ψ ⊆ Set.Ioo a b) :
    ∫ x, D x * f x = (d : ℝ) * volume.real (ball (0 : Euc d) 1) *
        ∫ r in Set.Ioo a b, deriv ψ r * f_rad r := by
  have : NeZero d := ⟨by omega⟩; have : Nontrivial (Euc d) := inferInstance
  rw [integral_eq_integral_Ioi_integral_toSphere _ hint]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ (Euc d) - 1) •
        ∫ u : sphere (0 : Euc d) 1, D (r • (u : Euc d)) * f (r • (u : Euc d))
          ∂(volume : Measure _).toSphere =
      (volume : Measure (Euc d)).toSphere.real univ * (deriv ψ r * f_rad r) := fun r hr ↦ by
    rw [finrank_euclideanSpace_fin]
    have hcongr : ∀ u : sphere (0 : Euc d) 1,
        D (r • (u : Euc d)) * f (r • (u : Euc d)) = (deriv ψ r / r ^ (d - 1)) * f_rad r :=
      fun u ↦ by
        have hn : ‖r • (u : Euc d)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
        have hne : r • (u : Euc d) ≠ 0 :=
          fun h0 ↦ by rw [h0, norm_zero] at hn; linarith [Set.mem_Ioi.mp hr]
        rw [hf_rad, hD _ hne, hn]
    simp_rw [hcongr]; rw [integral_const, smul_eq_mul, smul_eq_mul]
    field_simp [pow_ne_zero (d - 1) (Set.mem_Ioi.mp hr).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  congr 1
  have hzero : ∀ r ∉ Set.Ioo a b, deriv ψ r * f_rad r = 0 := fun r hr ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hsupp (tsupport_deriv_subset hm)), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Set.Ioi 0)) hzero,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))]

private def radialTestField {d : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (ψ : 𝓓(openIoo a b, ℝ)) : 𝓓(radialAnnulus d a b, Euc d) :=
  let F : Euc d → Euc d := fun x ↦ (ψ ‖x‖ / ‖x‖ ^ d) • x
  have hF0 : ∀ x : Euc d, ‖x‖ ∉ tsupport (ψ : ℝ → ℝ) → F x = 0 := fun x hx ↦ by
    simp [F, image_eq_zero_of_notMem_tsupport hx]
  have hsupp : Function.support F ⊆ norm ⁻¹' tsupport (ψ : ℝ → ℝ) := fun x hx ↦
    by_contra fun h ↦ hx (hF0 x h)
  have hcl : IsClosed (norm ⁻¹' tsupport (ψ : ℝ → ℝ) : Set (Euc d)) :=
    (isClosed_tsupport _).preimage continuous_norm
  have hcd : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx0 : x = 0
    · subst hx0
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hcl.isOpen_compl.mem_nhds (by
          simpa using fun h ↦ (ha.trans_lt (ψ.tsupport_subset h).1).ne rfl)) fun y hy ↦ hF0 y hy)
    · have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Euc d ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
      exact ((ψ.contDiff.contDiffAt.comp x hn).div (hn.pow d)
        (pow_ne_zero d (norm_ne_zero_iff.mpr hx0))).smul contDiffAt_id
  ⟨F, hcd, HasCompactSupport.of_support_subset_isCompact
    (isCompact_preimage_norm ψ.hasCompactSupport.isCompact) hsupp,
    fun _ hx ↦ mem_openAnnulus.mpr (ψ.tsupport_subset (closure_minimal hsupp hcl hx))⟩

private lemma norm_radialTestField_le_one {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    (ψ : 𝓓(openIoo a b, ℝ)) (hψ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1))
    (x : Euc d) : ‖radialTestField (d := d) ha ψ x‖ ≤ 1 := by
  change ‖(ψ ‖x‖ / ‖x‖ ^ d) • x‖ ≤ 1
  by_cases hx : ‖x‖ ∈ Set.Ioo a b
  · have hr : 0 < ‖x‖ := ha.trans_lt hx.1
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr d),
      div_mul_eq_mul_div, div_le_one (pow_pos hr d)]
    calc |ψ ‖x‖| * ‖x‖
        ≤ ‖x‖ ^ (d - 1) * ‖x‖ := mul_le_mul_of_nonneg_right (hψ _ hx) hr.le
      _ = ‖x‖ ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)]

private lemma continuous_sphere_div_avg {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Euc d)}
    (Φ : 𝓓(Ω, Euc d)) :
    Continuous fun t : ℝ ↦ t ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1,
      divergenceCLM Φ (t • (u : Euc d)) ∂(volume : Measure (Euc d)).toSphere := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC⟩ := (divergenceCLM Φ).continuous.bounded_above_of_compact_support
    (divergenceCLM Φ).hasCompactSupport
  exact (continuous_id.pow (d - 1)).mul (continuous_of_dominated (bound := fun _ ↦ C)
    (fun t ↦ ((divergenceCLM Φ).continuous.comp
      (continuous_subtype_val.const_smul t)).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hC _) (integrable_const C)
    (Eventually.of_forall fun _ ↦ (divergenceCLM Φ).continuous.comp
      (continuous_id.smul continuous_const)))

/-- **Divergence theorem on `ball 0 r`:** for `Φ ∈ 𝓓(Ω, Euc d)` (`d ≥ 1`) and `r > 0`,
`∫ x in ball 0 r, div Φ x = r^{d-1} ∫_{S^{d-1}} ⟪Φ(r u), u⟫ dσ(u)`. -/
private lemma integral_ball_divergenceCLM_eq_toSphere {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Euc d)}
    (Φ : 𝓓(Ω, Euc d)) {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : Euc d) r, divergenceCLM Φ x =
      r ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1, ⟪Φ (r • (u : Euc d)), (u : Euc d)⟫_ℝ
        ∂(volume : Measure (Euc d)).toSphere := by
  have : NeZero d := ⟨by omega⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcd : ContDiff ℝ 1 (fun y : Euc d ↦ Φ (r • y)) :=
    (Φ.contDiff.of_le (by simp)).comp (contDiff_id.const_smul r)
  have hcoord : ∀ i : Fin d,
      ∫ u in ball (0 : Euc d) 1, ⟪fderiv ℝ (fun y ↦ Φ (r • y)) u (b i), b i⟫_ℝ =
        ∫ s : sphere (0 : Euc d) 1, ⟪(s : Euc d), b i⟫_ℝ * ⟪Φ (r • (s : Euc d)), b i⟫_ℝ
          ∂(volume : Measure (Euc d)).toSphere := fun i ↦ by
    let g : Euc d → Euc d := fun y ↦
      ((fderiv ℝ (fun z ↦ Φ (r • z)) y).adjoint : Euc d →L[ℝ] Euc d) (b i)
    have hh : ∀ y : Euc d, HasFDerivAt (fun z ↦ ⟪Φ (r • z), b i⟫_ℝ) (innerSL ℝ (g y)) y :=
      fun y ↦ (((hcd.differentiable one_ne_zero y).hasFDerivAt).inner ℝ
        (hasFDerivAt_const (b i) y)).congr_fderiv (by
          ext v; simp [g, ContinuousLinearMap.adjoint_inner_left, real_inner_comm])
    have hg : Continuous g :=
      (ContinuousLinearMap.adjoint.continuous.comp (hcd.continuous_fderiv one_ne_zero)).clm_apply
        continuous_const
    simpa only [g, ContinuousLinearMap.adjoint_inner_left, real_inner_comm] using
      PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere hh hg (b i)
  have htr : ∀ y : Euc d,
      ∑ i : Fin d, ⟪fderiv ℝ (fun z ↦ Φ (r • z)) y (b i), b i⟫_ℝ =
        r * divergenceCLM Φ (r • y) := fun y ↦ by
    have hd1 : HasFDerivAt (fun z : Euc d ↦ Φ (r • z))
        (r • fderiv ℝ (Φ : Euc d → Euc d) (r • y)) y :=
      (((Φ.contDiff.differentiable (by simp) (r • y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_smul r)).congr_fderiv (by ext v; simp)
    rw [hd1.fderiv, divergenceCLM_apply]
    simp_rw [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
    congr 1; rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪(fderiv ℝ (Φ : Euc d → Euc d) (r • y) : Euc d →ₗ[ℝ] Euc d) (b i), b i⟫_ℝ =
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (Φ : Euc d → Euc d) (r • y) :
        Euc d →ₗ[ℝ] Euc d) i i
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis,
      real_inner_comm]
  have hsum_lhs : r * ∫ y in ball (0 : Euc d) 1, divergenceCLM Φ (r • y) =
      ∫ s : sphere (0 : Euc d) 1, ⟪Φ (r • (s : Euc d)), (s : Euc d)⟫_ℝ
        ∂(volume : Measure (Euc d)).toSphere := by
    rw [← integral_const_mul]; simp_rw [← htr]
    rw [integral_finsetSum _ fun i _ ↦ (((((hcd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).inner continuous_const).continuousOn).integrableOn_compact
        (isCompact_closedBall (0 : Euc d) 1)).mono_set ball_subset_closedBall]
    simp_rw [hcoord]
    have hint_sph : ∀ i : Fin d, Integrable (fun s : sphere (0 : Euc d) 1 ↦
        ⟪(s : Euc d), b i⟫_ℝ * ⟪Φ (r • (s : Euc d)), b i⟫_ℝ)
        (volume : Measure (Euc d)).toSphere := fun i ↦ by
      have hc : Continuous fun s : sphere (0 : Euc d) 1 ↦
          ⟪(s : Euc d), b i⟫_ℝ * ⟪Φ (r • (s : Euc d)), b i⟫_ℝ :=
        (continuous_subtype_val.inner continuous_const).mul
          ((Φ.continuous.comp (continuous_subtype_val.const_smul r)).inner continuous_const)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum _ fun i _ ↦ hint_sph i]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      simpa [mul_comm, real_inner_comm] using b.sum_inner_mul_inner (Φ (r • (s : Euc d))) s)
  have hscale : ∫ x in ball (0 : Euc d) r, divergenceCLM Φ x =
      r ^ d * ∫ y in ball (0 : Euc d) 1, divergenceCLM Φ (r • y) := by
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := (ball (0 : Euc d) r).indicator (divergenceCLM Φ)) r (hR := hr.le)
    rw [integral_indicator measurableSet_ball, finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    have hind : (fun y : Euc d ↦ (ball (0 : Euc d) r).indicator (divergenceCLM Φ) (r • y)) =
        (ball (0 : Euc d) 1).indicator (fun y ↦ divergenceCLM Φ (r • y)) := funext fun y ↦ by
      have hmem : r • y ∈ ball (0 : Euc d) r ↔ y ∈ ball (0 : Euc d) 1 := by
        simp [norm_smul, Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]
      by_cases hy : y ∈ ball (0 : Euc d) 1 <;> simp [hy, hmem]
    rw [hind, integral_indicator measurableSet_ball] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
  rw [hscale, show r ^ d = r ^ (d - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hd],
    mul_assoc, hsum_lhs]

/-- **Spherical divergence identity**: for `Φ ∈ 𝓓(openAnnulus a b, Euc d)` (`1 ≤ d`),
the radial flux `r^{d-1} ∫_{S^{d-1}} ⟪Φ(r u), u⟫ dσ(u)` has derivative
`r^{d-1} ∫_{S^{d-1}} div Φ(r u) dσ(u)` for all `r > 0`. -/
private lemma hasDerivAt_radialFlux {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (Φ : 𝓓(openAnnulus (E := Euc d) a b, Euc d)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ if t ≤ 0 then 0 else
        t ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1, ⟪Φ (t • (u : Euc d)), (u : Euc d)⟫_ℝ
          ∂(volume : Measure (Euc d)).toSphere)
      (r ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1, divergenceCLM Φ (r • (u : Euc d))
        ∂(volume : Measure (Euc d)).toSphere) r := by
  have : NeZero d := ⟨by omega⟩; have : Nontrivial (Euc d) := inferInstance
  let g : ℝ → ℝ := fun t ↦ t ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1,
    divergenceCLM Φ (t • (u : Euc d)) ∂(volume : Measure (Euc d)).toSphere
  have hg_cont : Continuous g := continuous_sphere_div_avg hd Φ
  have hF_eq : ∀ t : ℝ, 0 < t →
      t ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1, ⟪Φ (t • (u : Euc d)), (u : Euc d)⟫_ℝ
        ∂(volume : Measure (Euc d)).toSphere = ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    rw [← integral_ball_divergenceCLM_eq_toSphere hd Φ ht, intervalIntegral.integral_of_le ht.le,
      ← integral_indicator measurableSet_ball, integral_eq_integral_Ioi_integral_toSphere _
        (((divergenceCLM Φ).continuous.integrable_of_hasCompactSupport
          (divergenceCLM Φ).hasCompactSupport).indicator measurableSet_ball)]
    have hinner : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (Module.finrank ℝ (Euc d) - 1) •
        ∫ u : sphere (0 : Euc d) 1, (ball (0 : Euc d) t).indicator (divergenceCLM Φ)
          (s • (u : Euc d)) ∂(volume : Measure (Euc d)).toSphere =
        (Set.Ioo 0 t).indicator g s := fun s hs ↦ by
      rw [finrank_euclideanSpace_fin]
      have hmem : ∀ u : sphere (0 : Euc d) 1,
          s • (u : Euc d) ∈ ball (0 : Euc d) t ↔ s < t := fun u ↦ by
        simp [norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg (le_of_lt hs)]
      by_cases hst : s < t
      · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 t from ⟨hs, hst⟩), smul_eq_mul]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun u ↦
          Set.indicator_of_mem ((hmem u).mpr hst) _)
      · rw [Set.indicator_of_notMem (show s ∉ Set.Ioo 0 t from fun h ↦ hst h.2)]
        simp_rw [show ∀ u : sphere (0 : Euc d) 1,
          (ball (0 : Euc d) t).indicator (divergenceCLM Φ) (s • (u : Euc d)) = 0 from
          fun u ↦ Set.indicator_of_notMem (fun h ↦ hst ((hmem u).mp h)) _]; simp
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_Ioc_eq_integral_Ioo]
  refine (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r))
      hg_cont.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
  simp only [not_le.mpr ht, ↓reduceIte]; exact hF_eq t ht

private lemma locallyIntegrableOn_Ioo_of_radial {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    {f : Euc d → ℝ} {f_rad : ℝ → ℝ} (hf_rad : ∀ x, f x = f_rad ‖x‖)
    (hloc : LocallyIntegrableOn f (radialAnnulus d a b) volume) :
    LocallyIntegrableOn f_rad (Set.Ioo a b) volume := by
  have : NeZero d := ⟨by omega⟩; have : Nontrivial (Euc d) := inferInstance
  rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]; intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  have hK_pos : ∀ r ∈ K, 0 < r := fun r hr ↦ ha.trans_lt (hKsub hr).1
  obtain ⟨r₀, hr₀K, hr₀_min⟩ := hK.exists_isMinOn hKne continuousOn_id
  have hr₀_pos : 0 < r₀ := hK_pos r₀ hr₀K
  have hpre_cpt := isCompact_preimage_norm (d := d) hK
  have hint_prod := (integrable_and_integral_eq_integral_prod_toSphere _
    ((integrable_indicator_iff hpre_cpt.measurableSet).mpr
      (hloc.integrableOn_compact_subset (fun _ hx ↦ mem_openAnnulus.mpr (hKsub hx))
        hpre_cpt))).1.integral_prod_right
  have hvol_pos : 0 < (volume : Measure (Euc d)).toSphere.real univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]; exact sphereArea_pos hd
  have hfun_eq : (fun r : Ioi (0 : ℝ) ↦ ∫ u : sphere (0 : Euc d) 1,
      (norm ⁻¹' K).indicator f ((r : ℝ) • (u : Euc d)) ∂(volume : Measure _).toSphere) =
      fun r : Ioi (0 : ℝ) ↦ (volume : Measure (Euc d)).toSphere.real univ *
        K.indicator f_rad r := funext fun r ↦ by
    have hconst : ∀ u : sphere (0 : Euc d) 1, (norm ⁻¹' K).indicator f ((r : ℝ) • (u : Euc d)) =
        K.indicator f_rad r := fun u ↦ by
      have hn : ‖(r : ℝ) • (u : Euc d)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt r.2)]
      by_cases hrK : (r : ℝ) ∈ K <;> simp [hrK, hn, hf_rad]
    simp_rw [hconst]; rw [integral_const, smul_eq_mul]
  rw [hfun_eq] at hint_prod
  have hint_sub : Integrable (fun r : Ioi (0 : ℝ) ↦ K.indicator f_rad r)
      (Measure.volumeIoiPow (d - 1)) := by
    have h1 := hint_prod.const_mul ((volume : Measure (Euc d)).toSphere.real univ)⁻¹
    simp only [finrank_euclideanSpace_fin] at h1
    exact h1.congr (Eventually.of_forall fun _ ↦ by field_simp [hvol_pos.ne'])
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul₀'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_sub
  have hint_K_w : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * f_rad r) K volume := by
    have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * K.indicator f_rad r)
        (Set.Ioi 0) volume := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      exact hint_sub.congr (Eventually.of_forall fun r ↦ by
        simp [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _), smul_eq_mul])
    exact (hIoi.mono_set hK_pos).congr_fun (fun r hr ↦ by simp [hr]) hK.measurableSet
  have hbdd : IntegrableOn (fun r : ℝ ↦ (r ^ (d - 1))⁻¹ * (r ^ (d - 1) * f_rad r)) K volume :=
    hint_K_w.bdd_mul (c := (r₀ ^ (d - 1))⁻¹)
      ((measurable_id.pow_const (d - 1)).inv.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hK.measurableSet fun r hr ↦ by
        change ‖(r ^ (d - 1))⁻¹‖ ≤ (r₀ ^ (d - 1))⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hK_pos r hr).le _))]
        exact inv_anti₀ (pow_pos hr₀_pos _) (pow_le_pow_left₀ hr₀_pos.le (hr₀_min hr) _))
  exact hbdd.congr_fun (fun r hr ↦ by field_simp [pow_ne_zero (d - 1) (hK_pos r hr).ne'])
    hK.measurableSet

/-- Equivalence between local integrability on `radialAnnulus d a b` and on `(a, b)` for radial
functions when `0 ≤ a` and `1 ≤ d`. -/
theorem locallyIntegrableOn_radialAnnulus_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖) :
    LocallyIntegrableOn f (radialAnnulus d a b) volume ↔
      LocallyIntegrableOn f_rad (Set.Ioo a b) volume := by
  refine ⟨locallyIntegrableOn_Ioo_of_radial hd ha hf_rad, fun hloc ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩; have : Nontrivial (Euc d) := inferInstance
  rw [locallyIntegrableOn_iff (radialAnnulus d a b).isOpen.isLocallyClosed]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact integrableOn_empty
  set S : Set ℝ := norm '' K
  have hS_cpt : IsCompact S := hK.image continuous_norm
  have hS_sub : S ⊆ Set.Ioo a b := by
    rintro r ⟨x, hx, rfl⟩; exact mem_openAnnulus.mp (hKsub hx)
  have hS_pos : ∀ r ∈ S, 0 < r := fun r hr ↦ ha.trans_lt (hS_sub hr).1
  obtain ⟨R, hR⟩ := hS_cpt.isBounded.subset_closedBall 0
  refine IntegrableOn.mono_set ?_ (subset_preimage_image norm K)
  rw [← integrable_indicator_iff (hS_cpt.measurableSet.preimage continuous_norm.measurable),
    ← integrableOn_univ, show (univ : Set (Euc d)) = {0}ᶜ ∪ {0} by simp]
  refine IntegrableOn.union ?_
    (integrableOn_singleton (μ := volume) (x := (0 : Euc d))
      (hx := isCompact_singleton.measure_lt_top))
  rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  have hcomp_eq : ((norm ⁻¹' S).indicator f ∘ Subtype.val : ({0}ᶜ : Set (Euc d)) → ℝ) =
      (fun p : sphere (0 : Euc d) 1 × Ioi (0 : ℝ) ↦ S.indicator f_rad p.2) ∘
        homeomorphUnitSphereProd (Euc d) := funext fun x ↦ by
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hx : ‖(x : Euc d)‖ ∈ S <;> simp [hx, hf_rad]
  rw [hcomp_eq, (volume : Measure (Euc d)).measurePreserving_homeomorphUnitSphereProd
    |>.integrable_comp_emb (homeomorphUnitSphereProd (Euc d)).measurableEmbedding]
  have hint_rad : Integrable (fun r : Ioi (0 : ℝ) ↦ S.indicator f_rad r)
      (Measure.volumeIoiPow (Module.finrank ℝ (Euc d) - 1)) := by
    rw [finrank_euclideanSpace_fin, Measure.volumeIoiPow,
      integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    change Integrable
      ((fun r : ℝ ↦ (ENNReal.ofReal (r ^ (d - 1))).toReal • S.indicator f_rad r) ∘ Subtype.val) _
    rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    have hS_ind : Integrable (S.indicator f_rad) volume :=
      (integrable_indicator_iff hS_cpt.measurableSet).mpr
        (hloc.integrableOn_compact_subset hS_sub hS_cpt)
    have h1 : Integrable (fun r : ℝ ↦ r ^ (d - 1) * S.indicator f_rad r) volume :=
      (hS_ind.norm.const_mul (R ^ (d - 1))).mono'
        ((measurable_id.pow_const (d - 1)).aestronglyMeasurable.mul hS_ind.aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ by
          by_cases hrS : r ∈ S
          · rw [Set.indicator_of_mem hrS, norm_mul,
              Real.norm_of_nonneg (pow_nonneg (hS_pos r hrS).le _)]
            have hrR : r ≤ R := by
              simpa [mem_closedBall_zero_iff, Real.norm_of_nonneg (hS_pos r hrS).le] using hR hrS
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hS_pos r hrS).le hrR _) (norm_nonneg _)
          · simp [hrS])
    exact h1.integrableOn.congr_fun
      (fun r hr ↦ by simp [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _), smul_eq_mul])
      measurableSet_Ioi
  exact hint_rad.comp_snd (volume : Measure (Euc d)).toSphere

/-- Shared `C¹_c((a, b))` to `𝓓(openIoo a b, ℝ)` weighted approximation lemma. -/
private lemma ofReal_weighted_integral_contDiff_one_le_iSup {d : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) {f_rad : ℝ → ℝ} (hloc_rad : LocallyIntegrableOn f_rad (Set.Ioo a b) volume)
    {σ : ℝ} (hσ_pos : 0 < σ) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Set.Ioo a b)
    (hψ_le : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1)) :
    ENNReal.ofReal (σ * ∫ r in Set.Ioo a b, deriv ψ r * f_rad r) ≤
      ⨆ (η : 𝓓(openIoo a b, ℝ)) (_ : ∀ r ∈ Set.Ioo a b, |η r| ≤ r ^ (d - 1)),
        ENNReal.ofReal (σ * ∫ r in Set.Ioo a b, deriv η r * f_rad r) := by
  set I₀ : ℝ := ∫ r in Set.Ioo a b, deriv ψ r * f_rad r
  rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hKne
  · have h0 : ψ = 0 := funext fun r ↦ image_eq_zero_of_notMem_tsupport (by simp [hemp])
    rw [show I₀ = 0 by simp [I₀, h0], mul_zero, ENNReal.ofReal_zero]; exact bot_le
  obtain ⟨δ, hδ, hδ_sub⟩ := hψ_cs.isCompact.exists_cthickening_subset_open isOpen_Ioo hψ_sub
  let K' : Set ℝ := cthickening δ (tsupport ψ)
  have hK'_cpt : IsCompact K' := hψ_cs.isCompact.cthickening
  obtain ⟨r₀, hr₀K', hr₀_min⟩ :=
    hK'_cpt.exists_isMinOn (hKne.mono (self_subset_cthickening _)) continuousOn_id
  have hr₀_pos : 0 < r₀ := ha.trans_lt (hδ_sub hr₀K').1
  have hK'_int := hloc_rad.integrableOn_compact_subset hδ_sub hK'_cpt
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hI₀_le : I₀ ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hσ_pos.le hI₀_le)]; exact bot_le
  push Not at hI₀_le
  rcases eq_or_ne ε ∞ with rfl | hε_top; · simp
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  set L : ℝ := ∫ r in K', ‖f_rad r‖; have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  set c₀ : ℝ := r₀ ^ (d - 1); have hc₀_pos : 0 < c₀ := pow_pos hr₀_pos (d - 1)
  set α : ℝ := ε.toReal / (2 * σ * (L + I₀ / c₀ + 1)); have hα_pos : 0 < α := by positivity
  obtain ⟨φ, hφK', hφ_dist⟩ := hψ_cd.exists_testFunction_dist_le_and_dist_fderiv_le
    (Ω := openIoo a b) hψ_cs.isCompact Subset.rfl hδ hδ_sub hα_pos
  set t : ℝ := (1 + α / c₀)⁻¹
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [div_pos hα_pos hc₀_pos])
  let η : 𝓓(openIoo a b, ℝ) := t • φ
  have hη_le : ∀ r ∈ Set.Ioo a b, |η r| ≤ r ^ (d - 1) := fun r hr ↦ by
    change |t * φ r| ≤ r ^ (d - 1)
    by_cases hrK' : r ∈ K'
    · have hφ_le : |φ r| ≤ r ^ (d - 1) + α := by
        have hd1 : |φ r - ψ r| ≤ α := by simpa [Real.dist_eq] using (hφ_dist r).1
        linarith [hψ_le r hr, (by simpa using abs_add_le (ψ r) (φ r - ψ r) :
          |φ r| ≤ |ψ r| + |φ r - ψ r|)]
      have h1 : α ≤ (α / c₀) * r ^ (d - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀_pos.le (hr₀_min hrK') _) hα_pos.le
      rw [abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left (by linarith : |φ r| ≤ (1 + α / c₀) * r ^ (d - 1))
        ht_pos.le).trans_eq (by dsimp [t]; field_simp [show (1 + α / c₀ : ℝ) ≠ 0 by positivity])
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hrK' (hφK' hm), mul_zero, abs_zero]
      exact pow_nonneg (ha.trans hr.1.le) (d - 1)
  have hder_diff : ∀ r, |deriv (φ : ℝ → ℝ) r - deriv ψ r| ≤ α := fun r ↦ by
    have hd2 := (hφ_dist r).2; rw [dist_eq_norm] at hd2
    have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (φ : ℝ → ℝ) r - fderiv ℝ ψ r) 1).trans
      (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
    rw [sub_apply, (φ.contDiff.differentiable (by simp) r).hasDerivAt.hasFDerivAt.fderiv,
      (hψ_cd.differentiable one_ne_zero r).hasDerivAt.hasFDerivAt.fderiv] at h1
    simpa [Real.norm_eq_abs] using h1
  have hK'_eq : ∀ g : ℝ → ℝ, tsupport g ⊆ K' →
      ∫ r in Set.Ioo a b, deriv g r * f_rad r = ∫ r in K', deriv g r * f_rad r := fun g hg ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K')
        (μ := volume.restrict (Set.Ioo a b)) fun r hr ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hg (tsupport_deriv_subset hm)),
            zero_mul],
      Measure.restrict_restrict hK'_cpt.measurableSet, Set.inter_eq_self_of_subset_left hδ_sub]
  have hint_K' : ∀ g : ℝ → ℝ, Continuous (deriv g) →
      IntegrableOn (fun r ↦ deriv g r * f_rad r) K' volume := fun g hg ↦
    let ⟨_, hM⟩ := hK'_cpt.exists_bound_of_continuousOn hg.continuousOn
    hK'_int.bdd_mul hg.aestronglyMeasurable (ae_restrict_of_forall_mem hK'_cpt.measurableSet hM)
  have hdiff_int : |(∫ r in K', deriv (φ : ℝ → ℝ) r * f_rad r) - I₀| ≤ α * L := by
    rw [show I₀ = ∫ r in K', deriv ψ r * f_rad r from hK'_eq ψ (self_subset_cthickening _),
      ← integral_sub (hint_K' φ (φ.contDiff.continuous_deriv (by simp)))
        (hint_K' ψ (hψ_cd.continuous_deriv le_rfl)), ← Real.norm_eq_abs]
    calc ‖∫ r in K', (deriv (φ : ℝ → ℝ) r * f_rad r - deriv ψ r * f_rad r)‖
        ≤ ∫ r in K', ‖deriv (φ : ℝ → ℝ) r * f_rad r - deriv ψ r * f_rad r‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in K', α * ‖f_rad r‖ := integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (hK'_int.norm.const_mul α)
          (Eventually.of_forall fun r ↦ by
            dsimp only; rw [← sub_mul, norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hder_diff r) (norm_nonneg _))
      _ = α * L := integral_const_mul α _
  have hη_int : ∫ r in Set.Ioo a b, deriv (η : ℝ → ℝ) r * f_rad r =
      t * ∫ r in K', deriv (φ : ℝ → ℝ) r * f_rad r := by
    rw [← hK'_eq φ hφK']
    simp_rw [show ∀ r, deriv (η : ℝ → ℝ) r = t * deriv (φ : ℝ → ℝ) r from
      fun r ↦ deriv_const_mul _ (φ.contDiff.differentiable (by simp) r), mul_assoc]
    exact integral_const_mul t _
  have h1_sub_t : 1 - t ≤ α / c₀ := by
    rw [show 1 - t = (α / c₀) / (1 + α / c₀) by
      dsimp [t]; field_simp [show (1 + α / c₀ : ℝ) ≠ 0 by positivity]; ring]
    exact div_le_self (div_pos hα_pos hc₀_pos).le (by linarith [div_pos hα_pos hc₀_pos])
  have hsum : σ * I₀ ≤ σ * (∫ r in Set.Ioo a b, deriv (η : ℝ → ℝ) r * f_rad r) + ε.toReal := by
    have hα_bound : σ * (α * (L + I₀ / c₀)) ≤ ε.toReal := by
      dsimp [α]
      rw [show σ * (ε.toReal / (2 * σ * (L + I₀ / c₀ + 1)) * (L + I₀ / c₀)) =
          (ε.toReal / 2) * ((L + I₀ / c₀) / (L + I₀ / c₀ + 1)) by
        field_simp [hσ_pos.ne', show (2 * σ * (L + I₀ / c₀ + 1) : ℝ) ≠ 0 by positivity]]
      nlinarith [(div_le_one (by positivity : 0 < L + I₀ / c₀ + 1)).mpr (by linarith :
        L + I₀ / c₀ ≤ L + I₀ / c₀ + 1)]
    rw [hη_int]
    have h1 := mul_le_mul_of_nonneg_right h1_sub_t hI₀_le.le
    have h2 := mul_le_mul_of_nonneg_right ht_le (mul_nonneg hα_pos.le hL_nn)
    have h3 : (α / c₀) * I₀ = α * (I₀ / c₀) := by ring
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp hdiff_int).1] :
        I₀ - α * L ≤ ∫ r in K', deriv (φ : ℝ → ℝ) r * f_rad r) ht_pos.le) hσ_pos.le
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hsum).trans (ENNReal.ofReal_add_le.trans <| by
    rw [ENNReal.ofReal_toReal hε_top]; gcongr; exact le_iSup₂_of_le η hη_le le_rfl)

/-- **Weak radial disintegration formula on an open annulus**
(`\label{gradfdisintegrationformulaweak}`):
for `1 ≤ d`, `0 ≤ a`, and a radial function `f(x) = f_rad ‖x‖` locally integrable on
`radialAnnulus d a b`, the distributional total variation of `f` on `{a < ‖x‖ < b}` equals
`sup { σ_{d-1} ∫_{(a,b)} ψ'(r) f_rad(r) dr | ψ ∈ 𝓓((a,b), ℝ), ∀ r ∈ (a,b), |ψ(r)| ≤ r^{d-1} }`. -/
theorem totalVariationOn_radialAnnulus_eq_iSup {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖)
    (hloc : LocallyIntegrableOn f (radialAnnulus d a b) volume) :
    totalVariationOn volume (radialAnnulus d a b) f =
      ⨆ (ψ : 𝓓(openIoo a b, ℝ)) (_ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1)),
        ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ r in Set.Ioo a b, deriv ψ r * f_rad r) := by
  have : NeZero d := ⟨by omega⟩; have : Nontrivial (Euc d) := inferInstance
  set σ : ℝ := (d : ℝ) * volume.real (ball (0 : Euc d) 1)
  have hσ_pos : 0 < σ := sphereArea_pos hd
  have hσ_eq : (volume : Measure (Euc d)).toSphere.real univ = σ := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  refine le_antisymm ?_ (iSup₂_le fun ψ hψ ↦ by
    let Φ := radialTestField (d := d) ha ψ
    have hdiv : ∀ x : Euc d, x ≠ 0 → divergenceCLM Φ x = deriv (ψ : ℝ → ℝ) ‖x‖ / ‖x‖ ^ (d - 1) :=
      fun x hx ↦ by
        rw [divergenceCLM_apply]
        exact trace_fderiv_radialVec hd hx ((ψ.contDiff.differentiable (by simp) _).hasDerivAt)
    rw [← integral_radial_div_eq hd ha hf_rad
      (by simpa using TestFunction.integrable_smul (divergenceCLM Φ) hloc) hdiv ψ.tsupport_subset]
    exact ofReal_integral_le_totalVariationOn Φ (norm_radialTestField_le_one hd ha ψ hψ))
  have hloc_rad := locallyIntegrableOn_Ioo_of_radial hd ha hf_rad hloc
  rw [totalVariationOn_le_iff]; intro Φ hΦ
  let F : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else
    r ^ (d - 1) * ∫ u : sphere (0 : Euc d) 1, ⟪Φ (r • (u : Euc d)), (u : Euc d)⟫_ℝ
      ∂(volume : Measure (Euc d)).toSphere
  let ψ : ℝ → ℝ := fun r ↦ σ⁻¹ * F r
  let K_rad : Set ℝ := norm '' tsupport (Φ : Euc d → Euc d)
  have hK_cpt : IsCompact K_rad := Φ.hasCompactSupport.isCompact.image continuous_norm
  have hK_sub : K_rad ⊆ Set.Ioo a b := by
    rintro r ⟨x, hx, rfl⟩; exact mem_openAnnulus.mp (Φ.tsupport_subset hx)
  have hK_pos : ∀ r ∈ K_rad, 0 < r := fun r hr ↦ ha.trans_lt (hK_sub hr).1
  have hF0 : ∀ r ∉ K_rad, F r = 0 := fun r hr ↦ by
    dsimp [F]; split_ifs with hr0; · rfl
    push Not at hr0
    simp_rw [show ∀ u : sphere (0 : Euc d) 1, Φ (r • (u : Euc d)) = 0 from fun u ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr ⟨r • (u : Euc d), hm, by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]⟩]; simp
  have hψ_supp : tsupport ψ ⊆ K_rad :=
    closure_minimal (fun r hr ↦ by_contra fun h ↦ hr (by simp [ψ, hF0 r h])) hK_cpt.isClosed
  have hψ_cs : HasCompactSupport ψ := hK_cpt.of_isClosed_subset (isClosed_tsupport ψ) hψ_supp
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (if r ≤ 0 then 0 else r ^ (d - 1) *
      ∫ u : sphere (0 : Euc d) 1, divergenceCLM Φ (r • (u : Euc d))
        ∂(volume : Measure (Euc d)).toSphere) r := fun r ↦ by
    rcases lt_or_ge 0 r with hr_pos | hr_nonpos
    · simp only [not_le.mpr hr_pos, ↓reduceIte]; exact hasDerivAt_radialFlux hd Φ hr_pos
    · simp only [hr_nonpos, ↓reduceIte]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_cpt.isClosed.isOpen_compl.mem_nhds
          fun hm ↦ not_lt.mpr hr_nonpos (hK_pos r hm)) fun t ht ↦ hF0 t ht)
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ ((hF_deriv r).const_mul σ⁻¹).differentiableAt, ?_⟩
    rw [show deriv ψ = fun r ↦ σ⁻¹ * if r ≤ 0 then 0 else r ^ (d - 1) *
        ∫ u : sphere (0 : Euc d) 1, divergenceCLM Φ (r • (u : Euc d))
          ∂(volume : Measure (Euc d)).toSphere from
      funext fun r ↦ ((hF_deriv r).const_mul σ⁻¹).deriv]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun r ↦ ?_)
    rcases lt_or_ge 0 r with hr_pos | hr_nonpos
    · exact (continuous_sphere_div_avg hd Φ).continuousAt.congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr_pos) fun t ht ↦ by simp [not_le.mpr ht])
    · refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (hK_cpt.isClosed.isOpen_compl.mem_nhds
          fun hm ↦ not_lt.mpr hr_nonpos (hK_pos r hm)) fun t ht ↦ ?_)
      dsimp only; split_ifs with ht0; · rfl
      push Not at ht0
      have h0 : ∀ u : sphere (0 : Euc d) 1, divergenceCLM Φ (t • (u : Euc d)) = 0 := fun u ↦ by
        have hnot : t • (u : Euc d) ∉ tsupport (Φ : Euc d → Euc d) := fun hm ↦ ht ⟨_, hm, by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg ht0.le]⟩
        rw [divergenceCLM_apply,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm)]; simp
      simp_rw [h0]; simp
  have hψ_le : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1) := fun r hr ↦ by
    have hr0 : 0 < r := ha.trans_lt hr.1
    simp only [ψ, F, not_le.mpr hr0, ↓reduceIte, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos),
      abs_of_pos (pow_pos hr0 (d - 1))]
    have hint_le : |∫ u : sphere (0 : Euc d) 1, ⟪Φ (r • (u : Euc d)), (u : Euc d)⟫_ℝ
        ∂(volume : Measure (Euc d)).toSphere| ≤ σ := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ u : sphere (0 : Euc d) 1, ⟪Φ (r • (u : Euc d)), (u : Euc d)⟫_ℝ
              ∂(volume : Measure (Euc d)).toSphere‖
          ≤ ∫ u : sphere (0 : Euc d) 1, ‖⟪Φ (r • (u : Euc d)), (u : Euc d)⟫_ℝ‖
              ∂(volume : Measure (Euc d)).toSphere := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : sphere (0 : Euc d) 1, (1 : ℝ) ∂(volume : Measure (Euc d)).toSphere :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const 1) (Eventually.of_forall fun u ↦ (norm_inner_le_norm _ _).trans <|
                by rw [norm_eq_of_mem_sphere u, mul_one]; exact hΦ _)
        _ = σ := by simp [hσ_eq]
    calc σ⁻¹ * (r ^ (d - 1) * |∫ u : sphere (0 : Euc d) 1, ⟪Φ (r • (u : Euc d)), (u : Euc d)⟫_ℝ
            ∂(volume : Measure (Euc d)).toSphere|)
        ≤ σ⁻¹ * (r ^ (d - 1) * σ) := by gcongr
      _ = r ^ (d - 1) := by field_simp [hσ_pos.ne']
  have hpolar : ∫ x, divergenceCLM Φ x * f x = σ * ∫ r in Set.Ioo a b, deriv ψ r * f_rad r := by
    rw [integral_eq_integral_Ioi_integral_toSphere _
      (by simpa using TestFunction.integrable_smul (divergenceCLM Φ) hloc)]
    have hinner : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ (Euc d) - 1) •
        ∫ u : sphere (0 : Euc d) 1, divergenceCLM Φ (r • (u : Euc d)) * f (r • (u : Euc d))
          ∂(volume : Measure (Euc d)).toSphere = σ * (deriv ψ r * f_rad r) := fun r hr ↦ by
      rw [finrank_euclideanSpace_fin, ((hF_deriv r).const_mul σ⁻¹).deriv]
      simp only [not_le.mpr hr, ↓reduceIte]
      simp_rw [show ∀ u : sphere (0 : Euc d) 1,
        divergenceCLM Φ (r • (u : Euc d)) * f (r • (u : Euc d)) =
          divergenceCLM Φ (r • (u : Euc d)) * f_rad r from fun u ↦ by
        rw [hf_rad, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]]
      rw [integral_mul_const, smul_eq_mul]; field_simp [hσ_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Set.Ioi 0))
        fun r hr ↦ by
          rw [image_eq_zero_of_notMem_tsupport
            fun hm ↦ hr (hK_sub (hψ_supp (tsupport_deriv_subset hm))), zero_mul],
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))]
  rw [hpolar]
  exact ofReal_weighted_integral_contDiff_one_le_iSup ha hloc_rad hσ_pos hψ_cd hψ_cs
    (hψ_supp.trans hK_sub) hψ_le

/-- `C¹_c` version of the weak radial disintegration formula on an open annulus. -/
theorem totalVariationOn_radialAnnulus_eq_iSup_contDiff_one {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 ≤ a) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖)
    (hloc : LocallyIntegrableOn f (radialAnnulus d a b) volume) :
    totalVariationOn volume (radialAnnulus d a b) f =
      ⨆ (ψ : ℝ → ℝ) (_ : ContDiff ℝ 1 ψ) (_ : HasCompactSupport ψ)
        (_ : tsupport ψ ⊆ Set.Ioo a b) (_ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1)),
        ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ r in Set.Ioo a b, deriv ψ r * f_rad r) := by
  rw [totalVariationOn_radialAnnulus_eq_iSup hd ha hf_rad hloc]
  refine le_antisymm
    (iSup₂_le fun ψ hψ ↦ le_iSup₂_of_le (ψ : ℝ → ℝ) (ψ.contDiff.of_le (by simp))
      (le_iSup₂_of_le ψ.hasCompactSupport ψ.tsupport_subset (le_iSup_of_le hψ le_rfl)))
    (iSup₂_le fun ψ hcd ↦ iSup₂_le fun hcs hsub ↦ iSup_le fun hle ↦
      ofReal_weighted_integral_contDiff_one_le_iSup ha
        (locallyIntegrableOn_Ioo_of_radial hd ha hf_rad hloc) (sphereArea_pos hd) hcd hcs hsub hle)

/-- **Weak radial disintegration formula on an exterior domain `{a < ‖x‖}`**
(`\label{gradfdisintegrationformulaweak}` with `b = ∞`). -/
theorem totalVariationOn_radialExterior_eq_iSup {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖)
    (hloc : LocallyIntegrableOn f (radialExterior d a) volume) :
    totalVariationOn volume (radialExterior d a) f =
      ⨆ (ψ : 𝓓(openIoi a, ℝ)) (_ : ∀ r ∈ Set.Ioi a, |ψ r| ≤ r ^ (d - 1)),
        ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ r in Set.Ioi a, deriv ψ r * f_rad r) := by
  rw [radialExterior_eq_iSup_radialAnnulus, totalVariationOn_iSup
    (fun m n ↦ ⟨max m n, radialAnnulus_mono le_rfl (by simp), radialAnnulus_mono le_rfl (by simp)⟩)]
  have hIoo_eq : ∀ {b : ℝ} (ψ : ℝ → ℝ), tsupport ψ ⊆ Set.Ioo a b →
      ∫ r in Set.Ioo a b, deriv ψ r * f_rad r = ∫ r in Set.Ioi a, deriv ψ r * f_rad r :=
    fun ψ hsub ↦ by
      have h0 : ∀ r ∉ Set.Ioo a _, deriv ψ r * f_rad r = 0 := fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hsub (tsupport_deriv_subset hm)),
          zero_mul]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h0).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ h0 r fun hm ↦ hr hm.1).symm
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun ψ hψ ↦ ?_)
  · rw [totalVariationOn_radialAnnulus_eq_iSup hd ha hf_rad
      (hloc.mono_set (radialAnnulus_le_radialExterior a _))]
    refine iSup₂_le fun ψ hψ ↦ ?_
    let ψ' : 𝓓(openIoi a, ℝ) :=
      ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans Ioo_subset_Ioi_self⟩
    have hψ'_le : ∀ r ∈ Set.Ioi a, |ψ' r| ≤ r ^ (d - 1) := fun r hr ↦ by
      change |ψ r| ≤ r ^ (d - 1)
      by_cases hmem : r ∈ Set.Ioo a (a + (n : ℝ) + 1)
      · exact hψ r hmem
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (ψ.tsupport_subset hm), abs_zero]
        exact pow_nonneg (ha.trans hr.le) (d - 1)
    rw [hIoo_eq (ψ : ℝ → ℝ) ψ.tsupport_subset]
    exact le_iSup₂_of_le ψ' hψ'_le le_rfl
  · obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
    have hsub : tsupport (ψ : ℝ → ℝ) ⊆ Set.Ioo a (a + (n : ℝ) + 1) := fun r hr ↦
      ⟨ψ.tsupport_subset hr, by
        have hrR : |r| ≤ R := by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hR hr
        linarith [le_abs_self r, lt_of_le_of_lt (le_max_left R 0) hn]⟩
    let ψ_n : 𝓓(openIoo a (a + (n : ℝ) + 1), ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hsub⟩
    rw [← hIoo_eq (ψ : ℝ → ℝ) hsub]
    refine le_iSup_of_le n ?_
    rw [totalVariationOn_radialAnnulus_eq_iSup hd ha hf_rad
      (hloc.mono_set (radialAnnulus_le_radialExterior a _))]
    exact le_iSup₂_of_le ψ_n (fun r hr ↦ hψ r hr.1) le_rfl

/-! ### 3. Weighted variation disintegration and compact subinterval bounds -/

private lemma integral_divergenceCLM_openIoo {a b : ℝ} (ψ : 𝓓(openIoo a b, ℝ)) (g : ℝ → ℝ) :
    ∫ x, divergenceCLM ψ x * g x = ∫ r in Set.Ioo a b, deriv (ψ : ℝ → ℝ) r * g r := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
    rw [image_eq_zero_of_notMem_tsupport
      fun hm ↦ hr (ψ.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ by
    dsimp only; rw [divergenceCLM_real_eq_deriv])

private lemma totalVariationOn_openIoo_eq_iSup_unit (a b : ℝ) (g : ℝ → ℝ) :
    totalVariationOn volume (openIoo a b) g =
      ⨆ (ψ : 𝓓(openIoo a b, ℝ)) (_ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ 1),
        ENNReal.ofReal (∫ r in Set.Ioo a b, deriv ψ r * g r) := by
  rw [totalVariationOn_def]
  refine le_antisymm (iSup₂_le fun ψ hψ ↦ by
    rw [integral_divergenceCLM_openIoo]
    exact le_iSup₂_of_le ψ (fun r _ ↦ by simpa [Real.norm_eq_abs] using hψ r) le_rfl)
    (iSup₂_le fun ψ hψ ↦ by
      rw [← integral_divergenceCLM_openIoo]
      refine le_iSup₂_of_le ψ (fun x ↦ ?_) le_rfl
      by_cases hx : x ∈ Set.Ioo a b
      · simpa [Real.norm_eq_abs] using hψ x hx
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm), norm_zero]
        exact zero_le_one)

/-- On a compactly bounded annulus `0 < a < b`, a radial function has finite distributional total
variation on `radialAnnulus d a b` iff its radial profile has finite distributional total
variation on `openIoo a b`. -/
theorem totalVariationOn_radialAnnulus_lt_top_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖) (hloc : LocallyIntegrableOn f (radialAnnulus d a b) volume) :
    totalVariationOn volume (radialAnnulus d a b) f < ⊤ ↔
      totalVariationOn volume (openIoo a b) f_rad < ⊤ := by
  have hσ_pos := sphereArea_pos hd
  have hca : 0 < a ^ (d - 1) := pow_pos ha (d - 1)
  have hcb : 0 < b ^ (d - 1) := pow_pos (ha.trans hab) (d - 1)
  rw [totalVariationOn_radialAnnulus_eq_iSup hd ha.le hf_rad hloc,
    lt_top_iff_ne_top, lt_top_iff_ne_top]
  constructor
  · intro hfin htop; apply hfin; rw [eq_top_iff]
    rw [show (⊤ : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : Euc d) 1) *
        a ^ (d - 1)) * ⊤ from (ENNReal.mul_top (ENNReal.ofReal_pos.mpr
        (mul_pos hσ_pos hca)).ne').symm,
      ← htop, totalVariationOn_openIoo_eq_iSup_unit, ENNReal.mul_iSup]
    refine iSup_le fun ψ ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun hψ ↦ ?_
    let η : 𝓓(openIoo a b, ℝ) := (a ^ (d - 1)) • ψ
    have hη : ∀ r ∈ Set.Ioo a b, |η r| ≤ r ^ (d - 1) := fun r hr ↦ by
      change |a ^ (d - 1) * ψ r| ≤ r ^ (d - 1); rw [abs_mul, abs_of_pos hca]
      exact (mul_le_of_le_one_right hca.le (hψ r hr)).trans (pow_le_pow_left₀ ha.le hr.1.le _)
    have hder : ∫ r in Set.Ioo a b, deriv η r * f_rad r =
        a ^ (d - 1) * ∫ r in Set.Ioo a b, deriv ψ r * f_rad r := by
      simp_rw [show ∀ r, deriv (η : ℝ → ℝ) r = a ^ (d - 1) * deriv (ψ : ℝ → ℝ) r from
        fun r ↦ deriv_const_mul _ (ψ.contDiff.differentiable (by simp) r), mul_assoc]
      exact integral_const_mul _ _
    rw [← ENNReal.ofReal_mul (mul_pos hσ_pos hca).le, mul_assoc, ← hder]
    exact le_iSup₂_of_le η hη le_rfl
  · intro hfin
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r :=
        (d : ℝ) * volume.real (ball (0 : Euc d) 1) * b ^ (d - 1))) hfin) (iSup₂_le fun ψ hψ ↦ ?_)
    let η : 𝓓(openIoo a b, ℝ) := (b ^ (d - 1))⁻¹ • ψ
    have hη : ∀ r ∈ Set.Ioo a b, |η r| ≤ 1 := fun r hr ↦ by
      change |(b ^ (d - 1))⁻¹ * ψ r| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcb), inv_mul_le_one₀ hcb]
      exact (hψ r hr).trans (pow_le_pow_left₀ (ha.le.trans hr.1.le) hr.2.le _)
    have hder : ∫ r in Set.Ioo a b, deriv ψ r * f_rad r =
        b ^ (d - 1) * ∫ r in Set.Ioo a b, deriv η r * f_rad r := by
      simp_rw [show ∀ r, deriv (η : ℝ → ℝ) r = (b ^ (d - 1))⁻¹ * deriv (ψ : ℝ → ℝ) r from
        fun r ↦ deriv_const_mul _ (ψ.contDiff.differentiable (by simp) r), mul_assoc]
      rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hcb.ne', one_mul]
    rw [hder, ← mul_assoc, ENNReal.ofReal_mul (mul_pos hσ_pos hcb).le,
      totalVariationOn_openIoo_eq_iSup_unit]
    exact mul_le_mul_right (le_iSup₂_of_le (f := fun (ψ : 𝓓(openIoo a b, ℝ))
      (_ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ 1) ↦
        ENNReal.ofReal (∫ r in Set.Ioo a b, deriv ψ r * f_rad r)) η hη le_rfl) _

private lemma exists_Ioo_Icc_between {a b : ℝ} {S : Set ℝ} (hS : IsCompact S)
    (hSne : S.Nonempty) (hSsub : S ⊆ Set.Ioo a b) :
    ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ S ⊆ Set.Ioo a' b' := by
  obtain ⟨r₁, hr₁, hmin⟩ := hS.exists_isMinOn hSne continuousOn_id
  obtain ⟨r₂, hr₂, hmax⟩ := hS.exists_isMaxOn hSne continuousOn_id
  have h12 : r₁ ≤ r₂ := hmin hr₂
  have har₁ : a < r₁ := (hSsub hr₁).1; have hr₂b : r₂ < b := (hSsub hr₂).2
  exact ⟨(a + r₁) / 2, (r₂ + b) / 2, by linarith, by linarith, by linarith, fun r hr ↦
    ⟨by have h1 : r₁ ≤ r := hmin hr; linarith, by have h2 : r ≤ r₂ := hmax hr; linarith⟩⟩

/-- Local finiteness of variation on `radialAnnulus d a b` is equivalent to local finiteness of
variation of `f_rad` on `openIoo a b`, for `1 ≤ d` and `0 ≤ a`. -/
theorem locallyFiniteVariation_radialAnnulus_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ} (hf_rad : ∀ x, f x = f_rad ‖x‖)
    (hloc : LocallyIntegrableOn f (radialAnnulus d a b) volume) :
    (∀ K, IsCompact K → K ⊆ radialAnnulus d a b →
        ∃ U : Opens (EuclideanSpace ℝ (Fin d)),
          K ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧ totalVariationOn volume U f ≠ ⊤) ↔
      (∀ K, IsCompact K → K ⊆ openIoo a b →
        ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U f_rad ≠ ⊤) := by
  have hbot : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] {μ : Measure E} {u : E → ℝ}, totalVariationOn μ (⊥ : Opens E) u ≠ ⊤ := by
    intro E _ _ _ _ μ u
    refine ne_top_of_le_ne_top ENNReal.zero_ne_top (totalVariationOn_le_iff.mpr fun φ _ ↦ ?_)
    have h0 : φ = 0 := by
      ext x; exact image_eq_zero_of_notMem_tsupport fun hm ↦ absurd (φ.tsupport_subset hm) id
    simp [h0]
  constructor
  · intro h K hK hKsub
    rcases K.eq_empty_or_nonempty with rfl | hKne; · exact ⟨⊥, empty_subset _, hbot⟩
    obtain ⟨a', b', ha', hab', hb', hK_in⟩ := exists_Ioo_Icc_between hK hKne hKsub
    obtain ⟨U, hLU, hUfin⟩ := h (norm ⁻¹' Set.Icc a' b') (isCompact_preimage_norm isCompact_Icc)
      (fun _ hx ↦ mem_openAnnulus.mpr ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩)
    exact ⟨openIoo a' b', hK_in, lt_top_iff_ne_top.mp
      ((totalVariationOn_radialAnnulus_lt_top_iff hd (ha.trans_lt ha') hab' hf_rad
        (hloc.mono_set (radialAnnulus_mono ha'.le hb'.le))).mp (lt_top_iff_ne_top.mpr
          (ne_top_of_le_ne_top hUfin (totalVariationOn_mono fun _ hx ↦
            hLU ⟨(mem_openAnnulus.mp hx).1.le, (mem_openAnnulus.mp hx).2.le⟩))))⟩
  · intro h K hK hKsub
    rcases K.eq_empty_or_nonempty with rfl | hKne; · exact ⟨⊥, empty_subset _, hbot⟩
    obtain ⟨a', b', ha', hab', hb', hS_in⟩ := exists_Ioo_Icc_between (hK.image continuous_norm)
      (hKne.image norm) (by rintro r ⟨x, hx, rfl⟩; exact mem_openAnnulus.mp (hKsub hx))
    obtain ⟨U, hU, hUfin⟩ := h (Set.Icc a' b') isCompact_Icc
      (fun _ hx ↦ ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩)
    exact ⟨radialAnnulus d a' b', fun x hx ↦ mem_openAnnulus.mpr (hS_in ⟨x, hx, rfl⟩),
      lt_top_iff_ne_top.mp ((totalVariationOn_radialAnnulus_lt_top_iff hd (ha.trans_lt ha') hab'
        hf_rad (hloc.mono_set (radialAnnulus_mono ha'.le hb'.le))).mpr (lt_top_iff_ne_top.mpr
          (ne_top_of_le_ne_top hUfin (totalVariationOn_mono (Ioo_subset_Icc_self.trans hU)))))⟩

/-- Weighted supremum identity on `(a, b)` (`\label{weak_definition_weighted}`): for `0 ≤ a` and
`f_rad` locally integrable with locally finite variation on `openIoo a b`, the weighted
test-function supremum equals `∫⁻ r : openIoo a b, ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν`. -/
theorem iSup_weighted_eq_lintegral_variationMeasure_Ioo {d : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) {f_rad : ℝ → ℝ} (hloc : LocallyIntegrableOn f_rad (Set.Ioo a b) volume)
    (hfin : ∀ K, IsCompact K → K ⊆ openIoo a b →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U f_rad ≠ ⊤) :
    (⨆ (ψ : 𝓓(openIoo a b, ℝ)) (_ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1)),
        ENNReal.ofReal (∫ r in Set.Ioo a b, deriv ψ r * f_rad r)) =
      ∫⁻ r : openIoo a b, ENNReal.ofReal ((r : ℝ) ^ (d - 1))
        ∂variationMeasure volume (openIoo a b) f_rad := by
  let ν := variationMeasure volume (openIoo a b) f_rad
  let S : ℝ≥0∞ := ⨆ (ψ : 𝓓(openIoo a b, ℝ)) (_ : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1)),
    ENNReal.ofReal (∫ r in Set.Ioo a b, deriv ψ r * f_rad r)
  refine le_antisymm (iSup₂_le fun ψ hψ ↦ ?_) ?_
  · rw [← integral_divergenceCLM_openIoo]
    calc ENNReal.ofReal (∫ x, divergenceCLM ψ x * f_rad x)
        ≤ ‖∫ x, divergenceCLM ψ x * f_rad x‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ∫⁻ r : openIoo a b, ‖ψ r‖ₑ ∂ν :=
          enorm_integral_divergenceCLM_mul_le_lintegral_enorm hloc hfin ψ
      _ ≤ ∫⁻ r : openIoo a b, ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν :=
          lintegral_mono fun r ↦ by
            rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hψ r r.2)
  · rcases le_or_gt b a with hba | hab
    · have : IsEmpty (openIoo a b) := ⟨fun r ↦ by linarith [r.2.1, r.2.2]⟩; simp
    have hsub : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ < c₂ → c₂ < b →
        ∫⁻ r in ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo c₁ c₂,
          ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν ≤ S := fun c₁ c₂ hac₁ hc₁₂ hc₂b ↦ by
      have hK_cpt : IsCompact (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) :=
        isOpen_Ioo.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' isCompact_Icc
          (by rw [Subtype.range_coe]; exact fun r hr ↦ ⟨hac₁.trans_le hr.1, hr.2.trans_lt hc₂b⟩)
      have hν_fin : ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) < ⊤ := hK_cpt.measure_lt_top
      have : Fact (ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) < ⊤) := ⟨hν_fin⟩
      have hct : Set.Countable {t : ℝ | 0 < ν.restrict (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂)
          {r : openIoo a b | (r : ℝ) = t}} :=
        Measure.countable_meas_level_set_pos measurable_subtype_coe
      have hnoatom : ∀ u v : ℝ, c₁ ≤ u → u < v → v ≤ c₂ →
          ∃ t ∈ Set.Ioo u v, ν (((↑) : openIoo a b → ℝ) ⁻¹' {t}) = 0 := fun u v hcu huv hvc ↦ by
        obtain ⟨t, ht_in, ht_not⟩ := Set.sdiff_nonempty.mpr fun hsub ↦
          (Cardinal.Real.Ioo_countable_iff.mp (hct.mono hsub)).not_gt huv
        refine ⟨t, ht_in, le_antisymm ?_ zero_le⟩
        have hsub_K : {r : openIoo a b | (r : ℝ) = t} ⊆
            ((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂ := fun r (hr : (r : ℝ) = t) ↦
          ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
        change ν {r : openIoo a b | (r : ℝ) = t} ≤ 0
        have hmeas : MeasurableSet {r : openIoo a b | (r : ℝ) = t} :=
          (measurableSet_singleton t).preimage measurable_subtype_coe
        have hrw : ν.restrict (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂)
            {r : openIoo a b | (r : ℝ) = t} = ν {r : openIoo a b | (r : ℝ) = t} := by
          rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hsub_K]
        rw [← hrw]; exact not_lt.mp ht_not
      have hpart : ∀ (N : ℕ) (t : Fin (N + 1) → ℝ),
          (∀ i, a < t i ∧ t i < b) → StrictMono t →
          (∑ k : Fin N, ENNReal.ofReal (t k.castSucc ^ (d - 1)) *
              ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ))) ≤ S := by
        intro N t htb ht_mono
        let Adm (m : ℕ) (hm : m ≤ N) := {ψ : 𝓓(openIoo a b, ℝ) //
          (∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1)) ∧
            tsupport (ψ : ℝ → ℝ) ⊆ Set.Ioo (t ⟨0, by omega⟩) (t ⟨m, by omega⟩)}
        have hAdm0 : ∀ (m : ℕ) (hm : m ≤ N), Nonempty (Adm m hm) := fun m hm ↦
          ⟨⟨0, fun r hr ↦ by simp [pow_nonneg (ha.trans hr.1.le)], by simp⟩⟩
        have hstep : ∀ (m : ℕ) (hm : m ≤ N),
            ∑ k : Fin m, ENNReal.ofReal (t ⟨k, by omega⟩ ^ (d - 1)) *
                ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩)) ≤
              ⨆ ψ : Adm m hm,
                ENNReal.ofReal (∫ r in Set.Ioo a b, deriv (ψ.1 : ℝ → ℝ) r * f_rad r) := by
          intro m; induction m with
          | zero => intro hm; simp
          | succ m ih =>
            intro hm; have := hAdm0 m (by omega)
            let U_m := openIoo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩)
            let Unit_m := {ψ : 𝓓(U_m, ℝ) // ∀ r ∈ Set.Ioo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩),
              |ψ r| ≤ 1}
            have : Nonempty Unit_m := ⟨⟨0, fun _ _ ↦ by simp⟩⟩
            have htv_m : ν (((↑) : openIoo a b → ℝ) ⁻¹'
                Set.Ioo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩)) =
                ⨆ ψ : Unit_m, ENNReal.ofReal
                  (∫ r in Set.Ioo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩),
                    deriv (ψ.1 : ℝ → ℝ) r * f_rad r) := by
              change variationMeasure volume (openIoo a b) f_rad
                (((↑) : openIoo a b → ℝ) ⁻¹' (U_m : Set ℝ)) = _
              rw [variationMeasure_preimage_coe hloc hfin (openIoo_mono (htb _).1.le (htb _).2.le),
                totalVariationOn_openIoo_eq_iSup_unit, iSup_subtype']
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            rw [htv_m, ENNReal.mul_iSup]
            refine (add_le_add (ih (by omega)) le_rfl).trans ?_
            rw [ENNReal.iSup_add]; refine iSup_le fun ⟨ψ₁, hψ₁, hsupp₁⟩ ↦ ?_
            rw [ENNReal.add_iSup]; refine iSup_le fun ⟨ψ₂, hψ₂⟩ ↦ ?_
            let w : ℝ := t ⟨m, by omega⟩ ^ (d - 1)
            have hw_pos : 0 < w := pow_pos (ha.trans_lt (htb _).1) (d - 1)
            set A : ℝ := ∫ r in Set.Ioo a b, deriv (ψ₁ : ℝ → ℝ) r * f_rad r
            set I₂ : ℝ := ∫ r in Set.Ioo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩),
              deriv (ψ₂ : ℝ → ℝ) r * f_rad r
            let s₁ : ℝ := if 0 ≤ A then 1 else 0; let s₂ : ℝ := if 0 ≤ w * I₂ then w else 0
            have hs₁_01 : 0 ≤ s₁ ∧ s₁ ≤ 1 := by dsimp [s₁]; split_ifs <;> norm_num
            have hs₂_0w : 0 ≤ s₂ ∧ s₂ ≤ w := by
              dsimp [s₂]; split_ifs <;> exact ⟨by positivity, by linarith⟩
            let ψ₂' : 𝓓(openIoo a b, ℝ) := ⟨ψ₂, ψ₂.contDiff, ψ₂.hasCompactSupport,
              ψ₂.tsupport_subset.trans (openIoo_mono (htb _).1.le (htb _).2.le)⟩
            let ψ : 𝓓(openIoo a b, ℝ) := s₁ • ψ₁ + s₂ • ψ₂'
            have hdisj : Disjoint (tsupport (ψ₁ : ℝ → ℝ)) (tsupport (ψ₂ : ℝ → ℝ)) :=
              Set.disjoint_left.mpr fun r h1 h2 ↦
                not_lt.mpr (hsupp₁ h1).2.le (ψ₂.tsupport_subset h2).1
            have hψ_le : ∀ r ∈ Set.Ioo a b, |ψ r| ≤ r ^ (d - 1) := fun r hr ↦ by
              change |s₁ * ψ₁ r + s₂ * ψ₂ r| ≤ r ^ (d - 1)
              by_cases h2 : r ∈ tsupport (ψ₂ : ℝ → ℝ)
              · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj h2), mul_zero,
                  zero_add, abs_mul, abs_of_nonneg hs₂_0w.1]
                exact (mul_le_mul hs₂_0w.2 (hψ₂ r (ψ₂.tsupport_subset h2)) (abs_nonneg _)
                  hw_pos.le).trans ((mul_one w).trans_le
                    (pow_le_pow_left₀ (ha.trans_lt (htb _).1).le (ψ₂.tsupport_subset h2).1.le _))
              · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, add_zero, abs_mul,
                  abs_of_nonneg hs₁_01.1]
                exact (mul_le_of_le_one_left (abs_nonneg _) hs₁_01.2).trans (hψ₁ r hr)
            have hψ_supp : tsupport (ψ : ℝ → ℝ) ⊆
                Set.Ioo (t ⟨0, by omega⟩) (t ⟨m + 1, by omega⟩) :=
              (closure_minimal (fun r (hr : r ∈ Function.support (ψ : ℝ → ℝ)) ↦ by
                by_cases h1 : ψ₁ r = 0
                · exact Or.inr (subset_tsupport (ψ₂ : ℝ → ℝ) fun h2 ↦
                    hr (by change s₁ * ψ₁ r + s₂ * ψ₂ r = 0; simp [h1, h2]))
                · exact Or.inl (subset_tsupport (ψ₁ : ℝ → ℝ) h1))
                ((isClosed_tsupport _).union (isClosed_tsupport _))).trans <|
              Set.union_subset
                (hsupp₁.trans (Ioo_subset_Ioo_right
                  (ht_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))).le))
                (ψ₂.tsupport_subset.trans
                  (Ioo_subset_Ioo_left (ht_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m)))))
            have hint : ∫ r in Set.Ioo a b, deriv (ψ : ℝ → ℝ) r * f_rad r =
                s₁ * A + s₂ * I₂ := by
              have hder : ∀ r, deriv (ψ : ℝ → ℝ) r =
                  s₁ * deriv (ψ₁ : ℝ → ℝ) r + s₂ * deriv (ψ₂' : ℝ → ℝ) r := fun r ↦
                (((ψ₁.contDiff.differentiable (by simp) r).hasDerivAt.const_mul s₁).add
                  ((ψ₂'.contDiff.differentiable (by simp) r).hasDerivAt.const_mul s₂)).deriv
              have hi : ∀ (η : 𝓓(openIoo a b, ℝ)) (c : ℝ),
                  IntegrableOn (fun r ↦ c * (deriv (η : ℝ → ℝ) r * f_rad r)) (Set.Ioo a b) volume :=
                fun η c ↦ (((TestFunction.integrable_smul (divergenceCLM η) hloc).const_mul
                  c).integrableOn (s := Set.Ioo a b)).congr_fun (fun r _ ↦ by
                    dsimp only; rw [divergenceCLM_real_eq_deriv, smul_eq_mul]) measurableSet_Ioo
              simp_rw [hder, add_mul, mul_assoc]
              rw [integral_add (hi ψ₁ s₁) (hi ψ₂' s₂), integral_const_mul, integral_const_mul]
              congr 2
              have hcompl : ∀ r ∉ Set.Ioo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩),
                  deriv (ψ₂ : ℝ → ℝ) r * f_rad r = 0 := fun r hr ↦ by
                rw [image_eq_zero_of_notMem_tsupport
                  fun hm ↦ hr (ψ₂.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]
              exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a b) fun r hr ↦
                hcompl r fun hm ↦ hr (openIoo_mono (htb _).1.le (htb _).2.le hm)).trans
                (setIntegral_eq_integral_of_forall_compl_eq_zero
                  (s := Set.Ioo (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩)) hcompl).symm
            have hA_eq : ENNReal.ofReal A = ENNReal.ofReal (s₁ * A) := by
              dsimp [s₁]; split_ifs with hA; · rw [one_mul]
              · rw [zero_mul, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (not_le.mp hA).le]
            have hB_eq : ENNReal.ofReal w * ENNReal.ofReal I₂ = ENNReal.ofReal (s₂ * I₂) := by
              rw [← ENNReal.ofReal_mul hw_pos.le]; dsimp [s₂]; split_ifs with hB; · rfl
              · rw [zero_mul, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (not_le.mp hB).le]
            have hs₁A : 0 ≤ s₁ * A := by dsimp [s₁]; split_ifs with hA <;> [linarith; simp]
            have hs₂B : 0 ≤ s₂ * I₂ := by dsimp [s₂]; split_ifs with hB <;> [exact hB; simp]
            rw [hA_eq, hB_eq, ← ENNReal.ofReal_add hs₁A hs₂B, ← hint]
            exact le_iSup_of_le ⟨ψ, hψ_le, hψ_supp⟩ le_rfl
        exact (hstep N le_rfl).trans (iSup_le fun ⟨ψ, hψ, _⟩ ↦ le_iSup₂_of_le ψ hψ le_rfl)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_ne ε ∞ with rfl | hε_top; · simp
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      set η : ℝ := ε.toReal / (ν.real (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) + 1)
      have hη_pos : 0 < η := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous
          (continuous_pow (d - 1) : Continuous fun r : ℝ ↦ r ^ (d - 1)).continuousOn) η hη_pos
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (c₂ - c₁) / δ)
      have hN_pos : 0 < N := by
        by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hN; norm_num at hN
        linarith [div_pos (mul_pos two_pos (sub_pos.mpr hc₁₂)) hδ_pos]
      let step : ℝ := (c₂ - c₁) / (N : ℝ)
      have hstep_pos : 0 < step := div_pos (sub_pos.mpr hc₁₂) (Nat.cast_pos.mpr hN_pos)
      have hNs : (N : ℝ) * step = c₂ - c₁ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')
      have h2step : 2 * step < δ := by
        dsimp [step]; rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
        exact (div_lt_iff₀ hδ_pos).mp hN |>.trans_eq (mul_comm _ _)
      have hex_pt : ∀ k : ℕ, 0 < k → k < N →
          ∃ t ∈ Set.Ioo (c₁ + ((k : ℝ) - 1 / 4) * step) (c₁ + ((k : ℝ) + 1 / 4) * step),
            ν (((↑) : openIoo a b → ℝ) ⁻¹' {t}) = 0 := fun k hk1 hkN ↦ by
        have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hkN' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
        exact hnoatom _ _ (by nlinarith) (by linarith) (by nlinarith)
      let t : Fin (N + 1) → ℝ := fun i ↦
        if h0 : (i : ℕ) = 0 then c₁
        else if hN' : (i : ℕ) = N then c₂
        else (hex_pt i (Nat.pos_of_ne_zero h0) (by omega)).choose
      have ht_bd : ∀ i : Fin (N + 1), c₁ + ((i : ℝ) - 1 / 4) * step ≤ t i ∧
          t i ≤ c₁ + ((i : ℝ) + 1 / 4) * step ∧ t i ∈ Set.Icc c₁ c₂ := fun i ↦ by
        dsimp [t]; split_ifs with h0 hN'
        · rw [h0]; push_cast; exact ⟨by nlinarith, by nlinarith, left_mem_Icc.mpr hc₁₂.le⟩
        · rw [hN']; exact ⟨by nlinarith, by nlinarith, right_mem_Icc.mpr hc₁₂.le⟩
        · have h := (hex_pt i (Nat.pos_of_ne_zero h0) (by omega)).choose_spec.1
          have hi1 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          have hiN : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (show (i : ℕ) < N by omega)
          exact ⟨h.1.le, h.2.le, by nlinarith [h.1], by nlinarith [h.2]⟩
      have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        have h1 := (ht_bd k.castSucc).2.1; have h2 := (ht_bd k.succ).1
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2; linarith
      have ht_step : ∀ k : Fin N, t k.succ - t k.castSucc < δ := fun k ↦ by
        have h1 := (ht_bd k.castSucc).1; have h2 := (ht_bd k.succ).2.1
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2; linarith
      have ht_atom : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
          ν (((↑) : openIoo a b → ℝ) ⁻¹' {t k}) = 0 := fun k hk1 hkN ↦ by
        dsimp [t]; rw [dite_eq_right hk1.ne', dite_eq_right hkN.ne]
        exact (hex_pt k hk1 hkN).choose_spec.2
      have hcov : ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo c₁ c₂ ⊆
          (⋃ k : Fin N, ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ)) ∪
          (⋃ k : {i : Fin (N + 1) // 0 < (i : ℕ) ∧ (i : ℕ) < N},
            ((↑) : openIoo a b → ℝ) ⁻¹' {t k.1}) := fun r ⟨hr1, hr2⟩ ↦ by
        have ht0 : t 0 = c₁ := dite_eq_left rfl
        have htN : t (Fin.last N) = c₂ := by
          dsimp [t]; rw [dite_eq_right hN_pos.ne', dite_eq_left rfl]
        by_cases hmem : ∃ i : Fin (N + 1), (r : ℝ) = t i
        · obtain ⟨i, hi⟩ := hmem
          have h0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ by
            have : i = 0 := Fin.ext h; subst this; linarith
          have hN' : (i : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h ↦ by
            have : i = Fin.last N := Fin.ext h; subst this; linarith
          exact Or.inr (mem_iUnion.mpr ⟨⟨i, h0, hN'⟩, hi⟩)
        · push Not at hmem
          have hex : ∃ i : Fin (N + 1), (r : ℝ) < t i := ⟨Fin.last N, by rwa [htN]⟩
          let j : Fin (N + 1) := Fin.find (fun i ↦ (r : ℝ) < t i) hex
          have hj_lt : (r : ℝ) < t j := Fin.find_spec (p := fun i ↦ (r : ℝ) < t i) hex
          have hj0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ by
            have : j = 0 := Fin.ext h; rw [this, ht0] at hj_lt; linarith
          let k : Fin N := ⟨(j : ℕ) - 1, by omega⟩
          have hkj : k.succ = j := Fin.ext (by simp [k]; omega)
          have hle : t k.castSucc ≤ (r : ℝ) := not_lt.mp (Fin.find_min (p := fun i ↦ (r : ℝ) < t i)
            hex (show k.castSucc < j by rw [← hkj]; exact Fin.castSucc_lt_succ))
          exact Or.inl (mem_iUnion.mpr ⟨k, lt_of_le_of_ne hle (hmem _).symm, hkj.symm ▸ hj_lt⟩)
      have hdisj_I : Pairwise (Disjoint on fun k : Fin N ↦
          ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ)) := fun i j hij ↦
        Set.disjoint_left.mpr fun r hi hj ↦ by
          rcases lt_or_gt_of_ne hij with h | h
          · linarith [hi.2, hj.1, ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr h)]
          · linarith [hj.2, hi.1, ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr h)]
      have hlin_le : ∫⁻ r in ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo c₁ c₂,
            ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν ≤
          ∑ k : Fin N, (ENNReal.ofReal (t k.castSucc ^ (d - 1)) + ENNReal.ofReal η) *
            ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ)) := by
        have hatom0 : ν (⋃ k : {i : Fin (N + 1) // 0 < (i : ℕ) ∧ (i : ℕ) < N},
            ((↑) : openIoo a b → ℝ) ⁻¹' {t k.1}) = 0 :=
          measure_iUnion_null fun k ↦ ht_atom k.1 k.2.1 k.2.2
        calc ∫⁻ r in ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo c₁ c₂,
              ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν
            ≤ (∫⁻ r in ⋃ k : Fin N, ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ),
                ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν) +
              (∫⁻ r in ⋃ k : {i : Fin (N + 1) // 0 < (i : ℕ) ∧ (i : ℕ) < N},
                ((↑) : openIoo a b → ℝ) ⁻¹' {t k.1},
                ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν) :=
                (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
          _ = ∑ k : Fin N, ∫⁻ r in ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ),
                ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂ν := by
              rw [setLIntegral_measure_zero _ _ hatom0, add_zero,
                lintegral_iUnion (fun _ ↦ isOpen_Ioo.measurableSet.preimage measurable_subtype_coe)
                  hdisj_I, tsum_fintype]
          _ ≤ ∑ k : Fin N, (ENNReal.ofReal (t k.castSucc ^ (d - 1)) + ENNReal.ofReal η) *
                ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ)) :=
              Finset.sum_le_sum fun k _ ↦ (setLIntegral_mono'
                (g := fun _ ↦ ENNReal.ofReal (t k.castSucc ^ (d - 1)) + ENNReal.ofReal η)
                (isOpen_Ioo.measurableSet.preimage measurable_subtype_coe) fun r hr ↦ by
                  have hval : |(r : ℝ) ^ (d - 1) - t k.castSucc ^ (d - 1)| < η := by
                    simpa [Real.dist_eq] using hδ (r : ℝ)
                      ⟨(ht_bd k.castSucc).2.2.1.trans hr.1.le, hr.2.le.trans (ht_bd k.succ).2.2.2⟩
                      (t k.castSucc) (ht_bd k.castSucc).2.2 (by
                        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
                        linarith [hr.2, ht_step k])
                  exact (ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hval).2])).trans
                    ENNReal.ofReal_add_le).trans_eq (by simp)
      have hsum_meas : ∑ k : Fin N,
            ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (t k.castSucc) (t k.succ)) ≤
          ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) := by
        rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_I hij)
          (fun _ _ ↦ isOpen_Ioo.measurableSet.preimage measurable_subtype_coe)]
        exact measure_mono (iUnion₂_subset fun k _ r hr ↦
          ⟨(ht_bd k.castSucc).2.2.1.trans hr.1.le, hr.2.le.trans (ht_bd k.succ).2.2.2⟩)
      have hη_mul : ENNReal.ofReal η *
          ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) ≤ ε := by
        rw [← ENNReal.ofReal_toReal hν_fin.ne, ← ENNReal.ofReal_mul hη_pos.le,
          ← ENNReal.ofReal_toReal hε_top]
        refine ENNReal.ofReal_le_ofReal ?_
        change ε.toReal / (ν.real (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) + 1) *
          ν.real (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂) ≤ ε.toReal
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := ν (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c₁ c₂))]
      exact (hlin_le.trans_eq
        (by simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum])).trans (add_le_add
          (hpart N t (fun i ↦ ⟨hac₁.trans_le (ht_bd i).2.2.1, (ht_bd i).2.2.2.trans_lt hc₂b⟩)
            ht_mono) ((mul_le_mul_right hsum_meas _).trans hη_mul))
    have hIoo_mon : Monotone fun n : ℕ ↦ ((↑) : openIoo a b → ℝ) ⁻¹'
        Set.Ioo (a + (b - a) / (2 * (n : ℝ) + 4)) (b - (b - a) / (2 * (n : ℝ) + 4)) :=
      fun m n hmn r hr ↦ by
        have hdiv : (b - a) / (2 * (n : ℝ) + 4) ≤ (b - a) / (2 * (m : ℝ) + 4) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) (by gcongr)
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hIoo_union : (⋃ n : ℕ, ((↑) : openIoo a b → ℝ) ⁻¹'
        Set.Ioo (a + (b - a) / (2 * (n : ℝ) + 4)) (b - (b - a) / (2 * (n : ℝ) + 4))) = univ := by
      ext r; simp only [mem_iUnion, mem_preimage, mem_Ioo, mem_univ, iff_true]
      have hδ : 0 < min ((r : ℝ) - a) (b - (r : ℝ)) :=
        lt_min (sub_pos.mpr r.2.1) (sub_pos.mpr r.2.2)
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min ((r : ℝ) - a) (b - (r : ℝ)))
      have h1 : (b - a) / (2 * (n : ℝ) + 4) < min ((r : ℝ) - a) (b - (r : ℝ)) := by
        rw [div_lt_iff₀ (by positivity)]; have h2 := (div_lt_iff₀ hδ).mp hn; nlinarith
      exact ⟨n, by linarith [min_le_left ((r : ℝ) - a) (b - (r : ℝ))],
        by linarith [min_le_right ((r : ℝ) - a) (b - (r : ℝ))]⟩
    rw [← setLIntegral_univ, ← hIoo_union,
      setLIntegral_iUnion_of_directed _ (hIoo_mon.directed_le)]
    refine iSup_le fun n ↦ hsub _ _
      (by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 4)])
      (by have : 2 * ((b - a) / (2 * (n : ℝ) + 4)) < b - a := by
            rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hab]
          linarith)
      (by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 4)])

/-- **Weighted variation disintegration formula on an open annulus**
(`\label{gradfdisintegrationformula}`): for `1 ≤ d`, `0 ≤ a`, and a radial function
`f(x) = f_rad ‖x‖` locally integrable with locally finite variation on `radialAnnulus d a b`,
its total variation equals `σ_{d-1} ∫_{(a,b)} r^{d-1} d|D f_rad|(r)`. -/
theorem totalVariationOn_radialAnnulus_eq_lintegral_variationMeasure {d : ℕ} (hd : 1 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖) (hloc : LocallyIntegrableOn f (radialAnnulus d a b) volume)
    (hfin : ∀ K, IsCompact K → K ⊆ openIoo a b →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U f_rad ≠ ⊤) :
    totalVariationOn volume (radialAnnulus d a b) f =
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        ∫⁻ r : openIoo a b, ENNReal.ofReal ((r : ℝ) ^ (d - 1))
          ∂variationMeasure volume (openIoo a b) f_rad := by
  rw [totalVariationOn_radialAnnulus_eq_iSup hd ha hf_rad hloc,
    ← iSup_weighted_eq_lintegral_variationMeasure_Ioo ha
      (locallyIntegrableOn_Ioo_of_radial hd ha hf_rad hloc) hfin, ENNReal.mul_iSup]
  refine iSup_congr fun ψ ↦ ?_; rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ ENNReal.ofReal_mul (sphereArea_pos hd).le

/-- **Weighted variation disintegration formula on an exterior domain**
(`\label{gradfdisintegrationformula}` with `b = ∞`). -/
theorem totalVariationOn_radialExterior_eq_lintegral_variationMeasure {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha : 0 ≤ a) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖) (hloc : LocallyIntegrableOn f (radialExterior d a) volume)
    (hfin : ∀ K, IsCompact K → K ⊆ openIoi a →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U f_rad ≠ ⊤) :
    totalVariationOn volume (radialExterior d a) f =
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        ∫⁻ r : openIoi a, ENNReal.ofReal ((r : ℝ) ^ (d - 1))
          ∂variationMeasure volume (openIoi a) f_rad := by
  rw [radialExterior_eq_iSup_radialAnnulus, totalVariationOn_iSup (fun m n ↦ ⟨max m n,
    radialAnnulus_mono le_rfl (by simp), radialAnnulus_mono le_rfl (by simp)⟩)]
  have hloc_rad : LocallyIntegrableOn f_rad (Set.Ioi a) volume := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]; intro K hKsub hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0; obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
    have hK_Ioo : K ⊆ Set.Ioo a (a + (n : ℝ) + 1) := fun r hr ↦ ⟨hKsub hr, by
      have hrR : |r| ≤ R := by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hR hr
      linarith [le_abs_self r, lt_of_le_of_lt (le_max_left R 0) hn]⟩
    exact (locallyIntegrableOn_Ioo_of_radial hd ha hf_rad
      (hloc.mono_set (radialAnnulus_le_radialExterior a (a + (n : ℝ) + 1))))
      |>.integrableOn_compact_subset hK_Ioo hK
  have hsub_eq : ∀ n : ℕ,
      ∫⁻ r : openIoo a (a + (n : ℝ) + 1), ENNReal.ofReal ((r : ℝ) ^ (d - 1))
        ∂variationMeasure volume (openIoo a (a + (n : ℝ) + 1)) f_rad =
      ∫⁻ r in ((↑) : openIoi a → ℝ) ⁻¹' Set.Ioo a (a + (n : ℝ) + 1),
        ENNReal.ofReal ((r : ℝ) ^ (d - 1)) ∂variationMeasure volume (openIoi a) f_rad := fun n ↦ by
    have hU : openIoo a (a + (n : ℝ) + 1) ≤ openIoi a := Ioo_subset_Ioi_self
    have h1 := (Opens.isOpenEmbedding_of_le hU).measurableEmbedding.lintegral_map
      (μ := variationMeasure volume (openIoo a (a + (n : ℝ) + 1)) f_rad)
      (fun r : openIoi a ↦ ENNReal.ofReal ((r : ℝ) ^ (d - 1)))
    rw [map_inclusion_variationMeasure hloc_rad hfin hU] at h1; exact h1.symm
  have hunion : (⋃ n : ℕ, ((↑) : openIoi a → ℝ) ⁻¹' Set.Ioo a (a + (n : ℝ) + 1)) = univ := by
    ext r; simp only [mem_iUnion, mem_preimage, mem_Ioo, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ((r : ℝ) - a); exact ⟨n, r.2, by linarith⟩
  have hmon : Monotone fun n : ℕ ↦ ((↑) : openIoi a → ℝ) ⁻¹' Set.Ioo a (a + (n : ℝ) + 1) :=
    fun _ _ hmn _ hr ↦ ⟨hr.1, hr.2.trans_le (by gcongr)⟩
  simp_rw [fun n ↦ totalVariationOn_radialAnnulus_eq_lintegral_variationMeasure hd ha hf_rad
    (hloc.mono_set (radialAnnulus_le_radialExterior a (a + (n : ℝ) + 1)))
    (fun K hK hKsub ↦ hfin K hK (hKsub.trans Ioo_subset_Ioi_self)), hsub_eq]
  rw [← ENNReal.mul_iSup, ← setLIntegral_iUnion_of_directed _ hmon.directed_le,
    hunion, setLIntegral_univ]

/-- `C¹` specialization of the weighted radial disintegration formula on an open annulus. -/
theorem totalVariationOn_radialAnnulus_eq_lintegral_deriv_of_contDiff {d : ℕ} (hd : 1 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_rad : ℝ → ℝ}
    (hf_rad : ∀ x, f x = f_rad ‖x‖) (hcd : ContDiff ℝ 1 f_rad) :
    totalVariationOn volume (radialAnnulus d a b) f =
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        ∫⁻ r in Set.Ioo a b, ENNReal.ofReal (r ^ (d - 1)) * ‖deriv f_rad r‖ₑ := by
  have hloc_rad : LocallyIntegrableOn f_rad (Set.Ioo a b) volume :=
    hcd.continuous.locallyIntegrable.locallyIntegrableOn _
  have hloc := (locallyIntegrableOn_radialAnnulus_iff hd ha hf_rad).mpr hloc_rad
  have htv_U : ∀ U : Opens ℝ, totalVariationOn volume U f_rad =
      ∫⁻ r in (U : Set ℝ), ‖deriv f_rad r‖ₑ := fun U ↦ by
    rw [(hcd.locallyLipschitz.locallyLipschitzOn (s := (U : Set ℝ)))
      |>.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    exact setLIntegral_congr_fun U.isOpen.measurableSet fun r _ ↦ by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]; congr 1; ext
      exact (norm_deriv_eq_norm_fderiv (f := f_rad) (x := r)).symm
  have hfin : ∀ K, IsCompact K → K ⊆ openIoo a b →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U f_rad ≠ ⊤ := fun K hK hKsub ↦ by
    obtain ⟨U, hUo, hKU, _, hUcl⟩ := exists_open_between_and_isCompact_closure hK isOpen_Ioo hKsub
    refine ⟨⟨U, hUo⟩, hKU, ?_⟩; rw [htv_U ⟨U, hUo⟩]
    obtain ⟨M, hM⟩ := hUcl.exists_bound_of_continuousOn (hcd.continuous_deriv le_rfl).continuousOn
    have hle : ∫⁻ r in U, ‖deriv f_rad r‖ₑ ≤ ENNReal.ofReal M * volume U :=
      (setLIntegral_mono' (f := fun r ↦ ‖deriv f_rad r‖ₑ) (g := fun _ ↦ ENNReal.ofReal M)
        hUo.measurableSet fun r hr ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM r (subset_closure hr))).trans_eq
        (by simp)
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono subset_closure).trans_lt hUcl.measure_lt_top))).ne
  let μ0 : Measure (openIoo a b) := volume.comap ((↑) : openIoo a b → ℝ)
  let ν : Measure (openIoo a b) := μ0.withDensity fun r ↦ ‖deriv f_rad r‖ₑ
  have hcont_d : Continuous fun r : openIoo a b ↦ ‖deriv f_rad r‖ₑ :=
    ((hcd.continuous_deriv le_rfl).comp continuous_subtype_val).eNorm
  have : LocallyCompactSpace (openIoo a b) := isOpen_Ioo.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((hcd.continuous_deriv le_rfl).comp continuous_subtype_val).continuousOn
    rw [withDensity_apply _ hK.measurableSet]
    have hμ0K : μ0 K < ⊤ := by
      have hemb : Topology.IsOpenEmbedding ((↑) : openIoo a b → ℝ) :=
        (openIoo a b).isOpen.isOpenEmbedding_subtypeVal
      rw [show μ0 K = (volume.comap ((↑) : openIoo a b → ℝ)) K from rfl,
        hemb.measurableEmbedding.comap_apply]
      exact (hK.image continuous_subtype_val).measure_lt_top
    have hle : ∫⁻ r in K, ‖deriv f_rad r‖ₑ ∂μ0 ≤ ENNReal.ofReal M * μ0 K :=
      (setLIntegral_mono' (f := fun r : openIoo a b ↦ ‖deriv f_rad r‖ₑ)
        (g := fun _ ↦ ENNReal.ofReal M) hK.measurableSet fun r hr ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM r hr)).trans_eq (by simp)
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ0K)⟩
  have hν_eq : ν = variationMeasure volume (openIoo a b) f_rad := by
    refine eq_variationMeasure hloc_rad hfin fun U hU ↦ ?_
    rw [withDensity_apply _ (U.isOpen.measurableSet.preimage measurable_subtype_coe)]
    have hsub_eq : (∫⁻ r in ((↑) : openIoo a b → ℝ) ⁻¹' (U : Set ℝ), ‖deriv f_rad r‖ₑ ∂μ0) =
        ∫⁻ r : Set.Ioo a b, (U : Set ℝ).indicator (fun t ↦ ‖deriv f_rad t‖ₑ) r
          ∂volume.comap Subtype.val := by
      rw [← lintegral_indicator (U.isOpen.measurableSet.preimage measurable_subtype_coe)]
      exact lintegral_congr fun r ↦ by by_cases hr : (r : ℝ) ∈ (U : Set ℝ) <;> simp [hr]
    rw [hsub_eq, lintegral_subtype_comap isOpen_Ioo.measurableSet
        (fun r ↦ (U : Set ℝ).indicator (fun t ↦ ‖deriv f_rad t‖ₑ) r),
      setLIntegral_indicator U.isOpen.measurableSet,
      inter_eq_left.mpr (show (U : Set ℝ) ⊆ Set.Ioo a b from hU), htv_U U]
  rw [totalVariationOn_radialAnnulus_eq_lintegral_variationMeasure hd ha hf_rad hloc hfin, ← hν_eq,
    lintegral_withDensity_eq_lintegral_mul₀ hcont_d.aemeasurable
      ((measurable_subtype_coe.pow_const (d - 1)).ennreal_ofReal.aemeasurable)]
  congr 1
  change ∫⁻ r : Set.Ioo a b, ‖deriv f_rad r‖ₑ * ENNReal.ofReal ((r : ℝ) ^ (d - 1))
    ∂volume.comap Subtype.val = _
  rw [lintegral_subtype_comap isOpen_Ioo.measurableSet
    (fun r ↦ ‖deriv f_rad r‖ₑ * ENNReal.ofReal (r ^ (d - 1)))]
  exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ mul_comm _ _

/-- **Compact subinterval upper bound (`\label{20260903_14:36}`)**: on any `[c, d'] ⊆ (a, b)` with
`0 ≤ c`, the weighted variation integral over `[c, d']` is at most `d' ^ (d - 1) * ν ([c, d'])`. -/
theorem setLIntegral_pow_variationMeasure_Icc_le {d : ℕ} {a b c d' : ℝ}
    (hc0 : 0 ≤ c) {f_rad : ℝ → ℝ} :
    ∫⁻ r in ((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c d', ENNReal.ofReal ((r : ℝ) ^ (d - 1))
        ∂variationMeasure volume (openIoo a b) f_rad ≤
      ENNReal.ofReal (d' ^ (d - 1)) *
        variationMeasure volume (openIoo a b) f_rad (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c d') :=
  (setLIntegral_mono' (isClosed_Icc.measurableSet.preimage measurable_subtype_coe) fun r hr ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hc0.trans hr.1) hr.2 (d - 1))).trans_eq (by simp)

/-- **Classical-vs-weak interval bound (`\label{bound_classical_instead_of_weak}`)**: if `f_rad`
has locally finite variation on `(a, b)` and is constant on `(c - ε, c)` and `(d', d' + ε)`, then
the variation measure of `[c, d']` equals the distributional variation on `(c - ε, d' + ε)` and is
bounded above by the classical variation `eVariationOn f_rad (Ioo (c - ε) (d' + ε))`. -/
theorem variationMeasure_Icc_eq_totalVariationOn_of_eqOn_const {a b c d' ε : ℝ} (hε : 0 < ε)
    (hac : a < c - ε) (hcd : c < d') (hdb : d' + ε < b) {f_rad : ℝ → ℝ}
    (hloc : LocallyIntegrableOn f_rad (Set.Ioo a b) volume)
    (hfin : ∀ K, IsCompact K → K ⊆ openIoo a b →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U f_rad ≠ ⊤)
    {cL cR : ℝ} (hL : Set.EqOn f_rad (fun _ ↦ cL) (Set.Ioo (c - ε) c))
    (hR : Set.EqOn f_rad (fun _ ↦ cR) (Set.Ioo d' (d' + ε))) :
    variationMeasure volume (openIoo a b) f_rad (((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c d') =
        totalVariationOn volume (openIoo (c - ε) (d' + ε)) f_rad ∧
      totalVariationOn volume (openIoo (c - ε) (d' + ε)) f_rad ≤
        eVariationOn f_rad (Set.Ioo (c - ε) (d' + ε)) := by
  let ν := variationMeasure volume (openIoo a b) f_rad
  let W_eps : Set (openIoo a b) := ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (c - ε) (d' + ε)
  let W_L : Set (openIoo a b) := ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo (c - ε) c
  let W_R : Set (openIoo a b) := ((↑) : openIoo a b → ℝ) ⁻¹' Set.Ioo d' (d' + ε)
  let W_mid : Set (openIoo a b) := ((↑) : openIoo a b → ℝ) ⁻¹' Set.Icc c d'
  have hν_L : ν W_L = 0 := by
    rw [show W_L = ((↑) : openIoo a b → ℝ) ⁻¹' (openIoo (c - ε) c : Set ℝ) from rfl,
      variationMeasure_preimage_coe hloc hfin (openIoo_mono hac.le (by linarith)),
      totalVariationOn_congr_ae (show f_rad =ᵐ[volume.restrict (openIoo (c - ε) c : Set ℝ)]
        fun _ ↦ cL from ae_restrict_of_forall_mem measurableSet_Ioo hL), totalVariationOn_const]
  have hν_R : ν W_R = 0 := by
    rw [show W_R = ((↑) : openIoo a b → ℝ) ⁻¹' (openIoo d' (d' + ε) : Set ℝ) from rfl,
      variationMeasure_preimage_coe hloc hfin (openIoo_mono (by linarith) hdb.le),
      totalVariationOn_congr_ae (show f_rad =ᵐ[volume.restrict (openIoo d' (d' + ε) : Set ℝ)]
        fun _ ↦ cR from ae_restrict_of_forall_mem measurableSet_Ioo hR), totalVariationOn_const]
  have hpart : W_eps ⊆ W_L ∪ W_mid ∪ W_R := fun r ⟨hr1, hr2⟩ ↦ by
    rcases lt_or_ge (r : ℝ) c with h1 | h1
    · exact Or.inl (Or.inl ⟨hr1, h1⟩)
    · rcases le_or_gt (r : ℝ) d' with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h2, hr2⟩
  refine ⟨?_, ?_⟩
  · rw [← variationMeasure_preimage_coe hloc hfin (openIoo_mono hac.le hdb.le)]
    refine le_antisymm (measure_mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩) ?_
    calc ν W_eps ≤ ν (W_L ∪ W_mid ∪ W_R) := measure_mono hpart
      _ ≤ (ν W_L + ν W_mid) + ν W_R :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = ν W_mid := by rw [hν_L, hν_R, zero_add, add_zero]
  · change totalVariationOn volume ⟨Set.Ioo (c - ε) (d' + ε), isOpen_Ioo⟩ f_rad ≤ _
    rw [totalVariationOn_Ioo_eq_eVariationOn_approxContSet
      (hloc.mono_set (Ioo_subset_Ioo hac.le hdb.le))]
    exact eVariationOn.mono f_rad (approxContSet_subset f_rad _)

/-- Non-vacuity witness: the indicator of an origin-centered ball `ball 0 r` (`r > 0`) in `ℝ^d`
has whole-space total variation `d * r ^ (d - 1) * ω_d`. -/
theorem totalVariationOn_indicator_ball_zero {d : ℕ} {r : ℝ} (hr : 0 < r) :
    totalVariationOn volume ⊤
        ((ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) =
      ENNReal.ofReal ((d : ℝ) * r ^ (d - 1) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  rw [← perimeter_def, perimeter_ball hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr.le,
    Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Non-vacuity witness: the complement of `ball 0 r` (`r > 0`) is a locally integrable radial
characteristic function with finite total variation `d * r ^ (d - 1) * ω_d` that is not globally
integrable. -/
theorem totalVariationOn_indicator_compl_ball_zero {d : ℕ} {r : ℝ} (hr : 0 < r) :
    totalVariationOn volume ⊤
        ((ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) =
      ENNReal.ofReal ((d : ℝ) * r ^ (d - 1) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  rw [← perimeter_def, perimeter_compl, perimeter_def, totalVariationOn_indicator_ball_zero hr]

end RadialDisintegrationHelpers

end TauCeti
