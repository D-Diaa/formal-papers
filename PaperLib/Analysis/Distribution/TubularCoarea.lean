module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.MeasureTheory.Function.Coarea.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Eikonal Tubular Collars, Signed Coarea Disintegration, and Boundary Trace Limits

This module develops tubular-collar geometry and analytic coarea tools on finite-dimensional real
inner product spaces:

1. **Eikonal tubular collars (`TauCeti.Distribution.IsEikonalCollar`)**: a bounded open domain
   `Ω₀ ⊆ E` paired with a bounded open collar neighborhood `U ⊇ frontier Ω₀` and a smooth proper
   signed distance map `d : U → (a, b)` (`a < 0 < b`) satisfying `‖∇ d x‖ = 1` on `U` and
   `Ω₀ ∩ U = {x ∈ U | d x < 0}`. Every point of `frontier Ω₀` lies on `{d = 0}`, and `fderiv ℝ d x`
   is surjective with unit coarea Jacobian `(fderiv ℝ d x).adjoint.normDet = 1` on `U`.
2. **Signed coarea disintegration (`IsEikonalCollar.coarea_disintegration`)**: splitting a signed
   measurable function `φ ∈ L¹(U)` into positive and negative parts and applying `TauCeti`'s
   real-valued weighted coarea formula yields a.e.-fiber integrability, outer integrability on
   `(a, b)`, and `∫ x in U, φ x = ∫ y in Set.Ioo a b, ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[n - 1]`.
3. **Radial test-function lifts and coarea divergence pairing
   (`TauCeti.Distribution.eikonalRadialTest`)**: pulling back `θ ∈ 𝓓((a, b), ℝ)` along `d` on `U`
   and extending by `0` outside `U` yields a test function in `𝓓(U, ℝ)` with gradient
   `θ'(d x) • ∇ d x` on `U`, giving the radial divergence coarea identity and an `L¹` bound from
   fiber-area control.
4. **Inner-domain smooth collar cutoffs and `η → 0⁺` trace limits
   (`TauCeti.Distribution.eikonalInnerCutoffFun`, `TauCeti.Distribution.eikonalInnerCutoff`)**:
   smooth cutoffs in `𝓓(Ω₀, ℝ)` transitioning from `1` to `0` across `d ∈ [-η, -η / 2]`. As
   `η → 0⁺`, pairing against `w ∈ L¹(Ω₀)` converges to `∫_Ω₀ w`, and pairing the gradient against
   an integrable vector field `g` on `U` whose flux function `y ↦ ∫_{Γ_y} ⟪g, ∇ d⟫ dμHE[n - 1]`
   agrees a.e. on `(a, b)` with a function `hTilde` continuous at `0` converges to `-hTilde 0`.
5. **Non-vacuity and sharpness witnesses**: concrete Euclidean balls
   (`TauCeti.Distribution.isEikonalCollar_ball`) and refutation of constant distance functions
   (`TauCeti.Distribution.not_isEikonalCollar_const_dist`).

## Main declarations

* `TauCeti.Distribution.IsEikonalCollar`, `TauCeti.Distribution.isEikonalCollar_def`,
  `TauCeti.Distribution.isEikonalCollar_iff`, `TauCeti.Distribution.IsEikonalCollar.domainOpen`,
  `TauCeti.Distribution.IsEikonalCollar.collarOpen`,
  `TauCeti.Distribution.IsEikonalCollar.dist_eq_zero_of_mem_frontier`,
  `TauCeti.Distribution.IsEikonalCollar.differentiableAt`,
  `TauCeti.Distribution.IsEikonalCollar.fderiv_ne_zero`,
  `TauCeti.Distribution.IsEikonalCollar.surjective_fderiv`,
  `TauCeti.Distribution.IsEikonalCollar.normDet_adjoint_fderiv`
* `TauCeti.Distribution.IsEikonalCollar.coarea_disintegration`,
  `TauCeti.Distribution.IsEikonalCollar.setIntegral_eq_integral_fiber`
* `TauCeti.Distribution.eikonalRadialTestFun`, `TauCeti.Distribution.eikonalRadialTest`,
  `TauCeti.Distribution.eikonalRadialTest_apply_of_mem`,
  `TauCeti.Distribution.eikonalRadialTest_apply_of_notMem`,
  `TauCeti.Distribution.gradient_eikonalRadialTest_of_mem`,
  `TauCeti.Distribution.IsEikonalCollar.integral_inner_gradient_eikonalRadialTest`,
  `TauCeti.Distribution.IsEikonalCollar.integral_abs_eikonalRadialTest_le`
* `TauCeti.Distribution.eikonalInnerCutoffFun`, `TauCeti.Distribution.eikonalInnerCutoff`,
  `TauCeti.Distribution.eikonalInnerCutoff_nonneg`,
  `TauCeti.Distribution.eikonalInnerCutoff_le_one`,
  `TauCeti.Distribution.gradient_eikonalInnerCutoff_eq`,
  `TauCeti.Distribution.IsEikonalCollar.tendsto_integral_mul_eikonalInnerCutoff`,
  `TauCeti.Distribution.IsEikonalCollar.tendsto_integral_inner_gradient_eikonalInnerCutoff`
* `TauCeti.Distribution.isEikonalCollar_ball`,
  `TauCeti.Distribution.not_isEikonalCollar_const_dist`
-/

public section

noncomputable section

namespace TauCeti.Distribution

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

/-! ### Eikonal tubular collar predicate and basic geometry -/

section EikonalCollar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An **eikonal tubular collar** `(U, d, a, b)` of a bounded open set `Ω₀ ⊆ E` consists of a
bounded open neighborhood `U` of `frontier Ω₀` and a smooth proper signed distance map
`d : U → (a, b)` with `a < 0 < b`, unit gradient `‖gradient d x‖ = 1` throughout `U`, and
`Ω₀ ∩ U = {x ∈ U | d x < 0}`. -/
@[expose] def IsEikonalCollar (Ω₀ U : Set E) (d : E → ℝ) (a b : ℝ) : Prop :=
  a < 0 ∧ 0 < b ∧ IsOpen Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ IsOpen U ∧ Bornology.IsBounded U ∧
  frontier Ω₀ ⊆ U ∧ ContDiffOn ℝ ∞ d U ∧ (∀ x ∈ U, ‖gradient d x‖ = 1) ∧
  (∀ x ∈ U, d x ∈ Set.Ioo a b) ∧ Ω₀ ∩ U = {x ∈ U | d x < 0} ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo a b → IsCompact (U ∩ d ⁻¹' K)

/-- Definitional unfolding of `IsEikonalCollar`. -/
theorem isEikonalCollar_def (Ω₀ U : Set E) (d : E → ℝ) (a b : ℝ) :
    IsEikonalCollar Ω₀ U d a b =
      (a < 0 ∧ 0 < b ∧ IsOpen Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      frontier Ω₀ ⊆ U ∧ ContDiffOn ℝ ∞ d U ∧ (∀ x ∈ U, ‖gradient d x‖ = 1) ∧
      (∀ x ∈ U, d x ∈ Set.Ioo a b) ∧ Ω₀ ∩ U = {x ∈ U | d x < 0} ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo a b → IsCompact (U ∩ d ⁻¹' K)) :=
  rfl

@[simp, grind =]
theorem isEikonalCollar_iff {Ω₀ U : Set E} {d : E → ℝ} {a b : ℝ} :
    IsEikonalCollar Ω₀ U d a b ↔
      a < 0 ∧ 0 < b ∧ IsOpen Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      frontier Ω₀ ⊆ U ∧ ContDiffOn ℝ ∞ d U ∧ (∀ x ∈ U, ‖gradient d x‖ = 1) ∧
      (∀ x ∈ U, d x ∈ Set.Ioo a b) ∧ Ω₀ ∩ U = {x ∈ U | d x < 0} ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo a b → IsCompact (U ∩ d ⁻¹' K) :=
  Iff.rfl

namespace IsEikonalCollar

variable {Ω₀ U : Set E} {d : E → ℝ} {a b : ℝ}

/-- The lower collar endpoint `a` is negative. -/
theorem a_neg (h : IsEikonalCollar Ω₀ U d a b) : a < 0 := h.1

/-- The upper collar endpoint `b` is positive. -/
theorem b_pos (h : IsEikonalCollar Ω₀ U d a b) : 0 < b := h.2.1

/-- The inner domain `Ω₀` is open. -/
theorem isOpen_domain (h : IsEikonalCollar Ω₀ U d a b) : IsOpen Ω₀ := h.2.2.1

/-- The inner domain `Ω₀` is bounded. -/
theorem isBounded_domain (h : IsEikonalCollar Ω₀ U d a b) : Bornology.IsBounded Ω₀ := h.2.2.2.1

/-- The collar neighborhood `U` is open. -/
theorem isOpen_collar (h : IsEikonalCollar Ω₀ U d a b) : IsOpen U := h.2.2.2.2.1

/-- The collar neighborhood `U` is bounded. -/
theorem isBounded_collar (h : IsEikonalCollar Ω₀ U d a b) : Bornology.IsBounded U :=
  h.2.2.2.2.2.1

/-- The collar `U` contains the topological boundary `frontier Ω₀`. -/
theorem frontier_subset_collar (h : IsEikonalCollar Ω₀ U d a b) : frontier Ω₀ ⊆ U :=
  h.2.2.2.2.2.2.1

/-- The signed distance function `d` is smooth on the collar `U`. -/
theorem contDiffOn_dist (h : IsEikonalCollar Ω₀ U d a b) : ContDiffOn ℝ ∞ d U :=
  h.2.2.2.2.2.2.2.1

/-- The signed distance function `d` satisfies the eikonal equation `‖gradient d x‖ = 1` on `U`. -/
theorem norm_gradient_eq_one (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    ‖gradient d x‖ = 1 :=
  h.2.2.2.2.2.2.2.2.1 x hx

/-- The signed distance function `d` maps `U` into `(a, b)`. -/
theorem mapsTo_Ioo (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    d x ∈ Set.Ioo a b :=
  h.2.2.2.2.2.2.2.2.2.1 x hx

/-- On the collar `U`, membership in `Ω₀` is characterized by `d x < 0`. -/
theorem inter_eq_lt_zero (h : IsEikonalCollar Ω₀ U d a b) :
    Ω₀ ∩ U = {x ∈ U | d x < 0} :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Properness of `d` on `U`: preimages of compact subsets of `(a, b)` are compact in `E`. -/
theorem isCompact_preimage (h : IsEikonalCollar Ω₀ U d a b) {K : Set ℝ}
    (hK : IsCompact K) (hKab : K ⊆ Set.Ioo a b) :
    IsCompact (U ∩ d ⁻¹' K) :=
  h.2.2.2.2.2.2.2.2.2.2.2 K hK hKab

/-- The inner domain `Ω₀` bundled as an `Opens E`. -/
@[expose] def domainOpen (h : IsEikonalCollar Ω₀ U d a b) : Opens E :=
  ⟨Ω₀, h.isOpen_domain⟩

/-- The collar `U` bundled as an `Opens E`. -/
@[expose] def collarOpen (h : IsEikonalCollar Ω₀ U d a b) : Opens E :=
  ⟨U, h.isOpen_collar⟩

@[simp]
theorem coe_domainOpen (h : IsEikonalCollar Ω₀ U d a b) : (h.domainOpen : Set E) = Ω₀ := rfl

@[simp]
theorem coe_collarOpen (h : IsEikonalCollar Ω₀ U d a b) : (h.collarOpen : Set E) = U := rfl

/-- The signed distance function `d` is `C^∞` at every point of the collar `U`. -/
theorem contDiffAt_dist (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ d x :=
  h.contDiffOn_dist.contDiffAt (h.isOpen_collar.mem_nhds hx)

/-- The signed distance function `d` is differentiable at every point of `U`. -/
theorem differentiableAt (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ d x :=
  (h.contDiffAt_dist hx).differentiableAt (by simp)

/-- The Fréchet derivative of `d` is nonzero at every point of `U`. -/
theorem fderiv_ne_zero (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    fderiv ℝ d x ≠ 0 := by
  intro h0
  have h1 := h.norm_gradient_eq_one hx
  rw [TauCeti.norm_gradient_eq_norm_fderiv, h0, norm_zero] at h1
  exact zero_ne_one h1

/-- The Fréchet derivative of `d` is surjective onto `ℝ` at every point of `U`. -/
theorem surjective_fderiv (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    Function.Surjective (fderiv ℝ d x) :=
  surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ)
    (f := (fderiv ℝ d x).toLinearMap)
    ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2
      (h.fderiv_ne_zero hx))

/-- The coarea Jacobian `(fderiv ℝ d x).adjoint.normDet` equals `1` at every point of `U`. -/
theorem normDet_adjoint_fderiv (h : IsEikonalCollar Ω₀ U d a b) {x : E} (hx : x ∈ U) :
    (fderiv ℝ d x).adjoint.normDet = 1 := by
  rw [ContinuousLinearMap.normDet_adjoint_eq_norm, ← TauCeti.norm_gradient_eq_norm_fderiv]
  exact h.norm_gradient_eq_one hx

/-- Every point of `frontier Ω₀` satisfies `d x = 0`. -/
theorem dist_eq_zero_of_mem_frontier (h : IsEikonalCollar Ω₀ U d a b) {x : E}
    (hx : x ∈ frontier Ω₀) : d x = 0 := by
  have hxU : x ∈ U := h.frontier_subset_collar hx
  have hnot : x ∉ Ω₀ := by
    have := hx.2
    rwa [h.isOpen_domain.interior_eq] at this
  have hge : 0 ≤ d x := by
    by_contra hlt
    push Not at hlt
    have hmem : x ∈ Ω₀ ∩ U := h.inter_eq_lt_zero.symm ▸ ⟨hxU, hlt⟩
    exact hnot hmem.1
  have hle : d x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hcont : ContinuousAt d x := (h.differentiableAt hxU).continuousAt
    have hnhds : U ∩ {y | 0 < d y} ∈ 𝓝 x :=
      Filter.inter_mem (h.isOpen_collar.mem_nhds hxU) (hcont.preimage_mem_nhds (Ioi_mem_nhds hpos))
    obtain ⟨y, ⟨hyU, hyd⟩, hyΩ⟩ := mem_closure_iff_nhds.1 hx.1 _ hnhds
    have hmem : y ∈ Ω₀ ∩ U := ⟨hyΩ, hyU⟩
    rw [h.inter_eq_lt_zero] at hmem
    have hypos : 0 < d y := hyd
    linarith [hmem.2, hypos]
  exact le_antisymm hle hge

/-! ### Signed coarea disintegration on an eikonal collar -/

section MeasureTheory

variable [MeasurableSpace E] [BorelSpace E]

/-- **Signed coarea disintegration on an eikonal collar.** For any measurable function `φ : E → ℝ`
integrable on `U`, `φ` is integrable on almost every level hypersurface `U ∩ d ⁻¹' {y}` with
respect to normalized `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure, the fiber
integral is integrable on `(a, b)`, and `∫ x in U, φ x` equals its integral over `(a, b)`. -/
theorem coarea_disintegration (h : IsEikonalCollar Ω₀ U d a b) {φ : E → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : IntegrableOn φ U volume) :
    (∀ᵐ y ∂volume, IntegrableOn φ (U ∩ d ⁻¹' {y}) μHE[Module.finrank ℝ E - 1]) ∧
    IntegrableOn (fun y ↦ ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[Module.finrank ℝ E - 1])
      (Set.Ioo a b) volume ∧
    ∫ x in U, φ x =
      ∫ y in Set.Ioo a b, ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[Module.finrank ℝ E - 1] := by
  have hU_meas : NullMeasurableSet U volume := h.isOpen_collar.measurableSet.nullMeasurableSet
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ d x := fun _ hx ↦ h.differentiableAt hx
  have hsurj : ∀ x ∈ U, Function.Surjective (fderiv ℝ d x) := fun _ hx ↦ h.surjective_fderiv hx
  let gPos : E → ℝ≥0 := fun x ↦ Real.toNNReal (φ x)
  let gNeg : E → ℝ≥0 := fun x ↦ Real.toNNReal (-φ x)
  have hgPos_meas : Measurable gPos := hφ_meas.real_toNNReal
  have hgNeg_meas : Measurable gNeg := hφ_meas.neg.real_toNNReal
  have hgPos_int : IntegrableOn (fun x ↦ (gPos x : ℝ)) U volume := by
    refine hφ_int.norm.mono' hgPos_meas.coe_nnreal_real.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (gPos x).coe_nonneg, Real.norm_eq_abs, Real.coe_toNNReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgNeg_int : IntegrableOn (fun x ↦ (gNeg x : ℝ)) U volume := by
    refine hφ_int.norm.mono' hgNeg_meas.coe_nnreal_real.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (gNeg x).coe_nonneg, Real.norm_eq_abs, Real.coe_toNNReal']
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hJ_pos :
      IntegrableOn (fun x ↦ (fderiv ℝ d x).adjoint.normDet * (gPos x : ℝ)) U volume := by
    refine hgPos_int.congr_fun (fun x hx ↦ ?_) h.isOpen_collar.measurableSet
    rw [h.normDet_adjoint_fderiv hx, one_mul]
  have hJ_neg :
      IntegrableOn (fun x ↦ (fderiv ℝ d x).adjoint.normDet * (gNeg x : ℝ)) U volume := by
    refine hgNeg_int.congr_fun (fun x hx ↦ ?_) h.isOpen_collar.measurableSet
    rw [h.normDet_adjoint_fderiv hx, one_mul]
  have hfib_pos :=
    ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul hU_meas hdiff hsurj
      hgPos_meas hJ_pos
  have hfib_neg :=
    ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul hU_meas hdiff hsurj
      hgNeg_meas hJ_neg
  have hout_pos :=
    integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul hU_meas hdiff hsurj
      hgPos_meas hJ_pos
  have hout_neg :=
    integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul hU_meas hdiff hsurj
      hgNeg_meas hJ_neg
  have heq_pos :=
    integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber hU_meas hdiff hsurj
      hgPos_meas hJ_pos
  have heq_neg :=
    integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber hU_meas hdiff hsurj
      hgNeg_meas hJ_neg
  rw [Module.finrank_self] at hfib_pos hfib_neg hout_pos hout_neg heq_pos heq_neg
  have hsplit : ∀ x, φ x = (gPos x : ℝ) - (gNeg x : ℝ) := fun x ↦ by
    dsimp only [gPos, gNeg]
    rcases le_total 0 (φ x) with h0 | h0
    · rw [Real.coe_toNNReal _ h0, Real.toNNReal_of_nonpos (by linarith), NNReal.coe_zero, sub_zero]
    · rw [Real.toNNReal_of_nonpos h0, NNReal.coe_zero, Real.coe_toNNReal _ (by linarith),
        zero_sub, neg_neg]
  have hfib : ∀ᵐ y ∂volume, IntegrableOn φ (U ∩ d ⁻¹' {y}) μHE[Module.finrank ℝ E - 1] := by
    filter_upwards [hfib_pos, hfib_neg] with y hyP hyN
    have hfun : φ = fun x ↦ (gPos x : ℝ) - (gNeg x : ℝ) := funext hsplit
    rw [hfun]
    exact hyP.sub hyN
  have hfiber_sub :
      (fun y ↦ ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[Module.finrank ℝ E - 1]) =ᵐ[volume]
      (fun y ↦ (∫ x in U ∩ d ⁻¹' {y}, (gPos x : ℝ) ∂μHE[Module.finrank ℝ E - 1]) -
        ∫ x in U ∩ d ⁻¹' {y}, (gNeg x : ℝ) ∂μHE[Module.finrank ℝ E - 1]) := by
    filter_upwards [hfib_pos, hfib_neg] with y hyP hyN
    have hfun : φ = fun x ↦ (gPos x : ℝ) - (gNeg x : ℝ) := funext hsplit
    rw [hfun, integral_sub hyP hyN]
  have hout_all :
      Integrable (fun y ↦ ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[Module.finrank ℝ E - 1]) volume :=
    (hout_pos.sub hout_neg).congr hfiber_sub.symm
  have hzero_outside : ∀ y ∉ Set.Ioo a b,
      ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[Module.finrank ℝ E - 1] = 0 := by
    intro y hy
    have hempty : U ∩ d ⁻¹' {y} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hxU hdx
      exact hy (hdx ▸ h.mapsTo_Ioo hxU)
    rw [hempty, setIntegral_empty]
  have hlhs_pos :
      ∫ x in U, (fderiv ℝ d x).adjoint.normDet * (gPos x : ℝ) = ∫ x in U, (gPos x : ℝ) :=
    setIntegral_congr_fun h.isOpen_collar.measurableSet fun x hx ↦ by
      rw [h.normDet_adjoint_fderiv hx, one_mul]
  have hlhs_neg :
      ∫ x in U, (fderiv ℝ d x).adjoint.normDet * (gNeg x : ℝ) = ∫ x in U, (gNeg x : ℝ) :=
    setIntegral_congr_fun h.isOpen_collar.measurableSet fun x hx ↦ by
      rw [h.normDet_adjoint_fderiv hx, one_mul]
  refine ⟨hfib, hout_all.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_outside,
    integral_congr_ae hfiber_sub, integral_sub hout_pos hout_neg, ← heq_pos, ← heq_neg,
    hlhs_pos, hlhs_neg, ← integral_sub hgPos_int hgNeg_int]
  refine setIntegral_congr_fun h.isOpen_collar.measurableSet fun x _ ↦ hsplit x

/-- Standalone signed coarea integral identity on an eikonal collar. -/
theorem setIntegral_eq_integral_fiber (h : IsEikonalCollar Ω₀ U d a b) {φ : E → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : IntegrableOn φ U volume) :
    ∫ x in U, φ x =
      ∫ y in Set.Ioo a b, ∫ x in U ∩ d ⁻¹' {y}, φ x ∂μHE[Module.finrank ℝ E - 1] :=
  (h.coarea_disintegration hφ_meas hφ_int).2.2

end MeasureTheory

end IsEikonalCollar

end EikonalCollar

/-! ### Radial test-function lifting and coarea divergence identity -/

section RadialLiftFun

variable {E : Type*} {U : Set E} {d : E → ℝ}

/-- Underlying scalar function obtained by pulling back `θ : ℝ → ℝ` along `d` on `U` and extending
by `0` outside `U`. -/
@[expose] def eikonalRadialTestFun (U : Set E) (d : E → ℝ) (θ : ℝ → ℝ) (x : E) : ℝ :=
  U.indicator (fun y ↦ θ (d y)) x

/-- Definitional unfolding of `eikonalRadialTestFun`. -/
theorem eikonalRadialTestFun_def (U : Set E) (d : E → ℝ) (θ : ℝ → ℝ) (x : E) :
    eikonalRadialTestFun U d θ x = U.indicator (fun y ↦ θ (d y)) x :=
  rfl

@[simp]
theorem eikonalRadialTestFun_of_mem {x : E} (hx : x ∈ U) (θ : ℝ → ℝ) :
    eikonalRadialTestFun U d θ x = θ (d x) :=
  Set.indicator_of_mem hx _

@[simp]
theorem eikonalRadialTestFun_of_notMem {x : E} (hx : x ∉ U) (θ : ℝ → ℝ) :
    eikonalRadialTestFun U d θ x = 0 :=
  Set.indicator_of_notMem hx _

end RadialLiftFun

section RadialLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω₀ U : Set E} {d : E → ℝ} {a b : ℝ}

/-- Radial test-function lift `𝓓((a, b), ℝ) → 𝓓(U, ℝ)` along the eikonal signed distance `d`. -/
@[expose] def eikonalRadialTest (h : IsEikonalCollar Ω₀ U d a b)
    (θ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) : 𝓓(h.collarOpen, ℝ) where
  toFun := eikonalRadialTestFun U d θ
  contDiff' := by
    have hK_comp : IsCompact (U ∩ d ⁻¹' tsupport (θ : ℝ → ℝ)) :=
      h.isCompact_preimage θ.hasCompactSupport θ.tsupport_subset
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hev : eikonalRadialTestFun U d θ =ᶠ[𝓝 x] fun y ↦ (θ : ℝ → ℝ) (d y) := by
        filter_upwards [h.isOpen_collar.mem_nhds hx] with y hy
        exact eikonalRadialTestFun_of_mem hy _
      exact (θ.contDiff.contDiffAt.comp x (h.contDiffAt_dist hx)).congr_of_eventuallyEq hev
    · have hxK : x ∉ U ∩ d ⁻¹' tsupport (θ : ℝ → ℝ) := fun hmem ↦ hx hmem.1
      have hopen : IsOpen (U ∩ d ⁻¹' tsupport (θ : ℝ → ℝ))ᶜ := hK_comp.isClosed.isOpen_compl
      have hev : eikonalRadialTestFun U d θ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hxK] with y hy
        by_cases hyU : y ∈ U
        · rw [eikonalRadialTestFun_of_mem hyU]
          exact image_eq_zero_of_notMem_tsupport fun hsupp ↦ hy ⟨hyU, hsupp⟩
        · exact eikonalRadialTestFun_of_notMem hyU _
      exact contDiffAt_const.congr_of_eventuallyEq hev
  hasCompactSupport' := by
    have hK_comp : IsCompact (U ∩ d ⁻¹' tsupport (θ : ℝ → ℝ)) :=
      h.isCompact_preimage θ.hasCompactSupport θ.tsupport_subset
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_cases hxU : x ∈ U
    · refine ⟨hxU, subset_tsupport _ ?_⟩
      rw [Function.mem_support]
      rwa [eikonalRadialTestFun_of_mem hxU] at hx
    · exact (hx (eikonalRadialTestFun_of_notMem hxU _)).elim
  tsupport_subset' := by
    have hK_comp : IsCompact (U ∩ d ⁻¹' tsupport (θ : ℝ → ℝ)) :=
      h.isCompact_preimage θ.hasCompactSupport θ.tsupport_subset
    refine closure_minimal ?_ hK_comp.isClosed |>.trans inter_subset_left
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxU : x ∈ U
    · refine ⟨hxU, subset_tsupport _ ?_⟩
      rw [Function.mem_support]
      rwa [eikonalRadialTestFun_of_mem hxU] at hx
    · exact (hx (eikonalRadialTestFun_of_notMem hxU _)).elim

/-- Evaluation of `eikonalRadialTest` inside the collar `U`. -/
@[simp]
theorem eikonalRadialTest_apply_of_mem (h : IsEikonalCollar Ω₀ U d a b)
    (θ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) {x : E} (hx : x ∈ U) :
    (eikonalRadialTest h θ : E → ℝ) x = (θ : ℝ → ℝ) (d x) :=
  eikonalRadialTestFun_of_mem hx θ

/-- Evaluation of `eikonalRadialTest` outside the collar `U`. -/
@[simp]
theorem eikonalRadialTest_apply_of_notMem (h : IsEikonalCollar Ω₀ U d a b)
    (θ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) {x : E} (hx : x ∉ U) :
    (eikonalRadialTest h θ : E → ℝ) x = 0 :=
  eikonalRadialTestFun_of_notMem (d := d) hx θ

/-- Chain rule for the gradient of a radial test-function lift on the collar `U`. -/
theorem gradient_eikonalRadialTest_of_mem (h : IsEikonalCollar Ω₀ U d a b)
    (θ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) {x : E} (hx : x ∈ U) :
    gradient (eikonalRadialTest h θ : E → ℝ) x = deriv (θ : ℝ → ℝ) (d x) • gradient d x := by
  have hev : (eikonalRadialTest h θ : E → ℝ) =ᶠ[𝓝 x] (θ : ℝ → ℝ) ∘ d := by
    filter_upwards [h.isOpen_collar.mem_nhds hx] with y hy
    exact eikonalRadialTest_apply_of_mem h θ hy
  rw [hev.gradient_eq]
  have hθ : HasDerivAt (θ : ℝ → ℝ) (deriv (θ : ℝ → ℝ) (d x)) (d x) :=
    (θ.contDiff.differentiable (by simp) (d x)).hasDerivAt
  exact (hθ.comp_hasGradientAt (h.differentiableAt hx).hasGradientAt).gradient

section MeasureTheory

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_collar_fiber (h : IsEikonalCollar Ω₀ U d a b) (y : ℝ) :
    MeasurableSet (U ∩ d ⁻¹' {y}) := by
  by_cases hy : y ∈ Set.Ioo a b
  · exact (h.isCompact_preimage isCompact_singleton
      (singleton_subset_iff.2 hy)).isClosed.measurableSet
  · have hempty : U ∩ d ⁻¹' {y} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hxU hdx
      exact hy (hdx ▸ h.mapsTo_Ioo hxU)
    rw [hempty]
    exact MeasurableSet.empty

/-- **Radial divergence coarea formula on an eikonal collar.** Pairing an integrable measurable
vector field `g` on `U` against the gradient of a lifted test function `eikonalRadialTest h θ`
disintegrates into the 1D pairing of the level-set flux function with `θ'`. -/
theorem IsEikonalCollar.integral_inner_gradient_eikonalRadialTest (h : IsEikonalCollar Ω₀ U d a b)
    {g : E → E} (hg_meas : Measurable g) (hg_int : IntegrableOn g U volume)
    (θ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∫ x in U, ⟪g x, gradient (eikonalRadialTest h θ : E → ℝ) x⟫ =
      ∫ y in Set.Ioo a b,
        (∫ x in U ∩ d ⁻¹' {y}, ⟪g x, gradient d x⟫ ∂μHE[Module.finrank ℝ E - 1]) *
          deriv (θ : ℝ → ℝ) y := by
  let ψ : E → ℝ := (eikonalRadialTest h θ : E → ℝ)
  have hφ_meas : Measurable fun x ↦ ⟪g x, gradient ψ x⟫ :=
    hg_meas.inner (TauCeti.measurable_gradient ψ)
  obtain ⟨M, hM⟩ :=
    (eikonalRadialTest h θ).contDiff.continuous_gradient (by simp)
      |>.bounded_above_of_compact_support (eikonalRadialTest h θ).hasCompactSupport.gradient
  have hφ_int : IntegrableOn (fun x ↦ ⟪g x, gradient ψ x⟫) U volume := by
    refine (hg_int.norm.const_mul M).mono' hφ_meas.aestronglyMeasurable ?_
    filter_upwards with x
    calc ‖⟪g x, gradient ψ x⟫‖
        ≤ ‖g x‖ * ‖gradient ψ x‖ := norm_inner_le_norm _ _
      _ ≤ ‖g x‖ * M := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
      _ = M * ‖g x‖ := mul_comm _ _
  rw [h.setIntegral_eq_integral_fiber hφ_meas hφ_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  have hfib_eq :
      ∫ x in U ∩ d ⁻¹' {y}, ⟪g x, gradient ψ x⟫ ∂μHE[Module.finrank ℝ E - 1] =
      ∫ x in U ∩ d ⁻¹' {y}, deriv (θ : ℝ → ℝ) y * ⟪g x, gradient d x⟫
        ∂μHE[Module.finrank ℝ E - 1] := by
    refine setIntegral_congr_fun (measurableSet_collar_fiber h y) fun x hx ↦ ?_
    have hdx : d x = y := hx.2
    rw [gradient_eikonalRadialTest_of_mem h θ hx.1, hdx, real_inner_smul_right]
  rw [hfib_eq, integral_const_mul, mul_comm]

/-- **Radial `L¹` norm bound on an eikonal collar.** If almost every level set `U ∩ d ⁻¹' {y}`
for `y ∈ (a, b)` has `(n - 1)`-dimensional Euclidean Hausdorff measure at most `A_max`, then
`∫ x in U, |(eikonalRadialTest h θ) x| ≤ A_max * ∫ y in Ioo a b, |θ y|`. -/
theorem IsEikonalCollar.integral_abs_eikonalRadialTest_le (h : IsEikonalCollar Ω₀ U d a b)
    {A_max : ℝ} (hA : 0 ≤ A_max)
    (harea : ∀ᵐ y ∂volume.restrict (Set.Ioo a b),
      μHE[Module.finrank ℝ E - 1] (U ∩ d ⁻¹' {y}) ≤ ENNReal.ofReal A_max)
    (θ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∫ x in U, |(eikonalRadialTest h θ : E → ℝ) x| ≤
      A_max * ∫ y in Set.Ioo a b, |(θ : ℝ → ℝ) y| := by
  let ψ : E → ℝ := (eikonalRadialTest h θ : E → ℝ)
  have hψ_cont : Continuous fun x ↦ |ψ x| := (eikonalRadialTest h θ).continuous.abs
  have hψ_int : IntegrableOn (fun x ↦ |ψ x|) U volume :=
    (hψ_cont.integrable_of_hasCompactSupport
      ((eikonalRadialTest h θ).hasCompactSupport.comp_left abs_zero)).integrableOn
  have hco := h.coarea_disintegration hψ_cont.measurable hψ_int
  rw [hco.2.2]
  have hθ_int : IntegrableOn (fun y ↦ A_max * |(θ : ℝ → ℝ) y|) (Set.Ioo a b) volume :=
    ((θ.continuous.abs.integrable_of_hasCompactSupport
      (θ.hasCompactSupport.comp_left abs_zero)).const_mul A_max).integrableOn
  rw [← integral_const_mul]
  refine integral_mono_ae hco.2.1 hθ_int ?_
  filter_upwards [harea, ae_restrict_mem measurableSet_Ioo] with y hy _
  have hfib :
      ∫ x in U ∩ d ⁻¹' {y}, |ψ x| ∂μHE[Module.finrank ℝ E - 1] =
        μHE[Module.finrank ℝ E - 1].real (U ∩ d ⁻¹' {y}) * |(θ : ℝ → ℝ) y| := by
    have hcongr :
        ∫ x in U ∩ d ⁻¹' {y}, |ψ x| ∂μHE[Module.finrank ℝ E - 1] =
          ∫ _ in U ∩ d ⁻¹' {y}, |(θ : ℝ → ℝ) y| ∂μHE[Module.finrank ℝ E - 1] := by
      refine setIntegral_congr_fun (measurableSet_collar_fiber h y) fun x hx ↦ ?_
      have hdx : d x = y := hx.2
      dsimp only [ψ]
      rw [eikonalRadialTest_apply_of_mem h θ hx.1, hdx]
    rw [hcongr, setIntegral_const, smul_eq_mul]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Measure.real, ← ENNReal.toReal_ofReal hA]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hy

end MeasureTheory

end RadialLift

/-! ### Inner-domain smooth collar cutoff and `η → 0⁺` trace limits -/

section InnerCutoffFun

variable {E : Type*} {Ω₀ U : Set E} {d : E → ℝ}

/-- Underlying scalar function of the inner-domain smooth collar cutoff transitioning from `1` on
`d ≤ -η` down to `0` on `d ≥ -η / 2`. -/
@[expose] def eikonalInnerCutoffFun (Ω₀ U : Set E) (d : E → ℝ) (η : ℝ) (x : E) : ℝ :=
  Ω₀.indicator (fun y ↦ 1 - U.indicator (fun z ↦ Real.smoothTransition ((d z + η) / (η / 2))) y) x

/-- Definitional unfolding of `eikonalInnerCutoffFun`. -/
theorem eikonalInnerCutoffFun_def (Ω₀ U : Set E) (d : E → ℝ) (η : ℝ) (x : E) :
    eikonalInnerCutoffFun Ω₀ U d η x =
      Ω₀.indicator
        (fun y ↦ 1 - U.indicator (fun z ↦ Real.smoothTransition ((d z + η) / (η / 2))) y) x :=
  rfl

@[simp]
theorem eikonalInnerCutoffFun_of_notMem_domain {η : ℝ} {x : E} (hx : x ∉ Ω₀) :
    eikonalInnerCutoffFun Ω₀ U d η x = 0 :=
  Set.indicator_of_notMem hx _

@[simp]
theorem eikonalInnerCutoffFun_of_mem_sdiff {η : ℝ} {x : E} (hxΩ : x ∈ Ω₀) (hxU : x ∉ U) :
    eikonalInnerCutoffFun Ω₀ U d η x = 1 := by
  rw [eikonalInnerCutoffFun_def, Set.indicator_of_mem hxΩ, Set.indicator_of_notMem hxU, sub_zero]

@[simp]
theorem eikonalInnerCutoffFun_of_mem_inter {η : ℝ} {x : E} (hxΩ : x ∈ Ω₀) (hxU : x ∈ U) :
    eikonalInnerCutoffFun Ω₀ U d η x = 1 - Real.smoothTransition ((d x + η) / (η / 2)) := by
  rw [eikonalInnerCutoffFun_def, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxU]

/-- The inner collar cutoff takes nonnegative values everywhere. -/
theorem eikonalInnerCutoffFun_nonneg (Ω₀ U : Set E) (d : E → ℝ) (η : ℝ) (x : E) :
    0 ≤ eikonalInnerCutoffFun Ω₀ U d η x := by
  by_cases hxΩ : x ∈ Ω₀
  · by_cases hxU : x ∈ U
    · rw [eikonalInnerCutoffFun_of_mem_inter hxΩ hxU]
      exact sub_nonneg.2 (Real.smoothTransition.le_one _)
    · rw [eikonalInnerCutoffFun_of_mem_sdiff hxΩ hxU]
      exact zero_le_one
  · rw [eikonalInnerCutoffFun_of_notMem_domain hxΩ]

/-- The inner collar cutoff is bounded above by `1` everywhere. -/
theorem eikonalInnerCutoffFun_le_one (Ω₀ U : Set E) (d : E → ℝ) (η : ℝ) (x : E) :
    eikonalInnerCutoffFun Ω₀ U d η x ≤ 1 := by
  by_cases hxΩ : x ∈ Ω₀
  · by_cases hxU : x ∈ U
    · rw [eikonalInnerCutoffFun_of_mem_inter hxΩ hxU]
      linarith [Real.smoothTransition.nonneg ((d x + η) / (η / 2))]
    · rw [eikonalInnerCutoffFun_of_mem_sdiff hxΩ hxU]
  · rw [eikonalInnerCutoffFun_of_notMem_domain hxΩ]
    exact zero_le_one

end InnerCutoffFun

section InnerCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω₀ U : Set E} {d : E → ℝ} {a b : ℝ}

/-- On the entire collar `U`, `eikonalInnerCutoffFun` agrees with the smooth profile
`x ↦ 1 - smoothTransition ((d x + η) / (η / 2))` whenever `η > 0`. -/
theorem IsEikonalCollar.eikonalInnerCutoffFun_eq_on_collar (h : IsEikonalCollar Ω₀ U d a b)
    {η : ℝ} (hη : 0 < η) {x : E} (hx : x ∈ U) :
    eikonalInnerCutoffFun Ω₀ U d η x = 1 - Real.smoothTransition ((d x + η) / (η / 2)) := by
  by_cases hxΩ : x ∈ Ω₀
  · exact eikonalInnerCutoffFun_of_mem_inter hxΩ hx
  · rw [eikonalInnerCutoffFun_of_notMem_domain hxΩ]
    have hge : 0 ≤ d x := by
      by_contra hlt
      push Not at hlt
      have hmem : x ∈ {y ∈ U | d y < 0} := ⟨hx, hlt⟩
      rw [← h.inter_eq_lt_zero] at hmem
      exact hxΩ hmem.1
    have harg : 1 ≤ (d x + η) / (η / 2) := by
      rw [one_le_div (half_pos hη)]
      linarith
    rw [Real.smoothTransition.one_of_one_le harg, sub_self]

private lemma isCompact_innerCutoffSupport (h : IsEikonalCollar Ω₀ U d a b)
    {η : ℝ} (hη0 : 0 < η) :
    IsCompact {x ∈ Ω₀ | x ∈ U → d x ≤ -(η / 2)} ∧
      {x ∈ Ω₀ | x ∈ U → d x ≤ -(η / 2)} ⊆ Ω₀ := by
  let S : Set E := {x ∈ Ω₀ | x ∈ U → d x ≤ -(η / 2)}
  have hSsub : S ⊆ Ω₀ := fun _ hx ↦ hx.1
  have hcompl_eq : Sᶜ = (closure Ω₀)ᶜ ∪ {x ∈ U | -(η / 2) < d x} := by
    ext x
    simp only [mem_compl_iff, S, Set.mem_ofPred_eq, not_and, not_forall, not_le, mem_union]
    constructor
    · intro hx
      by_cases hxcl : x ∈ closure Ω₀
      · right
        by_cases hxΩ : x ∈ Ω₀
        · obtain ⟨hxU, hxd⟩ := hx hxΩ
          exact ⟨hxU, hxd⟩
        · have hxf : x ∈ frontier Ω₀ :=
            ⟨hxcl, by rwa [h.isOpen_domain.interior_eq]⟩
          exact ⟨h.frontier_subset_collar hxf,
            by rw [h.dist_eq_zero_of_mem_frontier hxf]; linarith⟩
      · exact Or.inl hxcl
    · rintro (hxcl | ⟨hxU, hxd⟩) hxΩ
      · exact (hxcl (subset_closure hxΩ)).elim
      · exact ⟨hxU, hxd⟩
  have hopen_sub : IsOpen {x ∈ U | -(η / 2) < d x} := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxd⟩
    have hcont : ContinuousAt d x := (h.differentiableAt hxU).continuousAt
    exact Filter.inter_mem (h.isOpen_collar.mem_nhds hxU)
      (hcont.preimage_mem_nhds (Ioi_mem_nhds hxd))
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, hcompl_eq]
    exact isClosed_closure.isOpen_compl.union hopen_sub
  have hS_comp : IsCompact S :=
    h.isBounded_domain.isCompact_closure.of_isClosed_subset hS_closed (hSsub.trans subset_closure)
  exact ⟨hS_comp, hSsub⟩

private lemma eikonalInnerCutoffFun_eventuallyEq_one_of_mem_sdiff (h : IsEikonalCollar Ω₀ U d a b)
    {η : ℝ} (hη0 : 0 < η) (hηa : a < -η) {x : E} (hxΩ : x ∈ Ω₀) (hxU : x ∉ U) :
    eikonalInnerCutoffFun Ω₀ U d η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  have hK_comp : IsCompact (U ∩ d ⁻¹' Set.Icc (-η) 0) :=
    h.isCompact_preimage isCompact_Icc fun t ht ↦
      ⟨lt_of_lt_of_le hηa ht.1, lt_of_le_of_lt ht.2 h.b_pos⟩
  have hopen_inner : IsOpen (Ω₀ \ (U ∩ d ⁻¹' Set.Icc (-η) 0)) :=
    h.isOpen_domain.sdiff hK_comp.isClosed
  filter_upwards [hopen_inner.mem_nhds ⟨hxΩ, fun hmem ↦ hxU hmem.1⟩] with y hy
  by_cases hyU : y ∈ U
  · have hmem : y ∈ Ω₀ ∩ U := ⟨hy.1, hyU⟩
    rw [h.inter_eq_lt_zero] at hmem
    have hylt : d y < 0 := hmem.2
    have hyle : d y < -η := by
      by_contra hge
      push Not at hge
      exact hy.2 ⟨hyU, hge, hylt.le⟩
    rw [eikonalInnerCutoffFun_of_mem_inter hy.1 hyU,
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hη0).le),
      sub_zero]
  · exact eikonalInnerCutoffFun_of_mem_sdiff hy.1 hyU

/-- Smooth inner-domain collar cutoff `eikonalInnerCutoff h η hη0 hηa ∈ 𝓓(Ω₀, ℝ)`. -/
@[expose] def eikonalInnerCutoff (h : IsEikonalCollar Ω₀ U d a b) (η : ℝ) (hη0 : 0 < η)
    (hηa : a < -η) : 𝓓(h.domainOpen, ℝ) where
  toFun := eikonalInnerCutoffFun Ω₀ U d η
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have hev : eikonalInnerCutoffFun Ω₀ U d η =ᶠ[𝓝 x]
          fun y ↦ 1 - Real.smoothTransition ((d y + η) / (η / 2)) := by
        filter_upwards [h.isOpen_collar.mem_nhds hxU] with y hy
        exact h.eikonalInnerCutoffFun_eq_on_collar hη0 hy
      have hsmooth : ContDiffAt ℝ ∞
          (fun y ↦ 1 - Real.smoothTransition ((d y + η) / (η / 2))) x :=
        contDiffAt_const.sub
          (Real.smoothTransition.contDiff.contDiffAt.comp x
            (((h.contDiffAt_dist hxU).add contDiffAt_const).div_const (η / 2)))
      exact hsmooth.congr_of_eventuallyEq hev
    · by_cases hxΩ : x ∈ Ω₀
      · exact contDiffAt_const.congr_of_eventuallyEq
          (eikonalInnerCutoffFun_eventuallyEq_one_of_mem_sdiff h hη0 hηa hxΩ hxU)
      · have hxcl : x ∉ closure Ω₀ := fun hcl ↦
          hxU (h.frontier_subset_collar ⟨hcl, by rwa [h.isOpen_domain.interior_eq]⟩)
        have hev : eikonalInnerCutoffFun Ω₀ U d η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
          exact eikonalInnerCutoffFun_of_notMem_domain fun hyΩ ↦ hy (subset_closure hyΩ)
        exact contDiffAt_const.congr_of_eventuallyEq hev
  hasCompactSupport' := by
    obtain ⟨hS_comp, _⟩ := isCompact_innerCutoffSupport h hη0
    refine HasCompactSupport.of_support_subset_isCompact hS_comp fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_cases hxΩ : x ∈ Ω₀
    · refine ⟨hxΩ, fun hxU ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have harg : 1 ≤ (d x + η) / (η / 2) := by
        rw [one_le_div (half_pos hη0)]
        linarith
      apply hx
      rw [eikonalInnerCutoffFun_of_mem_inter hxΩ hxU,
        Real.smoothTransition.one_of_one_le harg, sub_self]
    · exact (hx (eikonalInnerCutoffFun_of_notMem_domain hxΩ)).elim
  tsupport_subset' := by
    obtain ⟨hS_comp, hSsub⟩ := isCompact_innerCutoffSupport h hη0
    refine (closure_minimal ?_ hS_comp.isClosed).trans hSsub
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxΩ : x ∈ Ω₀
    · refine ⟨hxΩ, fun hxU ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have harg : 1 ≤ (d x + η) / (η / 2) := by
        rw [one_le_div (half_pos hη0)]
        linarith
      apply hx
      rw [eikonalInnerCutoffFun_of_mem_inter hxΩ hxU,
        Real.smoothTransition.one_of_one_le harg, sub_self]
    · exact (hx (eikonalInnerCutoffFun_of_notMem_domain hxΩ)).elim

@[simp]
theorem coe_eikonalInnerCutoff (h : IsEikonalCollar Ω₀ U d a b) (η : ℝ) (hη0 : 0 < η)
    (hηa : a < -η) :
    (eikonalInnerCutoff h η hη0 hηa : E → ℝ) = eikonalInnerCutoffFun Ω₀ U d η :=
  rfl

/-- The bundled inner collar cutoff takes nonnegative values everywhere. -/
theorem eikonalInnerCutoff_nonneg (h : IsEikonalCollar Ω₀ U d a b) (η : ℝ) (hη0 : 0 < η)
    (hηa : a < -η) (x : E) :
    0 ≤ (eikonalInnerCutoff h η hη0 hηa : E → ℝ) x :=
  eikonalInnerCutoffFun_nonneg Ω₀ U d η x

/-- The bundled inner collar cutoff is bounded above by `1` everywhere. -/
theorem eikonalInnerCutoff_le_one (h : IsEikonalCollar Ω₀ U d a b) (η : ℝ) (hη0 : 0 < η)
    (hηa : a < -η) (x : E) :
    (eikonalInnerCutoff h η hη0 hηa : E → ℝ) x ≤ 1 :=
  eikonalInnerCutoffFun_le_one Ω₀ U d η x

/-- Explicit gradient formula for the inner collar cutoff on the entire space `E`: on the collar
`U`, `∇ χ_η(x) = -((2 / η) * smoothTransition' ((d x + η) / (η / 2))) • ∇ d(x)`, and outside `U`
the gradient vanishes identically. -/
theorem gradient_eikonalInnerCutoff_eq (h : IsEikonalCollar Ω₀ U d a b) {η : ℝ} (hη0 : 0 < η)
    (hηa : a < -η) (x : E) :
    gradient (eikonalInnerCutoffFun Ω₀ U d η) x =
      U.indicator
        (fun y ↦ -((2 / η) * deriv Real.smoothTransition ((d y + η) / (η / 2))) • gradient d y)
        x := by
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU]
    have hev : eikonalInnerCutoffFun Ω₀ U d η =ᶠ[𝓝 x]
        (fun t : ℝ ↦ 1 - Real.smoothTransition ((t + η) / (η / 2))) ∘ d := by
      filter_upwards [h.isOpen_collar.mem_nhds hxU] with y hy
      exact h.eikonalInnerCutoffFun_eq_on_collar hη0 hy
    rw [hev.gradient_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ (t + η) / (η / 2)) (2 / η) (d x) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t + η) / (η / 2)) (1 / (η / 2)) (d x) :=
        ((hasDerivAt_id (d x)).add_const η).div_const (η / 2)
      refine h1.congr_deriv ?_
      field_simp [hη0.ne']
    have hcomp : HasDerivAt (fun t : ℝ ↦ 1 - Real.smoothTransition ((t + η) / (η / 2)))
        (-((2 / η) * deriv Real.smoothTransition ((d x + η) / (η / 2)))) (d x) := by
      have h2 := hlin.smoothTransition.const_sub 1
      refine h2.congr_deriv ?_
      ring
    exact (hcomp.comp_hasGradientAt (h.differentiableAt hxU).hasGradientAt).gradient
  · rw [Set.indicator_of_notMem hxU]
    by_cases hxΩ : x ∈ Ω₀
    · rw [(eikonalInnerCutoffFun_eventuallyEq_one_of_mem_sdiff h hη0 hηa hxΩ hxU).gradient_eq,
        gradient_fun_const]
    · have hxcl : x ∉ closure Ω₀ := fun hcl ↦
        hxU (h.frontier_subset_collar ⟨hcl, by rwa [h.isOpen_domain.interior_eq]⟩)
      have hev : eikonalInnerCutoffFun Ω₀ U d η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
        exact eikonalInnerCutoffFun_of_notMem_domain fun hyΩ ↦ hy (subset_closure hyΩ)
      rw [hev.gradient_eq, gradient_fun_const]

section MeasureTheory

variable [MeasurableSpace E] [BorelSpace E]

/-- **Domain integral limit for inner collar cutoffs.** For every `w ∈ L¹(Ω₀)`, multiplying by the
inner collar cutoff `eikonalInnerCutoffFun Ω₀ U d η` recovers `∫ x in Ω₀, w x` as `η → 0⁺`. -/
theorem IsEikonalCollar.tendsto_integral_mul_eikonalInnerCutoff
    (h : IsEikonalCollar Ω₀ U d a b) {w : E → ℝ} (hw : IntegrableOn w Ω₀ volume) :
    Tendsto (fun η ↦ ∫ x in Ω₀, w x * eikonalInnerCutoffFun Ω₀ U d η x)
      (𝓝[>] 0) (𝓝 (∫ x in Ω₀, w x)) := by
  have hdom : ∀ᶠ η in 𝓝[>] 0,
      AEStronglyMeasurable (fun x ↦ w x * eikonalInnerCutoffFun Ω₀ U d η x)
        (volume.restrict Ω₀) := by
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 h.a_neg)] with η hη
    have hcont : Continuous (eikonalInnerCutoffFun Ω₀ U d η) :=
      (eikonalInnerCutoff h η hη.1 (by linarith [hη.2])).continuous
    exact hw.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hbound : ∀ᶠ η in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict Ω₀,
      ‖w x * eikonalInnerCutoffFun Ω₀ U d η x‖ ≤ ‖w x‖ := by
    refine Eventually.of_forall fun η ↦ Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (eikonalInnerCutoffFun_nonneg Ω₀ U d η x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (eikonalInnerCutoffFun_le_one Ω₀ U d η x)
  have hpt : ∀ᵐ x ∂volume.restrict Ω₀,
      Tendsto (fun η ↦ w x * eikonalInnerCutoffFun Ω₀ U d η x) (𝓝[>] 0) (𝓝 (w x)) := by
    filter_upwards [ae_restrict_mem h.isOpen_domain.measurableSet] with x hxΩ
    by_cases hxU : x ∈ U
    · have hmem : x ∈ Ω₀ ∩ U := ⟨hxΩ, hxU⟩
      rw [h.inter_eq_lt_zero] at hmem
      have hdx : d x < 0 := hmem.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hdx)] with η hη
      have harg : (d x + η) / (η / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hη.2]) (half_pos hη.1).le
      rw [eikonalInnerCutoffFun_of_mem_inter hxΩ hxU,
        Real.smoothTransition.zero_of_nonpos harg, sub_zero, mul_one]
    · refine tendsto_const_nhds.congr' ?_
      refine Eventually.of_forall fun η ↦ ?_
      dsimp only
      rw [eikonalInnerCutoffFun_of_mem_sdiff hxΩ hxU, mul_one]
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖) hdom hbound hw.norm hpt

private lemma integral_inner_gradient_eikonalInnerCutoff_eq
    (h : IsEikonalCollar Ω₀ U d a b) {g : E → E}
    (hg_meas : Measurable g) (hg_int : IntegrableOn g U volume) {hTilde : ℝ → ℝ}
    (hhTilde_ae : (fun y ↦ ∫ x in U ∩ d ⁻¹' {y}, ⟪g x, gradient d x⟫ ∂μHE[Module.finrank ℝ E - 1])
      =ᵐ[volume.restrict (Set.Ioo a b)] hTilde)
    {η : ℝ} (hη0 : 0 < η) (hηa : a < -η) :
    ∫ x in Ω₀, ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ =
      -(∫ y in Set.Ioo a b,
        ((2 / η) * deriv Real.smoothTransition ((y + η) / (η / 2))) * hTilde y) := by
  let w : ℝ → ℝ := fun y ↦ (2 / η) * deriv Real.smoothTransition ((y + η) / (η / 2))
  have hw_zero : ∀ y, y ∉ Set.Icc (-η) (-(η / 2)) → w y = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    dsimp only [w]
    rcases hy with hy | hy
    · rw [Real.smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith) (half_pos hη0)),
        mul_zero]
    · rw [Real.smoothTransition.deriv_of_one_lt ((one_lt_div (half_pos hη0)).2 (by linarith)),
        mul_zero]
  have hzero_sdiff : ∀ x ∈ Ω₀ \ U,
      ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ = 0 := fun x hx ↦ by
    rw [gradient_eikonalInnerCutoff_eq h hη0 hηa x, Set.indicator_of_notMem hx.2, inner_zero_right]
  have hzero_U_sdiff : ∀ x ∈ U \ Ω₀,
      ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ = 0 := fun x hx ↦ by
    rw [gradient_eikonalInnerCutoff_eq h hη0 hηa x, Set.indicator_of_mem hx.1]
    have hge : 0 ≤ d x := by
      by_contra hlt; push Not at hlt
      have hmem : x ∈ {y ∈ U | d y < 0} := ⟨hx.1, hlt⟩
      rw [← h.inter_eq_lt_zero] at hmem; exact hx.2 hmem.1
    have hw0 : w (d x) = 0 := hw_zero (d x) fun hm ↦ by linarith [hm.2]
    dsimp only [w] at hw0; rw [hw0, neg_zero, zero_smul, inner_zero_right]
  have hdom_eq_U :
      ∫ x in Ω₀, ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ =
      ∫ x in U, ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ := by
    have h1 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
      (f := fun x ↦ ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫)
      h.isOpen_domain.measurableSet.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun x hx ↦ hzero_sdiff x ⟨hx.1, fun hxU ↦ hx.2 ⟨hx.1, hxU⟩⟩)
    have h2 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
      (f := fun x ↦ ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫)
      h.isOpen_collar.measurableSet.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun x hx ↦ hzero_U_sdiff x ⟨hx.1, fun hxΩ ↦ hx.2 ⟨hx.1, hxΩ⟩⟩)
    rw [h1, h2, inter_comm]
  rw [hdom_eq_U]
  have hφ_meas : Measurable fun x ↦ ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ :=
    hg_meas.inner (TauCeti.measurable_gradient _)
  obtain ⟨M, hM⟩ :=
    (eikonalInnerCutoff h η hη0 hηa).contDiff.continuous_gradient (by simp)
      |>.bounded_above_of_compact_support
        (eikonalInnerCutoff h η hη0 hηa).hasCompactSupport.gradient
  have hφ_int :
      IntegrableOn (fun x ↦ ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫) U volume := by
    refine (hg_int.norm.const_mul M).mono' hφ_meas.aestronglyMeasurable ?_
    filter_upwards with x
    calc ‖⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫‖
        ≤ ‖g x‖ * ‖gradient (eikonalInnerCutoffFun Ω₀ U d η) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖g x‖ * M := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
      _ = M * ‖g x‖ := mul_comm _ _
  rw [h.setIntegral_eq_integral_fiber hφ_meas hφ_int, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hhTilde_ae] with y hy
  have hcongr :
      ∫ x in U ∩ d ⁻¹' {y}, ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫
        ∂μHE[Module.finrank ℝ E - 1] =
      ∫ x in U ∩ d ⁻¹' {y}, (-w y) * ⟪g x, gradient d x⟫ ∂μHE[Module.finrank ℝ E - 1] := by
    refine setIntegral_congr_fun (measurableSet_collar_fiber h y) fun x hx ↦ ?_
    rw [gradient_eikonalInnerCutoff_eq h hη0 hηa x, Set.indicator_of_mem hx.1, hx.2,
      real_inner_smul_right]
  rw [hcongr, integral_const_mul, neg_mul, hy]

/-- **Boundary flux trace limit**: if `g : E → E` is measurable and integrable on the collar `U`,
and its coarea normal-flux profile
`H(y) = ∫ x in U ∩ d ⁻¹' {y}, ⟪g x, ∇ d x⟫ dμHE[n - 1]` agrees a.e. on `(a, b)` with a function
`hTilde : ℝ → ℝ` continuous at `0`, then
`∫ x in Ω₀, ⟪g x, ∇ (eikonalInnerCutoffFun Ω₀ U d η) x⟫ → -hTilde 0` as `η → 0⁺`. -/
theorem IsEikonalCollar.tendsto_integral_inner_gradient_eikonalInnerCutoff
    (h : IsEikonalCollar Ω₀ U d a b) {g : E → E}
    (hg_meas : Measurable g) (hg_int : IntegrableOn g U volume) {hTilde : ℝ → ℝ}
    (hhTilde_cont : ContinuousAt hTilde 0)
    (hhTilde_ae : (fun y ↦ ∫ x in U ∩ d ⁻¹' {y}, ⟪g x, gradient d x⟫ ∂μHE[Module.finrank ℝ E - 1])
      =ᵐ[volume.restrict (Set.Ioo a b)] hTilde) :
    Tendsto (fun η ↦ ∫ x in Ω₀, ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫)
      (𝓝[>] 0) (𝓝 (-hTilde 0)) := by
  let w : ℝ → ℝ → ℝ := fun η y ↦ (2 / η) * deriv Real.smoothTransition ((y + η) / (η / 2))
  have hw_nonneg : ∀ {η : ℝ}, 0 < η → ∀ y, 0 ≤ w η y := fun hη y ↦
    mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hw_zero : ∀ {η : ℝ}, 0 < η → ∀ y, y ∉ Set.Icc (-η) (-(η / 2)) → w η y = 0 := by
    intro η hη y hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    dsimp only [w]
    rcases hy with hy | hy
    · rw [Real.smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith) (half_pos hη)),
        mul_zero]
    · rw [Real.smoothTransition.deriv_of_one_lt ((one_lt_div (half_pos hη)).2 (by linarith)),
        mul_zero]
  have hw_int : ∀ {η : ℝ}, 0 < η → a < -η → ∫ y in Set.Ioo a b, w η y = 1 := by
    intro η hη hηa
    have hsub : Set.Icc (-η) (-(η / 2)) ⊆ Set.Ioo a b := fun y hy ↦
      ⟨lt_of_lt_of_le hηa hy.1, lt_of_le_of_lt hy.2 (by linarith [h.b_pos])⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      hw_zero hη y fun hmem ↦ hy (hsub hmem)]
    have hform : w η = fun y ↦ (2 / η) * deriv Real.smoothTransition ((2 / η) * (y - (-η))) := by
      ext y; dsimp only [w]; congr 2; have hne : η ≠ 0 := hη.ne'; field_simp [hne]; ring
    rw [hform]
    exact Real.smoothTransition.integral_mul_deriv_mul_sub (-η) (by positivity)
  have hw_integrable : ∀ {η : ℝ}, 0 < η → IntegrableOn (w η) (Set.Ioo a b) volume := by
    intro η hη
    have hcont : Continuous (w η) :=
      continuous_const.mul
        (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
          ((continuous_id.add continuous_const).div_const _))
    exact (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun y hy ↦ by
        by_contra hnot; exact hy (hw_zero hη y hnot))).integrableOn
  have hident : ∀ᶠ η in 𝓝[>] 0,
      ∫ x in Ω₀, ⟪g x, gradient (eikonalInnerCutoffFun Ω₀ U d η) x⟫ =
        -(∫ y in Set.Ioo a b, w η y * hTilde y) := by
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 h.a_neg)] with η hη
    exact integral_inner_gradient_eikonalInnerCutoff_eq h hg_meas hg_int hhTilde_ae hη.1
      (by linarith [hη.2])
  suffices htend : Tendsto (fun η ↦ ∫ y in Set.Ioo a b, w η y * hTilde y) (𝓝[>] 0) (𝓝 (hTilde 0)) by
    exact htend.neg.congr' (hident.mono fun _ h ↦ h.symm)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.1 hhTilde_cont (ε / 2) (half_pos hε)
  have hmin : 0 < min (-a) δ := lt_min (neg_pos.2 h.a_neg) hδ
  filter_upwards [Ioo_mem_nhdsGT hmin] with η hη
  have hη0 : 0 < η := hη.1
  have hηa : a < -η := by linarith [lt_of_lt_of_le hη.2 (min_le_left _ _)]
  have hηδ : η < δ := lt_of_lt_of_le hη.2 (min_le_right _ _)
  have hhTilde_int_w : IntegrableOn (fun y ↦ w η y * hTilde y) (Set.Ioo a b) volume := by
    have hH_meas : IntegrableOn
        (fun y ↦ ∫ x in U ∩ d ⁻¹' {y}, ⟪g x, gradient d x⟫ ∂μHE[Module.finrank ℝ E - 1])
        (Set.Ioo a b) volume := by
      have hgd_meas : Measurable fun x ↦ ⟪g x, gradient d x⟫ :=
        hg_meas.inner (TauCeti.measurable_gradient d)
      have hgd_int : IntegrableOn (fun x ↦ ⟪g x, gradient d x⟫) U volume := by
        refine hg_int.norm.mono' hgd_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem h.isOpen_collar.measurableSet] with x hx
        calc ‖⟪g x, gradient d x⟫‖
            ≤ ‖g x‖ * ‖gradient d x‖ := norm_inner_le_norm _ _
          _ = ‖g x‖ := by rw [h.norm_gradient_eq_one hx, mul_one]
      exact (h.coarea_disintegration hgd_meas hgd_int).2.1
    have hhTilde_int : IntegrableOn hTilde (Set.Ioo a b) volume := hH_meas.congr hhTilde_ae
    obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    refine (hhTilde_int.norm.const_mul ((2 / η) * max L 0)).mono' ?_ ?_
    · have hw_cont : Continuous (w η) :=
        continuous_const.mul
          (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
            ((continuous_id.add continuous_const).div_const _))
      exact hw_cont.aestronglyMeasurable.mul hhTilde_int.aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul, Real.norm_of_nonneg (hw_nonneg hη0 y)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hle : deriv Real.smoothTransition ((y + η) / (η / 2)) ≤ max L 0 := by
        have := hL ((y + η) / (η / 2))
        rw [Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hdiff : (∫ y in Set.Ioo a b, w η y * hTilde y) - hTilde 0 =
      ∫ y in Set.Ioo a b, w η y * (hTilde y - hTilde 0) := by
    simp_rw [mul_sub]
    rw [integral_sub hhTilde_int_w ((hw_integrable hη0).mul_const (hTilde 0)), integral_mul_const,
      hw_int hη0 hηa, one_mul]
  have hpt_le : ∀ y ∈ Set.Ioo a b,
      ‖w η y * (hTilde y - hTilde 0)‖ ≤ w η y * (ε / 2) := by
    intro y _
    rw [norm_mul, Real.norm_of_nonneg (hw_nonneg hη0 y)]
    by_cases hy : y ∈ Set.Icc (-η) (-(η / 2))
    · refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg hη0 y)
      have hdist : dist y 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith [hy.2])]
        linarith [hy.1]
      have := hδ_cont hdist
      rw [Real.dist_eq, ← Real.norm_eq_abs] at this
      exact this.le
    · rw [hw_zero hη0 y hy, zero_mul, zero_mul]
  calc dist (∫ y in Set.Ioo a b, w η y * hTilde y) (hTilde 0)
      = ‖∫ y in Set.Ioo a b, w η y * (hTilde y - hTilde 0)‖ := by
        rw [Real.dist_eq, hdiff, Real.norm_eq_abs]
    _ ≤ ∫ y in Set.Ioo a b, w η y * (ε / 2) := by
        refine norm_integral_le_of_norm_le ((hw_integrable hη0).mul_const (ε / 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hpt_le y hy
    _ = ε / 2 := by
        rw [integral_mul_const, hw_int hη0 hηa, one_mul]
    _ < ε := half_lt_self hε

end MeasureTheory

end InnerCutoff

/-! ### Concrete Euclidean non-vacuity and sharpness witnesses -/

section Witnesses

private lemma gradient_norm_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} (hx : x ≠ 0) (R : ℝ) :
    gradient (fun y : E ↦ ‖y‖ - R) x = ‖x‖⁻¹ • x := by
  have hsq : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos
  have hnorm : HasGradientAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : E ↦ ‖y‖ ^ 2) hsqrt hsq
    have hfun : Real.sqrt ∘ (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    rw [hfun, Real.sqrt_sq (norm_nonneg x), smul_smul] at hcomp
    have hcoeff : 1 / (2 * ‖x‖) * (2 : ℝ) = ‖x‖⁻¹ := by
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp [hnx]
    rwa [hcoeff] at hcomp
  have hsub : HasGradientAt (fun y : E ↦ ‖y‖ - R) (‖x‖⁻¹ • x) x := by
    have hcomp :=
      HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ t - R) (g := fun y : E ↦ ‖y‖)
        ((hasDerivAt_id ‖x‖).sub_const R) hnorm
    simpa [Function.comp_def] using hcomp
  exact hsub.gradient

/-- **Positive non-vacuity witness:** in every Euclidean dimension `n`,
the open ball `Metric.ball 0 R` admits the annular shell `{x | R - δ < ‖x‖ ∧ ‖x‖ < R + (1 - δ)}`
with signed distance `x ↦ ‖x‖ - R` as an eikonal tubular collar for `0 < δ < min R 1`. -/
theorem isEikonalCollar_ball {n : ℕ} {R δ : ℝ}
    (hδ0 : 0 < δ) (hδR : δ < R) (hδ1 : δ < 1) :
    IsEikonalCollar (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
      {x | R - δ < ‖x‖ ∧ ‖x‖ < R + (1 - δ)} (fun x ↦ ‖x‖ - R) (-δ) (1 - δ) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | R - δ < ‖x‖ ∧ ‖x‖ < R + (1 - δ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R + (1 - δ), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.le
  have hfront : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ⊆ U := by
    intro x hx
    have hle : ‖x‖ ≤ R := by
      have := Metric.closure_ball_subset_closedBall hx.1
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hnot : ¬ ‖x‖ < R := by
      have := hx.2
      rwa [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right] at this
    have hnorm : ‖x‖ = R := le_antisymm hle (not_lt.1 hnot)
    exact ⟨by linarith, by linarith⟩
  have hne : ∀ x ∈ U, x ≠ 0 := fun x hx h0 ↦ by
    have := hx.1
    rw [h0, norm_zero] at this
    linarith
  have hsmooth : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ - R) U :=
    (contDiffOn_id.norm ℝ hne).sub contDiffOn_const
  refine isEikonalCollar_iff.2 ⟨by linarith, by linarith, Metric.isOpen_ball,
    Metric.isBounded_ball, hU_open, hU_bdd, hfront, hsmooth, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [gradient_norm_sub_const (hne x hx) R, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
      (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x hx))]
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · ext x
    simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxR, hxU⟩; exact ⟨hxU, by linarith⟩
    · rintro ⟨hxU, hlt⟩; exact ⟨by linarith, hxU⟩
  · intro K hK hKab
    have hsub : U ∩ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ - R) ⁻¹' K =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ - R) ⁻¹' K := by
      ext x
      simp only [mem_inter_iff, mem_preimage, and_iff_right_iff_imp, U]
      intro hxK
      have hIoo := hKab hxK
      exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
    rw [hsub]
    have hclosed : IsClosed ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ - R) ⁻¹' K) :=
      hK.isClosed.preimage (continuous_norm.sub continuous_const)
    have hbdd : Bornology.IsBounded ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ - R) ⁻¹' K) := by
      rw [← hsub]
      exact hU_bdd.subset inter_subset_left
    exact hbdd.isCompact_closure.of_isClosed_subset hclosed subset_closure

/-- **Negative sharpness witness:** the constant function `d = 0` never satisfies
`IsEikonalCollar` on any nonempty collar `U` (its gradient has norm `0 ≠ 1`). -/
theorem not_isEikonalCollar_const_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω₀ : Set E) {U : Set E} (hU : U.Nonempty) (a b : ℝ) :
    ¬ IsEikonalCollar Ω₀ U (fun _ ↦ (0 : ℝ)) a b := by
  intro h
  obtain ⟨x, hx⟩ := hU
  have h1 := h.norm_gradient_eq_one hx
  rw [gradient_fun_const, norm_zero] at h1
  exact zero_ne_one h1

end Witnesses

end TauCeti.Distribution
