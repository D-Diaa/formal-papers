module

public import PaperLib.Geometry.MeasureTheory.BoundaryOrientation
public import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
public import TauCeti.Analysis.Distribution.Mass.Normal
public import TauCeti.Analysis.Distribution.TestFunction.FormCurrent
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
public import TauCeti.Analysis.Distribution.TestFunction.SegmentCurrent

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Mass
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.Mass.SegmentCurrent
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density

/-!
# De Giorgi–Stokes Boundary Current Theorem and Strict Hierarchy Witnesses

Culminating the geometric measure theory chapter, this module establishes the De Giorgi–Stokes
boundary current representation for sets of locally finite perimeter across all dimensions `m ≥ 0`
and constructs explicit witnesses separating the integral, integer-multiplicity rectifiable,
rectifiable, and normal `1`-current classes on `B(0, 2) ⊆ ℝ²`:

1. **Top-degree set integration current (`Orientation.setIntegrationCurrent`)**:
   continuous linear functional on `𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)` integrating `ω x b` over
   `(Ω : Set E) ∩ s` against Lebesgue `volume` in any `o`-positively oriented orthonormal basis `b`
   when `Module.finrank ℝ E = m` and `NullMeasurableSet ((Ω : Set E) ∩ s) volume` (and `0`
   otherwise, guarding Mathlib's totalized Bochner integral), with integer-rectifiable current
   representation and exact mass `volume ((Ω : Set E) ∩ s)`.
2. **De Giorgi–Stokes boundary theorem**: for `Module.finrank ℝ E = m + 1` and
   `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume Ω s`,
   `TauCeti.reducedBoundaryOrientation o Ω s` is a
   Borel simple unit `m`-vector orientation of `∂*(s; Ω)`, `∂⟦Ω ∩ s⟧_o` equals
   `⟦∂*(s; Ω), ξ_{∂*s}, θ_{∂*s}⟧_Ω` (`θ_{∂*s} = 1` when `1 ≤ m`), `⟦Ω ∩ s⟧_o` is an integral
   `(m + 1)`-current on `Ω`, and `mass (∂⟦Ω ∩ s⟧_o) = P(s; Ω) = μHE[m] (∂*(s; Ω))`.
3. **Strict hierarchy witnesses on `Ω = B(0, 2) ⊆ ℝ²`**:
   - `Distribution.isIntegralCurrentOn_segmentCurrent_ball_fin_two`: `segmentCurrent 0 e₁` is an
     integral `1`-current on `B(0, 2)` of mass `1` and boundary mass `2`;
   - `Distribution.isRectifiableCurrentOn_half_segmentCurrent_ball_fin_two`:
     `(1 / 2) • segmentCurrent 0 e₁` is a normal rectifiable `1`-current on `B(0, 2)` that is not
     integer-multiplicity rectifiable;
   - `Distribution.isNormal_and_not_isRectifiableCurrentOn_formCurrent_dx1_ball_fin_two`:
     the constant `1`-form current `[dx₁]_{B(0, 2)}` is a normal `1`-current on `B(0, 2)` that is
     not `1`-rectifiable.

## Main declarations

- `Orientation.setIntegrationCurrent`, `Orientation.setIntegrationCurrent_apply`,
  `Orientation.setIntegrationCurrent_apply_eq_signBasis_mul`,
  `Orientation.isIntegerRectifiableCurrentOn_setIntegrationCurrent`,
  `Orientation.mass_setIntegrationCurrent`
- `TauCeti.isSimpleUnitOrientationOn_reducedBoundaryOrientation`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
  `isIntegerRectifiableCurrentOn_setIntegrationCurrent`,
  `setIntegrationCurrent_comp_extDerivCLM`,
  `setIntegrationCurrent_comp_extDerivCLM_of_one_le`,
  `isIntegralCurrentOn_setIntegrationCurrent`,
  `mass_setIntegrationCurrent_comp_extDerivCLM`
- `Distribution.isIntegralCurrentOn_segmentCurrent_ball_fin_two`,
  `Distribution.isRectifiableCurrentOn_half_segmentCurrent_ball_fin_two`,
  `Distribution.isNormal_and_not_isRectifiableCurrentOn_formCurrent_dx1_ball_fin_two`

-:
  `\label{thm:gmt-degiorgi-stokes-and-witnesses}`:
  - Item (1a): `Orientation.setIntegrationCurrent`, `Orientation.setIntegrationCurrent_apply`,
    `Orientation.isIntegerRectifiableCurrentOn_setIntegrationCurrent`,
    `Orientation.mass_setIntegrationCurrent`,
    `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
    `isIntegerRectifiableCurrentOn_setIntegrationCurrent`.
  - Item (1b): `TauCeti.isSimpleUnitOrientationOn_reducedBoundaryOrientation`,
    `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
    `setIntegrationCurrent_comp_extDerivCLM`,
    `setIntegrationCurrent_comp_extDerivCLM_of_one_le`.
  - Item (1c): `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
    `isIntegralCurrentOn_setIntegrationCurrent`,
    `mass_setIntegrationCurrent_comp_extDerivCLM`.
  - Item (2a): `Distribution.isIntegralCurrentOn_segmentCurrent_ball_fin_two`.
  - Item (2b): `Distribution.isRectifiableCurrentOn_half_segmentCurrent_ball_fin_two`.
  - Item (2c): `Distribution.isNormal_and_not_isRectifiableCurrentOn_formCurrent_dx1_ball_fin_two`.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace InnerProductSpace TestFunction
  Distribution AffineMap ContinuousAlternatingMap
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

/-! ### 1. Top-Degree Set Integration Current -/

namespace Orientation
section SetIntegrationCurrent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

private lemma isApproximateTangentPlaneAt_top_of_ae_mem {M : Set E}
    (hMm : NullMeasurableSet M volume) :
    ∀ᵐ x ∂volume, x ∈ M →
      MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E) M x (⊤ : Submodule ℝ E) := by
  let b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hMr : TauCeti.CountablyRectifiable (finrank ℝ E) M := by
    rw [show M = b.repr.symm '' (b.repr '' M) by ext x; simp]
    exact (MeasureTheory.IsCountableLipschitzImage.euclidean
      (b.repr '' M)).countablyRectifiable.image b.repr.symm.lipschitzWith.lipschitzOnWith
  have hdens := hMr.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div
    (by rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume])
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hdens
  filter_upwards [hdens] with x hx hxM
  rw [MeasureTheory.isApproximateTangentPlaneAt_iff]
  refine ⟨finrank_top ℝ E, ?_, fun ε _ ↦
    tendsto_const_nhds.congr' (Eventually.of_forall fun r ↦ ?_)⟩
  · rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, (hx hxM).limsup_eq]
    exact zero_lt_one
  · have hempty : {z ∈ M ∩ closedBall x r |
        ε * dist z x < infDist (z - x) ((⊤ : Submodule ℝ E) : Set E)} = ∅ := by
      ext z; simp only [mem_ofPred_eq, Submodule.top_coe, mem_empty_iff_false, iff_false, not_and,
        not_lt]; intro _; rw [infDist_zero_of_mem trivial]; positivity
    change 0 = μHE[finrank ℝ E] {z ∈ M ∩ closedBall x r |
      ε * dist z x < infDist (z - x) ((⊤ : Submodule ℝ E) : Set E)} / _
    rw [hempty, measure_empty, ENNReal.zero_div]

/-- **Top-degree set integration current** `⟦Ω ∩ s⟧_o` on test `m`-forms `𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)`
of a finite-dimensional real inner product space `E` with orientation `o : Orientation ℝ E (Fin m)`.
When `Module.finrank ℝ E = m` and `NullMeasurableSet ((Ω : Set E) ∩ s) volume`, it evaluates on `ω`
in any `o`-positively oriented orthonormal basis `b` as `∫ x in (Ω : Set E) ∩ s, ω x b`; when
`Module.finrank ℝ E ≠ m` or `¬ NullMeasurableSet ((Ω : Set E) ∩ s) volume`, it is `0`. -/
noncomputable def setIntegrationCurrent (o : Orientation ℝ E (Fin m)) (Ω : Opens E) (s : Set E) :
    𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ := by
  classical
  exact if h : finrank ℝ E = m ∧ NullMeasurableSet ((Ω : Set E) ∩ s) volume then
    let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr h.1)
    (o.signBasis b.toBasis : ℝ) • integralAgainstBilinCLM
      (ContinuousLinearMap.mul ℝ ℝ ∘L ContinuousAlternatingMap.apply ℝ E ℝ ⇑b)
      (volume.restrict s) (fun _ ↦ (1 : ℝ))
  else 0

/-- Unfolding definition of `Orientation.setIntegrationCurrent`. -/
theorem setIntegrationCurrent_def (o : Orientation ℝ E (Fin m)) (Ω : Opens E) (s : Set E) :
    o.setIntegrationCurrent Ω s = by
      classical
      exact if h : finrank ℝ E = m ∧ NullMeasurableSet ((Ω : Set E) ∩ s) volume then
        let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr h.1)
        (o.signBasis b.toBasis : ℝ) • integralAgainstBilinCLM
          (ContinuousLinearMap.mul ℝ ℝ ∘L ContinuousAlternatingMap.apply ℝ E ℝ ⇑b)
          (volume.restrict s) (fun _ ↦ (1 : ℝ))
      else 0 := rfl

/-- Evaluation of `o.setIntegrationCurrent Ω s` in an arbitrary orthonormal basis `b`, multiplied by
`o.signBasis b.toBasis`. -/
theorem setIntegrationCurrent_apply_eq_signBasis_mul (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (s : Set E) (hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume)
    (b : OrthonormalBasis (Fin m) ℝ E) (ω : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.setIntegrationCurrent Ω s ω =
      (o.signBasis b.toBasis : ℝ) * ∫ x in (Ω : Set E) ∩ s, ω x b := by
  classical
  have hm : finrank ℝ E = m := by simpa using finrank_eq_card_basis b.toBasis
  have hcond : finrank ℝ E = m ∧ NullMeasurableSet ((Ω : Set E) ∩ s) volume := ⟨hm, hs⟩
  let b₀ : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
  rw [setIntegrationCurrent_def, dite_eq_left hcond]
  change ((o.signBasis b₀.toBasis : ℝ) • integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℝ ℝ ∘L ContinuousAlternatingMap.apply ℝ E ℝ ⇑b₀)
    (volume.restrict s) (fun _ ↦ (1 : ℝ))) ω = _
  rw [_root_.smul_apply, smul_eq_mul,
    integralAgainstBilinCLM_eq_integral ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
    ContinuousLinearMap.mul_apply', mul_one]
  have hrestrict₀ : (∫ x, ω x b₀ ∂volume.restrict s) = ∫ x in (Ω : Set E) ∩ s, ω x b₀ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) (fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ω.tsupport_subset h)]),
      Measure.restrict_restrict Ω.isOpen.measurableSet]
  rw [hrestrict₀]
  have hchange := b₀.toBasis.integral_signed_apply_eq o b.toBasis
    (((Ω : Set E) ∩ s).indicator (ω : E → E [⋀^Fin m]→L[ℝ] ℝ))
  rw [b₀.addHaar_eq_volume, b.addHaar_eq_volume, b₀.coe_toBasis, b.coe_toBasis] at hchange
  have hint_ind (c : OrthonormalBasis (Fin m) ℝ E) :
      (∫ x, ((Ω : Set E) ∩ s).indicator (ω : E → E [⋀^Fin m]→L[ℝ] ℝ) x c) =
        ∫ x in (Ω : Set E) ∩ s, ω x c := by
    rw [← integral_indicator₀ hs]; congr 1; ext x; by_cases hx : x ∈ (Ω : Set E) ∩ s <;> simp [hx]
  rwa [hint_ind b₀, hint_ind b] at hchange

/-- Evaluation of `o.setIntegrationCurrent Ω s` in any `o`-positively oriented orthonormal basis
`b` (`b.toBasis.orientation = o`). -/
theorem setIntegrationCurrent_apply (o : Orientation ℝ E (Fin m)) (Ω : Opens E) (s : Set E)
    (hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume) (b : OrthonormalBasis (Fin m) ℝ E)
    (hb : b.toBasis.orientation = o) (ω : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.setIntegrationCurrent Ω s ω = ∫ x in (Ω : Set E) ∩ s, ω x b := by
  subst hb; simp [setIntegrationCurrent_apply_eq_signBasis_mul _ Ω s hs b]

/-- `setIntegrationCurrent` vanishes when `Module.finrank ℝ E ≠ m`. -/
theorem setIntegrationCurrent_eq_zero_of_finrank_ne (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (s : Set E) (h : finrank ℝ E ≠ m) : o.setIntegrationCurrent Ω s = 0 := by
  classical rw [setIntegrationCurrent_def, dite_eq_right fun hc ↦ h hc.1]

/-- `setIntegrationCurrent` vanishes when `(Ω : Set E) ∩ s` is not Lebesgue null-measurable. -/
theorem setIntegrationCurrent_of_not_nullMeasurableSet (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (s : Set E) (hs : ¬ NullMeasurableSet ((Ω : Set E) ∩ s) volume) :
    o.setIntegrationCurrent Ω s = 0 := by
  classical rw [setIntegrationCurrent_def, dite_eq_right fun hc ↦ hs hc.2]

/-- The set integration current of the empty set is `0`. -/
@[simp] theorem setIntegrationCurrent_empty (o : Orientation ℝ E (Fin m)) (Ω : Opens E) :
    o.setIntegrationCurrent Ω (∅ : Set E) = 0 := by
  by_cases hm : finrank ℝ E = m
  · let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
    ext ω; rw [o.setIntegrationCurrent_apply_eq_signBasis_mul Ω ∅ (by simp) b ω]; simp
  · exact o.setIntegrationCurrent_eq_zero_of_finrank_ne Ω ∅ hm

/-- On `Set.univ`, `o.setIntegrationCurrent Ω univ` agrees with `o.integrationCurrent Ω`. -/
@[simp] theorem setIntegrationCurrent_univ_eq_integrationCurrent (o : Orientation ℝ E (Fin m))
    (Ω : Opens E) : o.setIntegrationCurrent Ω (univ : Set E) = o.integrationCurrent Ω := by
  by_cases hm : finrank ℝ E = m
  · let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
    have hs : NullMeasurableSet ((Ω : Set E) ∩ univ) volume := by
      rw [inter_univ]; exact Ω.isOpen.measurableSet.nullMeasurableSet
    ext ω
    rw [o.setIntegrationCurrent_apply_eq_signBasis_mul Ω univ hs b ω,
      o.integrationCurrent_apply_eq_signBasis_mul Ω b.toBasis ω, b.addHaar_eq_volume,
      b.coe_toBasis, inter_univ]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ω.tsupport_subset h)]
  · rw [o.setIntegrationCurrent_eq_zero_of_finrank_ne Ω univ hm,
      o.integrationCurrent_eq_zero_of_finrank_ne Ω hm]

/-- Reversing the orientation negates `setIntegrationCurrent`. -/
@[simp] theorem setIntegrationCurrent_neg (o : Orientation ℝ E (Fin m)) (Ω : Opens E) (s : Set E) :
    (-o).setIntegrationCurrent Ω s = -o.setIntegrationCurrent Ω s := by
  by_cases hm : finrank ℝ E = m
  · by_cases hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume
    · let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
      ext ω; simp [setIntegrationCurrent_apply_eq_signBasis_mul _ Ω s hs b ω]
    · simp [setIntegrationCurrent_of_not_nullMeasurableSet _ Ω s hs]
  · simp [setIntegrationCurrent_eq_zero_of_finrank_ne _ Ω s hm]

/-- Intersecting `s` with `(Ω : Set E)` leaves `o.setIntegrationCurrent Ω s` unchanged. -/
@[simp] theorem setIntegrationCurrent_inter_domain (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (s : Set E) : o.setIntegrationCurrent Ω ((Ω : Set E) ∩ s) = o.setIntegrationCurrent Ω s := by
  have hinter : (Ω : Set E) ∩ ((Ω : Set E) ∩ s) = (Ω : Set E) ∩ s := by
    rw [← inter_assoc, inter_self]
  by_cases hm : finrank ℝ E = m
  · by_cases hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume
    · let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
      ext ω
      rw [o.setIntegrationCurrent_apply_eq_signBasis_mul Ω ((Ω : Set E) ∩ s) (hinter.symm ▸ hs) b ω,
        o.setIntegrationCurrent_apply_eq_signBasis_mul Ω s hs b ω, hinter]
    · rw [o.setIntegrationCurrent_of_not_nullMeasurableSet Ω ((Ω : Set E) ∩ s) (hinter.symm ▸ hs),
        o.setIntegrationCurrent_of_not_nullMeasurableSet Ω s hs]
  · rw [o.setIntegrationCurrent_eq_zero_of_finrank_ne Ω ((Ω : Set E) ∩ s) hm,
      o.setIntegrationCurrent_eq_zero_of_finrank_ne Ω s hm]

/-- Almost-everywhere congruence of `setIntegrationCurrent` on `Ω`. -/
theorem setIntegrationCurrent_congr_ae (o : Orientation ℝ E (Fin m)) (Ω : Opens E) {s t : Set E}
    (hst : ((Ω : Set E) ∩ s : Set E) =ᵐ[volume] ((Ω : Set E) ∩ t : Set E)) :
    o.setIntegrationCurrent Ω s = o.setIntegrationCurrent Ω t := by
  by_cases hm : finrank ℝ E = m
  · by_cases hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume
    · have ht : NullMeasurableSet ((Ω : Set E) ∩ t) volume := hs.congr hst
      let b : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
      ext ω
      rw [o.setIntegrationCurrent_apply_eq_signBasis_mul Ω s hs b ω,
        o.setIntegrationCurrent_apply_eq_signBasis_mul Ω t ht b ω, setIntegral_congr_set hst]
    · have ht : ¬ NullMeasurableSet ((Ω : Set E) ∩ t) volume := fun ht' ↦ hs (ht'.congr hst.symm)
      rw [o.setIntegrationCurrent_of_not_nullMeasurableSet Ω s hs,
        o.setIntegrationCurrent_of_not_nullMeasurableSet Ω t ht]
  · rw [o.setIntegrationCurrent_eq_zero_of_finrank_ne Ω s hm,
      o.setIntegrationCurrent_eq_zero_of_finrank_ne Ω t hm]

/-- **Integer-rectifiability and exact mass of `setIntegrationCurrent`.** When
`Module.finrank ℝ E = m` and `NullMeasurableSet ((Ω : Set E) ∩ s) volume`,
`o.setIntegrationCurrent Ω s` is an integer-multiplicity rectifiable `m`-current on `Ω` (represented
on a Borel subset `s₀ ⊆ Ω` equal `volume`-almost everywhere to `(Ω : Set E) ∩ s`) with mass
`volume ((Ω : Set E) ∩ s)`. -/
theorem isIntegerRectifiableCurrentOn_setIntegrationCurrent (o : Orientation ℝ E (Fin m))
    (hm : finrank ℝ E = m) (Ω : Opens E) {s : Set E}
    (hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume) :
    IsIntegerRectifiableCurrentOn m Ω (o.setIntegrationCurrent Ω s) ∧
      mass (o.setIntegrationCurrent Ω s) = volume ((Ω : Set E) ∩ s) := by
  obtain ⟨s₀, hs₀_sub, hs₀m, hs₀_ae⟩ := hs.exists_measurable_subset_ae_eq
  have hs₀Ω : s₀ ⊆ Ω := hs₀_sub.trans inter_subset_left
  let b₀ : OrthonormalBasis (Fin m) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
  let σ : ℝ := o.signBasis b₀.toBasis
  let ξ : E → ⋀[ℝ]^m E := fun _ ↦ exteriorPower.ιMulti ℝ m b₀
  let θ : E → ℝ := fun _ ↦ σ
  have hμ_eq : (μHE[m] : Measure E) = volume :=
    hm ▸ InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hMr : TauCeti.CountablyRectifiable m s₀ := by
    rw [show s₀ = b₀.repr.symm '' (b₀.repr '' s₀) by ext x; simp]
    exact (MeasureTheory.IsCountableLipschitzImage.euclidean
      (b₀.repr '' s₀)).countablyRectifiable.image b₀.repr.symm.lipschitzWith.lipschitzOnWith
  have horient : MeasureTheory.IsSimpleUnitOrientationOn m Ω s₀ ξ := by
    rw [MeasureTheory.isSimpleUnitOrientationOn_iff]
    refine ⟨measurable_const.aestronglyMeasurable, ?_⟩
    have htan := isApproximateTangentPlaneAt_top_of_ae_mem (M := s₀) hs₀m.nullMeasurableSet
    rw [hm, ← hμ_eq] at htan
    filter_upwards [htan] with x hx ⟨_, hxs₀⟩
    exact ⟨⊤, b₀, hx hxs₀, b₀.orthonormal, fun _ ↦ Submodule.mem_top, rfl⟩
  have hξ_orth : ∀ᵐ x ∂μHE[m], x ∈ (Ω : Set E) ∩ s₀ →
      ∃ v : Fin m → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ m v :=
    Eventually.of_forall fun _ _ ↦ ⟨b₀, b₀.orthonormal, rfl⟩
  have hθ_loc : LocallyIntegrableOn θ Ω (μHE[m].restrict s₀) := by
    rw [hμ_eq, locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro K _ hK; refine integrableOn_const (hs := ?_); rw [Measure.restrict_apply hK.measurableSet]
    exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)
  have hloc := locallyIntegrableOn_smul_of_ae_orthonormal hs₀m measurable_const
    (ξ := ξ) hξ_orth hθ_loc
  have hTeq : o.setIntegrationCurrent Ω s = rectifiableIntegrationCurrent Ω s₀ ξ θ := by
    ext ω
    rw [o.setIntegrationCurrent_apply_eq_signBasis_mul Ω s hs b₀ ω,
      rectifiableIntegrationCurrent_apply (ξ := ξ) (θ := θ) hloc,
      inter_eq_right.mpr hs₀Ω, hμ_eq, ← integral_const_mul, setIntegral_congr_set hs₀_ae.symm]
    exact setIntegral_congr_fun hs₀m fun x _ ↦ by
      simp [ξ, θ, σ, exteriorPower.formDualEquiv_ιMulti_apply]
  refine ⟨⟨s₀, ξ, θ, hs₀m, hs₀Ω, hMr, measurable_const, horient, measurable_const, hloc,
    Eventually.of_forall fun _ _ ↦ ⟨o.signBasis b₀.toBasis, rfl⟩, hTeq⟩, ?_⟩
  rw [hTeq, mass_rectifiableIntegrationCurrent Ω hs₀m measurable_const (ξ := ξ) hξ_orth hθ_loc,
    inter_eq_right.mpr hs₀Ω, hμ_eq]
  have hσ_norm : ‖σ‖ₑ = 1 := by
    dsimp [σ]; rcases Int.units_eq_one_or (o.signBasis b₀.toBasis) with h | h <;> simp [h]
  simp only [θ, hσ_norm, setLIntegral_one]; exact measure_congr hs₀_ae

/-- Exact mass `volume ((Ω : Set E) ∩ s)` of `o.setIntegrationCurrent Ω s`. -/
theorem mass_setIntegrationCurrent (o : Orientation ℝ E (Fin m)) (hm : finrank ℝ E = m)
    (Ω : Opens E) {s : Set E} (hs : NullMeasurableSet ((Ω : Set E) ∩ s) volume) :
    mass (o.setIntegrationCurrent Ω s) = volume ((Ω : Set E) ∩ s) :=
  (o.isIntegerRectifiableCurrentOn_setIntegrationCurrent hm Ω hs).2
end SetIntegrationCurrent
end Orientation

/-! ### 2. De Giorgi–Stokes Boundary Current Theorem -/

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section DeGiorgiStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- **Simple unit `m`-vector orientation property on the reduced boundary.** When
`Module.finrank ℝ E = m + 1`, `TauCeti.reducedBoundaryOrientation o Ω s` is a measurable simple unit
`m`-vector orientation of `TauCeti.reducedBoundary volume Ω s` on `Ω`. -/
theorem isSimpleUnitOrientationOn_reducedBoundaryOrientation
    (o : Orientation ℝ E (Fin (m + 1))) (h : finrank ℝ E = m + 1) (Ω : Opens E) (s : Set E) :
    MeasureTheory.IsSimpleUnitOrientationOn m Ω
      (reducedBoundary volume Ω s) (reducedBoundaryOrientation o Ω s) := by
  rw [MeasureTheory.isSimpleUnitOrientationOn_iff]
  refine ⟨(measurable_reducedBoundaryOrientation o Ω s).aestronglyMeasurable,
    Eventually.of_forall fun x ⟨_, hxR⟩ ↦ ?_⟩
  obtain ⟨_, _, v, hv_on, hv_orth, hξ, _⟩ := exists_orthonormal_reducedBoundaryOrientation o h hxR
  have htan : MeasureTheory.IsApproximateTangentPlaneAt m (reducedBoundary volume Ω s) x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
    have ht := isApproximateTangentPlaneAt_reducedBoundary (by omega : 1 ≤ finrank ℝ E) hxR
    rwa [show finrank ℝ E - 1 = m by omega] at ht
  exact ⟨(ℝ ∙ outerNormal volume Ω s x)ᗮ, v, htan, hv_on, hv_orth, hξ⟩

private lemma locallyIntegrableOn_reducedBoundarySign (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) (Ω : Opens E) (s : Set E) :
    LocallyIntegrableOn (reducedBoundarySign o Ω s) Ω
      (μHE[m].restrict (reducedBoundary volume Ω s)) := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]; intro K hKΩ hK
  have hfin : (μHE[m].restrict (reducedBoundary volume Ω s)) K ≠ ⊤ := by
    rw [Measure.restrict_apply hK.measurableSet, inter_comm, show m = finrank ℝ E - 1 by omega]
    exact (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s hK hKΩ).ne
  exact Measure.integrableOn_of_bounded hfin
    (measurable_reducedBoundarySign o Ω s).aestronglyMeasurable (M := 1)
    (Eventually.of_forall fun x ↦ by
      by_cases hxR : x ∈ reducedBoundary volume Ω s
      · rw [Real.norm_eq_abs, abs_reducedBoundarySign o h hxR]
      · simp [reducedBoundarySign_of_notMem o Ω s hxR])

private lemma ae_orthonormal_reducedBoundaryOrientation (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) (Ω : Opens E) (s : Set E) :
    ∀ᵐ x ∂μHE[m], x ∈ (Ω : Set E) ∩ reducedBoundary volume Ω s →
      ∃ v : Fin m → E, Orthonormal ℝ v ∧
        reducedBoundaryOrientation o Ω s x = exteriorPower.ιMulti ℝ m v :=
  Eventually.of_forall fun _ ⟨_, hxR⟩ ↦
    let ⟨_, _, v, hv, _, hξx, _⟩ := exists_orthonormal_reducedBoundaryOrientation o h hxR
    ⟨v, hv, hξx⟩

end DeGiorgiStokes
end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section DeGiorgiStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

namespace HasLocallyFinitePerimeterOn

/-- **Integer-rectifiability and mass of set integration currents.** For a set `s ⊆ E` of locally
finite perimeter in `Ω`
with `Module.finrank ℝ E = m + 1`, `o.setIntegrationCurrent Ω s` is an integer-multiplicity
rectifiable `(m + 1)`-current on `Ω` of mass `volume ((Ω : Set E) ∩ s)`. -/
theorem isIntegerRectifiableCurrentOn_setIntegrationCurrent {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) :
    IsIntegerRectifiableCurrentOn (m + 1) Ω (o.setIntegrationCurrent Ω s) ∧
      mass (o.setIntegrationCurrent Ω s) = volume ((Ω : Set E) ∩ s) :=
  o.isIntegerRectifiableCurrentOn_setIntegrationCurrent h Ω
    (inter_comm (Ω : Set E) s ▸ hs.nullMeasurableSet_inter)

/-- **De Giorgi–Stokes boundary current representation (`m ≥ 0`).** For a set `s ⊆ E` of
locally finite perimeter in `Ω` (`Module.finrank ℝ E = m + 1`), the distributional boundary
`o.setIntegrationCurrent Ω s ∘L TestFunction.extDerivCLM` equals the rectifiable `m`-current
`⟦∂*(s; Ω), reducedBoundaryOrientation o Ω s, reducedBoundarySign o Ω s⟧_Ω`. -/
theorem setIntegrationCurrent_comp_extDerivCLM {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) :
    o.setIntegrationCurrent Ω s ∘L extDerivCLM =
      rectifiableIntegrationCurrent Ω (reducedBoundary volume Ω s)
        (reducedBoundaryOrientation o Ω s) (reducedBoundarySign o Ω s) := by
  let b : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation (Nat.succ_pos m) h
  have hs_nm : NullMeasurableSet ((Ω : Set E) ∩ s) volume :=
    inter_comm (Ω : Set E) s ▸ hs.nullMeasurableSet_inter
  have hloc :=
    locallyIntegrableOn_smul_of_ae_orthonormal measurableSet_reducedBoundary_measurability
      (measurable_reducedBoundaryOrientation o Ω s)
      (ae_orthonormal_reducedBoundaryOrientation o h Ω s)
      (locallyIntegrableOn_reducedBoundarySign o h Ω s)
  ext ζ
  rw [ContinuousLinearMap.comp_apply, o.setIntegrationCurrent_apply Ω s hs_nm b hb (extDerivCLM ζ),
    hs.integral_inter_extDerivCLM_eq_reducedBoundaryOrientation o b hb ζ,
    rectifiableIntegrationCurrent_apply hloc, inter_eq_right.mpr reducedBoundary_subset]

/-- **De Giorgi–Stokes boundary current representation for `1 ≤ m` (`2 ≤ dim E`, unit multiplicity
`1`).** Whenever `1 ≤ m`, `reducedBoundarySign` equals `1` on `∂*(s; Ω)`, so
`∂⟦Ω ∩ s⟧_o = ⟦∂*(s; Ω), reducedBoundaryOrientation o Ω s, 1⟧_Ω`. -/
theorem setIntegrationCurrent_comp_extDerivCLM_of_one_le (hm : 1 ≤ m) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) :
    o.setIntegrationCurrent Ω s ∘L extDerivCLM =
      rectifiableIntegrationCurrent Ω (reducedBoundary volume Ω s)
        (reducedBoundaryOrientation o Ω s) (fun _ ↦ 1) := by
  rw [hs.setIntegrationCurrent_comp_extDerivCLM o h]
  refine rectifiableIntegrationCurrent_congr_ae ((ae_restrict_iff'
    (Ω.isOpen.measurableSet.inter measurableSet_reducedBoundary_measurability)).mpr ?_)
  exact Eventually.of_forall fun x ⟨_, hxR⟩ ↦ by
    dsimp only; rw [reducedBoundarySign_eq_one_of_one_le hm o h hxR]

/-- **Integral-current property of sets of locally finite perimeter.** Every set `s ⊆ E` of locally
finite perimeter in `Ω` (`Module.finrank ℝ E = m + 1`) defines an integral `(m + 1)`-current
`o.setIntegrationCurrent Ω s` on `Ω`. -/
theorem isIntegralCurrentOn_setIntegrationCurrent {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) :
    IsIntegralCurrentOn Ω (o.setIntegrationCurrent Ω s) := by
  rw [isIntegralCurrentOn_succ_iff]
  refine ⟨(hs.isIntegerRectifiableCurrentOn_setIntegrationCurrent o h).1, ?_⟩
  have hrect : CountablyRectifiable m (reducedBoundary volume Ω s) := by
    have hr := (isCountableLipschitzImage_reducedBoundary (μ := volume) Ω s).countablyRectifiable
    rwa [show finrank ℝ E - 1 = m by omega] at hr
  have hloc :=
    locallyIntegrableOn_smul_of_ae_orthonormal measurableSet_reducedBoundary_measurability
      (measurable_reducedBoundaryOrientation o Ω s)
      (ae_orthonormal_reducedBoundaryOrientation o h Ω s)
      (locallyIntegrableOn_reducedBoundarySign o h Ω s)
  exact ⟨reducedBoundary volume Ω s, reducedBoundaryOrientation o Ω s, reducedBoundarySign o Ω s,
    measurableSet_reducedBoundary_measurability, reducedBoundary_subset, hrect,
    measurable_reducedBoundaryOrientation o Ω s,
    isSimpleUnitOrientationOn_reducedBoundaryOrientation o h Ω s,
    measurable_reducedBoundarySign o Ω s, hloc,
    Eventually.of_forall fun x _ ↦ exists_int_reducedBoundarySign o Ω s x,
    hs.setIntegrationCurrent_comp_extDerivCLM o h⟩

/-- **Boundary mass of a set integration current equals perimeter.** For a set `s ⊆ E` of
locally finite perimeter in `Ω` (`Module.finrank ℝ E = m + 1`), the mass of the boundary current
`o.setIntegrationCurrent Ω s ∘L TestFunction.extDerivCLM` equals both `TauCeti.perimeter volume Ω s`
and `μHE[m] (TauCeti.reducedBoundary volume Ω s)`. -/
theorem mass_setIntegrationCurrent_comp_extDerivCLM {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) :
    mass (o.setIntegrationCurrent Ω s ∘L extDerivCLM) = perimeter volume Ω s ∧
      mass (o.setIntegrationCurrent Ω s ∘L extDerivCLM) =
        μHE[m] (reducedBoundary volume Ω s) := by
  have hmass_R : mass (o.setIntegrationCurrent Ω s ∘L extDerivCLM) =
      μHE[m] (reducedBoundary volume Ω s) := by
    rw [hs.setIntegrationCurrent_comp_extDerivCLM o h,
      mass_rectifiableIntegrationCurrent Ω measurableSet_reducedBoundary_measurability
        (measurable_reducedBoundaryOrientation o Ω s)
        (ae_orthonormal_reducedBoundaryOrientation o h Ω s)
        (locallyIntegrableOn_reducedBoundarySign o h Ω s),
      inter_eq_right.mpr reducedBoundary_subset]
    rw [setLIntegral_congr_fun measurableSet_reducedBoundary_measurability (g := fun _ ↦ 1)
      (fun x hxR ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_reducedBoundarySign o h hxR, ENNReal.ofReal_one]),
      setLIntegral_one]
  refine ⟨?_, hmass_R⟩
  rw [hmass_R, hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary,
    show finrank ℝ E - 1 = m by omega]
end HasLocallyFinitePerimeterOn
end DeGiorgiStokes
end PaperLib.Geometry.MeasureTheory

/-! ### 3. Strict Hierarchy Witnesses on `B(0, 2) ⊆ ℝ²` -/

namespace Distribution
section HierarchyWitnesses

private lemma locallyIntegrableOn_const_of_measure_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (Ω : Opens E) {M : Set E} (hM : μHE[k] M = 1) (c : ℝ) :
    LocallyIntegrableOn (fun _ : E ↦ c) Ω (μHE[k].restrict M) := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]; intro K _ hK
  refine integrableOn_const (hs := ?_); rw [Measure.restrict_apply hK.measurableSet]
  exact ne_top_of_le_ne_top (by rw [hM]; exact ENNReal.one_ne_top) (measure_mono inter_subset_right)

private lemma unit_segment_fin_two_representation :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ξ : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ exteriorPower.ιMulti ℝ 1 ![q - p]
    p ≠ q ∧ MeasurableSet (segment ℝ p q) ∧ segment ℝ p q ⊆ (Ω : Set _) ∧
      TauCeti.CountablyRectifiable 1 (segment ℝ p q) ∧ μHE[1] (segment ℝ p q) = 1 ∧
      MeasureTheory.IsSimpleUnitOrientationOn 1 (Ω : Set _) (segment ℝ p q) ξ ∧
      (∀ᵐ x ∂μHE[1], x ∈ (Ω : Set _) ∩ segment ℝ p q →
        ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
          Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ 1 v) ∧
      (segmentCurrent p q : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) =
        rectifiableIntegrationCurrent Ω (segment ℝ p q) ξ (fun _ ↦ 1) := by
  intro Ω p q ξ
  have hpq : p ≠ q := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [p, q] at h0
  have hnorm_q : ‖q‖ = 1 := by simp [q]
  have hqp : q - p = q := sub_zero q
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ AffineMap.lineMap p q t
  have hγ_eq (t : ℝ) : γ t = t • q := by simp [γ, p, AffineMap.lineMap_apply_module]
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun a b ↦ by
    simp only [hγ_eq, dist_eq_norm, ← sub_smul, norm_smul, hnorm_q, mul_one]
  have himg : γ '' Icc 0 1 = segment ℝ p q := (segment_eq_image_lineMap ℝ p q).symm
  have hmeas_seg : MeasurableSet (segment ℝ p q) :=
    (TauCeti.isCompact_segment ℝ p q).isClosed.measurableSet
  have hμ_seg : μHE[1] (segment ℝ p q) = 1 := by
    rw [← himg, hγ_iso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
      hausdorffMeasure_real, Real.volume_Icc]; norm_num
  have hseg_sub : segment ℝ p q ⊆ (Ω : Set _) := by
    rw [← himg]; rintro _ ⟨t, ht, rfl⟩
    rw [Opens.coe_mk, mem_ball_zero_iff, hγ_eq, norm_smul, hnorm_q, mul_one, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans_lt (by norm_num)
  have hseg_rect : TauCeti.CountablyRectifiable 1 (segment ℝ p q) := by
    let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun u ↦ γ (u 0)
    have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, hγ_iso.dist_eq, Real.dist_eq, ← Real.norm_eq_abs, dist_eq_norm]
      simpa using PiLp.norm_apply_le (u - v) 0
    have himg_φ : φ '' {u | u 0 ∈ Icc (0 : ℝ) 1} = segment ℝ p q := by
      ext x; rw [← himg]; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u 0, hu, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨EuclideanSpace.single 0 t, by simpa using ht, by simp [φ]⟩
    exact himg_φ ▸ (MeasureTheory.IsCountableLipschitzImage.of_lipschitzOnWith
      hφ_lip.lipschitzOnWith).countablyRectifiable
  have hv_on : Orthonormal ℝ ![q - p] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp [hqp, q]
  have hξ_orth : ∀ᵐ x ∂μHE[1], x ∈ (Ω : Set _) ∩ segment ℝ p q →
      ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
        Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ 1 v :=
    Eventually.of_forall fun _ _ ↦ ⟨![q - p], hv_on, rfl⟩
  have horient : MeasureTheory.IsSimpleUnitOrientationOn 1 (Ω : Set _) (segment ℝ p q) ξ := by
    rw [MeasureTheory.isSimpleUnitOrientationOn_iff]
    refine ⟨measurable_const.aestronglyMeasurable, ?_⟩
    have hpt0 (z : EuclideanSpace ℝ (Fin 2)) : μHE[1] ({z} : Set _) = 0 := by
      have hle := ((LipschitzWith.const z).lipschitzOnWith
        (s := ({0} : Set (EuclideanSpace ℝ (Fin 1))))).euclideanHausdorffMeasure_image_le 1
      rwa [show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z) '' {0} = {z} by simp,
        ENNReal.coe_zero, zero_pow one_ne_zero, zero_mul, nonpos_iff_eq_zero] at hle
    have hends : μHE[1] {x | ¬ x ∉ ({p, q} : Set _)} = 0 :=
      measure_mono_null (t := {p} ∪ {q})
        (fun _ hx ↦ by rcases not_not.mp hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
        (measure_union_null (hpt0 p) (hpt0 q))
    filter_upwards [ae_iff.mpr hends] with x hxnot ⟨_, hxseg⟩
    rw [← himg] at hxseg; obtain ⟨t, ht, rfl⟩ := hxseg
    have ht_open : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun h0 ↦ hxnot (Or.inl (by subst h0; simp [hγ_eq, p])),
       lt_of_le_of_ne ht.2 fun h1 ↦ hxnot (Or.inr (by subst h1; simp [hγ_eq]))⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ q
    have hW_range : (W : Set (EuclideanSpace ℝ (Fin 2))) = range γ := by
      ext z; simp [W, Submodule.mem_span_singleton, hγ_eq]
    have hW_tan : MeasureTheory.IsApproximateTangentPlaneAt 1 (W : Set _) (γ t) W :=
      MeasureTheory.isApproximateTangentPlaneAt_submodule W
        (finrank_span_singleton (norm_ne_zero_iff.mp (hnorm_q ▸ one_ne_zero)))
        (by rw [hγ_eq]; exact Submodule.smul_mem W t (Submodule.mem_span_singleton_self q))
    have hloc_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        segment ℝ p q ∩ closedBall (γ t) r = (W : Set _) ∩ closedBall (γ t) r := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht_open.1 (sub_pos.mpr ht_open.2))] with r hr
      ext z; constructor
      · rintro ⟨hzs, hzcb⟩; rw [← himg] at hzs; obtain ⟨s, _, rfl⟩ := hzs
        exact ⟨hW_range ▸ mem_range_self s, hzcb⟩
      · rintro ⟨hzW, hzcb⟩; rw [hW_range] at hzW; obtain ⟨s, rfl⟩ := hzW
        refine ⟨himg ▸ ⟨s, ?_, rfl⟩, hzcb⟩
        have hst : |s - t| ≤ r := by
          simpa [Real.dist_eq, hγ_iso.dist_eq] using mem_closedBall.mp hzcb
        exact ⟨by linarith [(abs_le.mp hst).1, hr.2.trans_le (min_le_left _ _)],
          by linarith [(abs_le.mp hst).2, hr.2.trans_le (min_le_right _ _)]⟩
    have hseg_tan : MeasureTheory.IsApproximateTangentPlaneAt 1 (segment ℝ p q) (γ t) W := by
      rw [MeasureTheory.isApproximateTangentPlaneAt_iff] at hW_tan ⊢
      refine ⟨hW_tan.1, ?_, fun ε hε ↦ (hW_tan.2.2 ε hε).congr' ?_⟩
      · have hcongr : (fun r ↦ μHE[1] (segment ℝ p q ∩ closedBall (γ t) r) /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)) =ᶠ[𝓝[>] 0]
            (fun r ↦ μHE[1] ((W : Set _) ∩ closedBall (γ t) r) /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)) :=
          hloc_eq.mono fun r hr ↦ by dsimp only; rw [hr]
        rw [Filter.limsup_congr hcongr]; exact hW_tan.2.1
      · refine hloc_eq.mono fun r hr ↦ ?_
        change μHE[1] {z ∈ (W : Set _) ∩ closedBall (γ t) r | _} / _ =
          μHE[1] {z ∈ segment ℝ p q ∩ closedBall (γ t) r | _} / _; rw [hr]
    exact ⟨W, ![q - p], hseg_tan, hv_on, fun i ↦ by
      fin_cases i; simp [hqp, W, Submodule.mem_span_singleton_self], rfl⟩
  have hloc := locallyIntegrableOn_smul_of_ae_orthonormal hmeas_seg measurable_const (ξ := ξ)
    hξ_orth (locallyIntegrableOn_const_of_measure_eq_one Ω hμ_seg 1)
  refine ⟨hpq, hmeas_seg, hseg_sub, hseg_rect, hμ_seg, horient, hξ_orth, ?_⟩
  ext ω
  rw [segmentCurrent_apply_eq_intervalIntegral_lineMap,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    rectifiableIntegrationCurrent_apply (ξ := ξ) (θ := fun _ ↦ 1) hloc,
    inter_eq_right.mpr hseg_sub]
  have hmap_seg : μHE[1].restrict (segment ℝ p q) =
      Measure.map γ (volume.restrict (Icc (0 : ℝ) 1)) := by
    ext A hAm
    rw [Measure.restrict_apply hAm, Measure.map_apply hγ_iso.continuous.measurable hAm,
      Measure.restrict_apply (hAm.preimage hγ_iso.continuous.measurable)]
    rw [← hausdorffMeasure_real, ← Measure.euclideanHausdorffMeasure_one,
      ← hγ_iso.euclideanHausdorffMeasure_image, ← himg, image_preimage_inter]
  rw [hmap_seg, (hγ_iso.isClosedEmbedding.measurableEmbedding).integral_map]
  exact setIntegral_congr_fun isClosed_Icc.measurableSet fun t _ ↦ by
    simp [ξ, γ, exteriorPower.formDualEquiv_ιMulti_apply]

/-- **Oriented unit segment integral `1`-current witness in `B(0, 2) ⊆ ℝ²`.** For `p := 0` and
`q := e₁` in `EuclideanSpace ℝ (Fin 2)` on `Ω := B(0, 2)`, `Distribution.segmentCurrent p q` is an
integral `1`-current on `Ω` with mass `1` and boundary mass `2`. -/
theorem isIntegralCurrentOn_segmentCurrent_ball_fin_two :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    p ≠ q ∧
      IsIntegralCurrentOn Ω
        (segmentCurrent p q : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) ∧
      mass (segmentCurrent p q : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) = 1 ∧
      mass ((segmentCurrent p q : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) ∘L
        extDerivCLM) = 2 := by
  classical
  intro Ω p q
  obtain ⟨hpq, hmeas_seg, hseg_sub, hseg_rect, hμ_seg, horient, hξ_orth, hseg_eq⟩ :=
    unit_segment_fin_two_representation
  let ξ : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ exteriorPower.ιMulti ℝ 1 ![q - p]
  have hloc := locallyIntegrableOn_smul_of_ae_orthonormal hmeas_seg measurable_const (ξ := ξ)
    hξ_orth (locallyIntegrableOn_const_of_measure_eq_one Ω hμ_seg 1)
  have hint_rect₁ : IsIntegerRectifiableCurrentOn 1 Ω
      (segmentCurrent p q : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
    ⟨segment ℝ p q, ξ, fun _ ↦ 1, hmeas_seg, hseg_sub, hseg_rect, measurable_const, horient,
      measurable_const, hloc, Eventually.of_forall fun _ _ ↦ ⟨1, by simp⟩, hseg_eq⟩
  have hmass₁ : mass (segmentCurrent p q : 𝓓(Ω, _) →L[ℝ] ℝ) = 1 := by
    rw [mass_segmentCurrent hseg_sub, sub_zero, ← ofReal_norm, show ‖q‖ = 1 by simp [q],
      ENNReal.ofReal_one]
  let ξ₀ : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^0 (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ exteriorPower.ιMulti ℝ 0 ![]
  let θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x = q then 1 else -1
  have hpq_sub : ({p, q} : Set _) ⊆ (Ω : Set _) := fun x hx ↦ by
    rcases hx with rfl | rfl; · simp [Ω, p]
    rw [Opens.coe_mk, mem_ball_zero_iff]; simp [q]
  have hpq_meas : MeasurableSet ({p, q} : Set _) := (Set.toFinite {p, q}).measurableSet
  have hθ₀_meas : Measurable θ₀ :=
    Measurable.ite (measurableSet_singleton q) measurable_const measurable_const
  have hμ0_eq : (μHE[0] : Measure (EuclideanSpace ℝ (Fin 2))) = Measure.count := by
    rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count]
  have hpq_union : ({p, q} : Set _) = {p} ∪ {q} := insert_eq p {q}
  have hμ_pq : μHE[0] ({p, q} : Set _) = 2 := by
    rw [hμ0_eq, hpq_union, measure_union (disjoint_singleton.mpr hpq) (measurableSet_singleton q),
      Measure.count_singleton, Measure.count_singleton]; norm_num
  have hθ₀_loc : LocallyIntegrableOn θ₀ Ω (μHE[0].restrict ({p, q} : Set _)) := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]; intro K _ hK
    have hfin : (μHE[0].restrict ({p, q} : Set _)) K ≠ ⊤ := by
      rw [Measure.restrict_apply hK.measurableSet]
      exact ne_top_of_le_ne_top (by rw [hμ_pq]; exact ENNReal.ofNat_ne_top)
        (measure_mono inter_subset_right)
    exact Measure.integrableOn_of_bounded hfin hθ₀_meas.aestronglyMeasurable (M := 1)
      (Eventually.of_forall fun x ↦ by dsimp [θ₀]; split_ifs <;> norm_num)
  have hξ₀_orth : ∀ᵐ x ∂μHE[0], x ∈ (Ω : Set _) ∩ ({p, q} : Set _) →
      ∃ v : Fin 0 → EuclideanSpace ℝ (Fin 2), Orthonormal ℝ v ∧ ξ₀ x = exteriorPower.ιMulti ℝ 0 v :=
    Eventually.of_forall fun _ _ ↦ ⟨![], ⟨fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩, rfl⟩
  have hloc₀ := locallyIntegrableOn_smul_of_ae_orthonormal hpq_meas measurable_const
    (ξ := ξ₀) hξ₀_orth hθ₀_loc
  have horient₀ : MeasureTheory.IsSimpleUnitOrientationOn 0 (Ω : Set _) ({p, q} : Set _) ξ₀ := by
    rw [MeasureTheory.isSimpleUnitOrientationOn_iff]
    refine ⟨measurable_const.aestronglyMeasurable, Eventually.of_forall fun x ⟨_, hxpq⟩ ↦ ?_⟩
    refine ⟨⊥, ![], ?_, ⟨fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, rfl⟩
    rw [MeasureTheory.isApproximateTangentPlaneAt_iff]
    have hev_iso : ∀ᶠ r in 𝓝[>] (0 : ℝ), ({p, q} : Set _) ∩ closedBall x r = {x} := by
      filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hpq)] with r hr
      ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨hzpq, hzcb⟩ ↦ ?_, fun hzx ↦ ⟨hzx ▸ hxpq, hzx ▸ mem_closedBall_self hr.1.le⟩⟩
      rcases hxpq with rfl | rfl <;> rcases hzpq with rfl | rfl
      · rfl
      · exfalso; exact not_lt_of_ge (mem_closedBall.mp hzcb) (dist_comm p q ▸ hr.2)
      · exfalso; exact not_lt_of_ge (mem_closedBall.mp hzcb) hr.2
      · rfl
    have hvol0 {r : ℝ} (hr : 0 < r) :
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r) = 1 := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
        Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
        show closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = {0} by
          ext y; simp [Subsingleton.elim y 0, hr.le], Measure.count_singleton]
    refine ⟨finrank_bot ℝ _, ?_, fun ε _ ↦ tendsto_const_nhds.congr' ?_⟩
    · have ht1 : Tendsto (fun r ↦ μHE[0] (({p, q} : Set _) ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r)) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_iso, self_mem_nhdsWithin] with r hr_eq (hr : 0 < r)
        rw [hr_eq, hμ0_eq, Measure.count_singleton, hvol0 hr, div_one]
      rw [ht1.limsup_eq]; exact zero_lt_one
    · filter_upwards [hev_iso] with r hr_eq
      have hempty : {z ∈ ({p, q} : Set _) ∩ closedBall x r | ε * dist z x < infDist (z - x)
          ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set _)} = ∅ := by
        rw [hr_eq]; ext z
        simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and,
          not_lt]; rintro rfl
        rw [dist_self, mul_zero, sub_self, Submodule.bot_coe, infDist_singleton, dist_self]
      change 0 = μHE[0] {z ∈ ({p, q} : Set _) ∩ closedBall x r | _} / _
      rw [hempty, measure_empty, ENNReal.zero_div]
  have hbdry_eq : ((segmentCurrent p q :
      𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) ∘L extDerivCLM) =
      rectifiableIntegrationCurrent Ω ({p, q} : Set _) ξ₀ θ₀ := by
    ext g
    have hint_pt (z : EuclideanSpace ℝ (Fin 2)) : IntegrableOn
        (fun x ↦ θ₀ x * exteriorPower.formDualEquiv ℝ (EuclideanSpace ℝ (Fin 2)) 0 (ξ₀ x) (g x))
        {z} Measure.count :=
      @integrableOn_singleton _ _ _ _ _ _ _ z _
        (by simp only [eNorm_mul]; exact (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top).ne)
        (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)
    rw [ContinuousLinearMap.comp_apply, segmentCurrent_extDerivCLM,
      rectifiableIntegrationCurrent_apply (ξ := ξ₀) (θ := θ₀) hloc₀, inter_eq_right.mpr hpq_sub,
      hμ0_eq, hpq_union, setIntegral_union (disjoint_singleton.mpr hpq) (measurableSet_singleton q)
        (hint_pt p) (hint_pt q), integral_singleton, integral_singleton]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
      ξ₀, θ₀, show p = 0 from rfl, show q = EuclideanSpace.single 0 1 from rfl, hpq, ↓reduceIte,
      exteriorPower.formDualEquiv_ιMulti_apply]; ring
  have hint_rect₀ : IsIntegerRectifiableCurrentOn 0 Ω ((segmentCurrent p q :
      𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) ∘L extDerivCLM) :=
    ⟨{p, q}, ξ₀, θ₀, hpq_meas, hpq_sub, (MeasureTheory.IsCountableLipschitzImage.of_countable
      (Set.to_countable {p, q})).countablyRectifiable, measurable_const, horient₀, hθ₀_meas, hloc₀,
      Eventually.of_forall fun x _ ↦ by dsimp [θ₀]; split_ifs; exacts [⟨1, by simp⟩, ⟨-1, by simp⟩],
      hbdry_eq⟩
  have hmass₀ : mass ((segmentCurrent p q :
      𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) ∘L extDerivCLM) = 2 := by
    rw [hbdry_eq, mass_rectifiableIntegrationCurrent Ω hpq_meas measurable_const
      (ξ := ξ₀) hξ₀_orth hθ₀_loc, inter_eq_right.mpr hpq_sub, setLIntegral_congr_fun hpq_meas
      (g := fun _ ↦ 1) (fun x _ ↦ by dsimp [θ₀]; split_ifs <;> simp), setLIntegral_one, hμ_pq]
  exact ⟨hpq, isIntegralCurrentOn_succ_iff.mpr ⟨hint_rect₁, hint_rect₀⟩, hmass₁, hmass₀⟩

/-- **Half-weighted segment rectifiable non-integer `1`-current witness in `B(0, 2) ⊆ ℝ²`.** For
`p := 0 ≠ q := e₁` on `Ω := B(0, 2)`, `(1 / 2) • Distribution.segmentCurrent p q` is a normal
rectifiable `1`-current on `Ω` that is not an integer-multiplicity rectifiable `1`-current on `Ω`
(and hence not an integral `1`-current on `Ω`). -/
theorem isRectifiableCurrentOn_half_segmentCurrent_ball_fin_two :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T_half : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • segmentCurrent p q
    IsNormal T_half ∧ IsRectifiableCurrentOn 1 Ω T_half ∧
      ¬ IsIntegerRectifiableCurrentOn 1 Ω T_half := by
  intro Ω p q T_half
  obtain ⟨_, hmeas_seg, hseg_sub, _, hμ_seg, _, hξ₀_orth, hseg_eq⟩ :=
    unit_segment_fin_two_representation
  refine ⟨(isNormal_segmentCurrent p q).smul (1 / 2),
    isIntegralCurrentOn_segmentCurrent_ball_fin_two.2.1.isRectifiableCurrentOn.smul (1 / 2), ?_⟩
  rintro ⟨M, ξ, θ, hMm, _, _, hξm, hξo, hθm, hloc, hint, hTeq⟩
  let ξ₀ : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ exteriorPower.ιMulti ℝ 1 ![q - p]
  let θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
  have hThalf_eq : T_half = rectifiableIntegrationCurrent Ω (segment ℝ p q) ξ₀ θ₀ := by
    change (1 / 2 : ℝ) • segmentCurrent p q = _
    rw [hseg_eq, ← rectifiableIntegrationCurrent_smul]; congr 1; ext x; simp [θ₀]
  have hmap₀ := map_massMeasure_rectifiableIntegrationCurrent Ω hmeas_seg measurable_const
    (ξ := ξ₀) hξ₀_orth (locallyIntegrableOn_const_of_measure_eq_one Ω hμ_seg (1 / 2))
  have hmap₁ := map_massMeasure_rectifiableIntegrationCurrent Ω hMm hξm
    (hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩)
    (locallyIntegrableOn_of_locallyIntegrableOn_smul hMm hξo hθm hloc)
  rw [← hThalf_eq, hTeq] at hmap₀
  have hmeas_eq := hmap₀.symm.trans hmap₁
  rw [inter_eq_right.mpr hseg_sub] at hmeas_eq
  let I := segment ℝ p q
  have hhalf : ‖(1 / 2 : ℝ)‖ₑ = 1 / 2 := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hnull {S : Set (EuclideanSpace ℝ (Fin 2))} (hSm : MeasurableSet S) (hSI : S ⊆ I)
      (h0 : ∫⁻ x in S ∩ ((Ω : Set _) ∩ M), ‖θ x‖ₑ ∂μHE[1] = 0) : μHE[1] S = 0 := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ S) hmeas_eq
    rw [withDensity_apply _ hSm, withDensity_apply _ hSm, Measure.restrict_restrict hSm,
      Measure.restrict_restrict hSm, inter_eq_left.mpr hSI, h0, setLIntegral_const, hhalf] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hIM_zero : μHE[1] (I \ M) = 0 := hnull (hmeas_seg.diff hMm) sdiff_subset (by
    rw [show (I \ M) ∩ ((Ω : Set _) ∩ M) = ∅ by ext x; simp; tauto, Measure.restrict_empty,
      lintegral_zero_measure])
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := I ∩ (M ∩ {x | θ x = 0})
  have hZm : MeasurableSet Z := hmeas_seg.inter (hMm.inter (hθm (measurableSet_singleton 0)))
  have hZ_zero : μHE[1] Z = 0 := hnull hZm inter_subset_left (nonpos_iff_eq_zero.mp
    ((setLIntegral_mono' (hZm.inter (Ω.isOpen.measurableSet.inter hMm)) fun x hx ↦ by
      simp [show θ x = 0 from hx.1.2.2]).trans_eq lintegral_zero))
  let Pset : Set (EuclideanSpace ℝ (Fin 2)) := I ∩ (M ∩ {x | θ x ≠ 0})
  have hPm : MeasurableSet Pset :=
    hmeas_seg.inter (hMm.inter (hθm (measurableSet_singleton 0)).compl)
  have hcov : I ⊆ (I \ M) ∪ Z ∪ Pset := fun x hxI ↦ by
    by_cases hxM : x ∈ M
    · exact if hx0 : θ x = 0 then Or.inl (Or.inr ⟨hxI, hxM, hx0⟩) else Or.inr ⟨hxI, hxM, hx0⟩
    · exact Or.inl (Or.inl ⟨hxI, hxM⟩)
  have hI_le_P : μHE[1] I ≤ μHE[1] Pset := calc
    μHE[1] I ≤ μHE[1] ((I \ M) ∪ Z) + μHE[1] Pset :=
      (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ (μHE[1] (I \ M) + μHE[1] Z) + μHE[1] Pset := add_le_add (measure_union_le _ _) le_rfl
    _ = μHE[1] Pset := by rw [hIM_zero, hZ_zero, zero_add, zero_add]
  have hae_ge_one : ∀ᵐ x ∂(μHE[1].restrict (I ∩ ((Ω : Set _) ∩ M))),
      x ∈ Pset → (1 : ℝ≥0∞) ≤ ‖θ x‖ₑ := by
    rw [ae_restrict_iff' (hmeas_seg.inter (Ω.isOpen.measurableSet.inter hMm))]
    filter_upwards [hint] with x hx _ hxP
    obtain ⟨z, hz⟩ := hx hxP.2.1
    have hz0 : z ≠ 0 := by intro rfl; exact hxP.2.2 (by simpa using hz)
    have h1 : (1 : ℝ) ≤ |θ x| := by rw [hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.one_le_ofReal]
  have h_eval_I := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ I) hmeas_eq
  rw [withDensity_apply _ hmeas_seg, withDensity_apply _ hmeas_seg,
    Measure.restrict_restrict hmeas_seg, Measure.restrict_restrict hmeas_seg, inter_self,
    setLIntegral_const, hhalf] at h_eval_I
  have hsub : Pset ⊆ I ∩ ((Ω : Set _) ∩ M) := fun _ hx ↦ ⟨hx.1, hseg_sub hx.1, hx.2.1⟩
  have hge : μHE[1] I ≤ ∫⁻ x in I ∩ ((Ω : Set _) ∩ M), ‖θ x‖ₑ ∂μHE[1] := calc
    μHE[1] I ≤ μHE[1] Pset := hI_le_P
    _ = ∫⁻ x in I ∩ ((Ω : Set _) ∩ M), Pset.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μHE[1] := by
        rw [lintegral_indicator hPm, Measure.restrict_restrict hPm, inter_eq_left.mpr hsub,
          lintegral_one, Measure.restrict_apply .univ, univ_inter]
    _ ≤ ∫⁻ x in I ∩ ((Ω : Set _) ∩ M), ‖θ x‖ₑ ∂μHE[1] :=
        lintegral_mono_ae (hae_ge_one.mono fun x hx ↦ by by_cases hxP : x ∈ Pset <;> simp [hxP, hx])
  rw [← h_eval_I, hμ_seg] at hge; norm_num at hge

/-- **Smooth constant `1`-form normal non-rectifiable `1`-current witness in `B(0, 2) ⊆ ℝ²`.**
For the standard orientation `o` on `EuclideanSpace ℝ (Fin 2)` and constant `1`-form `dx₁`, the form
`1`-current `o.formCurrent Ω dx₁` on `Ω := B(0, 2)` is a normal `1`-current that is not a
rectifiable `1`-current on `Ω`. -/
theorem isNormal_and_not_isRectifiableCurrentOn_formCurrent_dx1_ball_fin_two :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    let dx₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
      fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ 0
        (EuclideanSpace.proj (0 : Fin 2))
    IsNormal (o.formCurrent Ω dx₁ :
        𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) ∧
      ¬ IsRectifiableCurrentOn 1 Ω
        (o.formCurrent Ω dx₁ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  intro Ω o dx₁
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := o.formCurrent Ω dx₁
  have hdx₁_loc : LocallyIntegrableOn dx₁ Ω volume :=
    (locallyIntegrable_const _).locallyIntegrableOn _
  have hT_apply (ζ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ)) :
      T ζ = ∫ x, ζ x ![b 1] ∂volume := by
    change o.formCurrent Ω dx₁ ζ = _
    rw [o.formCurrent_apply Ω b.toBasis rfl hdx₁_loc ζ, b.addHaar_eq_volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [show (b.toBasis : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ![b 0, b 1] by
      ext i; fin_cases i <;> rfl, wedge_apply_one_one]; simp [dx₁, b]
  have hlocal_le (U : Set (EuclideanSpace ℝ (Fin 2))) : localMass T U ≤ volume U := by
    refine localMass_le_iff.mpr fun ζ hζU hζ1 ↦ ?_
    rw [hT_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hζU h)]]
    calc ‖∫ x in U, ζ x ![b 1] ∂volume‖ₑ
        ≤ ∫⁻ x in U, ‖ζ x ![b 1]‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in U, 1 ∂volume := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact ((ζ x).le_opNorm ![b 1]).trans (by simpa [b.norm_eq_one] using hζ1 x)
      _ = volume U := by simp
  have hbdry : T ∘L extDerivCLM = 0 :=
    o.formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero (j := 1) (k := 0) Ω
      contDiffOn_const (by rw [extDeriv_const]; exact fun _ _ ↦ rfl)
  have hT_normal : IsNormal T := isNormal_succ_iff.mpr
    ⟨ne_top_of_le_ne_top measure_ball_lt_top.ne
      ((localMass_eq_mass_of_subset (f := T) (U := ball 0 2) subset_rfl).symm.trans_le
        (hlocal_le _)), by simp [hbdry]⟩
  refine ⟨hT_normal, ?_⟩
  rintro ⟨M, ξ, θ, hMm, _, hMr, hξm, hξo, hθm, hloc, hTeq⟩
  have hvolM : volume M = 0 := volume_eq_zero_of_countablyRectifiable_of_lt_finrank
    (by rw [finrank_euclideanSpace_fin]; decide) hMr
  have hfin : HasLocallyFiniteMass T := hT_normal.isLocallyNormal.hasLocallyFiniteMass
  have hmap := map_massMeasure_rectifiableIntegrationCurrent Ω hMm hξm
    (hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩)
    (locallyIntegrableOn_of_locallyIntegrableOn_smul hMm hξo hθm hloc)
  rw [← hTeq] at hmap
  have hMc_zero : massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' Mᶜ) = 0 := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Mᶜ) hmap
    rw [Measure.map_apply measurable_subtype_coe hMm.compl, withDensity_apply _ hMm.compl,
      Measure.restrict_restrict hMm.compl] at h1
    simpa [show Mᶜ ∩ ((Ω : Set _) ∩ M) = ∅ by ext x; simp; tauto] using h1
  let B := ball (0 : EuclideanSpace ℝ (Fin 2)) 2
  let K₀ := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hK₀c : IsCompact K₀ := isCompact_closedBall 0 1
  have hK₀_pos : 0 < volume K₀ := measure_closedBall_pos volume 0 one_pos
  have hK₀_le_localMass : volume K₀ ≤ localMass T B := by
    obtain ⟨ψ, hψ01, hψ1, hψB⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
      hK₀c isOpen_ball (closedBall_subset_ball (by norm_num)) Subset.rfl
    let dx₂ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ 0
        (EuclideanSpace.proj (1 : Fin 2))
    have hdx₂_norm : ‖dx₂‖ ≤ 1 := dx₂.opNorm_le_bound zero_le_one fun v ↦ by
      simpa [dx₂] using PiLp.norm_apply_le (v 0) 1
    let ζ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) :=
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ dx₂) ψ
    have hζB : tsupport ζ ⊆ B :=
      (show tsupport (fun x ↦ ψ x • dx₂) ⊆ tsupport ψ from tsupport_smul_subset_left _ _).trans hψB
    have hζ1 (x : EuclideanSpace ℝ (Fin 2)) : ‖ζ x‖ ≤ 1 := by
      change ‖ψ x • dx₂‖ ≤ 1; rw [norm_smul, Real.norm_of_nonneg (hψ01 x).1]
      exact (mul_le_mul (hψ01 x).2 hdx₂_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hTζ_ge : volume.real K₀ ≤ T ζ := by
      rw [hT_apply]; simp_rw [show ∀ x, ζ x ![b 1] = ψ x by intro x; simp [ζ, dx₂, b]]
      calc volume.real K₀ = ∫ x, K₀.indicator (fun _ ↦ (1 : ℝ)) x ∂volume := by
              rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const,
                smul_eq_mul, mul_one]
        _ ≤ ∫ x, ψ x ∂volume := integral_mono
              ((integrableOn_const hK₀c.measure_lt_top.ne).integrable_indicator
                isClosed_closedBall.measurableSet)
              (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) fun x ↦ by
              by_cases hxK : x ∈ K₀
              · rw [indicator_of_mem hxK, hψ1.self_of_nhdsSet x hxK]
              · rw [indicator_of_notMem hxK]; exact (hψ01 x).1
    have hle_enorm : ENNReal.ofReal (T ζ) ≤ ‖T ζ‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [(ENNReal.ofReal_toReal hK₀c.measure_lt_top.ne).symm]
    exact (ENNReal.ofReal_le_ofReal hTζ_ge).trans (hle_enorm.trans (enorm_le_localMass hζB hζ1))
  have h_univ_eq : massMeasure T univ =
      massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' M) := by
    have hadd := measure_add_measure_compl (μ := massMeasure T)
      (hMm.preimage measurable_subtype_coe)
    rw [show ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' M)ᶜ =
      (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' Mᶜ from rfl, hMc_zero, add_zero] at hadd
    exact hadd.symm
  have : (volume : Measure (EuclideanSpace ℝ (Fin 2))).OuterRegular := inferInstance
  obtain ⟨U₀, hMU₀, hU₀_open, hU₀_lt⟩ := M.exists_isOpen_lt_of_lt (volume K₀ / 2)
    (by rw [hvolM]; exact ENNReal.div_pos hK₀_pos.ne' (by norm_num))
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := U₀ ∩ B
  have hcontra : volume K₀ < volume K₀ / 2 := calc
    volume K₀ ≤ localMass T B := hK₀_le_localMass
    _ = massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' B) :=
        (massMeasure_preimage_coe hfin isOpen_ball).symm
    _ = massMeasure T univ := by congr 1; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    _ = massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' M) := h_univ_eq
    _ ≤ massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' U₁) :=
        measure_mono fun x hx ↦ ⟨hMU₀ hx, x.2⟩
    _ = localMass T U₁ := massMeasure_preimage_coe hfin (hU₀_open.inter isOpen_ball)
    _ ≤ volume U₁ := hlocal_le U₁
    _ ≤ volume U₀ := measure_mono inter_subset_left
    _ < volume K₀ / 2 := hU₀_lt
  exact (ENNReal.half_lt_self hK₀_pos.ne' hK₀c.measure_lt_top.ne).not_gt hcontra
end HierarchyWitnesses
end Distribution
