/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.Coarea.Integral

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Coarea Surface Integrals and Pushforward Densities for Bayesian Disintegration

Measure-theoretic and geometric prerequisites for disintegration-based Bayesian statistical
calibration on finite-dimensional Euclidean spaces:

* Weak-convergence preservation for bounded almost-everywhere continuous observables via the
  Mann–Wald–Rubin continuous mapping theorem.
* Weighted coarea identities and pushforward Radon–Nikodym densities on measurable parameter domains
  for maps that are differentiable with surjective Fréchet derivative outside a Lebesgue-null
  singular set.

All results are proved under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.tendsto_integral_of_tendsto_of_ae_continuousAt`: convergence of
  expectations $\int_X g\,\mathrm{d}\mu_i \to \int_X g\,\mathrm{d}\mu$ for bounded measurable
  $g : X \to \mathbb{R}$ continuous $\mu$-almost everywhere whenever $\mu_i \to \mu$ weakly.
* `PaperLib.MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_fiber_ae`: weighted `ℝ≥0∞`
  coarea identity on a measurable set $\Lambda \subseteq E$ outside a Lebesgue-null singular set
  $N$.
* `PaperLib.MeasureTheory.map_withDensity_eq_withDensity_fiber`: Radon–Nikodym density
  representation of the pushforward measure $Q_*(\rho\,\mathrm{vol}|_\Lambda)$ as a fiberwise
  Euclidean Hausdorff surface integral.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  DOI `10.1002/9780470316962`, ISBN `0-471-19745-9`.
* T. Butler, J. Jakeman, and T. Wildey, *Combining Push-Forward Measures and Bayes' Rule to
  Construct Consistent Solutions to Stochastic Inverse Problems*, SIAM J. Sci. Comput., 2018,
  DOI `10.1137/16m1087229`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press,
  2025, §3.4, DOI `10.1201/9781003583004`, ISBN `978-1-032-94644-3`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`, ISBN `978-3-030-61871-1`.

## Tags

Bayesian calibration, coarea formula, disintegration, weak convergence
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PaperLib

namespace ProbabilityTheory

/-! ### Bounded almost-everywhere continuous convergence under weak convergence -/

section WeakConvergence

variable {ι X : Type*} {L : Filter ι} [L.IsCountablyGenerated]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]

/-- If probability measures `μs i` converge weakly to `μ` along a countably generated filter `L`,
and `g : X → ℝ` is measurable, bounded by `C`, and continuous `μ`-almost everywhere, then
`∫ x, g x ∂(μs i)` converges to `∫ x, g x ∂μ`. -/
theorem tendsto_integral_of_tendsto_of_ae_continuousAt
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto μs L (𝓝 μ)) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt g x) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure X)) L (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  let gIcc : X → Icc (-C) C := fun x ↦ ⟨g x, abs_le.mp (hC x)⟩
  have hgIcc : Measurable gIcc := hg.subtype_mk
  have hcontIcc : ∀ᵐ x ∂(μ : Measure X), ContinuousAt gIcc x :=
    hcont.mono fun _ hx ↦ hx.codRestrict (fun y ↦ abs_le.mp (hC y))
  have hmap : Tendsto (fun i ↦ (μs i).map gIcc) L (𝓝 (μ.map gIcc)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hlim hgIcc hcontIcc
  let incl : Icc (-C) C →ᵇ ℝ :=
    { toFun := Subtype.val
      continuous_toFun := continuous_subtype_val
      map_bounded' := ⟨2 * C, fun x y ↦ by
        calc
          dist (x : ℝ) (y : ℝ) = |(x : ℝ) - (y : ℝ)| := Real.dist_eq _ _
          _ ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub _ _
          _ ≤ C + C := add_le_add (abs_le.mpr x.2) (abs_le.mpr y.2)
          _ = 2 * C := (two_mul C).symm⟩ }
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap) incl
  have heq (ν : ProbabilityMeasure X) :
      ∫ y, incl y ∂((ν.map gIcc : ProbabilityMeasure (Icc (-C) C)) : Measure (Icc (-C) C)) =
        ∫ x, g x ∂(ν : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map ν,
      integral_map hgIcc.aemeasurable incl.continuous.aestronglyMeasurable]
    rfl
  simpa only [heq] using hint

end WeakConvergence

end ProbabilityTheory

namespace MeasureTheory

/-! ### Coarea surface integrals and pushforward densities -/

section CoareaSubmersion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Weighted `ℝ≥0∞` coarea identity with an admissible singular set.** If `Q : E → F` is
differentiable with surjective derivative on `Λ \ N` and admits a within-derivative on the
Lebesgue-null set `Λ ∩ N`, then integrating a measurable weight `g` times the coarea Jacobian
`(fderiv ℝ Q x).adjoint.normDet` over `Λ` equals the iterated fiber integral with respect to
`(dim E - dim F)`-dimensional normalized Euclidean Hausdorff measure. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_fiber_ae
    {Q : E → F} {Λ N : Set E} {f' : E → E →L[ℝ] F}
    (hQ : Measurable Q) (hΛ : MeasurableSet Λ) (hN : MeasurableSet N) (hN_vol : volume N = 0)
    (hd : ∀ x ∈ Λ \ N, DifferentiableAt ℝ Q x)
    (hsurj : ∀ x ∈ Λ \ N, Function.Surjective (fderiv ℝ Q x))
    (hdN : ∀ x ∈ Λ ∩ N, HasFDerivWithinAt Q (f' x) (Λ ∩ N) x)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Λ, ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet * g x =
      ∫⁻ y, ∫⁻ x in Λ ∩ Q ⁻¹' {y}, g x ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
  have hnull_int : volume (Λ ∩ N) = 0 := measure_mono_null inter_subset_right hN_vol
  have hlhs : ∫⁻ x in Λ, ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet * g x =
      ∫⁻ x in Λ \ N, ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet * g x :=
    setLIntegral_congr (sdiff_ae_eq_self.mpr hnull_int).symm
  have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (hΛ.diff hN).nullMeasurableSet hd hsurj hg
  have hfib_null :=
    ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_hasFDerivWithinAt hnull_int hdN
  rw [hlhs, hcoarea]
  refine lintegral_congr_ae (hfib_null.mono fun y hy ↦ ?_)
  dsimp only
  have hfib_split : Λ ∩ Q ⁻¹' {y} = ((Λ \ N) ∩ Q ⁻¹' {y}) ∪ ((Λ ∩ N) ∩ Q ⁻¹' {y}) := by
    rw [← union_inter_distrib_right, sdiff_union_inter]
  conv_rhs => rw [hfib_split]
  rw [lintegral_union ((hΛ.inter hN).inter (hQ (measurableSet_singleton y)))
    (disjoint_sdiff_inter.mono inter_subset_left inter_subset_left),
    setLIntegral_measure_zero _ _ hy, add_zero]

/-- **Pushforward Radon–Nikodym density via coarea.** Under the coarea submersion hypotheses on
`Λ`, for any measurable weight `w : E → ℝ≥0∞`, the pushforward of
`(volume.restrict Λ).withDensity w` by `Q` has density
`y ↦ ∫⁻ x in Λ ∩ Q ⁻¹' {y}, w x / ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet` with respect to
`volume` on `F`. -/
theorem map_withDensity_eq_withDensity_fiber
    {Q : E → F} {Λ N : Set E} {f' : E → E →L[ℝ] F}
    (hQ : Measurable Q) (hΛ : MeasurableSet Λ) (hN : MeasurableSet N) (hN_vol : volume N = 0)
    (hd : ∀ x ∈ Λ \ N, DifferentiableAt ℝ Q x)
    (hsurj : ∀ x ∈ Λ \ N, Function.Surjective (fderiv ℝ Q x))
    (hdN : ∀ x ∈ Λ ∩ N, HasFDerivWithinAt Q (f' x) (Λ ∩ N) x)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    ((volume.restrict Λ).withDensity w).map Q =
      volume.withDensity fun y ↦
        ∫⁻ x in Λ ∩ Q ⁻¹' {y}, w x / ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet
          ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
  ext B hB
  rw [Measure.map_apply hQ hB, withDensity_apply _ hB, withDensity_apply _ (hQ hB),
    Measure.restrict_restrict (hQ hB), inter_comm (Q ⁻¹' B) Λ]
  -- Step 1: Apply the weighted coarea formula to the masked density `g`.
  have hJ : Measurable fun x ↦ ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet :=
    ENNReal.measurable_ofReal.comp (ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ Q)))
  let g : E → ℝ≥0∞ := (Q ⁻¹' B).indicator fun x ↦
    w x / ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet
  have hg : Measurable g := (hw.div hJ).indicator (hQ hB)
  have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_fiber_ae hQ hΛ hN hN_vol hd hsurj hdN hg
  -- Step 2: Cancel the positive coarea Jacobian on the regular locus `Λ \ N`.
  have hlhs : ∫⁻ x in Λ ∩ Q ⁻¹' B, w x =
      ∫⁻ x in Λ, ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet * g x := by
    have hnull_int : volume (Λ ∩ N) = 0 := measure_mono_null inter_subset_right hN_vol
    have hsplit1 : (Λ \ N) ∩ Q ⁻¹' B =ᵐ[volume] Λ ∩ Q ⁻¹' B := by
      rw [← inter_sdiff_right_comm]
      exact sdiff_ae_eq_self.mpr
        (measure_mono_null (by rw [inter_right_comm]; exact inter_subset_left) hnull_int)
    rw [← setLIntegral_congr hsplit1, inter_comm (Λ \ N) (Q ⁻¹' B),
      ← Measure.restrict_restrict (hQ hB), ← lintegral_indicator (hQ hB),
      setLIntegral_congr (sdiff_ae_eq_self.mpr hnull_int).symm]
    refine setLIntegral_congr_fun (hΛ.diff hN) fun x hx ↦ ?_
    dsimp only [g]
    by_cases hxB : x ∈ Q ⁻¹' B
    · rw [indicator_of_mem hxB, indicator_of_mem hxB]
      have hpos : 0 < (fderiv ℝ Q x).adjoint.normDet :=
        LinearMap.normDet_adjoint_pos_iff.mpr (hsurj x hx)
      rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
    · rw [indicator_of_notMem hxB, indicator_of_notMem hxB, mul_zero]
  -- Step 3: Pull the indicator of `Q ⁻¹' B` outside each fiber integral `Λ ∩ Q ⁻¹' {y}`.
  have hrhs : ∫⁻ y in B,
      (∫⁻ x in Λ ∩ Q ⁻¹' {y}, w x / ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet
        ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) =
      ∫⁻ y, ∫⁻ x in Λ ∩ Q ⁻¹' {y}, g x ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [g]
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]
      refine setLIntegral_congr_fun (hΛ.inter (hQ (measurableSet_singleton y))) fun x hx ↦ ?_
      have hxy : Q x = y := hx.2
      exact (indicator_of_mem (by rwa [mem_preimage, hxy])
        (fun x ↦ w x / ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet)).symm
    · rw [indicator_of_notMem hyB]
      refine ((setLIntegral_congr_fun (hΛ.inter (hQ (measurableSet_singleton y))) fun x hx ↦
        indicator_of_notMem (s := Q ⁻¹' B) (fun h' ↦ hyB (hx.2 ▸ h'))
          (fun x ↦ w x / ENNReal.ofReal (fderiv ℝ Q x).adjoint.normDet)).trans
        lintegral_zero).symm
  rw [hlhs, hcoarea, hrhs]

end CoareaSubmersion

end MeasureTheory

end PaperLib
