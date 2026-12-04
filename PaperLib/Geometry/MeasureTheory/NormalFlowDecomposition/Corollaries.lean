module

public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.AcyclicDecomposition
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.Basic
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.BranchedTransportExistence
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.CurveMultiplicity
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.GilbertRepresentation
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.RectifiableStructure
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Corollaries of Normal Flow Decomposition, Šilhavý Structure, and Branched Transport

Standard `@[megatheorem_corollary]` consequences derived from `smirnov_acyclic_decomposition`,
`silhavy_divergenceMeasure_decomposition`, and `brancolini_wirth_gilbert_representation`, together
with the standard-axioms support-localization corollary `inf_branchedTransportCost_eq_supported`
from `brancolini_wirth_exists_minimizer` and the machinery in
`PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.{Basic,CurveMultiplicity}`:

1. **Full Šilhavý decomposition (`PaperLib.Geometry.MeasureTheory.exists_silhavy_decomposition`,
   `PaperLib.Geometry.MeasureTheory.silhavy_decomposition_rel_set`)**:
   for every $F \in \mathcal{DM}^n(\mathbb{R}^n)$, constructs $S = S_{|F|}$, $\xi =
   d(F \llcorner S)/d(\mathcal{H}^1 \llcorner S)$, and $F^\perp = F \llcorner S^c$ satisfying
   $F = (\mathcal{H}^1 \llcorner S) \cdot \xi + F^\perp$,
   $|F| = (\mathcal{H}^1 \llcorner S) \cdot \|\xi\| + |F^\perp|$, $\mathcal{H}^1$-diffuseness
   of $F^\perp$, and almost-everywhere tangency of $\xi$ to $S$; also provides the decomposition
   relative to any Borel countably $1$-rectifiable set $T$.
2. **General Gilbert representation
   (`PaperLib.Geometry.MeasureTheory.branchedTransportCost_eq_of_decomp`,
   `PaperLib.Geometry.MeasureTheory.integrable_cost_of_branchedTransportCost_lt_top`)**:
   extends the Gilbert representation from the canonical Šilhavý decomposition to any admissible
   decomposition $F = (\mathcal{H}^1 \llcorner S) \cdot \xi + F^\perp$ with $S$ Borel countably
   $1$-rectifiable and $F^\perp$ $\mathcal{H}^1$-diffuse, and deduces integrability of
   $\tau(\|\xi\|)$ on $S$ whenever $\mathcal{J}^{\tau, \mu_+, \mu_-}[F] < \infty$.
3. **Support localization of the infimum
   (`PaperLib.Geometry.MeasureTheory.inf_branchedTransportCost_eq_supported`)**:
   proves that the infimum of $\mathcal{J}^{\tau, \mu_+, \mu_-}$ over all admissible fluxes in
   $\mathbb{R}^n$ equals the infimum over fluxes supported in a compact convex set $K$ carrying
   $\mu_+$ and $\mu_-$.
4. **Acyclic upper-semicontinuous mass density
   (`PaperLib.Geometry.MeasureTheory.exists_acyclic_usc_massDensity_le`)**:
   given any compactly supported admissible flux $G$ of finite cost, produces an admissible flux
   $F$ supported in $K$ with no larger cost and an admissible decomposition $F = (\mathcal{H}^1
   \llcorner S) \cdot \xi + F^\perp$ such that $S = \{x \in K \mid \|\xi(x)\| > 0\}$ is Borel
   countably $1$-rectifiable, $\|\xi\| \le 1$ on $S$, $\|\xi\|$ is upper semicontinuous on $S$,
   and every superlevel set $\{x \in S \mid m \le \|\xi(x)\|\}$ ($m > 0$) is closed with finite
   $\mathcal{H}^1$-measure.
5. **Skorohod irrigation pattern
   (`PaperLib.Geometry.MeasureTheory.exists_irrigationPattern_of_smirnov`)**:
   pulls back the Smirnov curve probability measure $\eta$ to a measurable irrigation pattern
   $\Phi : [0, 1] \to C([0, 1], \mathbb{R}^n)$ via Janson's unit-interval realization
   (`MeasureTheory.Measure.exists_measurePreserving_from_unitInterval`).

## Main declarations

- `PaperLib.Geometry.MeasureTheory.exists_silhavy_decomposition`
- `PaperLib.Geometry.MeasureTheory.silhavy_decomposition_rel_set`
- `PaperLib.Geometry.MeasureTheory.branchedTransportCost_eq_of_decomp`
- `PaperLib.Geometry.MeasureTheory.integrable_cost_of_branchedTransportCost_lt_top`
- `PaperLib.Geometry.MeasureTheory.inf_branchedTransportCost_eq_supported`
- `PaperLib.Geometry.MeasureTheory.exists_acyclic_usc_massDensity_le`
- `PaperLib.Geometry.MeasureTheory.exists_irrigationPattern_of_smirnov`
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

/-! ### Section 1: Full Šilhavý Decomposition and Relative Decomposition -/

section SilhavyCorollaries

variable {n : ℕ}

/-- **Full Šilhavý Decomposition Corollary.** Every divergence-measure vector field
$F \in \mathcal{DM}^n(\mathbb{R}^n)$ decomposes as $F = (\mathcal{H}^1 \llcorner S) \cdot \xi
+ F^\perp$ with $S = S_{|F|}$ Borel countably $1$-rectifiable, $\xi$ Bochner integrable on $S$
and tangent to every finite-$\mathcal{H}^1$ measurable subset $T \subseteq S$ $\mathcal{H}^1$-a.e.,
$F^\perp$ bounded-variation and $\mathcal{H}^1$-diffuse with $F^\perp \llcorner S = 0$, and total
variation $|F| = (\mathcal{H}^1 \llcorner S) \cdot \|\xi\| + |F^\perp|$. -/
@[megatheorem_corollary]
theorem exists_silhavy_decomposition
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hF : IsDivMeasureField F) :
    let S := densitySupport1 F.variation
    let ξ := vectorRNDeriv (F.restrict S) (μHE[1].restrict S)
    let Fperp := F.restrict Sᶜ
    MeasurableSet S ∧
      TauCeti.CountablyRectifiable 1 S ∧
      Integrable ξ (μHE[1].restrict S) ∧
      VectorMeasure.HasBoundedVariation Fperp ∧
      IsH1Diffuse Fperp ∧
      Fperp.restrict S = 0 ∧
      F = (μHE[1].restrict S).withDensityᵥ ξ + Fperp ∧
      F.variation = (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) + Fperp.variation ∧
      (∀ (T : Set (EuclideanSpace ℝ (Fin n))),
        MeasurableSet T → T ⊆ S → μHE[1] T < ⊤ →
          ∀ᵐ x ∂μHE[1].restrict T,
            ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
              IsApproximateTangentPlaneAt 1 T x P ∧ ξ x ∈ P) := by
  intro S ξ Fperp
  have hS_meas : MeasurableSet S := measurableSet_densitySupport1 F.variation
  obtain ⟨hS_rect, hFS_ac, htan⟩ := silhavy_divergenceMeasure_decomposition hF
  have hsf : SigmaFinite (μHE[1].restrict S) :=
    sigmaFinite_euclideanHausdorffMeasure_restrict_of_countablyRectifiable hS_meas hS_rect
  have hF_bv := hF.hasBoundedVariation
  have hFperp_bv : VectorMeasure.HasBoundedVariation Fperp := by
    rw [VectorMeasure.hasBoundedVariation_iff_isFiniteMeasure_variation]
    exact isFiniteMeasure_of_le F.variation
      (VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self)
  have hFperp_diff : IsH1Diffuse Fperp := isH1Diffuse_restrict_compl_densitySupport1 F
  have hFperp_S : Fperp.restrict S = 0 := by
    rw [show Fperp = F.restrict Sᶜ from rfl,
      VectorMeasure.restrict_restrict (v := F) hS_meas hS_meas.compl,
      inter_compl_self, VectorMeasure.restrict_empty]
  have hwd_eq : (μHE[1].restrict S).withDensityᵥ ξ = F.restrict S :=
    withDensityᵥ_vectorRNDeriv (F.restrict S) (μHE[1].restrict S) hFS_ac
  have hF_split : F = (μHE[1].restrict S).withDensityᵥ ξ + Fperp := by
    rw [hwd_eq]
    exact (VectorMeasure.restrict_add_restrict_compl (v := F) hS_meas).symm
  have hvar_split : F.variation =
      (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) + Fperp.variation := by
    have h1 :=
      variation_eq_withDensity_enorm_vectorRNDeriv (F.restrict S) (μHE[1].restrict S) hFS_ac
    rw [← h1, VectorMeasure.variation_restrict hS_meas,
      VectorMeasure.variation_restrict hS_meas.compl]
    exact (Measure.restrict_add_restrict_compl (μ := F.variation) hS_meas).symm
  exact ⟨hS_meas, hS_rect, integrable_vectorRNDeriv _ _, hFperp_bv, hFperp_diff, hFperp_S,
    hF_split, hvar_split, htan⟩

/-- **Relative Šilhavý Decomposition Corollary.** Given $F \in \mathcal{DM}^n(\mathbb{R}^n)$ and
any Borel countably $1$-rectifiable set $T \subseteq \mathbb{R}^n$, $F$ decomposes as
$F = (\mathcal{H}^1 \llcorner T) \cdot \xi_T + F \llcorner T^c$ with $\xi_T$ integrable on $T$,
$(F \llcorner T^c) \llcorner T = 0$, and $|F| = (\mathcal{H}^1 \llcorner T) \cdot \|\xi_T\| +
|F \llcorner T^c|$. -/
@[megatheorem_corollary]
theorem silhavy_decomposition_rel_set
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hF : IsDivMeasureField F) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_meas : MeasurableSet T) (hT_rect : TauCeti.CountablyRectifiable 1 T) :
    let ξT := vectorRNDeriv (F.restrict T) (μHE[1].restrict T)
    Integrable ξT (μHE[1].restrict T) ∧
      (F.restrict Tᶜ).restrict T = 0 ∧
      F = (μHE[1].restrict T).withDensityᵥ ξT + F.restrict Tᶜ ∧
      F.variation =
        (μHE[1].restrict T).withDensity (fun x ↦ ‖ξT x‖ₑ) + (F.restrict Tᶜ).variation := by
  intro ξT
  obtain ⟨_, _, _, _, hFperp_diff, _, _, hvar_S, _⟩ := exists_silhavy_decomposition hF
  have hsfT : SigmaFinite (μHE[1].restrict T) :=
    sigmaFinite_euclideanHausdorffMeasure_restrict_of_countablyRectifiable hT_meas hT_rect
  have hFT_ac : (F.restrict T).variation ≪ μHE[1].restrict T := by
    intro B hB_null
    have hBT_H1 : μHE[1] (B ∩ T) = 0 := by rwa [Measure.restrict_apply' hT_meas] at hB_null
    let M := toMeasurable μHE[1] (B ∩ T)
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable μHE[1] (B ∩ T)
    have hM_H1 : μHE[1] M = 0 := by rw [measure_toMeasurable]; exact hBT_H1
    have hF_M : F.variation M = 0 := by
      rw [hvar_S, add_apply,
        (isH1Diffuse_def _).mp hFperp_diff M hM_meas (hM_H1.symm ▸ ENNReal.zero_lt_top), add_zero,
        withDensity_apply _ hM_meas]
      have hM_S : (μHE[1].restrict (densitySupport1 F.variation)) M = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_le_self M).trans_eq hM_H1)
      rw [Measure.restrict_eq_zero.mpr hM_S, lintegral_zero_measure]
    rw [VectorMeasure.variation_restrict hT_meas, Measure.restrict_apply' hT_meas]
    exact measure_mono_null (subset_toMeasurable μHE[1] (B ∩ T)) hF_M
  have hwd : (μHE[1].restrict T).withDensityᵥ ξT = F.restrict T :=
    withDensityᵥ_vectorRNDeriv (F.restrict T) (μHE[1].restrict T) hFT_ac
  have hvarT : (F.restrict T).variation = (μHE[1].restrict T).withDensity (fun x ↦ ‖ξT x‖ₑ) :=
    variation_eq_withDensity_enorm_vectorRNDeriv (F.restrict T) (μHE[1].restrict T) hFT_ac
  refine ⟨integrable_vectorRNDeriv _ _, ?_, ?_, ?_⟩
  · rw [VectorMeasure.restrict_restrict (v := F) hT_meas hT_meas.compl, inter_compl_self,
      VectorMeasure.restrict_empty]
  · rw [hwd]; exact (VectorMeasure.restrict_add_restrict_compl (v := F) hT_meas).symm
  · rw [← hvarT, VectorMeasure.variation_restrict hT_meas,
      VectorMeasure.variation_restrict hT_meas.compl]
    exact (Measure.restrict_add_restrict_compl (μ := F.variation) hT_meas).symm

end SilhavyCorollaries

/-! ### Section 2: General Gilbert Representation and Support Localization -/

section GilbertCorollaries

variable {n : ℕ}

/-- Uniqueness of admissible $(\mathcal{H}^1 \llcorner S) \cdot \xi + F^\perp$ decompositions. -/
private lemma admissible_decomp_unique
    {F Fperp₁ Fperp₂ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hS₁_meas : MeasurableSet S₁) (hS₁_rect : TauCeti.CountablyRectifiable 1 S₁)
    (hS₂_meas : MeasurableSet S₂) (hS₂_rect : TauCeti.CountablyRectifiable 1 S₂)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ₁_int : Integrable ξ₁ (μHE[1].restrict S₁))
    (hξ₂_int : Integrable ξ₂ (μHE[1].restrict S₂))
    (hdiff₁ : IsH1Diffuse Fperp₁) (hdiff₂ : IsH1Diffuse Fperp₂)
    (hF₁ : F = (μHE[1].restrict S₁).withDensityᵥ ξ₁ + Fperp₁)
    (hF₂ : F = (μHE[1].restrict S₂).withDensityᵥ ξ₂ + Fperp₂) :
    Fperp₁ = Fperp₂ ∧
      ∀ᵐ x ∂μHE[1].restrict (S₁ ∪ S₂), S₁.indicator ξ₁ x = S₂.indicator ξ₂ x := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := S₁ ∪ S₂
  have hU_meas : MeasurableSet U := hS₁_meas.union hS₂_meas
  have hU_rect : TauCeti.CountablyRectifiable 1 U := hS₁_rect.union hS₂_rect
  have hsfU : SigmaFinite (μHE[1].restrict U) :=
    sigmaFinite_euclideanHausdorffMeasure_restrict_of_countablyRectifiable hU_meas hU_rect
  have hFperp₁_U : Fperp₁.restrict U = 0 := by
    rw [← VectorMeasure.variation_eq_zero, VectorMeasure.variation_restrict hU_meas,
      Measure.restrict_eq_zero]
    exact hdiff₁.variation_eq_zero_of_countablyRectifiable hU_meas hU_rect
  have hFperp₂_U : Fperp₂.restrict U = 0 := by
    rw [← VectorMeasure.variation_eq_zero, VectorMeasure.variation_restrict hU_meas,
      Measure.restrict_eq_zero]
    exact hdiff₂.variation_eq_zero_of_countablyRectifiable hU_meas hU_rect
  have hwd_compl : ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (ξ : _ → EuclideanSpace ℝ (Fin n)),
      MeasurableSet S → S ⊆ U → Integrable ξ (μHE[1].restrict S) →
      ((μHE[1].restrict S).withDensityᵥ ξ).restrict Uᶜ = 0 := by
    intro S ξ hS hSU hξ
    ext B hB i
    have hvec : (((μHE[1].restrict S).withDensityᵥ ξ).restrict Uᶜ) B = 0 := by
      rw [VectorMeasure.restrict_apply _ hU_meas.compl hB,
        withDensityᵥ_apply hξ (hB.inter hU_meas.compl),
        Measure.restrict_restrict (hB.inter hU_meas.compl)]
      have hempty : B ∩ Uᶜ ∩ S = ∅ := by
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        intro h hxS; exact h.2 (hSU hxS)
      rw [hempty, Measure.restrict_empty, integral_zero_measure]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hvec
  have hFperp_eq : Fperp₁ = Fperp₂ := by
    have hUc : F.restrict Uᶜ = Fperp₁.restrict Uᶜ := by
      rw [hF₁, VectorMeasure.restrict_add, hwd_compl S₁ ξ₁ hS₁_meas subset_union_left hξ₁_int,
        zero_add]
    have hUc2 : F.restrict Uᶜ = Fperp₂.restrict Uᶜ := by
      rw [hF₂, VectorMeasure.restrict_add, hwd_compl S₂ ξ₂ hS₂_meas subset_union_right hξ₂_int,
        zero_add]
    have h1 := (VectorMeasure.restrict_add_restrict_compl (v := Fperp₁) hU_meas).symm
    have h2 := (VectorMeasure.restrict_add_restrict_compl (v := Fperp₂) hU_meas).symm
    rw [hFperp₁_U, zero_add] at h1
    rw [hFperp₂_U, zero_add] at h2
    rw [h1, h2, ← hUc, hUc2]
  have hwd_ind : ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (ξ : _ → EuclideanSpace ℝ (Fin n)),
      MeasurableSet S → S ⊆ U → Integrable ξ (μHE[1].restrict S) →
      Integrable (S.indicator ξ) (μHE[1].restrict U) ∧
        (μHE[1].restrict S).withDensityᵥ ξ = (μHE[1].restrict U).withDensityᵥ (S.indicator ξ) := by
    intro S ξ hS hSU hξ
    have hintU : Integrable (S.indicator ξ) (μHE[1].restrict U) := by
      rw [integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS,
        inter_eq_left.mpr hSU]
      exact hξ
    refine ⟨hintU, ?_⟩
    ext B hB i
    have hvec : ((μHE[1].restrict S).withDensityᵥ ξ) B =
        ((μHE[1].restrict U).withDensityᵥ (S.indicator ξ)) B := by
      rw [withDensityᵥ_apply hξ hB, withDensityᵥ_apply hintU hB,
        setIntegral_indicator hS, Measure.restrict_restrict hB,
        Measure.restrict_restrict (hB.inter hS), inter_assoc, inter_eq_left.mpr hSU]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hvec
  obtain ⟨hξ₁U, hwd₁U⟩ := hwd_ind S₁ ξ₁ hS₁_meas subset_union_left hξ₁_int
  obtain ⟨hξ₂U, hwd₂U⟩ := hwd_ind S₂ ξ₂ hS₂_meas subset_union_right hξ₂_int
  have hwd_eq : (μHE[1].restrict U).withDensityᵥ (S₁.indicator ξ₁) =
      (μHE[1].restrict U).withDensityᵥ (S₂.indicator ξ₂) := by
    have hEq := hF₁.symm.trans hF₂
    rw [hFperp_eq] at hEq
    have hcancel := add_right_cancel hEq
    rwa [hwd₁U, hwd₂U] at hcancel
  have hae : ∀ᵐ x ∂μHE[1].restrict U, S₁.indicator ξ₁ x = S₂.indicator ξ₂ x := by
    have hsub0 : (μHE[1].restrict U).withDensityᵥ (S₁.indicator ξ₁ - S₂.indicator ξ₂) = 0 := by
      rw [withDensityᵥ_sub hξ₁U hξ₂U, hwd_eq, sub_self]
    have hvar0 : (μHE[1].restrict U).withDensity
        (fun x ↦ ‖S₁.indicator ξ₁ x - S₂.indicator ξ₂ x‖ₑ) = 0 := by
      have hv := Measure.variation_withDensityᵥ (hξ₁U.sub hξ₂U)
      rw [hsub0, VectorMeasure.variation_zero] at hv
      exact hv.symm
    have h0' : (μHE[1].restrict U).withDensity
        (fun x ↦ ‖S₁.indicator ξ₁ x - S₂.indicator ξ₂ x‖ₑ) =
        (μHE[1].restrict U).withDensity (fun _ ↦ 0) := by
      simpa using hvar0
    have hae0 := (withDensity_eq_iff_of_sigmaFinite
      (hξ₁U.sub hξ₂U).aestronglyMeasurable.eNorm measurable_const.aemeasurable).mp h0'
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (eNorm_eq_zero.mp hx)
  exact ⟨hFperp_eq, hae⟩

/-- **General Gilbert Representation Corollary (Brancolini–Wirth 2018, Prop. 2.32).** For a
nondecreasing concave cost $\tau$ with $\tau(0) = 0$, compact convex $K$, probability measures
$\mu_+, \mu_-$ supported on $K$, and any admissible flux $F$ supported on $K$ written as $F =
(\mathcal{H}^1 \llcorner S) \cdot \xi + F^\perp$ with $S$ Borel countably $1$-rectifiable,
$\xi$ integrable on $S$, and $F^\perp$ $\mathcal{H}^1$-diffuse, the branched transport cost equals
$\int_S \tau(\|\xi\|) \, d\mathcal{H}^1 + \tau'(0) \, |F^\perp|(\mathbb{R}^n)$. -/
@[megatheorem_corollary]
theorem branchedTransportCost_eq_of_decomp
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0)
    {F Fperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasDistDiv F μp μm) (hFK : F.variation Kᶜ = 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_rect : TauCeti.CountablyRectifiable 1 S)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ_int : Integrable ξ (μHE[1].restrict S))
    (hFperp_diff : IsH1Diffuse Fperp)
    (hF_eq : F = (μHE[1].restrict S).withDensityᵥ ξ + Fperp) :
    let τ'0 : ℝ≥0∞ := ⨆ m : {m : ℝ // 0 < m}, ENNReal.ofReal (τ m.1 / m.1)
    branchedTransportCost τ μp μm F =
      ∫⁻ x in S, ENNReal.ofReal (τ ‖ξ x‖) ∂μHE[1] + τ'0 * Fperp.variation univ := by
  intro τ'0
  have hrep := brancolini_wirth_gilbert_representation
    hτ0 hτ_mono hτ_conc hK_comp hK_conv hμp hμm F hdiv hFK
  obtain ⟨hS₀_meas, hS₀_rect, hξ₀_int, _, hFperp₀_diff, _, hF₀_eq, _, _⟩ :=
    exists_silhavy_decomposition hdiv.isDivMeasureField
  set S₀ := densitySupport1 F.variation
  set ξ₀ := vectorRNDeriv (F.restrict S₀) (μHE[1].restrict S₀)
  obtain ⟨hFperp_eq, hae_ind⟩ := admissible_decomp_unique
    hS₀_meas hS₀_rect hS_meas hS_rect hξ₀_int hξ_int hFperp₀_diff hFperp_diff hF₀_eq hF_eq
  rw [hrep, hFperp_eq]
  congr 1
  have hind_int : ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (f : _ → EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → A ⊆ S₀ ∪ S →
      ∫⁻ x in A, ENNReal.ofReal (τ ‖f x‖) ∂μHE[1] =
        ∫⁻ x in S₀ ∪ S, ENNReal.ofReal (τ ‖A.indicator f x‖) ∂μHE[1] := by
    intro A f hA hAU
    have hfun : (fun x ↦ ENNReal.ofReal (τ ‖A.indicator f x‖)) =
        A.indicator (fun x ↦ ENNReal.ofReal (τ ‖f x‖)) := by
      funext x; by_cases hx : x ∈ A
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, hτ0]
    rw [hfun, lintegral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.mpr hAU]
  rw [hind_int S₀ ξ₀ hS₀_meas subset_union_left, hind_int S ξ hS_meas subset_union_right]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_ind] with x hx
  rw [hx]

/-- **Integrability of cost density.** Under the hypotheses of
`branchedTransportCost_eq_of_decomp`, if $\mathcal{J}^{\tau, \mu_+, \mu_-}[F] < \infty$, then
$x \mapsto \tau(\|\xi(x)\|)$ is integrable with respect to $\mathcal{H}^1 \llcorner S$. -/
@[megatheorem_corollary]
theorem integrable_cost_of_branchedTransportCost_lt_top
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0)
    {F Fperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasDistDiv F μp μm) (hFK : F.variation Kᶜ = 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_rect : TauCeti.CountablyRectifiable 1 S)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ_int : Integrable ξ (μHE[1].restrict S))
    (hFperp_diff : IsH1Diffuse Fperp)
    (hF_eq : F = (μHE[1].restrict S).withDensityᵥ ξ + Fperp)
    (hcost : branchedTransportCost τ μp μm F < ⊤) :
    Integrable (fun x ↦ τ ‖ξ x‖) (μHE[1].restrict S) := by
  have hrep := branchedTransportCost_eq_of_decomp hτ0 hτ_mono hτ_conc hK_comp hK_conv hμp hμm
    hdiv hFK hS_meas hS_rect hξ_int hFperp_diff hF_eq
  have hlint_lt : ∫⁻ x in S, ENNReal.ofReal (τ ‖ξ x‖) ∂μHE[1] < ⊤ :=
    (le_self_add.trans_eq hrep.symm).trans_lt hcost
  have hτ_mono' : Monotone (fun t : ℝ ↦ τ (max 0 t)) := fun a b hab ↦
    hτ_mono (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)
  have hτ_meas : Measurable (fun t : ℝ ↦ τ (max 0 t)) := hτ_mono'.measurable
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ τ ‖ξ x‖) (μHE[1].restrict S) := by
    have h1 : (fun x ↦ τ ‖ξ x‖) = (fun t : ℝ ↦ τ (max 0 t)) ∘ (fun x ↦ ‖ξ x‖) := by
      funext x; simp
    rw [h1]
    exact (hτ_meas.comp_aemeasurable
      hξ_int.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable
  refine ⟨hcomp_meas, ?_⟩
  rw [HasFiniteIntegral]
  have hnonneg : ∀ x, 0 ≤ τ ‖ξ x‖ := fun x ↦
    hτ0 ▸ hτ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
  have hEq : (fun x ↦ ‖τ ‖ξ x‖‖ₑ) = fun x ↦ ENNReal.ofReal (τ ‖ξ x‖) := by
    funext x
    rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg x)]
  rwa [hEq]

/-- **Support Localization of the Infimum (Brancolini–Wirth 2018, Lem. 2.4).** When $\mu_+, \mu_-$
are probability measures supported on a compact convex set $K \subseteq \mathbb{R}^n$, the infimum
of $\mathcal{J}^{\tau, \mu_+, \mu_-}$ over all admissible fluxes on $\mathbb{R}^n$ equals the
infimum over admissible fluxes supported on $K$. -/
theorem inf_branchedTransportCost_eq_supported
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0) :
    (⨅ (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (_ : HasDistDiv F μp μm), branchedTransportCost τ μp μm F) =
      ⨅ (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (_ : HasDistDiv F μp μm) (_ : F.variation Kᶜ = 0),
        branchedTransportCost τ μp μm F := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun F hdiv ↦ le_iInf fun _ ↦ iInf₂_le F hdiv
  · by_cases htop : (⨅ (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (_ : HasDistDiv F μp μm), branchedTransportCost τ μp μm F) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨F, hdiv, hFK, hmin⟩ := brancolini_wirth_exists_minimizer
        hτ0 hτ_mono hτ_conc hK_comp hK_conv hμp hμm (lt_top_iff_ne_top.mpr htop)
      rw [← hmin]
      exact iInf₂_le_of_le F hdiv (iInf_le _ hFK)

end GilbertCorollaries

/-! ### Section 3: Acyclic Upper-Semicontinuous Mass Density -/

section AcyclicMassDensity

variable {n : ℕ}

/-- **Acyclic Upper-Semicontinuous Mass Density Corollary.** Given any admissible flux $G$
supported on a compact convex set $K$, there exist an admissible flux $F$ supported on $K$ with no
larger cost and an admissible decomposition $F = (\mathcal{H}^1 \llcorner S) \cdot \xi + F^\perp$
with $S \subseteq K$ Borel countably $1$-rectifiable, $S = \{x \in K \mid \|\xi(x)\| > 0\}$,
$\|\xi\| \le 1$ on $S$, $\|\xi\|$ upper semicontinuous on $S$, and every superlevel set
$\{x \in S \mid m \le \|\xi(x)\|\}$ ($m > 0$) closed with finite $\mathcal{H}^1$-measure. -/
@[megatheorem_corollary]
theorem exists_acyclic_usc_massDensity_le
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0)
    {G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hG_div : HasDistDiv G μp μm) (hGK : G.variation Kᶜ = 0) :
    ∃ (F Fperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (S : Set (EuclideanSpace ℝ (Fin n)))
      (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      HasDistDiv F μp μm ∧
        F.variation Kᶜ = 0 ∧
        branchedTransportCost τ μp μm F ≤ branchedTransportCost τ μp μm G ∧
        S ⊆ K ∧
        MeasurableSet S ∧
        TauCeti.CountablyRectifiable 1 S ∧
        Integrable ξ (μHE[1].restrict S) ∧
        VectorMeasure.HasBoundedVariation Fperp ∧
        Fperp.restrict S = 0 ∧
        IsH1Diffuse Fperp ∧
        F = (μHE[1].restrict S).withDensityᵥ ξ + Fperp ∧
        (∀ x ∈ S, ‖ξ x‖ ≤ 1) ∧
        UpperSemicontinuousOn (fun x ↦ ‖ξ x‖) S ∧
        (∀ m : ℝ, 0 < m →
          IsClosed {x ∈ S | m ≤ ‖ξ x‖} ∧ μHE[1] {x ∈ S | m ≤ ‖ξ x‖} < ⊤) ∧
        S = {x ∈ K | 0 < ‖ξ x‖} := by
  obtain ⟨F₀, F, η, _, _, hF_div, hG_var_split, hsup⟩ :=
    smirnov_acyclic_decomposition hG_div
  obtain ⟨hη_fin, hη_simple, hη0, _, _, hF_var_η⟩ := (isCurveSuperposition_def F μp μm η).mp hsup
  have hFK : F.variation Kᶜ = 0 := by
    have hsum : F₀.variation Kᶜ + F.variation Kᶜ = 0 := by
      rw [← add_apply, ← hG_var_split, hGK]
    exact (add_eq_zero.mp hsum).2
  have hη_univ : η univ = 1 := by
    have h := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m univ) hη0
    rw [Measure.map_apply (ContinuousMap.measurable_eval _) MeasurableSet.univ,
      preimage_univ] at h
    exact h.trans measure_univ
  obtain ⟨hS₀_meas, hS₀_rect, hξ₀_int, _, hFperp₀_diff, _, _, hF₀_var, _⟩ :=
    exists_silhavy_decomposition hF_div.isDivMeasureField
  set S₀ := densitySupport1 F.variation
  set ξ₀ := vectorRNDeriv (F.restrict S₀) (μHE[1].restrict S₀)
  -- Show `branchedTransportCost τ μp μm F ≤ branchedTransportCost τ μp μm G`.
  have hcost_le : branchedTransportCost τ μp μm F ≤ branchedTransportCost τ μp μm G := by
    have hrepG := brancolini_wirth_gilbert_representation
      hτ0 hτ_mono hτ_conc hK_comp hK_conv hμp hμm G hG_div hGK
    have hrepF := brancolini_wirth_gilbert_representation
      hτ0 hτ_mono hτ_conc hK_comp hK_conv hμp hμm F hF_div hFK
    obtain ⟨hSG_meas, hSG_rect, hξG_int, _, hFGperp_diff, _, _, hG_var_S, _⟩ :=
      exists_silhavy_decomposition hG_div.isDivMeasureField
    set SG := densitySupport1 G.variation
    set ξG := vectorRNDeriv (G.restrict SG) (μHE[1].restrict SG)
    have hF_le_G_var : F.variation ≤ G.variation := by
      rw [hG_var_split]
      exact Measure.le_add_left le_rfl
    have hS₀_sub_SG : S₀ ⊆ SG := fun x hx ↦ by
      have hx_pos : 0 < upperDensity1 F.variation x := (mem_densitySupport1_iff _ _).mp hx
      have hle : upperDensity1 F.variation x ≤ upperDensity1 G.variation x := by
        rw [upperDensity1_def, upperDensity1_def]
        exact limsup_le_limsup (Eventually.of_forall fun r ↦
          ENNReal.div_le_div_right (hF_le_G_var (Metric.ball x r)) _)
          (by isBoundedDefault) (by isBoundedDefault)
      exact (mem_densitySupport1_iff _ _).mpr (hx_pos.trans_le hle)
    have hsfS₀ : SigmaFinite (μHE[1].restrict S₀) :=
      sigmaFinite_euclideanHausdorffMeasure_restrict_of_countablyRectifiable hS₀_meas hS₀_rect
    have hae_norm_le : ∀ᵐ x ∂μHE[1].restrict S₀, ‖ξ₀ x‖ ≤ ‖ξG x‖ := by
      have hle_set : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
          (μHE[1].restrict S₀) B < ⊤ →
          ∫⁻ x in B, ‖ξ₀ x‖ₑ ∂μHE[1].restrict S₀ ≤ ∫⁻ x in B, ‖ξG x‖ₑ ∂μHE[1].restrict S₀ := by
        intro B hB _
        have h1 : ∫⁻ x in B, ‖ξ₀ x‖ₑ ∂μHE[1].restrict S₀ ≤ F.variation (B ∩ S₀) := by
          rw [← withDensity_apply _ hB, hF₀_var, add_apply,
            withDensity_apply _ (hB.inter hS₀_meas), withDensity_apply _ hB,
            Measure.restrict_restrict (hB.inter hS₀_meas), Measure.restrict_restrict hB,
            inter_assoc, inter_self]
          exact le_self_add
        have h3 : G.variation (B ∩ S₀) = ∫⁻ x in B, ‖ξG x‖ₑ ∂μHE[1].restrict S₀ := by
          rw [hG_var_S, add_apply,
            hFGperp_diff.variation_eq_zero_of_countablyRectifiable (hB.inter hS₀_meas)
              (hS₀_rect.mono inter_subset_right), add_zero,
            withDensity_apply _ (hB.inter hS₀_meas),
            Measure.restrict_restrict (hB.inter hS₀_meas), Measure.restrict_restrict hB,
            inter_assoc, inter_eq_left.mpr hS₀_sub_SG]
        exact h1.trans ((hF_le_G_var (B ∩ S₀)).trans_eq h3)
      have hle_ae := ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
        hξ₀_int.aestronglyMeasurable.eNorm hle_set
      filter_upwards [hle_ae] with x hx
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (by simpa [ofReal_norm] using hx)
    have hint_le : ∫⁻ x in S₀, ENNReal.ofReal (τ ‖ξ₀ x‖) ∂μHE[1] ≤
        ∫⁻ x in SG, ENNReal.ofReal (τ ‖ξG x‖) ∂μHE[1] :=
      (lintegral_mono_ae (by
        filter_upwards [hae_norm_le] with x hx
        exact ENNReal.ofReal_le_ofReal (hτ_mono (norm_nonneg _) (norm_nonneg _) hx))).trans
        (lintegral_mono_set hS₀_sub_SG)
    have hdiff_le : (F.restrict S₀ᶜ).variation univ ≤ (G.restrict SGᶜ).variation univ := by
      rw [VectorMeasure.variation_restrict hS₀_meas.compl,
        VectorMeasure.variation_restrict hSG_meas.compl,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      have hSG_diff : F.variation (SG \ S₀) = 0 := by
        have hF_SG : F.variation (SG \ S₀) = (F.restrict S₀ᶜ).variation (SG \ S₀) := by
          rw [VectorMeasure.variation_restrict hS₀_meas.compl,
            Measure.restrict_apply (hSG_meas.diff hS₀_meas),
            show (SG \ S₀) ∩ S₀ᶜ = SG \ S₀ by ext x; simp]
        rw [hF_SG]
        exact hFperp₀_diff.variation_eq_zero_of_countablyRectifiable (hSG_meas.diff hS₀_meas)
          (hSG_rect.mono sdiff_subset)
      have hsplit : S₀ᶜ = SGᶜ ∪ (SG \ S₀) := by
        ext x; by_cases hx : x ∈ SG
        · simp [hx]
        · exact ⟨fun _ ↦ Or.inl hx, fun _ hxS₀ ↦ hx (hS₀_sub_SG hxS₀)⟩
      have heq_compl : F.variation S₀ᶜ = F.variation SGᶜ := by
        rw [hsplit]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hSG_diff, add_zero]))
          (measure_mono subset_union_left)
      rw [heq_compl]
      exact hF_le_G_var SGᶜ
    rw [hrepF, hrepG]
    exact add_le_add hint_le (mul_le_mul_right hdiff_le _)
  -- Handle the degenerate zero-dimensional case `n = 0`.
  by_cases hn0 : n = 0
  · subst hn0
    have hF0 : F = 0 := by ext B _ i; exact i.elim0
    refine ⟨F, F, ∅, 0, hF_div, hFK, hcost_le, empty_subset K, MeasurableSet.empty,
      TauCeti.CountablyRectifiable.empty, by simp, hF_div.hasBoundedVariation,
      VectorMeasure.restrict_empty F, ?_, by simp, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ _ ↦ ⟨by simp, by simp⟩, by ext x; simp⟩
    rw [hF0]; exact isH1Diffuse_zero
  -- Show `curveMultiplicity η x = 0` for `x ∉ K`.
  have hθ_zero_compl : ∀ x ∉ K, curveMultiplicity η x = 0 := by
    intro x hxK
    have hKne : K.Nonempty := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp at hμp
      · exact hne
    let ε : ℝ := Metric.infDist x K
    have hε_pos : 0 < ε := (hK_comp.isClosed.notMem_iff_infDist_pos hKne).mp hxK
    let A : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) :=
      {γ | x ∈ range γ} ∩ {γ | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ K}
    have hA_meas : MeasurableSet A :=
      (isClosed_setOf_mem_range x).measurableSet.inter
        (hK_comp.isClosed.measurableSet.preimage (ContinuousMap.measurable_eval _))
    have hη_A : η A = curveMultiplicity η x := by
      have h0_compl : η {γ | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∉ K} = 0 := by
        have h0 := hμp
        rwa [← hη0, Measure.map_apply (ContinuousMap.measurable_eval _)
          hK_comp.isClosed.measurableSet.compl] at h0
      rw [curveMultiplicity_def]
      refine le_antisymm (measure_mono inter_subset_left) ?_
      have hsub : {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} ⊆
          A ∪ {γ | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∉ K} := fun γ hγ ↦ by
        by_cases h0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ K
        · exact Or.inl ⟨hγ, h0⟩
        · exact Or.inr h0
      calc η {γ | x ∈ range γ} ≤ η A + η {γ | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∉ K} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = η A := by rw [h0_compl, add_zero]
    have hlow : ∀ᵐ γ ∂η, A.indicator (fun _ ↦ ENNReal.ofReal ε) γ ≤
        (curveVectorMeasure (clampUnitCurve γ)).variation Kᶜ := by
      filter_upwards [hη_simple] with γ hγ
      by_cases hA : γ ∈ A
      · rw [indicator_of_mem hA, hγ.variation_eq,
          Measure.restrict_apply hK_comp.isClosed.isOpen_compl.measurableSet]
        obtain ⟨⟨t, ht⟩, h0K⟩ := hA
        let p : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Metric.infDist z K
        have hp_lip : LipschitzWith 1 p := Metric.lipschitz_infDist_pt K
        have hconn : IsConnected (range γ) := by
          have h := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image (clampUnitCurve γ)
            hγ.exists_lipschitzOnWith.choose_spec.continuousOn
          rwa [range_clampUnitCurve_Icc] at h
        have hp0 : p (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := Metric.infDist_zero_of_mem h0K
        have hpt : p (γ t) = ε := by rw [ht]
        have hIoo_sub : Ioo (0 : ℝ) ε ⊆ p '' (Kᶜ ∩ range γ) := by
          intro r hr
          obtain ⟨z, hz_rg, hzp⟩ :=
            (hconn.image p hp_lip.continuous.continuousOn).isPreconnected.Icc_subset
              ⟨_, mem_range_self _, hp0⟩ ⟨_, mem_range_self _, hpt⟩ ⟨hr.1.le, hr.2.le⟩
          refine ⟨z, ⟨fun hzK ↦ ?_, hz_rg⟩, hzp⟩
          have : p z = 0 := Metric.infDist_zero_of_mem hzK
          linarith [hr.1]
        have hvol : ENNReal.ofReal ε ≤ μH[1] (p '' (Kᶜ ∩ range γ)) := by
          rw [hausdorffMeasure_real]
          calc ENNReal.ofReal ε = volume (Ioo (0 : ℝ) ε) := by rw [Real.volume_Ioo, sub_zero]
            _ ≤ volume (p '' (Kᶜ ∩ range γ)) := measure_mono hIoo_sub
        have hlip_le := hp_lip.lipschitzOnWith.hausdorffMeasure_image_le
          (s := Kᶜ ∩ range γ) zero_le_one
        simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hlip_le
        rw [Measure.euclideanHausdorffMeasure_one]
        exact hvol.trans hlip_le
      · rw [indicator_of_notMem hA]; exact bot_le
    have hmul0 : ENNReal.ofReal ε * η A = 0 := by
      have h1 : ∫⁻ γ, A.indicator (fun _ ↦ ENNReal.ofReal ε) γ ∂η ≤
          ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation Kᶜ ∂η :=
        lintegral_mono_ae hlow
      rw [lintegral_indicator hA_meas, setLIntegral_const,
        ← hF_var_η Kᶜ hK_comp.isClosed.measurableSet.compl, hFK] at h1
      exact nonpos_iff_eq_zero.mp h1
    rw [← hη_A]
    exact (mul_eq_zero.mp hmul0).resolve_left (ENNReal.ofReal_pos.mpr hε_pos).ne'
  -- Set `S := {x | 0 < curveMultiplicity η x}` and rescale `ξS` to match `curveMultiplicity η`.
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < curveMultiplicity η x}
  have hS_sub_K : S ⊆ K := fun x hx ↦ by
    by_contra hxK
    have hx_pos : 0 < curveMultiplicity η x := hx
    rw [hθ_zero_compl x hxK] at hx_pos
    exact lt_irrefl 0 hx_pos
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_curveMultiplicity η)
  have hS_rect : TauCeti.CountablyRectifiable 1 S :=
    countablyRectifiable_curveMultiplicity_pos hS₀_meas hS₀_rect hF₀_var hFperp₀_diff
      hη_simple hF_var_η
  have hθ_le_one : ∀ x, curveMultiplicity η x ≤ 1 := fun x ↦
    (curveMultiplicity_le_measure_univ η x).trans_eq hη_univ
  have hθ_ne_top : ∀ x, curveMultiplicity η x ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (hθ_le_one x)
  obtain ⟨hξS_int, hFperp_S, hF_rel_eq, hF_rel_var⟩ :=
    silhavy_decomposition_rel_set hF_div.isDivMeasureField hS_meas hS_rect
  set ξS := vectorRNDeriv (F.restrict S) (μHE[1].restrict S)
  set Fperp := F.restrict Sᶜ
  have hFperp_bv : VectorMeasure.HasBoundedVariation Fperp := by
    have := hF_div.hasBoundedVariation
    rw [VectorMeasure.hasBoundedVariation_iff_isFiniteMeasure_variation]
    exact isFiniteMeasure_of_le F.variation
      (VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self)
  have hFperp_diff : IsH1Diffuse Fperp := by
    rw [isH1Diffuse_def]
    intro B hB hB_H1
    rw [VectorMeasure.variation_restrict hS_meas.compl, Measure.restrict_apply hB]
    have hBS_meas : MeasurableSet (B ∩ Sᶜ) := hB.inter hS_meas.compl
    have hBS_H1 : μHE[1] (B ∩ Sᶜ) < ⊤ := (measure_mono inter_subset_left).trans_lt hB_H1
    rw [hF_var_η (B ∩ Sᶜ) hBS_meas, ← lintegral_curveMultiplicity_eq η hη_simple hBS_meas hBS_H1]
    have hzero : EqOn (curveMultiplicity η) (fun _ ↦ 0) (B ∩ Sᶜ) := fun x hx ↦
      nonpos_iff_eq_zero.mp (not_lt.mp hx.2)
    rw [setLIntegral_congr_fun hBS_meas hzero, lintegral_zero]
  have hae_θ_S : ∀ᵐ x ∂μHE[1].restrict S, curveMultiplicity η x = ‖ξS x‖ₑ :=
    ae_eq_curveMultiplicity_of_smirnov hS_meas hS_rect hξS_int.aestronglyMeasurable.eNorm
      hF_rel_var hFperp_diff hη_simple hF_var_η
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let e_dir : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
  have he_dir_norm : ‖e_dir‖ = 1 := by simp [e_dir, PiLp.norm_single]
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if ξS x = 0 then e_dir else (‖ξS x‖⁻¹) • ξS x
  let ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    (curveMultiplicity η x).toReal • u x
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x ↦ by
    dsimp only [u]; split_ifs with h
    · exact he_dir_norm
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hξ_norm : ∀ x, ‖ξ x‖ = (curveMultiplicity η x).toReal := fun x ↦ by
    simp only [ξ, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, hu_norm x, mul_one]
  have hξ_ae_eq : ξ =ᵐ[μHE[1].restrict S] ξS := by
    filter_upwards [hae_θ_S] with x hx
    have hnorm_eq : (curveMultiplicity η x).toReal = ‖ξS x‖ := by
      rw [hx, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    dsimp only [ξ, u]
    by_cases h0 : ξS x = 0
    · rw [hnorm_eq, h0, norm_zero, zero_smul]
    · rw [ite_eq_right h0, hnorm_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  have hξ_int : Integrable ξ (μHE[1].restrict S) := hξS_int.congr hξ_ae_eq.symm
  have hF_wd : F = (μHE[1].restrict S).withDensityᵥ ξ + Fperp := by
    rw [hF_rel_eq, WithDensityᵥEq.congr_ae hξ_ae_eq.symm]
  have hnorm_le_one : ∀ x ∈ S, ‖ξ x‖ ≤ 1 := fun x _ ↦ by
    rw [hξ_norm x]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hθ_le_one x)
  have husc_global : UpperSemicontinuous (fun x ↦ ‖ξ x‖) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    by_cases hr : r ≤ 0
    · have huniv : (fun x ↦ ‖ξ x‖) ⁻¹' Ici r = univ :=
        eq_univ_of_forall fun x ↦ hr.trans (norm_nonneg _)
      rw [huniv]; exact isClosed_univ
    · push Not at hr
      have hpre : (fun x ↦ ‖ξ x‖) ⁻¹' Ici r = {x | ENNReal.ofReal r ≤ curveMultiplicity η x} := by
        ext x; simp only [mem_preimage, mem_Ici, mem_ofPred_eq, hξ_norm x]
        exact (ENNReal.ofReal_le_iff_le_toReal (hθ_ne_top x)).symm
      rw [hpre]
      exact isClosed_setOf_le_curveMultiplicity η (ENNReal.ofReal r)
  have hsuper : ∀ m : ℝ, 0 < m →
      IsClosed {x ∈ S | m ≤ ‖ξ x‖} ∧ μHE[1] {x ∈ S | m ≤ ‖ξ x‖} < ⊤ := by
    intro m hm
    have hset_eq : {x ∈ S | m ≤ ‖ξ x‖} = {x | ENNReal.ofReal m ≤ curveMultiplicity η x} := by
      ext x; simp only [mem_ofPred_eq, S, hξ_norm x]
      rw [ENNReal.ofReal_le_iff_le_toReal (hθ_ne_top x)]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(ENNReal.toReal_pos_iff.mp (hm.trans_le h)).1, h⟩⟩
    rw [hset_eq]
    exact ⟨isClosed_setOf_le_curveMultiplicity η (ENNReal.ofReal m),
      hausdorffMeasure_setOf_le_curveMultiplicity_lt_top hS₀_meas hS₀_rect hξ₀_int hF₀_var
        hFperp₀_diff hη_simple hF_var_η hm⟩
  have hS_eq : S = {x ∈ K | 0 < ‖ξ x‖} := by
    ext x; simp only [S, mem_ofPred_eq, hξ_norm x]
    exact ⟨fun hx ↦ ⟨hS_sub_K hx, ENNReal.toReal_pos hx.ne' (hθ_ne_top x)⟩,
      fun hx ↦ (ENNReal.toReal_pos_iff.mp hx.2).1⟩
  exact ⟨F, Fperp, S, ξ, hF_div, hFK, hcost_le, hS_sub_K, hS_meas, hS_rect, hξ_int, hFperp_bv,
    hFperp_S, hFperp_diff, hF_wd, hnorm_le_one, husc_global.upperSemicontinuousOn S, hsuper, hS_eq⟩

end AcyclicMassDensity

/-! ### Section 4: Skorohod Pullback to a Parameterized Irrigation Pattern -/

section IrrigationPattern

variable {n : ℕ}

/-- For a simple or constant constant-speed curve $\gamma \in C([0, 1], \mathbb{R}^n)$ and any
Borel set $B \subseteq \mathbb{R}^n$, the variation $|F_{\widetilde{\gamma}}|(B)$ equals
$\mathcal{L}^1(\{t \in [0, 1] \mid \gamma(t) \in B\}) \cdot \mathrm{Var}_{[0, 1]}(\gamma)$. -/
private lemma variation_curveVectorMeasure_eq_mul_eVariationOn
    {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} (hγ : IsSimpleOrConstLipCurve γ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    (curveVectorMeasure (clampUnitCurve γ)).variation B =
      (∫⁻ t in Icc (0 : ℝ) 1, B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
        (clampUnitCurve γ t)) * eVariationOn (clampUnitCurve γ) (Icc (0 : ℝ) 1) := by
  obtain ⟨⟨K, hK⟩, hcase⟩ := (isSimpleOrConstLipCurve_def γ).mp hγ
  have hKu : HasConstantSpeedOnWith (clampUnitCurve γ) (uIcc (0 : ℝ) 1) K := by
    rwa [uIcc_of_le zero_le_one]
  have hvar_eq : eVariationOn (clampUnitCurve γ) (Icc (0 : ℝ) 1) = (K : ℝ≥0∞) := by
    have h := hKu.eVariationOn_uIcc
    rw [uIcc_of_le zero_le_one, sub_zero, abs_one, mul_one, ENNReal.ofReal_coe_nnreal] at h
    exact h
  rcases hcase with hinj | hconst
  · have hlip : LipschitzOnWith K (clampUnitCurve γ) (Icc (0 : ℝ) 1) := hK.lipschitzOnWith
    have hinjOn : InjOn (clampUnitCurve γ) (Icc (0 : ℝ) 1) := fun s hs t ht hst ↦ by
      rw [clampUnitCurve_of_mem γ hs, clampUnitCurve_of_mem γ ht] at hst
      exact congrArg Subtype.val (hinj hst)
    have h1 := lintegral_variation_curveVectorMeasure_of_injOn hlip hinjOn
      (f := B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)) (measurable_const.indicator hB)
    rw [lintegral_indicator_one hB] at h1
    have hcl_cont : Continuous (clampUnitCurve γ) := by
      let c : ℝ → Icc (0 : ℝ) 1 := fun t ↦
        ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
      have hc : Continuous c :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have heq : clampUnitCurve γ = γ ∘ c := funext fun t ↦ clampUnitCurve_def γ t
      rw [heq]; exact γ.continuous.comp hc
    have hmeas_ind : Measurable (fun t : ℝ ↦
        B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (clampUnitCurve γ t)) :=
      (measurable_const.indicator hB).comp hcl_cont.measurable
    rw [h1, hvar_eq, ← lintegral_mul_const (K : ℝ≥0∞) hmeas_ind]
    have hAC : AbsolutelyContinuousOnInterval (clampUnitCurve γ) 0 1 := by
      have : LipschitzOnWith K (clampUnitCurve γ) (uIcc (0 : ℝ) 1) := by
        rwa [uIcc_of_le zero_le_one]
      exact this.absolutelyContinuousOnInterval
    have hae_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ‖deriv (clampUnitCurve γ) t‖ₑ = (K : ℝ≥0∞) := by
      have hmd := hKu.ae_metricDerivative_eq
      rw [uIcc_of_le zero_le_one] at hmd
      have hdiff := hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
      rw [uIcc_of_le zero_le_one] at hdiff
      filter_upwards [hmd, ae_restrict_of_ae hdiff, ae_restrict_mem measurableSet_Icc]
        with t ht hd hm
      rw [← (hd hm).hasDerivAt.metricDerivative_eq, ht]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_deriv] with t ht
    rw [ht]
  · have hclamp : clampUnitCurve γ = fun _ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
      funext fun t ↦ by rw [clampUnitCurve_def]; exact hconst _ _
    have h0_var : eVariationOn (clampUnitCurve γ) (Icc (0 : ℝ) 1) = 0 := by
      rw [hclamp]
      exact le_antisymm (iSup_le fun ⟨_, _, _, _⟩ ↦ by simp) bot_le
    have hderiv0 : deriv (clampUnitCurve γ) = 0 := by rw [hclamp]; exact deriv_const' _
    rw [curveVectorMeasure_def, hderiv0, withDensityᵥ_zero, VectorMeasure.map_zero,
      VectorMeasure.variation_zero, h0_var, mul_zero]
    rfl

private lemma measurable_eVariationOn_clampUnitCurve :
    Measurable (fun γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) ↦
      eVariationOn (clampUnitCurve γ) (Icc (0 : ℝ) 1)) := by
  have hlsc : LowerSemicontinuous (fun γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) ↦
      eVariationOn (clampUnitCurve γ) (Icc (0 : ℝ) 1)) := by
    intro γ v hv
    refine eVariationOn.lowerSemicontinuous_aux (F := fun γ' t ↦ clampUnitCurve γ' t)
      (f := clampUnitCurve γ) (p := 𝓝 γ) (s := Icc (0 : ℝ) 1) (fun t ht ↦ ?_) hv
    have hev : (fun γ' : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) ↦ clampUnitCurve γ' t) =
        fun γ' ↦ γ' ⟨t, ht⟩ := funext fun γ' ↦ clampUnitCurve_of_mem γ' ht
    rw [hev, clampUnitCurve_of_mem γ ht]
    exact (continuous_eval_const (F := C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)))
      (⟨t, ht⟩ : Icc (0 : ℝ) 1)).continuousAt.tendsto
  exact hlsc.measurable

/-- **Skorohod Irrigation Pattern Corollary.** Given any bounded-variation vector measure $F$
satisfying $\mathrm{div}(F) = \mu_+ - \mu_-$ between probability measures $\mu_+, \mu_-$ on
$\mathbb{R}^n$, pulling back the Smirnov curve probability measure $\eta$ along Janson's
measure-preserving map from $[0, 1]$ produces a Borel measurable curve-valued irrigation pattern
$\Phi : [0, 1] \to C([0, 1], \mathbb{R}^n)$ whose fibers are almost surely simple or constant
constant-speed curves with initial marginal $\mu_+$ and terminal marginal $\mu_-$, realizing the
acyclic component $G$ of $F = F_0 + G$. -/
@[megatheorem_corollary]
theorem exists_irrigationPattern_of_smirnov
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp]
    (hdiv : HasDistDiv F μp μm) :
    ∃ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (Φ : unitInterval → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))),
      F = F₀ + G ∧
        HasDistDiv F₀ 0 0 ∧
        HasDistDiv G μp μm ∧
        F.variation = F₀.variation + G.variation ∧
        Measurable Φ ∧
        (∀ᵐ ω ∂(volume : Measure unitInterval), IsSimpleOrConstLipCurve (Φ ω)) ∧
        Measure.map (fun ω ↦ Φ ω ⟨0, left_mem_Icc.mpr zero_le_one⟩)
          (volume : Measure unitInterval) = μp ∧
        Measure.map (fun ω ↦ Φ ω ⟨1, right_mem_Icc.mpr zero_le_one⟩)
          (volume : Measure unitInterval) = μm ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
          G.variation B = ∫⁻ ω, (curveVectorMeasure (clampUnitCurve (Φ ω))).variation B
            ∂(volume : Measure unitInterval)) := by
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompleteSpace C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := by
    have he := ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      (Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin n))
    rw [completeSpace_iff_isComplete_range he.isUniformInducing,
      (ContinuousMap.equivBoundedOfCompact (Icc (0 : ℝ) 1)
        (EuclideanSpace ℝ (Fin n))).surjective.range_eq]
    exact completeSpace_iff_isComplete_univ.mp inferInstance
  let _ : SecondCountableTopology C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := inferInstance
  let _ : PolishSpace C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := inferInstance
  obtain ⟨F₀, G, η, hFG, hF₀, hG, hvar_split, hsup⟩ :=
    smirnov_acyclic_decomposition hdiv
  obtain ⟨_, hη_simple, hη0, hη1, _, hG_var⟩ := (isCurveSuperposition_def G μp μm η).mp hsup
  have hη_prob : IsProbabilityMeasure η := ⟨by
    have h := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m univ) hη0
    rw [Measure.map_apply (ContinuousMap.measurable_eval _) MeasurableSet.univ,
      preimage_univ] at h
    exact h.trans measure_univ⟩
  obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval η
  have hmap0 : Measure.map (fun ω ↦ Φ ω ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      (volume : Measure unitInterval) = μp := by
    change Measure.map ((fun γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) ↦
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∘ Φ) volume = μp
    rw [← Measure.map_map (ContinuousMap.measurable_eval _) hΦ.measurable, hΦ.map_eq, hη0]
  have hmap1 : Measure.map (fun ω ↦ Φ ω ⟨1, right_mem_Icc.mpr zero_le_one⟩)
      (volume : Measure unitInterval) = μm := by
    change Measure.map ((fun γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) ↦
      γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) ∘ Φ) volume = μm
    rw [← Measure.map_map (ContinuousMap.measurable_eval _) hΦ.measurable, hΦ.map_eq, hη1]
  have hae_simple : ∀ᵐ ω ∂(volume : Measure unitInterval), IsSimpleOrConstLipCurve (Φ ω) :=
    hΦ.quasiMeasurePreserving.ae hη_simple
  refine ⟨F₀, G, Φ, hFG, hF₀, hG, hvar_split, hΦ.measurable, hae_simple, hmap0, hmap1, ?_⟩
  intro B hB
  let gB : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun γ ↦
    (∫⁻ t in Icc (0 : ℝ) 1, B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
      (clampUnitCurve γ t)) * eVariationOn (clampUnitCurve γ) (Icc (0 : ℝ) 1)
  have hgB_meas : Measurable gB := by
    have hclamp_cont : Continuous (fun p : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) × ℝ ↦
        clampUnitCurve p.1 p.2) := by
      let c : ℝ → Icc (0 : ℝ) 1 := fun t ↦
        ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
      have hc : Continuous c :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have heq : (fun p : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) × ℝ ↦
          clampUnitCurve p.1 p.2) = fun p ↦ p.1 (c p.2) :=
        funext fun p ↦ clampUnitCurve_def p.1 p.2
      rw [heq]
      exact continuous_eval.comp (continuous_fst.prodMk (hc.comp continuous_snd))
    have hind_meas : Measurable (fun p : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) × ℝ ↦
        B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (clampUnitCurve p.1 p.2)) :=
      (measurable_const.indicator hB).comp hclamp_cont.measurable
    exact hind_meas.lintegral_prod_right'.mul measurable_eVariationOn_clampUnitCurve
  have hae_η : (fun γ ↦ (curveVectorMeasure (clampUnitCurve γ)).variation B) =ᵐ[η] gB := by
    filter_upwards [hη_simple] with γ hγ
    exact variation_curveVectorMeasure_eq_mul_eVariationOn hγ hB
  have hae_vol : (fun ω ↦ (curveVectorMeasure (clampUnitCurve (Φ ω))).variation B) =ᵐ[volume]
      (fun ω ↦ gB (Φ ω)) := by
    filter_upwards [hae_simple] with ω hω
    exact variation_curveVectorMeasure_eq_mul_eVariationOn hω hB
  rw [hG_var B hB, lintegral_congr_ae hae_η, ← hΦ.map_eq, lintegral_map hgB_meas hΦ.measurable,
    lintegral_congr_ae hae_vol.symm]

end IrrigationPattern

end PaperLib.Geometry.MeasureTheory
