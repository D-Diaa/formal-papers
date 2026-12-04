module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.SubgraphCoupling.IntensitySubgraph
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# General Sigma-Finite Poisson Overlap Coupling

This module constructs canonical three-component independent overlap couplings on
`Fin 3 → Measure X` for arbitrary pairs of sigma-finite intensity measures `Λ₁, Λ₂ : Measure X`
without topological or diagonal-measurability hypotheses on `X` or `Measure X`, proves the exact
residual-activity probability `1 - ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W)`,
identifies the residual mass sum with `etvDist (Λ₁.restrict W) (Λ₂.restrict W)` on finite-mass
windows, and derives existential coupling theorems for both sigma-finite and finite intensities.

## Main declarations

- `TauCeti.Probability.sub_inf_apply_add_eq_etvDist_restrict`: identification of the residual mass
  sum `(Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W` with `etvDist (Λ₁.restrict W) (Λ₂.restrict W)`
  whenever `Λ₁ W < ∞` and `Λ₂ W < ∞`.
- `TauCeti.Probability.poissonOverlapPiece`, `TauCeti.Probability.poissonOverlapSampleLaw`,
  `TauCeti.Probability.poissonOverlapLeft`, `TauCeti.Probability.poissonOverlapRight`: the
  three-component intensity triple `(Λ₁ ⊓ Λ₂, Λ₁ - (Λ₁ ⊓ Λ₂), Λ₂ - (Λ₁ ⊓ Λ₂))`, independent
  product sample law on `Fin 3 → Measure X`, and coupled left/right realizations.
- `TauCeti.Probability.isPoissonRandomMeasure_poissonOverlapLeft`,
  `TauCeti.Probability.isPoissonRandomMeasure_poissonOverlapRight`,
  `TauCeti.Probability.poissonOverlapSampleLaw_residual_ne_zero`,
  `TauCeti.Probability.poissonOverlapSampleLaw_restrict_ne_le_one_sub_expNeg`: marginal Poisson
  laws, exact residual-activity probability, and windowwise disagreement bound.
- `TauCeti.Probability.exists_coupled_isPoissonRandomMeasure`,
  `TauCeti.Probability.exists_coupled_isPoissonRandomMeasure_finite`: general sigma-finite and
  finite-intensity existential Poisson coupling theorems.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### General sigma-finite overlap coupling without diagonal measurability -/

section OverlapCoupling

variable {X : Type*} [MeasurableSpace X]

private lemma sub_add_cancel_of_le_sigmaFinite {μ ν : Measure X} [SigmaFinite ν] (h : ν ≤ μ) :
    μ - ν + ν = μ := by
  rw [← sum_restrict_disjointed_spanningSets (μ - ν + ν) ν]
  nth_rw 2 [← sum_restrict_disjointed_spanningSets μ ν]
  refine congrArg Measure.sum (funext fun n ↦ ?_)
  have : IsFiniteMeasure (ν.restrict (disjointed (spanningSets ν) n)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ν n)).ne
  rw [Measure.restrict_add,
    Measure.restrict_sub_eq_restrict_sub_restrict (.disjointed (measurableSet_spanningSets ν) n),
    Measure.sub_add_cancel_of_le (Measure.restrict_mono Subset.rfl h)]

private lemma restrict_inf_eq {μ ν : Measure X} {s : Set X} (hs : MeasurableSet s) :
    (μ ⊓ ν).restrict s = μ.restrict s ⊓ ν.restrict s := by
  refine le_antisymm (le_inf (Measure.restrict_mono Subset.rfl inf_le_left)
      (Measure.restrict_mono Subset.rfl inf_le_right)) (Measure.le_iff.mpr fun A hA ↦ ?_)
  rw [Measure.restrict_apply hA, Measure.inf_apply (hA.inter hs), Measure.inf_apply hA]
  refine le_csInf ⟨μ (univ ∩ (A ∩ s)) + ν (univᶜ ∩ (A ∩ s)), univ, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  refine csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ⟨t, ?_⟩
  rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs]; congr 2 <;> ac_rfl

private lemma sub_inf_univ_add_eq_etvDist {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    (μ - (μ ⊓ ν)) univ + (ν - (μ ⊓ ν)) univ = etvDist μ ν := by
  set j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  obtain ⟨H, hH, hpos, hneg⟩ := j.mutuallySingular
  have hbal : ∀ B, MeasurableSet B → μ B + j.negPart B = ν B + j.posPart B := fun B hB ↦ by
    have hjs : j.toSignedMeasure B = (μ.toSignedMeasure - ν.toSignedMeasure) B := by
      rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hB,
      Measure.toSignedMeasure_sub_apply hB] at hjs
    have hof := congrArg ENNReal.ofReal
      (show μ.real B + j.negPart.real B = ν.real B + j.posPart.real B by linarith)
    rwa [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal] at hof
  set σ : Measure X := μ.restrict H + ν.restrict Hᶜ
  have hσP : σ + j.posPart = μ := by
    ext A hA
    have h1 := hbal (A ∩ Hᶜ) (hA.inter hH.compl)
    rw [measure_mono_null inter_subset_right hneg, add_zero] at h1
    have h2 : j.posPart A = j.posPart (A ∩ Hᶜ) := by
      rw [← measure_inter_add_sdiff A hH, measure_mono_null inter_subset_right hpos, zero_add,
        Set.sdiff_eq]
    rw [_root_.add_apply, _root_.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
      h2, add_assoc, ← h1, ← Set.sdiff_eq, measure_inter_add_sdiff A hH]
  have hσN : σ + j.negPart = ν := by
    ext A hA
    have h1 := hbal (A ∩ H) (hA.inter hH)
    rw [measure_mono_null inter_subset_right hpos, add_zero] at h1
    have h2 : j.negPart A = j.negPart (A ∩ H) := by
      rw [← measure_inter_add_sdiff A hH, Set.sdiff_eq, measure_mono_null inter_subset_right hneg,
        add_zero]
    rw [_root_.add_apply, _root_.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
      h2, add_right_comm, h1, ← Set.sdiff_eq, measure_inter_add_sdiff A hH]
  have hinf : μ ⊓ ν = σ := by
    refine le_antisymm (Measure.le_iff.2 fun A hA ↦ ?_)
      (le_inf (hσP ▸ Measure.le_add_right le_rfl) (hσN ▸ Measure.le_add_right le_rfl))
    rw [_root_.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, ← Set.sdiff_eq,
      ← measure_inter_add_sdiff A hH]
    exact add_le_add (Measure.measure_mono_left inf_le_left _)
      (Measure.measure_mono_left inf_le_right _)
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hsub1 : μ - (μ ⊓ ν) = j.posPart := by
    have hμ : (μ ⊓ ν) + j.posPart = μ := hinf ▸ hσP
    nth_rw 1 [← hμ]; rw [add_comm (μ ⊓ ν), Measure.add_sub_cancel]
  have hsub2 : ν - (μ ⊓ ν) = j.negPart := by
    have hν : (μ ⊓ ν) + j.negPart = ν := hinf ▸ hσN
    nth_rw 1 [← hν]; rw [add_comm (μ ⊓ ν), Measure.add_sub_cancel]
  rw [hsub1, hsub2, etvDist_eq_posPart_univ_add_negPart_univ]

/-- Whenever a measurable window `W` has finite mass under both `Λ₁` and `Λ₂`, the sum of the
residual masses `(Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W` coincides with the extended total
variation distance `etvDist (Λ₁.restrict W) (Λ₂.restrict W)`. -/
theorem sub_inf_apply_add_eq_etvDist_restrict {Λ₁ Λ₂ : Measure X} {W : Set X}
    (hW : MeasurableSet W) (h₁ : Λ₁ W < ∞) (h₂ : Λ₂ W < ∞) :
    (Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W = etvDist (Λ₁.restrict W) (Λ₂.restrict W) := by
  have : IsFiniteMeasure (Λ₁.restrict W) := isFiniteMeasure_restrict.mpr h₁.ne
  have : IsFiniteMeasure (Λ₂.restrict W) := isFiniteMeasure_restrict.mpr h₂.ne
  rw [← (Λ₁ - (Λ₁ ⊓ Λ₂)).restrict_apply_univ W, ← (Λ₂ - (Λ₁ ⊓ Λ₂)).restrict_apply_univ W,
    Measure.restrict_sub_eq_restrict_sub_restrict hW,
    Measure.restrict_sub_eq_restrict_sub_restrict hW,
    restrict_inf_eq hW, sub_inf_univ_add_eq_etvDist]

/-- Component intensity triple `(Λ₁ ⊓ Λ₂, Λ₁ - (Λ₁ ⊓ Λ₂), Λ₂ - (Λ₁ ⊓ Λ₂))` indexed by `Fin 3`. -/
def poissonOverlapPiece (Λ₁ Λ₂ : Measure X) : Fin 3 → Measure X :=
  ![Λ₁ ⊓ Λ₂, Λ₁ - (Λ₁ ⊓ Λ₂), Λ₂ - (Λ₁ ⊓ Λ₂)]

/-- Defining formula for `TauCeti.Probability.poissonOverlapPiece`. -/
theorem poissonOverlapPiece_def (Λ₁ Λ₂ : Measure X) :
    poissonOverlapPiece Λ₁ Λ₂ = ![Λ₁ ⊓ Λ₂, Λ₁ - (Λ₁ ⊓ Λ₂), Λ₂ - (Λ₁ ⊓ Λ₂)] := (rfl)

/-- The shared overlap component `poissonOverlapPiece Λ₁ Λ₂ 0` equals `Λ₁ ⊓ Λ₂`. -/
@[simp, grind =]
theorem poissonOverlapPiece_zero (Λ₁ Λ₂ : Measure X) :
    poissonOverlapPiece Λ₁ Λ₂ 0 = Λ₁ ⊓ Λ₂ := (rfl)

/-- The left residual component `poissonOverlapPiece Λ₁ Λ₂ 1` equals `Λ₁ - (Λ₁ ⊓ Λ₂)`. -/
@[simp, grind =]
theorem poissonOverlapPiece_one (Λ₁ Λ₂ : Measure X) :
    poissonOverlapPiece Λ₁ Λ₂ 1 = Λ₁ - (Λ₁ ⊓ Λ₂) := (rfl)

/-- The right residual component `poissonOverlapPiece Λ₁ Λ₂ 2` equals `Λ₂ - (Λ₁ ⊓ Λ₂)`. -/
@[simp, grind =]
theorem poissonOverlapPiece_two (Λ₁ Λ₂ : Measure X) :
    poissonOverlapPiece Λ₁ Λ₂ 2 = Λ₂ - (Λ₁ ⊓ Λ₂) := (rfl)

/-- Each overlap component of two sigma-finite measures is sigma-finite. -/
instance instSigmaFinitePoissonOverlapPiece (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] (i : Fin 3) :
    SigmaFinite (poissonOverlapPiece Λ₁ Λ₂ i) := by
  fin_cases i
  · exact Measure.sigmaFinite_of_le Λ₁ inf_le_left
  · exact Measure.sigmaFinite_of_le Λ₁ Measure.sub_le
  · exact Measure.sigmaFinite_of_le Λ₂ Measure.sub_le

/-- The three-component independent Poisson product law on `Fin 3 → Measure X` with component
intensities `Λ₁ ⊓ Λ₂`, `Λ₁ - (Λ₁ ⊓ Λ₂)`, and `Λ₂ - (Λ₁ ⊓ Λ₂)`. -/
def poissonOverlapSampleLaw (Λ₁ Λ₂ : Measure X) [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    Measure (Fin 3 → Measure X) :=
  Measure.pi fun i ↦ (poissonOverlapPiece Λ₁ Λ₂ i).poissonLaw

/-- Defining equation for `TauCeti.Probability.poissonOverlapSampleLaw`. -/
theorem poissonOverlapSampleLaw_def (Λ₁ Λ₂ : Measure X) [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    poissonOverlapSampleLaw Λ₁ Λ₂ =
      Measure.pi fun i ↦ (poissonOverlapPiece Λ₁ Λ₂ i).poissonLaw := (rfl)

/-- `poissonOverlapSampleLaw Λ₁ Λ₂` is a probability measure. -/
instance instIsProbabilityMeasurePoissonOverlapSampleLaw (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    IsProbabilityMeasure (poissonOverlapSampleLaw Λ₁ Λ₂) := by
  rw [poissonOverlapSampleLaw_def]; infer_instance

/-- Left coupled realization `ω 0 + ω 1` on `Fin 3 → Measure X`. -/
def poissonOverlapLeft (ω : Fin 3 → Measure X) : Measure X := ω 0 + ω 1

/-- Defining equation for `TauCeti.Probability.poissonOverlapLeft`. -/
theorem poissonOverlapLeft_def (ω : Fin 3 → Measure X) : poissonOverlapLeft ω = ω 0 + ω 1 := (rfl)

/-- Set evaluation of the left coupled realization `poissonOverlapLeft ω`. -/
@[simp, grind =]
theorem poissonOverlapLeft_apply (ω : Fin 3 → Measure X) (A : Set X) :
    poissonOverlapLeft ω A = ω 0 A + ω 1 A := by rw [poissonOverlapLeft_def, add_apply]

/-- Right coupled realization `ω 0 + ω 2` on `Fin 3 → Measure X`. -/
def poissonOverlapRight (ω : Fin 3 → Measure X) : Measure X := ω 0 + ω 2

/-- Defining equation for `TauCeti.Probability.poissonOverlapRight`. -/
theorem poissonOverlapRight_def (ω : Fin 3 → Measure X) :
    poissonOverlapRight ω = ω 0 + ω 2 := (rfl)

/-- Set evaluation of the right coupled realization `poissonOverlapRight ω`. -/
@[simp, grind =]
theorem poissonOverlapRight_apply (ω : Fin 3 → Measure X) (A : Set X) :
    poissonOverlapRight ω A = ω 0 A + ω 2 A := by rw [poissonOverlapRight_def, add_apply]

private lemma isPoissonRandomMeasure_poissonOverlap_coord (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] (i : Fin 3) :
    IsPoissonRandomMeasure (poissonOverlapSampleLaw Λ₁ Λ₂) (fun ω ↦ ω i)
      (poissonOverlapPiece Λ₁ Λ₂ i) := by
  have hbase : IsPoissonRandomMeasure (poissonOverlapPiece Λ₁ Λ₂ i).poissonLaw id
      (poissonOverlapPiece Λ₁ Λ₂ i) := isPoissonRandomMeasure_poissonLaw _
  have hmp := measurePreserving_eval (fun j ↦ (poissonOverlapPiece Λ₁ Λ₂ j).poissonLaw) i
  refine hbase.of_identDistrib (measurable_pi_apply i)
    ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.map_id, poissonOverlapSampleLaw_def]; exact hmp.map_eq.symm

private lemma iIndepFun_poissonOverlap_coord (Λ₁ Λ₂ : Measure X) [SigmaFinite Λ₁]
    [SigmaFinite Λ₂] :
    iIndepFun (fun (i : Fin 3) (ω : Fin 3 → Measure X) ↦ ω i) (poissonOverlapSampleLaw Λ₁ Λ₂) := by
  rw [poissonOverlapSampleLaw_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- `poissonOverlapLeft` is a Poisson random measure with intensity `Λ₁` under
`poissonOverlapSampleLaw Λ₁ Λ₂`. -/
theorem isPoissonRandomMeasure_poissonOverlapLeft (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    IsPoissonRandomMeasure (poissonOverlapSampleLaw Λ₁ Λ₂) poissonOverlapLeft Λ₁ := by
  have hsum := isPoissonRandomMeasure_finsetSum (s := ({0, 1} : Finset (Fin 3)))
    (N := fun (i : Fin 3) (ω : Fin 3 → Measure X) ↦ ω i) (Λ := poissonOverlapPiece Λ₁ Λ₂)
    (fun i _ ↦ isPoissonRandomMeasure_poissonOverlap_coord Λ₁ Λ₂ i)
    ((iIndepFun_poissonOverlap_coord Λ₁ Λ₂).precomp Subtype.val_injective)
  have hfun : (fun ω : Fin 3 → Measure X ↦ ∑ i ∈ ({0, 1} : Finset (Fin 3)), ω i) =
      poissonOverlapLeft := by ext ω A; simp [poissonOverlapLeft_def]
  have : SigmaFinite (Λ₁ ⊓ Λ₂) := Measure.sigmaFinite_of_le Λ₁ inf_le_left
  have hΛ : ∑ i ∈ ({0, 1} : Finset (Fin 3)), poissonOverlapPiece Λ₁ Λ₂ i = Λ₁ := by
    rw [Finset.sum_pair (by decide), poissonOverlapPiece_zero, poissonOverlapPiece_one,
      add_comm, sub_add_cancel_of_le_sigmaFinite inf_le_left]
  rwa [hfun, hΛ] at hsum

/-- `poissonOverlapRight` is a Poisson random measure with intensity `Λ₂` under
`poissonOverlapSampleLaw Λ₁ Λ₂`. -/
theorem isPoissonRandomMeasure_poissonOverlapRight (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    IsPoissonRandomMeasure (poissonOverlapSampleLaw Λ₁ Λ₂) poissonOverlapRight Λ₂ := by
  have hsum := isPoissonRandomMeasure_finsetSum (s := ({0, 2} : Finset (Fin 3)))
    (N := fun (i : Fin 3) (ω : Fin 3 → Measure X) ↦ ω i) (Λ := poissonOverlapPiece Λ₁ Λ₂)
    (fun i _ ↦ isPoissonRandomMeasure_poissonOverlap_coord Λ₁ Λ₂ i)
    ((iIndepFun_poissonOverlap_coord Λ₁ Λ₂).precomp Subtype.val_injective)
  have hfun : (fun ω : Fin 3 → Measure X ↦ ∑ i ∈ ({0, 2} : Finset (Fin 3)), ω i) =
      poissonOverlapRight := by ext ω A; simp [poissonOverlapRight_def]
  have : SigmaFinite (Λ₁ ⊓ Λ₂) := Measure.sigmaFinite_of_le Λ₁ inf_le_left
  have hΛ : ∑ i ∈ ({0, 2} : Finset (Fin 3)), poissonOverlapPiece Λ₁ Λ₂ i = Λ₂ := by
    rw [Finset.sum_pair (by decide), poissonOverlapPiece_zero, poissonOverlapPiece_two,
      add_comm, sub_add_cancel_of_le_sigmaFinite inf_le_right]
  rwa [hfun, hΛ] at hsum

/-- **Exact residual-activity probability**: on any measurable window `W : Set X`, the event that
either independent residual Poisson component `ω 1` or `ω 2` charges `W` has exact probability
`1 - ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W)`. -/
theorem poissonOverlapSampleLaw_residual_ne_zero (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] {W : Set X} (hW : MeasurableSet W) :
    poissonOverlapSampleLaw Λ₁ Λ₂ {ω | ω 1 W ≠ 0 ∨ ω 2 W ≠ 0} =
      1 - (ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W) : ℝ≥0∞) := by
  have hind12 : IndepFun (fun ω : Fin 3 → Measure X ↦ ω 1 W)
      (fun ω : Fin 3 → Measure X ↦ ω 2 W) (poissonOverlapSampleLaw Λ₁ Λ₂) :=
    ((iIndepFun_poissonOverlap_coord Λ₁ Λ₂).indepFun (show (1 : Fin 3) ≠ 2 by decide)).comp
      (Measure.measurable_coe hW) (Measure.measurable_coe hW)
  have hm1 : MeasurableSet {ω : Fin 3 → Measure X | ω 1 W = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hW).comp (measurable_pi_apply 1)) measurable_const
  have hm2 : MeasurableSet {ω : Fin 3 → Measure X | ω 2 W = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hW).comp (measurable_pi_apply 2)) measurable_const
  have hcompl : {ω : Fin 3 → Measure X | ω 1 W ≠ 0 ∨ ω 2 W ≠ 0} =
      ({ω | ω 1 W = 0} ∩ {ω | ω 2 W = 0})ᶜ := by ext ω; simp
  have hind_inter : poissonOverlapSampleLaw Λ₁ Λ₂ ({ω | ω 1 W = 0} ∩ {ω | ω 2 W = 0}) =
      poissonOverlapSampleLaw Λ₁ Λ₂ {ω | ω 1 W = 0} *
        poissonOverlapSampleLaw Λ₁ Λ₂ {ω | ω 2 W = 0} :=
    hind12.measure_inter_preimage_eq_mul (s := {0}) (t := {0})
      (measurableSet_singleton 0) (measurableSet_singleton 0)
  rw [hcompl, measure_compl (hm1.inter hm2) (measure_ne_top _ _), measure_univ, hind_inter,
    ← Measure.voidProb_def _ (fun ω : Fin 3 → Measure X ↦ ω 1),
    (isPoissonRandomMeasure_poissonOverlap_coord Λ₁ Λ₂ 1).voidProb_eq hW,
    ← Measure.voidProb_def _ (fun ω : Fin 3 → Measure X ↦ ω 2),
    (isPoissonRandomMeasure_poissonOverlap_coord Λ₁ Λ₂ 2).voidProb_eq hW,
    ← ENNReal.coe_mul, ← ENNReal.expNeg_add, poissonOverlapPiece_one, poissonOverlapPiece_two]

/-- Window disagreement bound for the canonical overlap coupling `poissonOverlapLeft` and
`poissonOverlapRight` without requiring `MeasurableEq (Measure X)`. -/
theorem poissonOverlapSampleLaw_restrict_ne_le_one_sub_expNeg (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] {W : Set X} (hW : MeasurableSet W) :
    poissonOverlapSampleLaw Λ₁ Λ₂
      {ω | (poissonOverlapLeft ω).restrict W ≠ (poissonOverlapRight ω).restrict W} ≤
      1 - (ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W) : ℝ≥0∞) := by
  rw [← poissonOverlapSampleLaw_residual_ne_zero Λ₁ Λ₂ hW]
  refine measure_mono fun ω hne ↦ ?_
  by_contra hboth
  simp only [mem_ofPred_eq, not_or, Classical.not_not] at hboth
  apply hne
  have h1 : (ω 1).restrict W = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hboth.1
  have h2 : (ω 2).restrict W = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hboth.2
  rw [poissonOverlapLeft_def, poissonOverlapRight_def, Measure.restrict_add, Measure.restrict_add,
    h1, h2]

end OverlapCoupling

section ExistsOverlapCoupling

/-- **General sigma-finite Poisson coupling theorem**: for any two sigma-finite measures
`Λ₁, Λ₂ : Measure X` (without topological or diagonal-measurability assumptions on `X` or
`Measure X`), there exist a probability space `(Ω, P)` and coupled Poisson random measures
`N₁, N₂ : Ω → Measure X` of intensities `Λ₁` and `Λ₂` whose restrictions on every measurable window
`W` disagree with outer probability at most
`1 - ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W)`. -/
theorem exists_coupled_isPoissonRandomMeasure.{u} {X : Type u} [MeasurableSpace X]
    (Λ₁ Λ₂ : Measure X) [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : Ω → Measure X),
      IsProbabilityMeasure P ∧ IsPoissonRandomMeasure P N₁ Λ₁ ∧ IsPoissonRandomMeasure P N₂ Λ₂ ∧
      ∀ {W : Set X}, MeasurableSet W →
        P {ω | (N₁ ω).restrict W ≠ (N₂ ω).restrict W} ≤
          1 - (ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W) : ℝ≥0∞) :=
  ⟨Fin 3 → Measure X, inferInstance, poissonOverlapSampleLaw Λ₁ Λ₂,
    poissonOverlapLeft, poissonOverlapRight, inferInstance,
    isPoissonRandomMeasure_poissonOverlapLeft Λ₁ Λ₂,
    isPoissonRandomMeasure_poissonOverlapRight Λ₁ Λ₂,
    fun {_} hW ↦ poissonOverlapSampleLaw_restrict_ne_le_one_sub_expNeg Λ₁ Λ₂ hW⟩

/-- Specialization of `exists_coupled_isPoissonRandomMeasure` to finite intensity measures
`Λ₁, Λ₂`, bounding global disagreement `P {ω | N₁ ω ≠ N₂ ω}` by
`1 - ENNReal.expNeg (etvDist Λ₁ Λ₂)` and by `etvDist Λ₁ Λ₂`. -/
theorem exists_coupled_isPoissonRandomMeasure_finite.{u} {X : Type u} [MeasurableSpace X]
    (Λ₁ Λ₂ : Measure X) [IsFiniteMeasure Λ₁] [IsFiniteMeasure Λ₂] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : Ω → Measure X),
      IsProbabilityMeasure P ∧ IsPoissonRandomMeasure P N₁ Λ₁ ∧ IsPoissonRandomMeasure P N₂ Λ₂ ∧
      P {ω | N₁ ω ≠ N₂ ω} ≤ 1 - (ENNReal.expNeg (etvDist Λ₁ Λ₂) : ℝ≥0∞) ∧
      P {ω | N₁ ω ≠ N₂ ω} ≤ etvDist Λ₁ Λ₂ := by
  have h1 : poissonOverlapSampleLaw Λ₁ Λ₂ {ω | poissonOverlapLeft ω ≠ poissonOverlapRight ω} ≤
      1 - (ENNReal.expNeg (etvDist Λ₁ Λ₂) : ℝ≥0∞) := by
    simpa only [Measure.restrict_univ, sub_inf_univ_add_eq_etvDist] using
      poissonOverlapSampleLaw_restrict_ne_le_one_sub_expNeg Λ₁ Λ₂ MeasurableSet.univ
  exact ⟨Fin 3 → Measure X, inferInstance, poissonOverlapSampleLaw Λ₁ Λ₂,
    poissonOverlapLeft, poissonOverlapRight, inferInstance,
    isPoissonRandomMeasure_poissonOverlapLeft Λ₁ Λ₂,
    isPoissonRandomMeasure_poissonOverlapRight Λ₁ Λ₂, h1,
    h1.trans (ENNReal.one_sub_expNeg_le _)⟩

end ExistsOverlapCoupling

end TauCeti.Probability
