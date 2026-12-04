module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.Integration

/-!
# Completed Canonical Wiener Space, Usual Conditions, and Path-Law Uniqueness

This module constructs the canonical completed $m$-dimensional Wiener probability space in an
arbitrary universe `u`, proves that its augmented natural filtration satisfies the usual conditions
(completeness and right-continuity), establishes null-augmentation and Doob–Dynkin measurable
factorization results for standard Borel codomains, identifies the raw natural filtration with
pullbacks of coordinate evaluations on $C([0, T], \mathbb{R}^m)$, and proves uniqueness of the
continuous-path law on $C([0, T], \mathbb{R}^m)$ for any filtered independent pre-Brownian motion
with almost surely continuous sample paths on a filtration satisfying the usual conditions.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.CompletedWienerSpace`,
  `PaperLib.ProbabilityTheory.completedWienerCoord`,
  `PaperLib.ProbabilityTheory.completedWienerMeasurableSpace`,
  `PaperLib.ProbabilityTheory.completedWienerMeasure`,
  `PaperLib.ProbabilityTheory.completedWienerRawFiltration`,
  `PaperLib.ProbabilityTheory.completedWienerFiltration`: canonical universe-polymorphic completed
  Wiener space, coordinate Brownian motion, completed ambient $\sigma$-algebra, Wiener measure,
  and raw and null-augmented natural filtrations.
- `PaperLib.ProbabilityTheory.isFilteredIndepPreBrownian_completedWiener`,
  `PaperLib.ProbabilityTheory.satisfiesUsualConditions_completedWienerFiltration`,
  `PaperLib.ProbabilityTheory.completedWienerFiltration_eq_nullAug`: filtered Brownian structure
  and usual conditions (completeness and right-continuity via Blumenthal-type future-increment
  independence).
- `PaperLib.ProbabilityTheory.exists_measurable_ae_eq_of_nullAug`,
  `PaperLib.ProbabilityTheory.exists_measurable_comp_of_measurable_comap`,
  `PaperLib.ProbabilityTheory.rawWienerFiltration_eq_comap_eval`,
  `PaperLib.ProbabilityTheory.rawWienerFiltration_eq_comap_continuousPathOnIcc`: null-augmentation
  modification, Doob–Dynkin factorization, and finite-horizon continuous-path pullback identities.
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_map_continuousPathOnIcc`,
  `PaperLib.ProbabilityTheory.map_continuousPathOnIcc_eq_completedWiener`: uniqueness of the
  $C([0, T], \mathbb{R}^m)$ path law for any almost surely continuous filtered independent
  pre-Brownian motion.
-/

public section

open Filter MeasureTheory Set TauCeti.Probability ProbabilityTheory
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Canonical completed Wiener space in universe `u` -/

section CompletedWienerConstruction

/-- Universe-polymorphic carrier of the canonical $m$-dimensional Wiener space, obtained by lifting
the glued path product `Fin m → ℕ → C(unitInterval, ℝ)` to universe `u`. -/
abbrev CompletedWienerSpace.{u} (m : ℕ) : Type u :=
  ULift.{u} (Fin m → ℕ → C(unitInterval, ℝ))

/-- Canonical $m$-dimensional coordinate Brownian motion on `CompletedWienerSpace.{u} m`. -/
noncomputable def completedWienerCoord.{u} (m : ℕ) (k : Fin m) (t : ℝ≥0)
    (ω : CompletedWienerSpace.{u} m) : ℝ :=
  piGluedWienerProcess (Fin m) k t ω.down

/-- Definitional unfolding of `completedWienerCoord`. -/
theorem completedWienerCoord_def.{u} (m : ℕ) :
    completedWienerCoord.{u} m = fun k t ω ↦ piGluedWienerProcess (Fin m) k t ω.down := by rfl

/-- Pointwise evaluation of `completedWienerCoord`. -/
@[simp, grind =]
theorem completedWienerCoord_apply.{u} (m : ℕ) (k : Fin m) (t : ℝ≥0)
    (ω : CompletedWienerSpace.{u} m) :
    completedWienerCoord.{u} m k t ω = gluedWienerProcess t (ω.down k) := by
  exact piGluedWienerProcess_apply (Fin m) k t ω.down

/-- Every coordinate path of `completedWienerCoord` starts at `0`. -/
theorem completedWienerCoord_zero.{u} (m : ℕ) (k : Fin m) (ω : CompletedWienerSpace.{u} m) :
    completedWienerCoord.{u} m k 0 ω = 0 := by
  simp [completedWienerCoord_apply, gluedWienerProcess_zero]

/-- Every coordinate sample path of `completedWienerCoord` is everywhere continuous. -/
theorem continuous_completedWienerCoord.{u} (m : ℕ) (k : Fin m) (ω : CompletedWienerSpace.{u} m) :
    Continuous (fun t ↦ completedWienerCoord.{u} m k t ω) := by
  simpa [completedWienerCoord_apply] using continuous_gluedWienerProcess (ω.down k)

@[instance_reducible]
private def completedWienerProdMS.{u} (m : ℕ) : MeasurableSpace (CompletedWienerSpace.{u} m) :=
  MeasurableSpace.comap ULift.down inferInstance

@[instance_reducible]
private noncomputable def completedWienerRawSeq.{u} (m : ℕ) (t : ℝ≥0) :
    MeasurableSpace (CompletedWienerSpace.{u} m) :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k s ω)
    inferInstance

@[instance_reducible]
private noncomputable def completedWienerBaseMS.{u} (m : ℕ) :
    MeasurableSpace (CompletedWienerSpace.{u} m) :=
  ⨆ t : ℝ≥0, completedWienerRawSeq.{u} m t

private lemma completedWienerRawSeq_mono.{u} (m : ℕ) :
    Monotone (completedWienerRawSeq.{u} m) :=
  fun _ _ hst ↦ iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hr.trans hst) le_rfl

private lemma completedWienerBaseMS_le_prod.{u} (m : ℕ) :
    completedWienerBaseMS.{u} m ≤ completedWienerProdMS.{u} m := by
  refine iSup_le fun t ↦ iSup₂_le fun s _ ↦ ?_
  have hm : Measurable (fun x : Fin m → ℕ → C(unitInterval, ℝ) ↦
      fun k : Fin m ↦ piGluedWienerProcess (Fin m) k s x) :=
    Measurable.of_eval fun k ↦ (measurable_gluedWienerProcess s).comp (measurable_pi_apply k)
  change MeasurableSpace.comap
      ((fun x k ↦ piGluedWienerProcess (Fin m) k s x) ∘ ULift.down) inferInstance ≤
    MeasurableSpace.comap ULift.down inferInstance
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

private lemma measurable_ulift_up_prod.{u} (m : ℕ) :
    @Measurable (Fin m → ℕ → C(unitInterval, ℝ)) (CompletedWienerSpace.{u} m)
      inferInstance (completedWienerProdMS.{u} m) ULift.up := by
  refine measurable_iff_comap_le.mpr ?_
  rw [completedWienerProdMS, MeasurableSpace.comap_comp]
  exact (@MeasurableSpace.comap_id (Fin m → ℕ → C(unitInterval, ℝ)) inferInstance).le

private noncomputable def completedWienerLiftMeasure.{u} (m : ℕ) :
    @Measure (CompletedWienerSpace.{u} m) (completedWienerProdMS.{u} m) :=
  @Measure.map _ _ inferInstance (completedWienerProdMS.{u} m) ULift.up
    (piGluedWienerMeasure (Fin m))

private noncomputable def completedWienerBaseMeasure.{u} (m : ℕ) :
    @Measure (CompletedWienerSpace.{u} m) (completedWienerBaseMS.{u} m) :=
  (completedWienerLiftMeasure.{u} m).trim (completedWienerBaseMS_le_prod.{u} m)

private lemma isProbabilityMeasure_completedWienerBaseMeasure.{u} (m : ℕ) :
    @IsProbabilityMeasure (CompletedWienerSpace.{u} m) (completedWienerBaseMS.{u} m)
      (completedWienerBaseMeasure.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerBaseMS.{u} m
  refine ⟨?_⟩
  change ((completedWienerLiftMeasure.{u} m).trim (completedWienerBaseMS_le_prod.{u} m)) univ = 1
  rw [trim_measurableSet_eq (completedWienerBaseMS_le_prod.{u} m) MeasurableSet.univ]
  change (@Measure.map _ _ inferInstance (completedWienerProdMS.{u} m) ULift.up
      (piGluedWienerMeasure (Fin m))) univ = 1
  rw [@Measure.map_apply _ _ inferInstance (completedWienerProdMS.{u} m) _ ULift.up
    (measurable_ulift_up_prod.{u} m) _ (@MeasurableSet.univ _ (completedWienerProdMS.{u} m))]
  simp

/-- Completed ambient $\sigma$-algebra on `CompletedWienerSpace.{u} m`, obtained by null-augmenting
the base $\sigma$-algebra generated by the coordinate process with respect to the trimmed Wiener
measure. Intentionally not registered as a global `instance` on `ULift`. -/
@[instance_reducible]
noncomputable def completedWienerMeasurableSpace.{u} (m : ℕ) :
    MeasurableSpace (CompletedWienerSpace.{u} m) :=
  @NullMeasurableSpace.instMeasurableSpace (CompletedWienerSpace.{u} m)
    (completedWienerBaseMS.{u} m) (completedWienerBaseMeasure.{u} m)

/-- Completed canonical $m$-dimensional Wiener measure on
`(CompletedWienerSpace.{u} m, completedWienerMeasurableSpace.{u} m)`. -/
noncomputable def completedWienerMeasure.{u} (m : ℕ) :
    @Measure (CompletedWienerSpace.{u} m) (completedWienerMeasurableSpace.{u} m) :=
  @Measure.completion (CompletedWienerSpace.{u} m) (completedWienerBaseMS.{u} m)
    (completedWienerBaseMeasure.{u} m)

private lemma completedWienerMeasure_apply.{u} (m : ℕ) (s : Set (CompletedWienerSpace.{u} m)) :
    completedWienerMeasure.{u} m s = completedWienerBaseMeasure.{u} m s :=
  @Measure.completion_apply (CompletedWienerSpace.{u} m) (completedWienerBaseMS.{u} m)
    (completedWienerBaseMeasure.{u} m) s

private lemma ae_completedWienerMeasure.{u} (m : ℕ) :
    ae (completedWienerMeasure.{u} m) = ae (completedWienerBaseMeasure.{u} m) :=
  @Measure.ae_completion (CompletedWienerSpace.{u} m) (completedWienerBaseMS.{u} m)
    (completedWienerBaseMeasure.{u} m)

private lemma completedWienerBaseMS_le_completed.{u} (m : ℕ) :
    completedWienerBaseMS.{u} m ≤ completedWienerMeasurableSpace.{u} m :=
  fun s hs ↦ ⟨s, hs, EventuallyEqSet.rfl⟩

/-- `completedWienerMeasure.{u} m` is a probability measure. -/
theorem isProbabilityMeasure_completedWienerMeasure.{u} (m : ℕ) :
    @IsProbabilityMeasure (CompletedWienerSpace.{u} m) (completedWienerMeasurableSpace.{u} m)
      (completedWienerMeasure.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  refine ⟨?_⟩
  rw [completedWienerMeasure_apply]
  exact @measure_univ _ (completedWienerBaseMS.{u} m) (completedWienerBaseMeasure.{u} m)
    (isProbabilityMeasure_completedWienerBaseMeasure.{u} m)

/-- Raw (uncompleted) natural filtration of `completedWienerCoord.{u} m` inside
`completedWienerMeasurableSpace.{u} m`. -/
noncomputable def completedWienerRawFiltration.{u} (m : ℕ) :
    Filtration ℝ≥0 (completedWienerMeasurableSpace.{u} m) where
  seq := completedWienerRawSeq.{u} m
  mono' := completedWienerRawSeq_mono.{u} m
  le' t :=
    (le_iSup (completedWienerRawSeq.{u} m) t).trans (completedWienerBaseMS_le_completed.{u} m)

/-- Formula for the $\sigma$-algebra of `completedWienerRawFiltration.{u} m` at time `t`. -/
theorem completedWienerRawFiltration_apply.{u} (m : ℕ) (t : ℝ≥0) :
    completedWienerRawFiltration.{u} m t =
      ⨆ s ≤ t, MeasurableSpace.comap (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k s ω)
        inferInstance := by rfl

/-- Characterization of sets measurable in `completedWienerMeasurableSpace.{u} m` as sets agreeing
almost surely with a set in the base $\sigma$-algebra `⨆ t, completedWienerRawFiltration m t`. -/
theorem completedWienerMeasurableSpace_iff.{u} (m : ℕ) (s : Set (CompletedWienerSpace.{u} m)) :
    @MeasurableSet (CompletedWienerSpace.{u} m) (completedWienerMeasurableSpace.{u} m) s ↔
      ∃ A, MeasurableSet[⨆ t : ℝ≥0, completedWienerRawFiltration.{u} m t] A ∧
        s =ᵐ[completedWienerMeasure.{u} m] A := by
  change (∃ A, MeasurableSet[completedWienerBaseMS.{u} m] A ∧
    s =ᵐ[completedWienerBaseMeasure.{u} m] A) ↔ _
  rw [ae_completedWienerMeasure]
  rfl

/-- Null-augmented canonical filtration on `CompletedWienerSpace.{u} m`. -/
noncomputable def completedWienerFiltration.{u} (m : ℕ) :
    Filtration ℝ≥0 (completedWienerMeasurableSpace.{u} m) where
  seq t :=
    eventuallyMeasurableSpace (completedWienerRawSeq.{u} m t)
      (ae (completedWienerBaseMeasure.{u} m))
  mono' _ _ hst _ := fun ⟨A, hA, hsA⟩ ↦ ⟨A, completedWienerRawSeq_mono.{u} m hst _ hA, hsA⟩
  le' t _ := fun ⟨A, hA, hsA⟩ ↦ ⟨A, le_iSup (completedWienerRawSeq.{u} m) t _ hA, hsA⟩

/-- Characterization of `completedWienerFiltration.{u} m t` as the null-augmentation of
`completedWienerRawFiltration.{u} m t` with respect to `completedWienerMeasure.{u} m`. -/
theorem completedWienerFiltration_eq_nullAug.{u} (m : ℕ) (t : ℝ≥0)
    (s : Set (CompletedWienerSpace.{u} m)) :
    MeasurableSet[completedWienerFiltration.{u} m t] s ↔
      ∃ A, MeasurableSet[completedWienerRawFiltration.{u} m t] A ∧
        s =ᵐ[completedWienerMeasure.{u} m] A := by
  change (∃ A, MeasurableSet[completedWienerRawSeq.{u} m t] A ∧
    s =ᵐ[completedWienerBaseMeasure.{u} m] A) ↔ _
  rw [ae_completedWienerMeasure]
  rfl

/-- The raw natural filtration is contained in the completed filtration. -/
theorem completedWienerRawFiltration_le_completedWienerFiltration.{u} (m : ℕ) :
    completedWienerRawFiltration.{u} m ≤ completedWienerFiltration.{u} m := by
  intro t s hA
  exact ⟨s, hA, EventuallyEqSet.rfl⟩

private lemma completedWienerMeasure_eq_piGlued.{u} (m : ℕ)
    {s : Set (CompletedWienerSpace.{u} m)}
    (hs : MeasurableSet[completedWienerBaseMS.{u} m] s) :
    completedWienerMeasure.{u} m s = piGluedWienerMeasure (Fin m) (ULift.up ⁻¹' s) := by
  rw [completedWienerMeasure_apply]
  change ((completedWienerLiftMeasure.{u} m).trim (completedWienerBaseMS_le_prod.{u} m)) s = _
  rw [trim_measurableSet_eq (completedWienerBaseMS_le_prod.{u} m) hs]
  change (@Measure.map _ _ inferInstance (completedWienerProdMS.{u} m) ULift.up
      (piGluedWienerMeasure (Fin m))) s = _
  rw [@Measure.map_apply _ _ inferInstance (completedWienerProdMS.{u} m) _ ULift.up
    (measurable_ulift_up_prod.{u} m) _ (completedWienerBaseMS_le_prod.{u} m _ hs)]

private lemma completedWienerMeasure_map_eq_piGlued.{u} {E : Type*} [MeasurableSpace E] (m : ℕ)
    {f : CompletedWienerSpace.{u} m → E}
    (hf : Measurable[completedWienerBaseMS.{u} m] f) :
    @Measure.map _ _ (completedWienerMeasurableSpace.{u} m) inferInstance f
        (completedWienerMeasure.{u} m) =
      (piGluedWienerMeasure (Fin m)).map (f ∘ ULift.up) := by
  have hf_c : @Measurable _ _ (completedWienerMeasurableSpace.{u} m) inferInstance f :=
    hf.mono (completedWienerBaseMS_le_completed.{u} m) le_rfl
  have hf_u : Measurable (f ∘ ULift.up) :=
    (hf.mono (completedWienerBaseMS_le_prod.{u} m) le_rfl).comp (measurable_ulift_up_prod.{u} m)
  ext s hs
  rw [@Measure.map_apply _ _ (completedWienerMeasurableSpace.{u} m) inferInstance _ f hf_c s hs,
    Measure.map_apply hf_u hs]
  exact completedWienerMeasure_eq_piGlued.{u} m (hf hs)

/-- The canonical coordinate process `completedWienerCoord.{u} m` is a filtered independent
pre-Brownian motion for `completedWienerFiltration.{u} m` and `completedWienerMeasure.{u} m`. -/
theorem isFilteredIndepPreBrownian_completedWiener.{u} (m : ℕ) :
    @IsFilteredIndepPreBrownian (Fin m) (CompletedWienerSpace.{u} m)
      (completedWienerMeasurableSpace.{u} m) (completedWienerFiltration.{u} m)
      (completedWienerCoord.{u} m) (completedWienerMeasure.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  have hprob : IsProbabilityMeasure (completedWienerMeasure.{u} m) :=
    isProbabilityMeasure_completedWienerMeasure.{u} m
  have hcoord_raw : ∀ k t, Measurable[completedWienerRawFiltration.{u} m t]
      (completedWienerCoord.{u} m k t) := fun k t ↦ by
    have hvec : Measurable[completedWienerRawFiltration.{u} m t]
        (fun ω (j : Fin m) ↦ completedWienerCoord.{u} m j t ω) := by
      rw [completedWienerRawFiltration_apply, measurable_iff_comap_le]
      exact le_iSup₂_of_le t (le_refl t) le_rfl
    exact (measurable_pi_apply k).comp hvec
  have hcoord_base : ∀ k t, Measurable[completedWienerBaseMS.{u} m]
      (completedWienerCoord.{u} m k t) := fun k t ↦
    (hcoord_raw k t).mono (le_iSup (completedWienerRawSeq.{u} m) t) le_rfl
  have hpi_filt := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin m)
  refine ⟨hprob, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun I ↦ ?_⟩
    have hm_I : Measurable[completedWienerBaseMS.{u} m]
        (fun ω (t : I) ↦ completedWienerCoord.{u} m k t.1 ω) :=
      (@measurable_pi_iff _ _ _ (completedWienerBaseMS.{u} m) _ _).mpr fun t ↦ hcoord_base k t.1
    refine ⟨(hm_I.mono (completedWienerBaseMS_le_completed.{u} m) le_rfl).aemeasurable, ?_⟩
    change (completedWienerMeasure.{u} m).map
        (fun ω (t : I) ↦ completedWienerCoord.{u} m k t.1 ω) = _
    rw [completedWienerMeasure_map_eq_piGlued.{u} m hm_I]
    exact ((hpi_filt.2.1 k).hasLaw I).map_eq
  · intro k t
    exact (hcoord_raw k t).mono
      (completedWienerRawFiltration_le_completedWienerFiltration.{u} m t) le_rfl
  · intro s t hst
    have hm_inc_base : Measurable[completedWienerBaseMS.{u} m]
        (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k t ω -
          completedWienerCoord.{u} m k s ω) :=
      (@measurable_pi_iff _ _ _ (completedWienerBaseMS.{u} m) _ _).mpr fun k ↦
        (hcoord_base k t).sub (hcoord_base k s)
    refine ⟨?_, ?_⟩
    · change iIndepFun
        (fun k ↦ completedWienerCoord.{u} m k t - completedWienerCoord.{u} m k s)
        (completedWienerMeasure.{u} m)
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦
            (((hcoord_base k t).sub (hcoord_base k s)).mono
              (completedWienerBaseMS_le_completed.{u} m) le_rfl).aemeasurable)]
      dsimp only [Pi.sub_apply]
      rw [completedWienerMeasure_map_eq_piGlued.{u} m hm_inc_base]
      have hmap_k : ∀ k : Fin m,
          (completedWienerMeasure.{u} m).map
              (completedWienerCoord.{u} m k t - completedWienerCoord.{u} m k s) =
            (piGluedWienerMeasure (Fin m)).map
              (fun x ↦ piGluedWienerProcess (Fin m) k t x -
                piGluedWienerProcess (Fin m) k s x) := fun k ↦
        completedWienerMeasure_map_eq_piGlued.{u} m ((hcoord_base k t).sub (hcoord_base k s))
      simp_rw [hmap_k]
      exact (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
        ((measurable_gluedWienerProcess t).comp (measurable_pi_apply k) |>.sub
          ((measurable_gluedWienerProcess s).comp (measurable_pi_apply k))).aemeasurable).mp
        (hpi_filt.2.2.2 hst).1
    · rw [Indep_iff]
      intro u v hu hv
      rcases (completedWienerFiltration_eq_nullAug.{u} m s v).mp hv with ⟨v₀, hv₀, hvv₀⟩
      have hu_b : MeasurableSet[completedWienerBaseMS.{u} m] u := hm_inc_base.comap_le _ hu
      have hv₀_b : MeasurableSet[completedWienerBaseMS.{u} m] v₀ :=
        le_iSup (completedWienerRawSeq.{u} m) s _ hv₀
      rw [measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl hvv₀), measure_congr hvv₀,
        completedWienerMeasure_eq_piGlued.{u} m (hu_b.inter hv₀_b),
        completedWienerMeasure_eq_piGlued.{u} m hu_b,
        completedWienerMeasure_eq_piGlued.{u} m hv₀_b]
      have hu_pre : MeasurableSet[MeasurableSpace.comap
          (fun x (k : Fin m) ↦ piGluedWienerProcess (Fin m) k t x -
            piGluedWienerProcess (Fin m) k s x) inferInstance] (ULift.up ⁻¹' u) := by
        rcases hu with ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
      have hle : (completedWienerRawSeq.{u} m s).comap ULift.up ≤
          Filtration.natural (fun r x (k : Fin m) ↦ piGluedWienerProcess (Fin m) k r x)
            (fun r ↦ (Measurable.of_eval fun k ↦
              (measurable_gluedWienerProcess r).comp (measurable_pi_apply k)).stronglyMeasurable)
            s := by
        simp only [completedWienerRawSeq, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        exact iSup₂_le fun r hr ↦ le_iSup₂_of_le r hr le_rfl
      exact ((Indep_iff _ _ _).mp (hpi_filt.2.2.2 hst).2) (ULift.up ⁻¹' u) (ULift.up ⁻¹' v₀)
        hu_pre (hle _ ⟨v₀, hv₀, rfl⟩)

end CompletedWienerConstruction

/-! ### Section 2: Right-continuity and usual conditions for `completedWienerFiltration` -/

section UsualConditions

private lemma isPiSystem_inter_measurableSet {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem {s : Set Ω | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B} := by
  rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂,
    by ext ω; simp [and_left_comm, and_assoc]⟩

private lemma sup_eq_generateFrom_inter {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {s : Set Ω | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · exact fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨A, univ, hA, MeasurableSet.univ, (inter_univ A).symm⟩
  · exact fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨univ, B, MeasurableSet.univ, hB, (univ_inter B).symm⟩
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    exact (le_sup_left (a := m₁) (b := m₂) A hA).inter (le_sup_right (a := m₁) (b := m₂) B hB)

private lemma indep_sup_of_indep_of_le {Ω : Type*} {m₁ m₂ m₃ m₄ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ) (h3 : m₃ ≤ mΩ)
    (h24 : m₂ ≤ m₄) (h34 : m₃ ≤ m₄)
    (h14 : Indep m₁ m₄ P) (h23 : Indep m₂ m₃ P) :
    Indep (m₁ ⊔ m₂) m₃ P := by
  have hpi3 : IsPiSystem {s : Set Ω | MeasurableSet[m₃] s} :=
    fun _ h₁ _ h₂ _ ↦ MeasurableSet.inter h₁ h₂
  refine IndepSets.indep (sup_le h1 h2) h3
    (isPiSystem_inter_measurableSet m₁ m₂) hpi3
    (sup_eq_generateFrom_inter m₁ m₂)
    (@MeasurableSpace.generateFrom_measurableSet Ω m₃).symm ?_
  rw [IndepSets_iff]
  rintro _ D ⟨A, B, hA, hB, rfl⟩ hD
  have h14' := (Indep_iff _ _ P).mp h14
  have h23' := (Indep_iff _ _ P).mp h23
  calc
    P ((A ∩ B) ∩ D) = P (A ∩ (B ∩ D)) := by rw [inter_assoc]
    _ = P A * P (B ∩ D) := h14' A (B ∩ D) hA ((h24 _ hB).inter (h34 _ hD))
    _ = P A * (P B * P D) := by rw [h23' B D hB hD]
    _ = (P A * P B) * P D := by ring
    _ = P (A ∩ B) * P D := by rw [h14' A B hA (h24 _ hB)]

private lemma indep_future_finset_rightCont {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ.rightCont B P) (t : ℝ≥0) :
    ∀ n : ℕ, ∀ I : Finset ℝ≥0, I.card ≤ n → (∀ r ∈ I, t ≤ r) →
      Indep (⨆ r ∈ I, MeasurableSpace.comap (fun ω i ↦ B i r ω - B i t ω) inferInstance)
        (ℱ.rightCont t) P := by
  have := hB.isProbabilityMeasure
  intro n
  induction n with
  | zero =>
    intro I hcard _
    obtain rfl : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [indep_bot_left]
  | succ n ih =>
    intro I hcard hI_ge
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · simp [indep_bot_left]
    let u := I.max' hIne
    have huI : u ∈ I := I.max'_mem hIne
    let J := I.erase u
    have hJcard : J.card ≤ n := by rw [Finset.card_erase_of_mem huI]; omega
    have hJ_ge : ∀ r ∈ J, t ≤ r := fun r hr ↦ hI_ge r (Finset.mem_of_mem_erase hr)
    rcases J.eq_empty_or_nonempty with hJempty | hJne
    · have hI_eq : I = {u} := by
        ext r
        simp only [Finset.mem_singleton]
        refine ⟨fun hr ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ huI⟩
        have : r ∈ J := Finset.mem_erase.mpr ⟨hne, hr⟩
        rw [hJempty] at this
        exact Finset.notMem_empty _ this
      rw [hI_eq]
      simpa using (hB.2.2.2 (hI_ge u huI)).2
    · let s := J.max' hJne
      have hsJ : s ∈ J := J.max'_mem hJne
      have hts : t ≤ s := hJ_ge s hsJ
      have hsu : s ≤ u := I.le_max' s (Finset.mem_of_mem_erase hsJ)
      have hmJ_le_s :
          (⨆ r ∈ J, MeasurableSpace.comap (fun ω i ↦ B i r ω - B i t ω) inferInstance) ≤
            ℱ.rightCont s :=
        iSup₂_le fun r hr ↦
          (@measurable_pi_iff _ _ _ (ℱ.rightCont s) _ _ |>.mpr fun i ↦
            ((hB.2.2.1 i r).mono (ℱ.rightCont.mono (J.le_max' r hr)) le_rfl).sub
              ((hB.2.2.1 i t).mono (ℱ.rightCont.mono hts) le_rfl)).comap_le
      have hmStep_le :
          MeasurableSpace.comap (fun ω i ↦ B i u ω - B i s ω) inferInstance ≤ mΩ :=
        (measurable_pi_iff.mpr fun i ↦
          ((hB.2.2.1 i u).mono (ℱ.rightCont.le u) le_rfl).sub
            ((hB.2.2.1 i s).mono (ℱ.rightCont.le s) le_rfl)).comap_le
      have hind_sup :
          Indep (MeasurableSpace.comap (fun ω i ↦ B i u ω - B i s ω) inferInstance ⊔
              ⨆ r ∈ J, MeasurableSpace.comap (fun ω i ↦ B i r ω - B i t ω) inferInstance)
            (ℱ.rightCont t) P :=
        indep_sup_of_indep_of_le (m₄ := ℱ.rightCont s) hmStep_le
          (hmJ_le_s.trans (ℱ.rightCont.le s)) (ℱ.rightCont.le t) hmJ_le_s (ℱ.rightCont.mono hts)
          (hB.2.2.2 hsu).2 (ih J hJcard hJ_ge)
      refine indep_of_indep_of_le_left hind_sup (iSup₂_le fun r hr ↦ ?_)
      by_cases hru : r = u
      · subst hru
        have hsum : (fun ω (i : ι) ↦ B i u ω - B i t ω) =
            fun ω i ↦ (B i u ω - B i s ω) + (B i s ω - B i t ω) := by ext ω i; ring
        have hstep :
            Measurable[MeasurableSpace.comap (fun ω i ↦ B i u ω - B i s ω) inferInstance ⊔
              ⨆ r ∈ J, MeasurableSpace.comap (fun ω i ↦ B i r ω - B i t ω) inferInstance]
              (fun ω (i : ι) ↦ B i u ω - B i s ω) :=
          (comap_measurable _).mono le_sup_left le_rfl
        have hprev :
            Measurable[MeasurableSpace.comap (fun ω i ↦ B i u ω - B i s ω) inferInstance ⊔
              ⨆ r ∈ J, MeasurableSpace.comap (fun ω i ↦ B i r ω - B i t ω) inferInstance]
              (fun ω (i : ι) ↦ B i s ω - B i t ω) :=
          (comap_measurable _).mono
            (le_trans (le_iSup₂_of_le s hsJ le_rfl) le_sup_right) le_rfl
        rw [hsum, ← measurable_iff_comap_le]
        exact (@measurable_pi_iff _ _ _
          (MeasurableSpace.comap (fun ω i ↦ B i u ω - B i s ω) inferInstance ⊔
            ⨆ r ∈ J, MeasurableSpace.comap (fun ω i ↦ B i r ω - B i t ω) inferInstance)
          _ _).mpr fun i ↦
          ((measurable_pi_apply i).comp hstep).add ((measurable_pi_apply i).comp hprev)
      · exact le_trans (le_iSup₂_of_le r (Finset.mem_erase.mpr ⟨hru, hr⟩) le_rfl) le_sup_right

private lemma exists_ae_eq_of_indep_future {Ω : Type*} {mRaw mRC mFut mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hRaw_le : mRaw ≤ mRC) (hRC_le : mRC ≤ mΩ) (hFut_le : mFut ≤ mΩ)
    (hind : Indep mFut mRC P)
    {s A : Set Ω} (hs : MeasurableSet[mRC] s) (hA : MeasurableSet[mRaw ⊔ mFut] A)
    (hsA : s =ᵐ[P] A) :
    ∃ B, MeasurableSet[mRaw] B ∧ s =ᵐ[P] B := by
  have hRaw_amb : mRaw ≤ mΩ := hRaw_le.trans hRC_le
  have hs_amb : MeasurableSet[mΩ] s := hRC_le _ hs
  have hind_raw : Indep mFut mRaw P := indep_of_indep_of_le_right hind hRaw_le
  let φ : Ω → ℝ := P[s.indicator (1 : Ω → ℝ) | mRaw]
  have hφ_sm : StronglyMeasurable[mRaw] φ := stronglyMeasurable_condExp
  have hind_int : Integrable (s.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator hs_amb
  have hφ_nonneg : 0 ≤ᵐ[P] φ :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hφ_le_one : φ ≤ᵐ[P] 1 := by
    have h1 : s.indicator (1 : Ω → ℝ) ≤ᵐ[P] 1 :=
      Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
    have hconst : P[(1 : Ω → ℝ) | mRaw] = (1 : Ω → ℝ) := condExp_const hRaw_amb (1 : ℝ)
    filter_upwards [condExp_mono hind_int (integrable_const 1) h1] with ω hω
    change φ ω ≤ P[(1 : Ω → ℝ) | mRaw] ω at hω
    rw [congrFun hconst ω] at hω
    exact hω
  let φe : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (φ ω)
  have hφe_m : Measurable[mRaw] φe := ENNReal.measurable_ofReal.comp hφ_sm.measurable
  have hlint_eq : ∀ C₁, MeasurableSet[mRaw] C₁ → ∫⁻ ω in C₁, φe ω ∂P = P (C₁ ∩ s) := by
    intro C₁ hC₁
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hφ_nonneg), setIntegral_condExp hRaw_amb hind_int hC₁,
      integral_indicator hs_amb, Measure.restrict_restrict hs_amb, inter_comm]
    simp
  have hmBoth_le : mRaw ⊔ mFut ≤ mΩ := sup_le hRaw_amb hFut_le
  let μ₁ : @Measure Ω (mRaw ⊔ mFut) := (P.restrict s).trim hmBoth_le
  let μ₂ : @Measure Ω (mRaw ⊔ mFut) := (P.withDensity φe).trim hmBoth_le
  have hμ₁_fin : @IsFiniteMeasure Ω (mRaw ⊔ mFut) μ₁ := by
    let _ : MeasurableSpace Ω := mRaw ⊔ mFut
    refine ⟨?_⟩
    change ((P.restrict s).trim hmBoth_le) univ < ∞
    rw [trim_measurableSet_eq hmBoth_le MeasurableSet.univ, Measure.restrict_apply_univ]
    exact measure_lt_top P s
  have hμ_eq : μ₁ = μ₂ := by
    refine @ext_of_generate_finite Ω (mRaw ⊔ mFut) μ₁ μ₂ _
      (sup_eq_generateFrom_inter mRaw mFut) (isPiSystem_inter_measurableSet mRaw mFut) hμ₁_fin
      ?_ ?_
    · rintro _ ⟨C₁, C₂, hC₁, hC₂, rfl⟩
      have hE : MeasurableSet[mRaw ⊔ mFut] (C₁ ∩ C₂) :=
        (le_sup_left (a := mRaw) (b := mFut) _ hC₁).inter
          (le_sup_right (a := mRaw) (b := mFut) _ hC₂)
      change ((P.restrict s).trim hmBoth_le) (C₁ ∩ C₂) =
        ((P.withDensity φe).trim hmBoth_le) (C₁ ∩ C₂)
      rw [trim_measurableSet_eq hmBoth_le hE, trim_measurableSet_eq hmBoth_le hE,
        Measure.restrict_apply (hmBoth_le _ hE), withDensity_apply _ (hmBoth_le _ hE)]
      have hLHS : P ((C₁ ∩ C₂) ∩ s) = P C₂ * P (C₁ ∩ s) := by
        rw [show (C₁ ∩ C₂) ∩ s = C₂ ∩ (C₁ ∩ s) by ext ω; simp only [mem_inter_iff]; tauto]
        exact ((Indep_iff _ _ P).mp hind) C₂ (C₁ ∩ s) hC₂ ((hRaw_le _ hC₁).inter hs)
      have hRHS : ∫⁻ ω in C₁ ∩ C₂, φe ω ∂P = P C₂ * P (C₁ ∩ s) := by
        have h1m : Measurable[mFut] (C₂.indicator (1 : Ω → ℝ≥0∞)) :=
          measurable_const.indicator hC₂
        have hmul : (fun ω ↦ C₂.indicator (1 : Ω → ℝ≥0∞) ω * C₁.indicator φe ω) =
            (C₁ ∩ C₂).indicator φe := by
          ext ω; by_cases h1 : ω ∈ C₁ <;> by_cases h2 : ω ∈ C₂ <;> simp [h1, h2]
        rw [← lintegral_indicator (hmBoth_le _ hE), ← hmul]
        dsimp only
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
            hFut_le hRaw_amb hind_raw h1m (hφe_m.indicator hC₁),
          lintegral_indicator (hFut_le _ hC₂), lintegral_indicator (hRaw_amb _ hC₁)]
        dsimp only [Pi.one_apply]
        rw [setLIntegral_one, hlint_eq C₁ hC₁]
      rw [hLHS, hRHS]
    · change ((P.restrict s).trim hmBoth_le) univ = ((P.withDensity φe).trim hmBoth_le) univ
      rw [trim_measurableSet_eq hmBoth_le MeasurableSet.univ,
        trim_measurableSet_eq hmBoth_le MeasurableSet.univ,
        Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ]
      simpa [univ_inter] using (hlint_eq univ MeasurableSet.univ).symm
  have hA_amb : MeasurableSet[mΩ] A := hmBoth_le _ hA
  have hzero_compl : ∀ᵐ ω ∂P, ω ∈ Aᶜ → φ ω ≤ 0 := by
    have hlint : ∫⁻ ω in Aᶜ, φe ω ∂P = 0 := by
      have h1 : μ₁ Aᶜ = μ₂ Aᶜ := congrArg (fun ν ↦ ν Aᶜ) hμ_eq
      change ((P.restrict s).trim hmBoth_le) Aᶜ = ((P.withDensity φe).trim hmBoth_le) Aᶜ at h1
      rw [trim_measurableSet_eq hmBoth_le hA.compl, trim_measurableSet_eq hmBoth_le hA.compl,
        Measure.restrict_apply hA_amb.compl, withDensity_apply _ hA_amb.compl] at h1
      rw [← h1]
      have hae : (Aᶜ ∩ s : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hsA] with ω hω
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hna hs' ↦ hna (hω.mp hs')
      rw [measure_congr hae, measure_empty]
    filter_upwards [(ae_restrict_iff' hA_amb.compl).mp
      ((lintegral_eq_zero_iff (hφe_m.mono hRaw_amb le_rfl)).mp hlint)] with ω hω hmem
    exact ENNReal.ofReal_eq_zero.mp (hω hmem)
  have hone_on : ∀ᵐ ω ∂P, ω ∈ A → 1 ≤ φ ω := by
    have hlintA : ∫⁻ ω in A, φe ω ∂P = P A := by
      have h1 : μ₁ A = μ₂ A := congrArg (fun ν ↦ ν A) hμ_eq
      change ((P.restrict s).trim hmBoth_le) A = ((P.withDensity φe).trim hmBoth_le) A at h1
      rw [trim_measurableSet_eq hmBoth_le hA, trim_measurableSet_eq hmBoth_le hA,
        Measure.restrict_apply hA_amb, withDensity_apply _ hA_amb] at h1
      rw [← h1]
      exact measure_congr (by
        filter_upwards [hsA] with ω hω
        simp only [mem_inter_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω.mpr h⟩⟩)
    have hsub_m : Measurable[mΩ] (fun ω ↦ (1 : ℝ≥0∞) - φe ω) :=
      measurable_const.sub (hφe_m.mono hRaw_amb le_rfl)
    have hsub_zero : ∫⁻ ω in A, (1 - φe ω) ∂P = 0 := by
      have hadd : ∫⁻ ω in A, (1 - φe ω) ∂P + ∫⁻ ω in A, φe ω ∂P = P A := by
        rw [← lintegral_add_left hsub_m]
        have hae1 : ∀ᵐ ω ∂(P.restrict A), (1 - φe ω) + φe ω = 1 := by
          filter_upwards [ae_restrict_of_ae hφ_le_one] with ω hω
          exact tsub_add_cancel_of_le (by simpa [φe] using ENNReal.ofReal_le_ofReal hω)
        rw [lintegral_congr_ae hae1, setLIntegral_one]
      rw [hlintA] at hadd
      exact (ENNReal.add_left_inj (measure_ne_top P A)).mp (by simpa using hadd)
    filter_upwards [(ae_restrict_iff' hA_amb).mp
      ((lintegral_eq_zero_iff hsub_m).mp hsub_zero)] with ω hω hmem
    have h1le : (1 : ℝ≥0∞) ≤ φe ω := tsub_eq_zero_iff_le.mp (hω hmem)
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h1le
      (by simpa [φe] using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one (α := ℝ))).mpr hlt)
  refine ⟨{ω | (1 / 2 : ℝ) ≤ φ ω}, hφ_sm.measurable measurableSet_Ici, ?_⟩
  filter_upwards [hsA, hzero_compl, hone_on] with ω hω h0 h1
  exact ⟨fun hms ↦ by linarith [h1 (hω.mp hms)], fun hge ↦ by_contra fun hns ↦
    by linarith [h0 (fun hA ↦ hns (hω.mpr hA))]⟩

@[instance_reducible]
private noncomputable def completedWienerFutureMS.{u} (m : ℕ) (t : ℝ≥0) :
    MeasurableSpace (CompletedWienerSpace.{u} m) :=
  ⨆ r : {r : ℝ≥0 // t ≤ r},
    MeasurableSpace.comap
      (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k r.1 ω - completedWienerCoord.{u} m k t ω)
      inferInstance

private lemma completedWienerFutureMS_le.{u} (m : ℕ) (t : ℝ≥0) :
    completedWienerFutureMS.{u} m t ≤ completedWienerMeasurableSpace.{u} m := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  have hB_rc : IsFilteredIndepPreBrownian (completedWienerFiltration.{u} m).rightCont
      (completedWienerCoord.{u} m) (completedWienerMeasure.{u} m) :=
    (isFilteredIndepPreBrownian_completedWiener.{u} m).rightCont fun k _ ↦
      Eventually.of_forall fun ω ↦ (continuous_completedWienerCoord.{u} m k ω).continuousWithinAt
  exact iSup_le fun r ↦
    (measurable_pi_iff.mpr fun k ↦
      ((hB_rc.2.2.1 k r.1).mono ((completedWienerFiltration.{u} m).rightCont.le r.1) le_rfl).sub
        ((hB_rc.2.2.1 k t).mono ((completedWienerFiltration.{u} m).rightCont.le t) le_rfl)).comap_le

private lemma indep_future_rightCont_completedWiener.{u} (m : ℕ) (t : ℝ≥0) :
    @Indep (CompletedWienerSpace.{u} m) (completedWienerFutureMS.{u} m t)
      ((completedWienerFiltration.{u} m).rightCont t) (completedWienerMeasurableSpace.{u} m)
      (completedWienerMeasure.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  have hprob : IsProbabilityMeasure (completedWienerMeasure.{u} m) :=
    isProbabilityMeasure_completedWienerMeasure.{u} m
  have hB_rc : IsFilteredIndepPreBrownian (completedWienerFiltration.{u} m).rightCont
      (completedWienerCoord.{u} m) (completedWienerMeasure.{u} m) :=
    (isFilteredIndepPreBrownian_completedWiener.{u} m).rightCont fun k _ ↦
      Eventually.of_forall fun ω ↦ (continuous_completedWienerCoord.{u} m k ω).continuousWithinAt
  let fFin : Finset {r : ℝ≥0 // t ≤ r} → MeasurableSpace (CompletedWienerSpace.{u} m) :=
    fun I ↦ ⨆ r ∈ I, MeasurableSpace.comap
      (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k r.1 ω - completedWienerCoord.{u} m k t ω)
      inferInstance
  have hmFut_eq : completedWienerFutureMS.{u} m t = ⨆ I : Finset {r : ℝ≥0 // t ≤ r}, fFin I :=
    le_antisymm
      (iSup_le fun r ↦ le_iSup_of_le {r} (le_iSup₂_of_le r (Finset.mem_singleton_self r) le_rfl))
      (iSup_le fun _ ↦ iSup₂_le fun r _ ↦ le_iSup_of_le r le_rfl)
  rw [hmFut_eq]
  refine indep_iSup_of_monotone ?_
    (fun I ↦ le_trans (show fFin I ≤ completedWienerFutureMS.{u} m t from
        iSup₂_le fun r _ ↦ le_iSup_of_le r le_rfl)
      (completedWienerFutureMS_le.{u} m t))
    ((completedWienerFiltration.{u} m).rightCont.le t)
    (fun _ _ hIJ ↦ iSup₂_le fun r hr ↦ le_iSup₂_of_le r (Finset.subset_iff.mp hIJ hr) le_rfl)
  intro I
  let I' : Finset ℝ≥0 := I.image Subtype.val
  refine indep_of_indep_of_le_left
    (indep_future_finset_rightCont hB_rc t I'.card I' le_rfl fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨r', _, rfl⟩; exact r'.2)
    (iSup₂_le fun r hr ↦ le_iSup₂_of_le r.1 (Finset.mem_image_of_mem _ hr) le_rfl)

private lemma baseMS_le_raw_sup_future.{u} (m : ℕ) (t : ℝ≥0) :
    (⨆ r : ℝ≥0, completedWienerRawFiltration.{u} m r) ≤
      completedWienerRawFiltration.{u} m t ⊔ completedWienerFutureMS.{u} m t := by
  refine iSup_le fun r ↦ ?_
  rw [completedWienerRawFiltration_apply]
  refine iSup₂_le fun u _ ↦ ?_
  rcases le_total u t with hut | htu
  · rw [completedWienerRawFiltration_apply]
    exact le_trans (le_iSup₂_of_le u hut le_rfl) le_sup_left
  · have hsum : (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k u ω) =
        fun ω k ↦ (completedWienerCoord.{u} m k u ω - completedWienerCoord.{u} m k t ω) +
          completedWienerCoord.{u} m k t ω := by
      ext ω k; ring
    have hfut_raw : Measurable[completedWienerFutureMS.{u} m t]
        (fun ω (k : Fin m) ↦
          completedWienerCoord.{u} m k u ω - completedWienerCoord.{u} m k t ω) := by
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le (⟨u, htu⟩ : {r : ℝ≥0 // t ≤ r}) le_rfl
    have hnow_raw : Measurable[completedWienerRawFiltration.{u} m t]
        (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k t ω) := by
      rw [measurable_iff_comap_le, completedWienerRawFiltration_apply]
      exact le_iSup₂_of_le t (le_refl t) le_rfl
    have hfut : Measurable[completedWienerRawFiltration.{u} m t ⊔ completedWienerFutureMS.{u} m t]
        (fun ω (k : Fin m) ↦
          completedWienerCoord.{u} m k u ω - completedWienerCoord.{u} m k t ω) :=
      hfut_raw.mono le_sup_right le_rfl
    have hnow : Measurable[completedWienerRawFiltration.{u} m t ⊔ completedWienerFutureMS.{u} m t]
        (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k t ω) :=
      hnow_raw.mono le_sup_left le_rfl
    rw [hsum, ← measurable_iff_comap_le]
    exact (@measurable_pi_iff _ _ _
      (completedWienerRawFiltration.{u} m t ⊔ completedWienerFutureMS.{u} m t) _ _).mpr fun k ↦
      ((measurable_pi_apply k).comp hfut).add ((measurable_pi_apply k).comp hnow)

/-- The completed filtration `completedWienerFiltration.{u} m` satisfies the usual conditions
(right-continuity and completeness) with respect to `completedWienerMeasure.{u} m`. -/
theorem satisfiesUsualConditions_completedWienerFiltration.{u} (m : ℕ) :
    SatisfiesUsualConditions (completedWienerFiltration.{u} m) (completedWienerMeasure.{u} m) := by
  let _ : MeasurableSpace (CompletedWienerSpace.{u} m) := completedWienerMeasurableSpace.{u} m
  have hprob : IsProbabilityMeasure (completedWienerMeasure.{u} m) :=
    isProbabilityMeasure_completedWienerMeasure.{u} m
  rw [satisfiesUsualConditions_iff]
  refine ⟨⟨fun t s hs ↦ ?_⟩, fun N hN ↦ (completedWienerFiltration_eq_nullAug.{u} m ⊥ N).mpr
    ⟨∅, @MeasurableSet.empty _ (completedWienerRawFiltration.{u} m ⊥), ae_eq_empty.mpr hN⟩⟩
  rcases (completedWienerMeasurableSpace_iff.{u} m s).mp
      ((completedWienerFiltration.{u} m).rightCont.le t _ hs) with ⟨A, hA_base, hsA⟩
  exact (completedWienerFiltration_eq_nullAug.{u} m t s).mpr
    (exists_ae_eq_of_indep_future
      ((completedWienerRawFiltration_le_completedWienerFiltration.{u} m t).trans
        ((completedWienerFiltration.{u} m).le_rightCont t))
      ((completedWienerFiltration.{u} m).rightCont.le t)
      (completedWienerFutureMS_le.{u} m t)
      (indep_future_rightCont_completedWiener.{u} m t)
      hs (baseMS_le_raw_sup_future.{u} m t _ hA_base) hsA)

end UsualConditions

/-! ### Section 3: Null-augmentation modification and Doob–Dynkin factorization -/

section NullAugmentationAndDoobDynkin

private lemma exists_measurable_ae_eq_of_nullAug_real {Ω : Type*}
    {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → ℝ}
    (hf : ∀ s : Set ℝ, MeasurableSet s → ∃ A, MeasurableSet[m₀] A ∧ f ⁻¹' s =ᵐ[P] A) :
    ∃ g : Ω → ℝ, Measurable[m₀] g ∧ f =ᵐ[P] g := by
  classical
  choose A hA_meas hA_ae using fun q : ℚ ↦ hf (Iic (q : ℝ)) measurableSet_Iic
  let gE : Ω → EReal := fun ω ↦ ⨅ q : ℚ, if ω ∈ A q then ((q : ℝ) : EReal) else ⊤
  have hgE_meas : Measurable[m₀] gE :=
    Measurable.iInf fun q ↦ Measurable.ite (hA_meas q) measurable_const measurable_const
  refine ⟨fun ω ↦ (gE ω).toReal, hgE_meas.ereal_toReal, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, (f ω ≤ (q : ℝ)) ↔ ω ∈ A q := ae_all_iff.mpr fun q ↦ by
    filter_upwards [hA_ae q] with ω hω
    simpa [Set.mem_preimage, Set.mem_Iic] using hω
  filter_upwards [hall] with ω hω
  have hgE_eq : gE ω = (f ω : EReal) := le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun x hx ↦ by
      obtain ⟨q, hfq, hqx⟩ := EReal.exists_rat_btwn_of_lt hx
      have hmem : ω ∈ A q := (hω q).mp (le_of_lt (by exact_mod_cast hfq))
      have hle : gE ω ≤ ((q : ℝ) : EReal) := by
        simpa [hmem] using
          iInf_le (fun r : ℚ ↦ if ω ∈ A r then ((r : ℝ) : EReal) else ⊤) q
      exact hle.trans (le_of_lt hqx))
    (le_iInf fun q ↦ by
      by_cases hq : ω ∈ A q
      · simp only [hq, ↓reduceIte]; exact_mod_cast (hω q).mpr hq
      · simp only [hq, ↓reduceIte]; exact le_top)
  simp [hgE_eq]

/-- **Null-augmentation modification theorem**: if every measurable preimage of `f : Ω → E`
(into a nonempty standard Borel space `E`) agrees $P$-almost surely with an `m₀`-measurable set,
then `f` admits an `m₀`-measurable modification `g` with `f =ᵐ[P] g`. -/
theorem exists_measurable_ae_eq_of_nullAug {Ω E : Type*}
    {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {f : Ω → E}
    (hf : ∀ s : Set E, MeasurableSet s → ∃ A, MeasurableSet[m₀] A ∧ f ⁻¹' s =ᵐ[P] A) :
    ∃ g : Ω → E, Measurable[m₀] g ∧ f =ᵐ[P] g := by
  classical
  let ι : E → ℝ := embeddingReal E
  have hι : MeasurableEmbedding ι := measurableEmbedding_embeddingReal E
  obtain ⟨gR, hgR_meas, hgR_ae⟩ := exists_measurable_ae_eq_of_nullAug_real (m₀ := m₀)
    (P := P) (f := ι ∘ f) fun s hs ↦ by
      simpa [Set.preimage_comp] using hf (ι ⁻¹' s) (hι.measurable hs)
  let e₀ : E := Classical.arbitrary E
  let ψ : ℝ → E := fun r ↦ if h : r ∈ Set.range ι then h.choose else e₀
  have hψ_left : ∀ e : E, ψ (ι e) = e := fun e ↦ by
    have hr : ι e ∈ Set.range ι := ⟨e, rfl⟩
    simp only [ψ, hr, ↓reduceDIte]
    exact hι.injective hr.choose_spec
  have hψ_not : ∀ r : ℝ, r ∉ Set.range ι → ψ r = e₀ := fun r hr ↦ by
    simp only [ψ, hr, ↓reduceDIte]
  have hψ_meas : Measurable ψ := fun t ht ↦ by
    have hpre : ψ ⁻¹' t = if e₀ ∈ t then ι '' t ∪ (Set.range ι)ᶜ else ι '' t := by
      ext r
      by_cases hr : r ∈ Set.range ι
      · rcases hr with ⟨e, rfl⟩
        by_cases he₀ : e₀ ∈ t <;> simp [hψ_left, he₀, hι.injective.mem_set_image]
      · by_cases he₀ : e₀ ∈ t
        · simp [hψ_not r hr, he₀, hr]
        · have hnot : r ∉ ι '' t := fun ⟨e, _, he⟩ ↦ hr ⟨e, he⟩
          simp [hψ_not r hr, he₀, hnot]
    rw [hpre]
    split_ifs
    · exact (hι.measurableSet_image.mpr ht).union hι.measurableSet_range.compl
    · exact hι.measurableSet_image.mpr ht
  refine ⟨ψ ∘ gR, hψ_meas.comp hgR_meas, ?_⟩
  filter_upwards [hgR_ae] with ω hω
  change f ω = ψ (gR ω)
  rw [← hω, Function.comp_apply, hψ_left]

/-- **Doob–Dynkin factorization**: any `mY.comap φ`-measurable map `g : Ω → E` into a nonempty
standard Borel space `E` factors as `g = h ∘ φ` for a measurable map `h : Y → E`. -/
theorem exists_measurable_comp_of_measurable_comap {Ω Y E : Type*}
    {mY : MeasurableSpace Y} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {φ : Ω → Y} {g : Ω → E} (hg : Measurable[mY.comap φ] g) :
    ∃ h : Y → E, Measurable h ∧ g = h ∘ φ :=
  (MeasurableSpace.comap_le_comap_iff_exists_measurable_comp (f := φ) (g := g)).mp
    (measurable_iff_comap_le.mp hg)

/-- On `[0, T]`, the raw natural filtration at any `t ≤ T` equals the pullback along
`continuousPathOnIcc T (completedWienerCoord m)` of the $\sigma$-algebra on
$C([0, T], \mathbb{R}^m)$ generated by evaluations up to time `t`. -/
theorem rawWienerFiltration_eq_comap_eval.{u} (m : ℕ) {t T : ℝ≥0} (ht : t ≤ T) :
    completedWienerRawFiltration.{u} m t =
      (⨆ s : {s : Set.Icc (0 : ℝ≥0) T // s.1 ≤ t},
        MeasurableSpace.comap
          (fun w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) ↦ w s.1)
          inferInstance).comap
        (continuousPathOnIcc T (completedWienerCoord.{u} m)) := by
  rw [completedWienerRawFiltration_apply, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  have hcoord_eq : ∀ s : Set.Icc (0 : ℝ≥0) T,
      MeasurableSpace.comap
          ((fun w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) ↦ w s) ∘
            continuousPathOnIcc T (completedWienerCoord.{u} m))
          inferInstance =
        MeasurableSpace.comap
          (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k s.1 ω) inferInstance := by
    intro s
    have hfun : ((fun w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) ↦ w s) ∘
        continuousPathOnIcc T (completedWienerCoord.{u} m)) =
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (fun ω (k : Fin m) ↦ completedWienerCoord.{u} m k s.1 ω) := by
      funext ω
      exact continuousPathOnIcc_apply_of_continuous T
        (fun k ↦ continuous_completedWienerCoord.{u} m k ω) s
    rw [hfun, ← MeasurableSpace.comap_comp]
    congr 1
    refine le_antisymm (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comap_le ?_
    have hcomp : MeasurableSpace.comap
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
        (MeasurableSpace.comap
          (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ)
          (inferInstance : MeasurableSpace (Fin m → ℝ))) =
        (inferInstance : MeasurableSpace (Fin m → ℝ)) := by
      rw [MeasurableSpace.comap_comp]
      exact @MeasurableSpace.comap_id (Fin m → ℝ) inferInstance
    calc (inferInstance : MeasurableSpace (Fin m → ℝ))
        = MeasurableSpace.comap
            (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
            (MeasurableSpace.comap
              (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ)
              (inferInstance : MeasurableSpace (Fin m → ℝ))) := hcomp.symm
      _ ≤ MeasurableSpace.comap
            (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) inferInstance :=
          MeasurableSpace.comap_mono
            (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comap_le
  simp_rw [hcoord_eq]
  exact le_antisymm
    (iSup₂_le fun r hr ↦ le_iSup_of_le ⟨⟨r, ⟨zero_le, hr.trans ht⟩⟩, hr⟩ le_rfl)
    (iSup_le fun s ↦ le_iSup₂_of_le s.1.1 s.2 le_rfl)

/-- At the horizon `t = T`, the raw natural filtration `completedWienerRawFiltration m T` equals
the full Borel pullback along `continuousPathOnIcc T (completedWienerCoord m)`. -/
theorem rawWienerFiltration_eq_comap_continuousPathOnIcc.{u} (m : ℕ) (T : ℝ≥0) :
    completedWienerRawFiltration.{u} m T =
      MeasurableSpace.comap (continuousPathOnIcc T (completedWienerCoord.{u} m)) inferInstance := by
  rw [rawWienerFiltration_eq_comap_eval.{u} m (le_refl T),
    ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  congr 1
  exact le_antisymm (iSup_le fun s ↦ le_iSup_of_le s.1 le_rfl)
    (iSup_le fun s ↦ le_iSup_of_le ⟨s, s.2.2⟩ le_rfl)

end NullAugmentationAndDoobDynkin

/-! ### Section 4: Uniqueness of the $C([0, T], \mathbb{R}^m)$ path law -/

section PathLawUniqueness

private lemma ae_zero_at_zero_of_isPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hm : Measurable (W 0)) :
    W 0 =ᵐ[P] 0 := by
  have hdirac : P.map (W 0) = Measure.dirac 0 := by simpa using (hW.hasLaw_eval 0).map_eq
  refine ae_iff.mpr ?_
  change P ((W 0) ⁻¹' ({0}ᶜ)) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton 0).compl, hdirac]
  simp

private lemma isFilteredIndepPreBrownian_map_finset_eq
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : ℕ}
    {B₁ : Fin m → ℝ≥0 → Ω₁ → ℝ} {B₂ : Fin m → ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂) :
    ∀ n : ℕ, ∀ I : Finset ℝ≥0, I.card ≤ n →
      P₁.map (fun ω (s : I) (k : Fin m) ↦ B₁ k s.1 ω) =
        P₂.map (fun ω (s : I) (k : Fin m) ↦ B₂ k s.1 ω) := by
  have hP₁ : IsProbabilityMeasure P₁ := hB₁.isProbabilityMeasure
  have hP₂ : IsProbabilityMeasure P₂ := hB₂.isProbabilityMeasure
  have hm₁ : ∀ t k, Measurable (B₁ k t) := fun t k ↦ (hB₁.2.2.1 k t).mono (ℱ₁.le t) le_rfl
  have hm₂ : ∀ t k, Measurable (B₂ k t) := fun t k ↦ (hB₂.2.2.1 k t).mono (ℱ₂.le t) le_rfl
  have hlaw_inc : ∀ s t, s ≤ t →
      P₁.map (fun ω (k : Fin m) ↦ B₁ k t ω - B₁ k s ω) =
        P₂.map (fun ω (k : Fin m) ↦ B₂ k t ω - B₂ k s ω) := fun s t hst ↦ by
    change P₁.map (fun ω (k : Fin m) ↦ (B₁ k t - B₁ k s) ω) =
      P₂.map (fun ω (k : Fin m) ↦ (B₂ k t - B₂ k s) ω)
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦
          ((hm₁ t k).sub (hm₁ s k)).aemeasurable).mp (hB₁.2.2.2 hst).1,
      (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
          ((hm₂ t k).sub (hm₂ s k)).aemeasurable).mp (hB₂.2.2.2 hst).1]
    congr 1
    ext k : 1
    rw [((hB₁.2.1 k).hasLaw_sub_of_le hst).map_eq, ((hB₂.2.1 k).hasLaw_sub_of_le hst).map_eq]
  intro n
  induction n with
  | zero =>
    intro I hcard
    obtain rfl : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have h1 : IsProbabilityMeasure (P₁.map (fun ω (s : (∅ : Finset ℝ≥0)) (k : Fin m) ↦
        B₁ k s.1 ω)) := (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun s ↦ absurd s.2 (Finset.notMem_empty _)).aemeasurable).mpr hP₁
    have h2 : IsProbabilityMeasure (P₂.map (fun ω (s : (∅ : Finset ℝ≥0)) (k : Fin m) ↦
        B₂ k s.1 ω)) := (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun s ↦ absurd s.2 (Finset.notMem_empty _)).aemeasurable).mpr hP₂
    ext A _
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨y, hy⟩
    · simp
    · have hA : A = univ := Set.eq_univ_of_forall fun x ↦ by
        have : x = y := by ext s; exact absurd s.2 (Finset.notMem_empty _)
        rwa [this]
      rw [hA, measure_univ, measure_univ]
  | succ n ih =>
    intro I hcard
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · exact ih ∅ (by simp)
    let u := I.max' hIne
    have huI : u ∈ I := I.max'_mem hIne
    let J := I.erase u
    have hJcard : J.card ≤ n := by rw [Finset.card_erase_of_mem huI]; omega
    rcases J.eq_empty_or_nonempty with hJempty | hJne
    · have hI_eq : I = {u} := by
        ext r
        simp only [Finset.mem_singleton]
        refine ⟨fun hr ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ huI⟩
        have : r ∈ J := Finset.mem_erase.mpr ⟨hne, hr⟩
        rw [hJempty] at this
        exact Finset.notMem_empty _ this
      have hvec_eq : P₁.map (fun ω (k : Fin m) ↦ B₁ k u ω) =
          P₂.map (fun ω (k : Fin m) ↦ B₂ k u ω) := by
        have h1 : (fun ω (k : Fin m) ↦ B₁ k u ω) =ᵐ[P₁]
            (fun ω (k : Fin m) ↦ B₁ k u ω - B₁ k 0 ω) := by
          filter_upwards [ae_all_iff.mpr fun k ↦
            ae_zero_at_zero_of_isPreBrownianReal (hB₁.2.1 k) (hm₁ 0 k)] with ω hω
          ext k; simp [hω k]
        have h2 : (fun ω (k : Fin m) ↦ B₂ k u ω) =ᵐ[P₂]
            (fun ω (k : Fin m) ↦ B₂ k u ω - B₂ k 0 ω) := by
          filter_upwards [ae_all_iff.mpr fun k ↦
            ae_zero_at_zero_of_isPreBrownianReal (hB₂.2.1 k) (hm₂ 0 k)] with ω hω
          ext k; simp [hω k]
        rw [Measure.map_congr h1, Measure.map_congr h2]
        exact hlaw_inc 0 u zero_le
      let Φ : (Fin m → ℝ) → (I → Fin m → ℝ) := fun v _ k ↦ v k
      have hΦ : Measurable Φ :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k
      have hs_eq : ∀ s : I, s.1 = u := fun s ↦ Finset.mem_singleton.mp (hI_eq ▸ s.2)
      have hc1 : (fun ω (s : I) (k : Fin m) ↦ B₁ k s.1 ω) = Φ ∘ (fun ω k ↦ B₁ k u ω) := by
        ext ω s k; simp [Φ, hs_eq s]
      have hc2 : (fun ω (s : I) (k : Fin m) ↦ B₂ k s.1 ω) = Φ ∘ (fun ω k ↦ B₂ k u ω) := by
        ext ω s k; simp [Φ, hs_eq s]
      rw [hc1, hc2, ← Measure.map_map hΦ (measurable_pi_iff.mpr fun k ↦ hm₁ u k),
        ← Measure.map_map hΦ (measurable_pi_iff.mpr fun k ↦ hm₂ u k), hvec_eq]
    · let s := J.max' hJne
      have hsJ : s ∈ J := J.max'_mem hJne
      have hsu : s ≤ u := I.le_max' s (Finset.mem_of_mem_erase hsJ)
      let X₁ : Ω₁ → J → Fin m → ℝ := fun ω r k ↦ B₁ k r.1 ω
      let X₂ : Ω₂ → J → Fin m → ℝ := fun ω r k ↦ B₂ k r.1 ω
      let D₁ : Ω₁ → Fin m → ℝ := fun ω k ↦ B₁ k u ω - B₁ k s ω
      let D₂ : Ω₂ → Fin m → ℝ := fun ω k ↦ B₂ k u ω - B₂ k s ω
      have hmX₁_s : Measurable[ℱ₁ s] X₁ :=
        @measurable_pi_iff _ _ _ (ℱ₁ s) _ _ |>.mpr fun r ↦
          @measurable_pi_iff _ _ _ (ℱ₁ s) _ _ |>.mpr fun k ↦
            (hB₁.2.2.1 k r.1).mono (ℱ₁.mono (J.le_max' r.1 r.2)) le_rfl
      have hmX₂_s : Measurable[ℱ₂ s] X₂ :=
        @measurable_pi_iff _ _ _ (ℱ₂ s) _ _ |>.mpr fun r ↦
          @measurable_pi_iff _ _ _ (ℱ₂ s) _ _ |>.mpr fun k ↦
            (hB₂.2.2.1 k r.1).mono (ℱ₂.mono (J.le_max' r.1 r.2)) le_rfl
      have hmX₁ : Measurable X₁ := hmX₁_s.mono (ℱ₁.le s) le_rfl
      have hmX₂ : Measurable X₂ := hmX₂_s.mono (ℱ₂.le s) le_rfl
      have hmD₁ : Measurable D₁ := measurable_pi_iff.mpr fun k ↦ (hm₁ u k).sub (hm₁ s k)
      have hmD₂ : Measurable D₂ := measurable_pi_iff.mpr fun k ↦ (hm₂ u k).sub (hm₂ s k)
      have hpair : P₁.map (fun ω ↦ (X₁ ω, D₁ ω)) = P₂.map (fun ω ↦ (X₂ ω, D₂ ω)) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hmX₁.aemeasurable hmD₁.aemeasurable).mp
              ((IndepFun_iff_Indep X₁ D₁ P₁).mpr
                (indep_of_indep_of_le_left (hB₁.2.2.2 hsu).2.symm hmX₁_s.comap_le)),
          (indepFun_iff_map_prod_eq_prod_map_map hmX₂.aemeasurable hmD₂.aemeasurable).mp
              ((IndepFun_iff_Indep X₂ D₂ P₂).mpr
                (indep_of_indep_of_le_left (hB₂.2.2.2 hsu).2.symm hmX₂_s.comap_le)),
          ih J hJcard, hlaw_inc s u hsu]
      classical
      let Ψ : (J → Fin m → ℝ) × (Fin m → ℝ) → (I → Fin m → ℝ) :=
        fun p r k ↦ if h : r.1 = u then p.1 ⟨s, hsJ⟩ k + p.2 k
          else p.1 ⟨r.1, Finset.mem_erase.mpr ⟨h, r.2⟩⟩ k
      have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun k ↦ by
        by_cases h : r.1 = u
        · simp only [Ψ, h, ↓reduceDIte]
          exact (((measurable_pi_apply k).comp
            (measurable_pi_apply (X := fun _ : J ↦ Fin m → ℝ) (⟨s, hsJ⟩ : J))).comp
            measurable_fst).add ((measurable_pi_apply k).comp measurable_snd)
        · simp only [Ψ, h, ↓reduceDIte]
          exact ((measurable_pi_apply k).comp
            (measurable_pi_apply (X := fun _ : J ↦ Fin m → ℝ)
              (⟨r.1, Finset.mem_erase.mpr ⟨h, r.2⟩⟩ : J))).comp measurable_fst
      have hc1 : (fun ω (r : I) (k : Fin m) ↦ B₁ k r.1 ω) = Ψ ∘ (fun ω ↦ (X₁ ω, D₁ ω)) := by
        ext ω r k; by_cases h : r.1 = u <;> simp [Ψ, X₁, D₁, h]
      have hc2 : (fun ω (r : I) (k : Fin m) ↦ B₂ k r.1 ω) = Ψ ∘ (fun ω ↦ (X₂ ω, D₂ ω)) := by
        ext ω r k; by_cases h : r.1 = u <;> simp [Ψ, X₂, D₂, h]
      rw [hc1, hc2, ← Measure.map_map hΨ (hmX₁.prodMk hmD₁),
        ← Measure.map_map hΨ (hmX₂.prodMk hmD₂), hpair]

/-- The pushforward law of `continuousPathOnIcc T B` under `P` is a probability measure on
$C([0, T], \mathbb{R}^m)$. -/
theorem isProbabilityMeasure_map_continuousPathOnIcc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} (T : ℝ≥0)
    {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hℱ : SatisfiesUsualConditions ℱ P)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    IsProbabilityMeasure (P.map (continuousPathOnIcc T B)) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_continuousPathOnIcc hℱ T hB.2.2.1 hB_cont).aemeasurable).mpr hB.isProbabilityMeasure

/-- **Uniqueness of the $C([0, T], \mathbb{R}^m)$ Wiener path law**: for any filtered independent
pre-Brownian motion `B` with almost surely continuous coordinate paths on a filtration satisfying
the usual conditions, the law of `continuousPathOnIcc T B` coincides with the law of
`continuousPathOnIcc T (completedWienerCoord.{u} m)` under `completedWienerMeasure.{u} m`. -/
theorem map_continuousPathOnIcc_eq_completedWiener.{u, v} {Ω : Type v} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} (T : ℝ≥0)
    {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hℱ : SatisfiesUsualConditions ℱ P)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    P.map (continuousPathOnIcc T B) =
      @Measure.map _ _ (completedWienerMeasurableSpace.{u} m) inferInstance
        (continuousPathOnIcc T (completedWienerCoord.{u} m))
        (completedWienerMeasure.{u} m) := by
  let X := C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))
  let μ : Measure X := P.map (continuousPathOnIcc T B)
  let ν : Measure X :=
    @Measure.map _ _ (completedWienerMeasurableSpace.{u} m) inferInstance
      (continuousPathOnIcc T (completedWienerCoord.{u} m))
      (completedWienerMeasure.{u} m)
  have hB_can := isFilteredIndepPreBrownian_completedWiener.{u} m
  have hℱ_can := satisfiesUsualConditions_completedWienerFiltration.{u} m
  have hcont_can : ∀ k, ∀ᵐ ω ∂(completedWienerMeasure.{u} m),
      Continuous (fun t ↦ completedWienerCoord.{u} m k t ω) :=
    fun k ↦ Eventually.of_forall (continuous_completedWienerCoord.{u} m k)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_map_continuousPathOnIcc T hℱ hB hB_cont
  have hν_prob : IsProbabilityMeasure ν :=
    @isProbabilityMeasure_map_continuousPathOnIcc _ (completedWienerMeasurableSpace.{u} m)
      (completedWienerFiltration.{u} m) (completedWienerMeasure.{u} m) m T
      (completedWienerCoord.{u} m) hℱ_can hB_can hcont_can
  have hm_path : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T hB.2.2.1 hB_cont
  have hm_can : @Measurable _ _ (completedWienerMeasurableSpace.{u} m) inferInstance
      (continuousPathOnIcc T (completedWienerCoord.{u} m)) :=
    @measurable_continuousPathOnIcc _ (completedWienerMeasurableSpace.{u} m)
      (completedWienerFiltration.{u} m) (completedWienerMeasure.{u} m) hℱ_can m T
      (completedWienerCoord.{u} m) hB_can.2.2.1 hcont_can
  let C : Set (Set X) :=
    {U | ∃ (I : Finset (Set.Icc (0 : ℝ≥0) T)) (S : Set (I → EuclideanSpace ℝ (Fin m))),
      MeasurableSet S ∧ U = (fun w (s : I) ↦ w s.1) ⁻¹' S}
  have hC_pi : IsPiSystem C := by
    classical
    rintro _ ⟨I₁, S₁, hS₁, rfl⟩ _ ⟨I₂, S₂, hS₂, rfl⟩ _
    let π₁ : ((I₁ ∪ I₂ : Finset _) → EuclideanSpace ℝ (Fin m)) →
        (I₁ → EuclideanSpace ℝ (Fin m)) := fun f s ↦ f ⟨s.1, Finset.mem_union_left I₂ s.2⟩
    let π₂ : ((I₁ ∪ I₂ : Finset _) → EuclideanSpace ℝ (Fin m)) →
        (I₂ → EuclideanSpace ℝ (Fin m)) := fun f s ↦ f ⟨s.1, Finset.mem_union_right I₁ s.2⟩
    have hπ₁ : Measurable π₁ := measurable_pi_iff.mpr fun s ↦
      measurable_pi_apply (⟨s.1, Finset.mem_union_left I₂ s.2⟩ : (I₁ ∪ I₂ : Finset _))
    have hπ₂ : Measurable π₂ := measurable_pi_iff.mpr fun s ↦
      measurable_pi_apply (⟨s.1, Finset.mem_union_right I₁ s.2⟩ : (I₁ ∪ I₂ : Finset _))
    exact ⟨I₁ ∪ I₂, π₁ ⁻¹' S₁ ∩ π₂ ⁻¹' S₂, (hπ₁ hS₁).inter (hπ₂ hS₂), by ext w; simp [π₁, π₂]⟩
  have hC_gen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      refine iSup_le fun s ↦ ?_
      rintro _ ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{s}, (fun f : ({s} : Finset _) → EuclideanSpace ℝ (Fin m) ↦
          f ⟨s, Finset.mem_singleton_self s⟩) ⁻¹' A, (measurable_pi_apply _) hA, by ext w; simp⟩
    · rintro _ ⟨I, S, hS, rfl⟩
      exact (measurable_pi_iff.mpr fun s ↦ ContinuousMap.measurable_eval s.1) hS
  refine ext_of_generate_finite C hC_gen hC_pi ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨I, S, hS, rfl⟩
  have heval : Measurable (fun w : X ↦ fun s : I ↦ w s.1) :=
    measurable_pi_iff.mpr fun s ↦ ContinuousMap.measurable_eval s.1
  change μ ((fun w (s : I) ↦ w s.1) ⁻¹' S) = ν ((fun w (s : I) ↦ w s.1) ⁻¹' S)
  rw [← Measure.map_apply heval hS, ← Measure.map_apply heval hS]
  congr 1
  change (P.map (continuousPathOnIcc T B)).map (fun w (s : I) ↦ w s.1) =
    (@Measure.map _ _ (completedWienerMeasurableSpace.{u} m) inferInstance
      (continuousPathOnIcc T (completedWienerCoord.{u} m))
      (completedWienerMeasure.{u} m)).map (fun w (s : I) ↦ w s.1)
  rw [Measure.map_map heval hm_path,
    @Measure.map_map _ _ _ (completedWienerMeasurableSpace.{u} m) _ _ _ _ _ heval hm_can]
  have hae₁ : ((fun w (s : I) ↦ w s.1) ∘ continuousPathOnIcc T B) =ᵐ[P]
      fun ω (s : I) ↦ WithLp.toLp 2 (fun k ↦ B k s.1.1 ω) := by
    filter_upwards [ae_all_iff.mpr hB_cont] with ω hω
    funext s
    exact continuousPathOnIcc_apply_of_continuous T hω s.1
  have hae₂ : ((fun w (s : I) ↦ w s.1) ∘ continuousPathOnIcc T (completedWienerCoord.{u} m)) =
      fun ω (s : I) ↦ WithLp.toLp 2 (fun k ↦ completedWienerCoord.{u} m k s.1.1 ω) := by
    funext ω s
    exact continuousPathOnIcc_apply_of_continuous T
      (fun k ↦ continuous_completedWienerCoord.{u} m k ω) s.1
  rw [Measure.map_congr hae₁, hae₂]
  classical
  let I' : Finset ℝ≥0 := I.image Subtype.val
  let Ψ : (I' → Fin m → ℝ) → (I → EuclideanSpace ℝ (Fin m)) :=
    fun f s ↦ WithLp.toLp 2 (f ⟨s.1.1, Finset.mem_image_of_mem _ s.2⟩)
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun _ ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp (measurable_pi_apply _)
  have hm_fin₁ : Measurable (fun ω (r : I') (k : Fin m) ↦ B k r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun k ↦
      (hB.2.2.1 k r.1).mono (ℱ.le r.1) le_rfl
  have hm_fin₂ : @Measurable _ _ (completedWienerMeasurableSpace.{u} m) inferInstance
      (fun ω (r : I') (k : Fin m) ↦ completedWienerCoord.{u} m k r.1 ω) :=
    @measurable_pi_iff _ _ _ (completedWienerMeasurableSpace.{u} m) _ _ |>.mpr fun r ↦
      @measurable_pi_iff _ _ _ (completedWienerMeasurableSpace.{u} m) _ _ |>.mpr fun k ↦
        (hB_can.2.2.1 k r.1).mono (completedWienerFiltration.{u} m |>.le r.1) le_rfl
  rw [show (fun ω (s : I) ↦ WithLp.toLp 2 (fun k ↦ B k s.1.1 ω)) =
        Ψ ∘ (fun ω (r : I') (k : Fin m) ↦ B k r.1 ω) from rfl,
    show (fun ω (s : I) ↦ WithLp.toLp 2 (fun k ↦ completedWienerCoord.{u} m k s.1.1 ω)) =
        Ψ ∘ (fun ω (r : I') (k : Fin m) ↦ completedWienerCoord.{u} m k r.1 ω) from rfl,
    ← Measure.map_map hΨ hm_fin₁,
    ← @Measure.map_map _ _ _ (completedWienerMeasurableSpace.{u} m) _ _ _ _ _ hΨ hm_fin₂,
    @isFilteredIndepPreBrownian_map_finset_eq Ω (CompletedWienerSpace.{u} m) mΩ
      (completedWienerMeasurableSpace.{u} m) ℱ (completedWienerFiltration.{u} m)
      P (completedWienerMeasure.{u} m) m B (completedWienerCoord.{u} m)
      hB hB_can I'.card I' le_rfl]

end PathLawUniqueness

end PaperLib.ProbabilityTheory
