module

public import PaperLib.Dynamics.Ergodic.TwoDimOseledets
public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration

import PaperLib.Dynamics.Ergodic.MixingCriterion
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Invariant Lifts of Two-Dimensional Projectivized Cocycles

Classification of invariant and ergodic lifts of two-dimensional invertible linear cocycles with
distinct Lyapunov exponents (`chiBot < chiTop` a.e.), invariant-function factorization on Rokhlin's
bilateral natural extension, and concrete `[Nontrivial]` witnesses.

## Main declarations

- Bundle map: `Projectivization.instPolishSpaceEuclideanFinTwo`, `MeasureTheory.projCocycleStep`,
  `MeasureTheory.projCocycleStepEquiv`, `MeasureTheory.projCocycleStep_iterate`,
  `MeasureTheory.measurable_projCocycleStep`,
  `MeasureTheory.integrable_log_norm_of_integrable_max_zero`.
- Canonical lifts: `MeasureTheory.oseledetsUnstableLift`, `MeasureTheory.oseledetsStableLift`,
  `MeasureTheory.measurePreserving_projCocycleStep_oseledetsUnstableLift`,
  `MeasureTheory.measurePreserving_projCocycleStep_oseledetsStableLift`,
  `MeasureTheory.ergodic_projCocycleStep_oseledetsUnstableLift`,
  `MeasureTheory.ergodic_projCocycleStep_oseledetsStableLift`,
  `MeasureTheory.oseledetsUnstableLift_ne_oseledetsStableLift`,
  `MeasureTheory.isFiberwiseDisintegration_oseledetsUnstableLift`,
  `MeasureTheory.isFiberwiseDisintegration_oseledetsStableLift`.
- Contraction, classification, bilateral factorization, witnesses:
  `MeasureTheory.tendsto_veronese_dist_map_cocycle_zero`,
  `MeasureTheory.ae_mem_oseledetsUnstableDir_or_oseledetsStableDir`,
  `MeasureTheory.exists_invariant_density_of_measurePreserving_projCocycleStep`,
  `MeasureTheory.ae_eq_of_isFiberwiseDisintegration_projCocycleStep`,
  `MeasureTheory.eq_oseledetsUnstableLift_or_oseledetsStableLift_of_ergodic`,
  `MeasureTheory.ergodic_projCocycleStep_lift_iff`,
  `MeasureTheory.exists_measurable_comp_bilateralProj_of_ae_invariant`,
  `MeasureTheory.exists_measurable_Icc_comp_bilateralProj_of_ae_invariant`,
  `MeasureTheory.exists_nontrivial_projectiveCocycle_witnesses`,
  `MeasureTheory.exists_three_ergodic_lifts_refl_bool`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace LinearAlgebra.Projectivization

/-- The real projective line `ℙ ℝ (EuclideanSpace ℝ (Fin 2))` is a Polish space. -/
instance Projectivization.instPolishSpaceEuclideanFinTwo :
    PolishSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
  Projectivization.isClosedEmbedding_planarVeronese.polishSpace

namespace MeasureTheory

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Projectivized bundle map and canonical Oseledets lifts -/

section ProjectiveBundleMap

variable {Ω V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Projectivized bundle map `(ω, u) ↦ (T ω, A(ω) · u)` on `Ω × ℙ ℝ V`. -/
@[expose] noncomputable def projCocycleStep (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V)
    (p : Ω × ℙ ℝ V) : Ω × ℙ ℝ V :=
  (T p.1, Projectivization.map (A p.1 : V →ₗ[ℝ] V) (A p.1).injective p.2)

/-- Definitional expansion of `projCocycleStep`. -/
theorem projCocycleStep_def (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (p : Ω × ℙ ℝ V) :
    projCocycleStep T A p =
      (T p.1, Projectivization.map (A p.1 : V →ₗ[ℝ] V) (A p.1).injective p.2) := rfl

/-- Evaluation of `projCocycleStep` on a pair `(ω, u)`. -/
@[simp, grind =]
theorem projCocycleStep_apply (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) (u : ℙ ℝ V) :
    projCocycleStep T A (ω, u) =
      (T ω, Projectivization.map (A ω : V →ₗ[ℝ] V) (A ω).injective u) := rfl

/-- First coordinate of `projCocycleStep T A p` equals `T p.1`. -/
@[simp, grind =]
theorem projCocycleStep_fst (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (p : Ω × ℙ ℝ V) :
    (projCocycleStep T A p).1 = T p.1 := rfl

/-- The base projection `Prod.fst` intertwines `projCocycleStep T A` with `T`. -/
theorem projCocycleStep_semiconj_fst (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) :
    Semiconj (Prod.fst : Ω × ℙ ℝ V → Ω) (projCocycleStep T A) T := fun _ ↦ rfl

/-- Forward iterates of `projCocycleStep T A` act on fibers by `linearEquivCocycle T A n`. -/
theorem projCocycleStep_iterate (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (p : Ω × ℙ ℝ V) :
    (projCocycleStep T A)^[n] p =
      (T^[n] p.1, Projectivization.map (linearEquivCocycle T A n p.1 : V →ₗ[ℝ] V)
        (linearEquivCocycle T A n p.1).injective p.2) := by
  rcases p with ⟨ω, u⟩
  induction u using Projectivization.ind with | h v hv =>
  induction n with
  | zero => simp [Projectivization.map_mk, linearEquivCocycle_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, projCocycleStep_apply, Function.iterate_succ_apply']
    simp only [Projectivization.map_mk, linearEquivCocycle_succ]; rfl

end ProjectiveBundleMap

section PlanarBundleMeasurability

private noncomputable def projSectionE2 (p : ℙ ℝ E2) : E2 :=
  let q := Projectivization.planarVeronese p
  if (WithLp.toLp 2 ![1 + q.1, q.2] : E2) = 0 then WithLp.toLp 2 ![0, 1]
  else WithLp.toLp 2 ![1 + q.1, q.2]

private lemma projSectionE2_ne_zero (p : ℙ ℝ E2) : projSectionE2 p ≠ 0 := by
  dsimp only [projSectionE2]; split_ifs with h
  · exact fun h0 ↦ by simpa using congrArg (fun x : E2 ↦ x 1) h0
  · exact h

private lemma mk_projSectionE2 (p : ℙ ℝ E2) :
    Projectivization.mk ℝ (projSectionE2 p) (projSectionE2_ne_zero p) = p := by
  obtain ⟨u, hu_ne, hu, rfl⟩ := Projectivization.exists_norm_eq_one_mk_eq p
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith
  rw [Projectivization.mk_eq_mk_iff' ℝ _ _ (projSectionE2_ne_zero _) hu_ne]
  dsimp only [projSectionE2]; rw [Projectivization.veronese_mk_unit hu hu_ne]; split_ifs with h0
  · have hu0 : u 0 = 0 := by
      have h0c := congrArg (fun x : E2 ↦ x 0) h0
      simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0c; nlinarith
    exact ⟨u 1, by ext i; fin_cases i <;> simp [hu0]; nlinarith [hu0, hu2]⟩
  · refine ⟨2 * u 0, ?_⟩; ext i; fin_cases i
    · change (2 * u 0) * u 0 = 1 + (u 0 ^ 2 - u 1 ^ 2); linarith [hu2]
    · change (2 * u 0) * u 1 = 2 * u 0 * u 1; ring

private lemma measurable_projSectionE2 : Measurable projSectionE2 :=
  let g : ℙ ℝ E2 → E2 := fun p ↦
    WithLp.toLp 2
      ![1 + (Projectivization.planarVeronese p).1, (Projectivization.planarVeronese p).2]
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const.add (continuous_fst.comp Projectivization.continuous_planarVeronese)
    · exact continuous_snd.comp Projectivization.continuous_planarVeronese)
  Measurable.piecewise (isClosed_eq hg continuous_const).measurableSet
    measurable_const hg.measurable

/-- Borel measurability of `projCocycleStep T A` on `Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem measurable_projCocycleStep {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} (hT : Measurable T)
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : StronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) :
    Measurable (projCocycleStep T A) := by
  refine (hT.comp measurable_fst).prodMk ?_
  have hvec : Measurable (fun p : Ω × ℙ ℝ E2 ↦ (A p.1 : E2 →L[ℝ] E2) (projSectionE2 p.2)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hA.measurable.comp measurable_fst).prodMk (measurable_projSectionE2.comp measurable_snd))
  have hne : ∀ p : Ω × ℙ ℝ E2, (A p.1 : E2 →L[ℝ] E2) (projSectionE2 p.2) ≠ 0 :=
    fun p ↦ (A p.1).map_ne_zero_iff.mpr (projSectionE2_ne_zero p.2)
  rw [show (fun p : Ω × ℙ ℝ E2 ↦
        Projectivization.map (A p.1 : E2 →ₗ[ℝ] E2) (A p.1).injective p.2) =
      fun p ↦ Projectivization.mk' ℝ ⟨(A p.1 : E2 →L[ℝ] E2) (projSectionE2 p.2), hne p⟩ from
    funext fun p ↦ by nth_rw 1 [← mk_projSectionE2 p.2]; rfl]
  exact Projectivization.continuous_mk'.measurable.comp hvec.subtype_mk

section Equiv

variable {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
  (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  (hA : StronglyMeasurable
    (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))))

/-- Invertible projectivized cocycle step `Ω × ℙ ℝ E2 ≃ᵐ Ω × ℙ ℝ E2`. -/
@[expose] noncomputable def projCocycleStepEquiv :
    Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) ≃ᵐ Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := projCocycleStep T A
  invFun := projCocycleStep T.symm (invCocycle T A)
  left_inv := fun ⟨ω, u⟩ ↦ Prod.ext (T.symm_apply_apply ω) <| by
    induction u using Projectivization.ind with | h v hv =>
      simp only [projCocycleStep_apply, Projectivization.map_mk]; congr 1
      change (A (T.symm (T ω))).symm (A ω v) = v
      rw [T.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  right_inv := fun ⟨ω, u⟩ ↦ Prod.ext (T.apply_symm_apply ω) <| by
    induction u using Projectivization.ind with | h v hv =>
      simp only [projCocycleStep_apply, Projectivization.map_mk]; congr 1
      exact ContinuousLinearEquiv.apply_symm_apply _ _
  measurable_toFun := measurable_projCocycleStep T.measurable hA
  measurable_invFun := by
    have haesm := aestronglyMeasurable_symm_euclidean_fin_two
      hA.aestronglyMeasurable (μ := Measure.count)
    have hsymm : StronglyMeasurable (fun ω ↦ ((A ω).symm : E2 →L[ℝ] E2)) :=
      (funext (Measure.ae_count_iff.mp haesm.ae_eq_mk) : _ = haesm.mk _) ▸
        haesm.stronglyMeasurable_mk
    exact measurable_projCocycleStep T.symm.measurable (hsymm.comp_measurable T.symm.measurable)

/-- Definitional expansion of `projCocycleStepEquiv`. -/
theorem projCocycleStepEquiv_def :
    (projCocycleStepEquiv T A hA :
        Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2))) =
      projCocycleStep T A := rfl

/-- Forward evaluation of `projCocycleStepEquiv`. -/
@[simp, grind =]
theorem projCocycleStepEquiv_apply (p : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    projCocycleStepEquiv T A hA p = projCocycleStep T A p := rfl

/-- Inverse evaluation of `projCocycleStepEquiv`. -/
@[simp, grind =]
theorem projCocycleStepEquiv_symm_apply (p : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    (projCocycleStepEquiv T A hA).symm p = projCocycleStep T.symm (invCocycle T A) p := rfl

end Equiv

/-- Bridge from `log⁺ ‖A‖, log⁺ ‖A⁻¹‖ ∈ L¹(μ)` to `log ‖A‖, log ‖A⁻¹‖ ∈ L¹(μ)`. -/
theorem integrable_log_norm_of_integrable_max_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : AEStronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ)
    (hpos_A : Integrable (fun ω ↦ max 0 (Real.log
      ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖)) μ)
    (hpos_symm : Integrable (fun ω ↦ max 0 (Real.log
      ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖)) μ) :
    Integrable
      (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ ∧
    Integrable (fun ω ↦
      Real.log ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ := by
  have hlog_add : ∀ ω : Ω,
      0 ≤ Real.log ‖(A ω : E2 →L[ℝ] E2)‖ + Real.log ‖((A ω).symm : E2 →L[ℝ] E2)‖ := fun ω ↦ by
    have h1 : (1 : ℝ) ≤ ‖(A ω : E2 →L[ℝ] E2)‖ * ‖((A ω).symm : E2 →L[ℝ] E2)‖ :=
      (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E2)).symm.trans_le <|
        (by congr 1; ext x; exact congrArg (fun z : E2 ↦ z _) ((A ω).apply_symm_apply x).symm :
          ‖(ContinuousLinearMap.id ℝ E2 : E2 →L[ℝ] E2)‖ =
            ‖(A ω : E2 →L[ℝ] E2).comp ((A ω).symm : E2 →L[ℝ] E2)‖).trans_le
          (ContinuousLinearMap.opNorm_comp_le _ _)
    have hlog := Real.log_le_log zero_lt_one h1
    rwa [Real.log_one, Real.log_mul (A ω).norm_pos.ne' (A ω).symm.norm_pos.ne'] at hlog
  refine ⟨(hpos_A.add hpos_symm).mono'
      (Real.measurable_log.comp_aemeasurable hA.norm.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_),
    (hpos_A.add hpos_symm).mono'
      (Real.measurable_log.comp_aemeasurable
        (aestronglyMeasurable_symm_euclidean_fin_two hA).norm.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)⟩ <;>
  · rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
    constructor <;> linarith [hlog_add ω, le_max_left (0 : ℝ) (Real.log ‖(A ω : E2 →L[ℝ] E2)‖),
      le_max_right (0 : ℝ) (Real.log ‖(A ω : E2 →L[ℝ] E2)‖),
      le_max_left (0 : ℝ) (Real.log ‖((A ω).symm : E2 →L[ℝ] E2)‖),
      le_max_right (0 : ℝ) (Real.log ‖((A ω).symm : E2 →L[ℝ] E2)‖)]

end PlanarBundleMeasurability

section CanonicalOseledetsLifts

/-- Canonical unstable Oseledets lift `μ^{p+} := (ω ↦ (ω, E⁺(ω)))_* μ`. -/
@[expose] noncomputable def oseledetsUnstableLift {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : Measure Ω) :
    Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
  μ.map (fun ω ↦ (ω, oseledetsUnstableDir T A ω))

/-- Definitional expansion of `oseledetsUnstableLift`. -/
theorem oseledetsUnstableLift_def {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : Measure Ω) :
    oseledetsUnstableLift T A μ = μ.map (fun ω ↦ (ω, oseledetsUnstableDir T A ω)) := rfl

/-- Canonical stable Oseledets lift `μ^{p-} := (ω ↦ (ω, E⁻(ω)))_* μ`. -/
@[expose] noncomputable def oseledetsStableLift {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : Measure Ω) :
    Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
  μ.map (fun ω ↦ (ω, oseledetsStableDir T A ω))

/-- Definitional expansion of `oseledetsStableLift`. -/
theorem oseledetsStableLift_def {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : Measure Ω) :
    oseledetsStableLift T A μ = μ.map (fun ω ↦ (ω, oseledetsStableDir T A ω)) := rfl

private lemma map_fst_sectionLift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Ω → ℙ ℝ E2} (hs : Measurable s) : (μ.map (fun ω ↦ (ω, s ω))).map Prod.fst = μ := by
  have hsec : Measurable (fun ω ↦ (ω, s ω)) := measurable_id.prodMk hs
  rw [Measure.map_map measurable_fst hsec]; exact Measure.map_id

private lemma measurePreserving_sectionLift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {A : Ω → E2 ≃L[ℝ] E2}
    (hA : StronglyMeasurable (fun ω ↦ (A ω : E2 →L[ℝ] E2))) {s : Ω → ℙ ℝ E2} (hs : Measurable s)
    (heqv : ∀ᵐ ω ∂μ, Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (s ω) = s (T ω)) :
    MeasurePreserving (projCocycleStep T A) (μ.map (fun ω ↦ (ω, s ω)))
      (μ.map (fun ω ↦ (ω, s ω))) := by
  have hsec : Measurable (fun ω ↦ (ω, s ω)) := measurable_id.prodMk hs
  have hstep := measurable_projCocycleStep hT.measurable hA
  refine ⟨hstep, ?_⟩
  rw [Measure.map_map hstep hsec,
    Measure.map_congr (heqv.mono fun _ hω ↦ Prod.ext rfl hω :
      (projCocycleStep T A ∘ fun ω ↦ (ω, s ω)) =ᵐ[μ] (fun ω ↦ (ω, s ω)) ∘ T),
    ← Measure.map_map hsec hT.measurable, hT.map_eq]

private lemma ergodic_sectionLift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : Ergodic T μ) {A : Ω → E2 ≃L[ℝ] E2}
    (hA : StronglyMeasurable (fun ω ↦ (A ω : E2 →L[ℝ] E2))) {s : Ω → ℙ ℝ E2} (hs : Measurable s)
    (heqv : ∀ᵐ ω ∂μ, Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (s ω) = s (T ω)) :
    Ergodic (projCocycleStep T A) (μ.map (fun ω ↦ (ω, s ω))) :=
  (⟨measurable_id.prodMk hs, rfl⟩ :
    MeasurePreserving (fun ω ↦ (ω, s ω)) μ (μ.map (fun ω ↦ (ω, s ω)))).ergodic_of_ae_semiconj
    hT (measurePreserving_sectionLift hT.toMeasurePreserving hA hs heqv)
    (heqv.mono fun _ hω ↦ Prod.ext rfl hω.symm)

private lemma regular_lincomb_dirac_of_t1 {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (x y : X) : (a • Measure.dirac x + b • Measure.dirac y).Regular := by
  let μ : Measure X := a • Measure.dirac x + b • Measure.dirac y
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.add_lt_top, ha.lt_top, hb.lt_top]⟩
  have hfin : ({x, y} : Set X).Finite := (finite_singleton x).union (finite_singleton y)
  refine {
    outerRegular := fun {A} _ r hr ↦
      ⟨({x, y} \ A)ᶜ, fun _ hz h ↦ h.2 hz, hfin.sdiff.isClosed.isOpen_compl,
        (by by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [μ, hx, hy] :
          μ ({x, y} \ A)ᶜ = μ A).symm ▸ hr⟩
    innerRegular := fun U _ r hr ↦
      ⟨{x, y} ∩ U, inter_subset_right, (hfin.subset inter_subset_left).isCompact,
        (by by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [μ, hx, hy] :
          μ ({x, y} ∩ U) = μ U).symm ▸ hr⟩ }

private lemma isFiberwiseDisintegration_sectionLift {Ω : Type*} [TopologicalSpace Ω] [T1Space Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω} {s : Ω → ℙ ℝ E2}
    (hs : Measurable s) :
    IsFiberwiseDisintegration (Prod.fst : Ω × ℙ ℝ E2 → Ω) (μ.map (fun ω ↦ (ω, s ω))) ∅
      (Kernel.deterministic (fun ω ↦ (ω, s ω)) (measurable_id.prodMk hs)) := by
  have hsec : Measurable (fun ω ↦ (ω, s ω)) := measurable_id.prodMk hs
  rw [isFiberwiseDisintegration_iff, map_fst_sectionLift hs]
  refine ⟨MeasurableSet.empty, measure_empty, fun _ h ↦ absurd h (notMem_empty _), fun ω _ ↦ ?_,
    fun B hB ↦ by simp_rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hB]
                  rw [Measure.map_apply hsec hB]; exact lintegral_indicator_one (hsec hB)⟩
  have hreg : (Measure.dirac (ω, s ω)).Regular := by
    simpa using regular_lincomb_dirac_of_t1 ENNReal.one_ne_top ENNReal.zero_ne_top (ω, s ω) (ω, s ω)
  rw [Kernel.deterministic_apply]
  exact ⟨inferInstance, inferInstance, hreg,
    by rw [Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton ω)).compl]; simp⟩

private lemma compProd_deterministic_sectionLift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {s : Ω → ℙ ℝ E2} (hs : Measurable s) :
    μ ⊗ₘ Kernel.deterministic s hs = μ.map (fun ω ↦ (ω, s ω)) := by
  have hsec : Measurable (fun ω ↦ (ω, s ω)) := measurable_id.prodMk hs
  ext B hB; rw [Measure.compProd_apply hB, Measure.map_apply hsec hB, ← lintegral_indicator_one
    (hsec hB)]
  simp_rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (hB.preimage measurable_prodMk_left)]
  exact lintegral_congr fun ω ↦ by by_cases h : (ω, s ω) ∈ B <;> simp [h]

section LiftProperties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω ≃ᵐ Ω} {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hA : StronglyMeasurable
    (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))))

include hA

/-- `oseledetsUnstableLift T A μ` is a probability measure. -/
theorem isProbabilityMeasure_oseledetsUnstableLift [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (oseledetsUnstableLift T A μ) := ⟨by
  have h : Measurable (fun ω ↦ (ω, oseledetsUnstableDir T A ω)) :=
    measurable_id.prodMk (measurable_oseledetsUnstableDir T hA)
  rw [oseledetsUnstableLift_def, Measure.map_apply h .univ, preimage_univ, measure_univ]⟩

/-- `oseledetsStableLift S A μ` is a probability measure. -/
theorem isProbabilityMeasure_oseledetsStableLift {S : Ω → Ω} [IsProbabilityMeasure μ]
    (hS : Measurable S) : IsProbabilityMeasure (oseledetsStableLift S A μ) := ⟨by
  have h : Measurable (fun ω ↦ (ω, oseledetsStableDir S A ω)) :=
    measurable_id.prodMk (measurable_oseledetsStableDir hS hA)
  rw [oseledetsStableLift_def, Measure.map_apply h .univ, preimage_univ, measure_univ]⟩

/-- Base marginal of `oseledetsUnstableLift T A μ` equals `μ`. -/
theorem map_fst_oseledetsUnstableLift : (oseledetsUnstableLift T A μ).map Prod.fst = μ :=
  map_fst_sectionLift (measurable_oseledetsUnstableDir T hA)

/-- Base marginal of `oseledetsStableLift S A μ` equals `μ`. -/
theorem map_fst_oseledetsStableLift {S : Ω → Ω} (hS : Measurable S) :
    (oseledetsStableLift S A μ).map Prod.fst = μ :=
  map_fst_sectionLift (measurable_oseledetsStableDir hS hA)

/-- Bochner integration against `oseledetsUnstableLift T A μ` evaluates along the unstable graph. -/
theorem integral_oseledetsUnstableLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → E}
    (hf : AEStronglyMeasurable f (oseledetsUnstableLift T A μ)) :
    ∫ p, f p ∂(oseledetsUnstableLift T A μ) = ∫ ω, f (ω, oseledetsUnstableDir T A ω) ∂μ :=
  integral_map (measurable_id.prodMk (measurable_oseledetsUnstableDir T hA)).aemeasurable hf

/-- Bochner integration against `oseledetsStableLift S A μ` evaluates along the stable graph. -/
theorem integral_oseledetsStableLift {S : Ω → Ω} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hS : Measurable S) {f : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → E}
    (hf : AEStronglyMeasurable f (oseledetsStableLift S A μ)) :
    ∫ p, f p ∂(oseledetsStableLift S A μ) = ∫ ω, f (ω, oseledetsStableDir S A ω) ∂μ :=
  integral_map (measurable_id.prodMk (measurable_oseledetsStableDir hS hA)).aemeasurable hf

/-- `compProd` disintegration of `oseledetsUnstableLift T A μ` with kernel `δ_{E⁺(ω)}`. -/
theorem compProd_dirac_oseledetsUnstableLift [SFinite μ] :
    μ ⊗ₘ Kernel.deterministic (oseledetsUnstableDir T A) (measurable_oseledetsUnstableDir T hA) =
      oseledetsUnstableLift T A μ :=
  compProd_deterministic_sectionLift (measurable_oseledetsUnstableDir T hA)

/-- `compProd` disintegration of `oseledetsStableLift S A μ` with kernel `δ_{E⁻(ω)}`. -/
theorem compProd_dirac_oseledetsStableLift {S : Ω → Ω} [SFinite μ] (hS : Measurable S) :
    μ ⊗ₘ Kernel.deterministic (oseledetsStableDir S A) (measurable_oseledetsStableDir hS hA) =
      oseledetsStableLift S A μ :=
  compProd_deterministic_sectionLift (measurable_oseledetsStableDir hS hA)

/-- Fiberwise disintegration of `oseledetsUnstableLift T A μ` along `Prod.fst`. -/
theorem isFiberwiseDisintegration_oseledetsUnstableLift [TopologicalSpace Ω] [T1Space Ω]
    [MeasurableSingletonClass Ω] :
    IsFiberwiseDisintegration (Prod.fst : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → Ω)
      (oseledetsUnstableLift T A μ) ∅
      (Kernel.deterministic (fun ω ↦ (ω, oseledetsUnstableDir T A ω))
        (measurable_id.prodMk (measurable_oseledetsUnstableDir T hA))) :=
  isFiberwiseDisintegration_sectionLift (measurable_oseledetsUnstableDir T hA)

/-- Fiberwise disintegration of `oseledetsStableLift S A μ` along `Prod.fst`. -/
theorem isFiberwiseDisintegration_oseledetsStableLift {S : Ω → Ω} [TopologicalSpace Ω] [T1Space Ω]
    [MeasurableSingletonClass Ω] (hS : Measurable S) :
    IsFiberwiseDisintegration (Prod.fst : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → Ω)
      (oseledetsStableLift S A μ) ∅
      (Kernel.deterministic (fun ω ↦ (ω, oseledetsStableDir S A ω))
        (measurable_id.prodMk (measurable_oseledetsStableDir hS hA))) :=
  isFiberwiseDisintegration_sectionLift (measurable_oseledetsStableDir hS hA)

section LiftDynamics

variable [IsFiniteMeasure μ]
  (hint_A : Integrable
    (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
  (hint_symm : Integrable (fun ω ↦
    Real.log ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
  (hgap : ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω)

include hint_A hint_symm hgap

/-- Under `chiBot < chiTop` a.e., `oseledetsUnstableLift T A μ` is invariant under
`projCocycleStep T A`. -/
theorem measurePreserving_projCocycleStep_oseledetsUnstableLift (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (projCocycleStep T A)
      (oseledetsUnstableLift T A μ) (oseledetsUnstableLift T A μ) :=
  measurePreserving_sectionLift hT hA (measurable_oseledetsUnstableDir T hA)
    ((ae_oseledetsUnstableDir_equivariant hT hA.aestronglyMeasurable hint_A hint_symm).mp
      (hgap.mono fun _ hg hω ↦ hω hg))

/-- Under `chiBot < chiTop` a.e., `oseledetsStableLift T A μ` is `projCocycleStep T A`-invariant. -/
theorem measurePreserving_projCocycleStep_oseledetsStableLift (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (projCocycleStep T A)
      (oseledetsStableLift T A μ) (oseledetsStableLift T A μ) :=
  measurePreserving_sectionLift hT hA (measurable_oseledetsStableDir T.measurable hA)
    ((ae_oseledetsStableDir_equivariant hT hA.aestronglyMeasurable hint_A hint_symm).mp
      (hgap.mono fun _ hg hω ↦ hω hg))

/-- Under `Ergodic T μ` and `chiBot < chiTop` a.e., `oseledetsUnstableLift T A μ` is ergodic. -/
theorem ergodic_projCocycleStep_oseledetsUnstableLift (hT : Ergodic T μ) :
    Ergodic (projCocycleStep T A) (oseledetsUnstableLift T A μ) :=
  ergodic_sectionLift hT hA (measurable_oseledetsUnstableDir T hA)
    ((ae_oseledetsUnstableDir_equivariant hT.toMeasurePreserving
      hA.aestronglyMeasurable hint_A hint_symm).mp (hgap.mono fun _ hg hω ↦ hω hg))

/-- Under `Ergodic T μ` and `chiBot < chiTop` a.e., `oseledetsStableLift T A μ` is ergodic. -/
theorem ergodic_projCocycleStep_oseledetsStableLift (hT : Ergodic T μ) :
    Ergodic (projCocycleStep T A) (oseledetsStableLift T A μ) :=
  ergodic_sectionLift hT hA (measurable_oseledetsStableDir T.measurable hA)
    ((ae_oseledetsStableDir_equivariant hT.toMeasurePreserving
      hA.aestronglyMeasurable hint_A hint_symm).mp (hgap.mono fun _ hg hω ↦ hω hg))

/-- Under `chiBot < chiTop` a.e. on a nonzero finite space, the unstable and stable lifts differ. -/
theorem oseledetsUnstableLift_ne_oseledetsStableLift (hμ : μ ≠ 0) (hT : MeasurePreserving T μ μ) :
    oseledetsUnstableLift T A μ ≠ oseledetsStableLift T A μ := fun heq ↦ by
  let G : Set (Ω × ℙ ℝ E2) := {p | p.2 = oseledetsUnstableDir T A p.1}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun measurable_snd ((measurable_oseledetsUnstableDir T hA).comp measurable_fst)
  have hsecP : Measurable (fun ω ↦ (ω, oseledetsUnstableDir T A ω)) :=
    measurable_id.prodMk (measurable_oseledetsUnstableDir T hA)
  have hsecM : Measurable (fun ω ↦ (ω, oseledetsStableDir T A ω)) :=
    measurable_id.prodMk (measurable_oseledetsStableDir T.measurable hA)
  have h1 : oseledetsUnstableLift T A μ G = μ Set.univ := by
    rw [oseledetsUnstableLift_def, Measure.map_apply hsecP hG,
      show (fun ω ↦ (ω, oseledetsUnstableDir T A ω)) ⁻¹' G = Set.univ from by ext; simp [G]]
  have h2 : oseledetsStableLift T A μ G = 0 := by
    rw [oseledetsStableLift_def, Measure.map_apply hsecM hG,
      show (fun ω ↦ (ω, oseledetsStableDir T A ω)) ⁻¹' G =
        {ω | oseledetsStableDir T A ω = oseledetsUnstableDir T A ω} from by ext; simp [G]]
    simpa only [not_not] using ae_iff.mp ((ae_oseledetsStableDir_ne_oseledetsUnstableDir hT
      hA.aestronglyMeasurable hint_A hint_symm).mp (hgap.mono fun _ hg hω ↦ hω hg))
  exact hμ (Measure.measure_univ_eq_zero.mp ((heq ▸ h1).symm.trans h2))

end LiftDynamics

end LiftProperties

end CanonicalOseledetsLifts

/-! ### 2. Deterministic projective contraction and Poincaré-recurrence support concentration -/

section ContractionAndSupport

private lemma e2Rot90_smul (r : ℝ) (w : E2) :
    Projectivization.e2Rot90 (r • w) = r • Projectivization.e2Rot90 w := by
  ext i; fin_cases i <;> simp [Projectivization.e2Rot90_def, mul_neg]

private lemma veronese_dist_le_two_abs_inner {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    dist (Projectivization.planarVeronese (Projectivization.mk ℝ u hu0))
      (Projectivization.planarVeronese (Projectivization.mk ℝ w hw0)) ≤
      2 * |⟪u, Projectivization.e2Rot90 w⟫_ℝ| := by
  set z₁ := Projectivization.planarVeronese (Projectivization.mk ℝ u hu0)
  set z₂ := Projectivization.planarVeronese (Projectivization.mk ℝ w hw0)
  have hsq := Projectivization.veronese_sq_dist_unit hu hw hu0 hw0
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  have hb : ∀ t : ℝ, t ^ 2 ≤ (2 * |⟪u, Projectivization.e2Rot90 w⟫_ℝ|) ^ 2 →
      |t| ≤ 2 * |⟪u, Projectivization.e2Rot90 w⟫_ℝ| := fun t ht ↦ by
    rw [← sq_abs] at ht
    have hs := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at hs
  refine ⟨hb _ ?_, hb _ ?_⟩ <;>
    (rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (z₁.1 - z₂.1), sq_nonneg (z₁.2 - z₂.2)])

private lemma isCompl_submodule_of_ne_e2 {p q : ℙ ℝ E2} (hpq : p ≠ q) :
    IsCompl p.submodule q.submodule := by
  have hdisj : Disjoint p.submodule q.submodule := by
    rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxp, hxq⟩
    rw [Projectivization.submodule_eq] at hxp hxq
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxp
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxq
    by_cases ha : a = 0
    · simp [ha]
    · exact absurd ((p.mk_rep ▸ q.mk_rep ▸ (Projectivization.mk_eq_mk_iff' ℝ _ _ p.rep_ne_zero
        q.rep_ne_zero).mpr ⟨a⁻¹ * b, by rw [mul_smul, hb, inv_smul_smul₀ ha]⟩)) hpq
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, Projectivization.finrank_submodule,
    Projectivization.finrank_submodule] at hadd
  simpa [finrank_euclideanSpace_fin] using hadd

/-- **Deterministic projective contraction lemma.** -/
theorem tendsto_veronese_dist_map_cocycle_zero
    {P : ℕ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {lamBot lamTop : ℝ}
    (hgap : lamBot < lamTop)
    {vPlus vMinus : EuclideanSpace ℝ (Fin 2)} (hvP : vPlus ≠ 0) (hvM : vMinus ≠ 0)
    (hlimP : Tendsto (fun n : ℕ ↦ Real.log ‖P n vPlus‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (hlimM : Tendsto (fun n : ℕ ↦ Real.log ‖P n vMinus‖ / (n : ℝ)) atTop (𝓝 lamBot))
    {u : ℙ ℝ (EuclideanSpace ℝ (Fin 2))} (hu : u ≠ Projectivization.mk ℝ vMinus hvM) :
    Tendsto (fun n : ℕ ↦
      dist
        (Projectivization.planarVeronese (Projectivization.map
          (P n : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (P n).injective u))
        (Projectivization.planarVeronese (Projectivization.map
          (P n : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (P n).injective
          (Projectivization.mk ℝ vPlus hvP)))) atTop (𝓝 0) := by
  have hPM_ne : Projectivization.mk ℝ vPlus hvP ≠ Projectivization.mk ℝ vMinus hvM := fun heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hvP hvM).mp heq
    have hc0 : c ≠ 0 := fun h0 ↦ hvP (by simp [← hc, h0])
    have hadd := (tendsto_const_nhds (x := Real.log |c|) |>.div_atTop
      tendsto_natCast_atTop_atTop).add hlimM
    rw [zero_add] at hadd
    exact hgap.ne (tendsto_nhds_unique (hadd.congr fun n ↦ by
      have hmn : ‖P n vMinus‖ ≠ 0 := norm_ne_zero_iff.mpr ((P n).map_ne_zero_iff.mpr hvM)
      rw [← hc, map_smul, norm_smul, Real.norm_eq_abs, Real.log_mul (abs_ne_zero.mpr hc0) hmn,
        add_div]) hlimP)
  obtain ⟨_, hx, _, hy, hxy⟩ := Submodule.mem_sup.mp (show u.rep ∈
    (Projectivization.mk ℝ vPlus hvP).submodule ⊔ (Projectivization.mk ℝ vMinus hvM).submodule from
      by rw [codisjoint_iff.mp (isCompl_submodule_of_ne_e2 hPM_ne).codisjoint]; trivial)
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hx hy
  obtain ⟨cP, rfl⟩ := hx; obtain ⟨cM, rfl⟩ := hy
  have hcP : cP ≠ 0 := fun h0 ↦ hu <| by
    rw [← u.mk_rep, Projectivization.mk_eq_mk_iff' ℝ _ _ u.rep_ne_zero hvM]
    exact ⟨cM, by simpa [h0] using hxy⟩
  have hratio : Tendsto (fun n : ℕ ↦ ‖P n vMinus‖ / ‖P n vPlus‖) atTop (𝓝 0) := by
    let δ := (lamTop - lamBot) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hgap)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((((tendsto_order.mp (hlimM.sub hlimP)).2 (-δ) (by dsimp [δ]; linarith)).and
        (eventually_ge_atTop 1)).mono fun n ⟨hlt, hn1⟩ ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := Real.exp (-δ)) (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
    have hp_pos : 0 < ‖P n vPlus‖ := norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr hvP)
    have hm_pos : 0 < ‖P n vMinus‖ := norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr hvM)
    rw [← Real.exp_nat_mul, ← Real.exp_log (div_pos hm_pos hp_pos), Real.exp_le_exp,
      Real.log_div hm_pos.ne' hp_pos.ne']
    have hmul := ((div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mp (by rwa [sub_div] :
      (Real.log ‖P n vMinus‖ - Real.log ‖P n vPlus‖) / (n : ℝ) < -δ)).le
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ((((tendsto_order.mp (by simpa using hratio.const_mul |cM|)).2 (|cP| / 2)
      (half_pos (abs_pos.mpr hcP))).mono fun _ h ↦ h.le).mono fun n hn ↦ ?_)
    (by simpa using hratio.const_mul (4 * |cM| / |cP|))
  set wn : E2 := P n u.rep; set pn : E2 := P n vPlus; set qn : E2 := P n vMinus
  have hwn_eq : wn = cP • pn + cM • qn := by
    dsimp only [wn, pn, qn]; rw [← hxy, map_add, map_smul, map_smul]
  have hwn_pos : 0 < ‖wn‖ := norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr u.rep_ne_zero)
  have hpn_pos : 0 < ‖pn‖ := norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr hvP)
  have hunit : ∀ {z : E2} (hz : 0 < ‖z‖), ‖‖z‖⁻¹ • z‖ = 1 ∧ ‖z‖⁻¹ • z ≠ 0 := fun {z} hz ↦
    have hn1 : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
    ⟨hn1, norm_ne_zero_iff.mp (hn1.symm ▸ one_ne_zero)⟩
  obtain ⟨hwHat_norm, hwHat_ne⟩ := hunit hwn_pos; obtain ⟨hpHat_norm, hpHat_ne⟩ := hunit hpn_pos
  have hmk_unit : ∀ {x : E2} (hx : x ≠ 0) (hz : ‖P n x‖⁻¹ • P n x ≠ 0),
      Projectivization.map (P n : E2 →ₗ[ℝ] E2) (P n).injective (Projectivization.mk ℝ x hx) =
        Projectivization.mk ℝ (‖P n x‖⁻¹ • P n x) hz := fun {x} hx hz ↦ by
    have hpx : ‖P n x‖ ≠ 0 := norm_ne_zero_iff.mpr ((P n).map_ne_zero_iff.mpr hx)
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff' ℝ _ _ _ hz]
    exact ⟨‖P n x‖, by rw [smul_smul, mul_inv_cancel₀ hpx, one_smul]; rfl⟩
  nth_rw 1 [← u.mk_rep]; rw [hmk_unit u.rep_ne_zero hwHat_ne, hmk_unit hvP hpHat_ne]
  have hinner_abs : |⟪‖wn‖⁻¹ • wn, Projectivization.e2Rot90 (‖pn‖⁻¹ • pn)⟫_ℝ| ≤
      |cM| * ‖qn‖ / ‖wn‖ := by
    rw [e2Rot90_smul, inner_smul_left, inner_smul_right, conj_trivial]
    nth_rw 2 [hwn_eq]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      Projectivization.inner_self_e2Rot90, mul_zero, zero_add, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hwn_pos.le), abs_of_nonneg (inv_nonneg.mpr hpn_pos.le)]
    have hcs : |⟪qn, Projectivization.e2Rot90 pn⟫_ℝ| ≤ ‖qn‖ * ‖pn‖ := by
      simpa only [Projectivization.norm_e2Rot90] using
        abs_real_inner_le_norm qn (Projectivization.e2Rot90 pn)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs
      (abs_nonneg cM)) (inv_nonneg.mpr hpn_pos.le)) (inv_nonneg.mpr hwn_pos.le)).trans_eq
      (by field_simp [hpn_pos.ne', hwn_pos.ne'])
  have hwn_ge : (|cP| / 2) * ‖pn‖ ≤ ‖wn‖ := by
    have htri := norm_sub_le (cP • pn + cM • qn) (cM • qn)
    rw [add_sub_cancel_right, ← hwn_eq, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs] at htri
    have h1 := mul_le_mul_of_nonneg_right hn hpn_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hpn_pos.ne'] at h1; linarith
  have hcP_pos : 0 < |cP| := abs_pos.mpr hcP
  calc dist (Projectivization.planarVeronese (Projectivization.mk ℝ (‖wn‖⁻¹ • wn) hwHat_ne))
        (Projectivization.planarVeronese (Projectivization.mk ℝ (‖pn‖⁻¹ • pn) hpHat_ne))
      ≤ 2 * |⟪‖wn‖⁻¹ • wn, Projectivization.e2Rot90 (‖pn‖⁻¹ • pn)⟫_ℝ| :=
        veronese_dist_le_two_abs_inner hwHat_norm hpHat_norm hwHat_ne hpHat_ne
    _ ≤ 2 * (|cM| * ‖qn‖ / ((|cP| / 2) * ‖pn‖)) :=
        mul_le_mul_of_nonneg_left (hinner_abs.trans (by gcongr)) (by norm_num)
    _ = (4 * |cM| / |cP|) * (‖qn‖ / ‖pn‖) := by field_simp [hcP_pos.ne', hpn_pos.ne']; ring

private lemma isFiniteMeasure_of_map_fst {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure (Ω × Y)} (hν_fst : ν.map Prod.fst = μ) :
    IsFiniteMeasure ν := ⟨by rw [← preimage_univ (f := Prod.fst),
  ← Measure.map_apply measurable_fst .univ, hν_fst]; exact measure_lt_top μ Set.univ⟩

/-- **Support concentration on `{E⁺(ω), E⁻(ω)}` via Poincaré recurrence.** -/
theorem ae_mem_oseledetsUnstableDir_or_oseledetsStableDir {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω ≃ᵐ Ω} {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hT : MeasurePreserving T μ μ)
    (hA : StronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))))
    (hint_A : Integrable
      (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
    (hint_symm : Integrable (fun ω ↦
      Real.log ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
    (hgap : ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω)
    {ν : Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} (hν_fst : ν.map Prod.fst = μ)
    (hν_inv : MeasurePreserving (projCocycleStep T A) ν ν) :
    ∀ᵐ p ∂ν, p.2 = oseledetsUnstableDir T A p.1 ∨ p.2 = oseledetsStableDir T A p.1 := by
  have _ := isFiniteMeasure_of_map_fst hν_fst
  obtain ⟨Ω_reg, hΩ_meas, hΩ_inv, hΩ_null, hΩ_prop⟩ :=
    ae_oseledets_regular_set hT hA.aestronglyMeasurable hint_A hint_symm
  let Ω₁ : Set Ω := Ω_reg ∩ {ω | chiBot T A μ ω < chiTop T A μ ω}
  have hΩ₁_meas : MeasurableSet Ω₁ := hΩ_meas.inter <| measurableSet_lt
    ((measurable_invariants_topLyapunovExponent T.symm (invCocycle T A) μ).neg.mono
      (MeasurableSpace.invariants_le T.symm) le_rfl)
    ((measurable_invariants_topLyapunovExponent T A μ).mono
      (MeasurableSpace.invariants_le T) le_rfl)
  have hΩ₁_iter : ∀ ω ∈ Ω₁, ∀ n : ℕ, (T : Ω → Ω)^[n] ω ∈ Ω₁ := fun ω hω n ↦ by
    induction n with
    | zero => exact hω
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hΩ_inv _).mpr ih.1, by simpa [chiBot_comp_apply, chiTop_comp_apply] using ih.2⟩
  have hEp_iter : ∀ ω ∈ Ω₁, ∀ n : ℕ,
      Projectivization.map (linearEquivCocycle T A n ω : E2 →ₗ[ℝ] E2)
        (linearEquivCocycle T A n ω).injective (oseledetsUnstableDir T A ω) =
        oseledetsUnstableDir T A ((T : Ω → Ω)^[n] ω) := fun ω hω n ↦ by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, linearEquivCocycle_zero]
      induction oseledetsUnstableDir T A ω using Projectivization.ind with | h v hv => rfl
    | succ k ih =>
      have hk := hΩ₁_iter ω hω k
      rw [Function.iterate_succ_apply', ← ((hΩ_prop _ hk.1).2.2.2 hk.2).2.2.2.1, ← ih]
      induction oseledetsUnstableDir T A ω using Projectivization.ind with
      | h v hv => simp only [Projectivization.map_mk, linearEquivCocycle_succ]; rfl
  let U : ℕ → Set (Ω × ℙ ℝ E2) := fun k ↦ {p | p.1 ∈ Ω₁ ∧
    (1 : ℝ) / ((k : ℝ) + 1) ≤ dist (Projectivization.planarVeronese p.2)
      (Projectivization.planarVeronese (oseledetsUnstableDir T A p.1)) ∧
    (1 : ℝ) / ((k : ℝ) + 1) ≤ dist (Projectivization.planarVeronese p.2)
      (Projectivization.planarVeronese (oseledetsStableDir T A p.1))}
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦
    let hv := Projectivization.continuous_planarVeronese.measurable
    (hΩ₁_meas.preimage measurable_fst).inter
      ((measurableSet_le measurable_const ((hv.comp measurable_snd).dist
        (hv.comp ((measurable_oseledetsUnstableDir T hA).comp measurable_fst)))).inter
      (measurableSet_le measurable_const ((hv.comp measurable_snd).dist
        (hv.comp ((measurable_oseledetsStableDir T.measurable hA).comp measurable_fst)))))
  have hU_null : ∀ k : ℕ, ν (U k) = 0 := fun k ↦
    measure_eq_zero_iff_ae_notMem.mpr
      ((hν_inv.conservative.ae_mem_imp_frequently_image_mem (hU_meas k).nullMeasurableSet).mono
        fun p hp ⟨hpΩ, hdp, hdm⟩ ↦ by
          have hprop := (hΩ_prop p.1 hpΩ.1).2.2.2 hpΩ.2
          have hneM : p.2 ≠ Projectivization.mk ℝ (oseledetsStableDir T A p.1).rep
              (oseledetsStableDir T A p.1).rep_ne_zero := by
            rw [Projectivization.mk_rep]; intro heq; rw [heq, dist_self] at hdm
            exact not_lt_of_ge hdm (by positivity)
          have hcontr := tendsto_veronese_dist_map_cocycle_zero hpΩ.2
            (oseledetsUnstableDir T A p.1).rep_ne_zero (oseledetsStableDir T A p.1).rep_ne_zero
            (hprop.2.2.2.2.2.2.2.1 _ (oseledetsUnstableDir T A p.1).rep_ne_zero
              (by rw [Projectivization.mk_rep]; exact hprop.2.2.2.2.1.symm))
            (hprop.2.2.2.2.2.2.1 _ (oseledetsStableDir T A p.1).rep_ne_zero
              (oseledetsStableDir T A p.1).mk_rep) hneM
          refine (Filter.not_frequently.mpr (((tendsto_order.mp hcontr).2 (1 / ((k : ℝ) + 1))
            (by positivity)).mono fun n hn hmem' ↦ ?_)) (hp ⟨hpΩ, hdp, hdm⟩)
          have h1 := hmem'.2.1; rw [projCocycleStep_iterate T A n p] at h1
          change 1 / ((k : ℝ) + 1) ≤ dist (Projectivization.planarVeronese (Projectivization.map
            (linearEquivCocycle T A n p.1 : E2 →ₗ[ℝ] E2) (linearEquivCocycle T A n p.1).injective
            p.2)) (Projectivization.planarVeronese
              (oseledetsUnstableDir T A ((T : Ω → Ω)^[n] p.1))) at h1
          rw [← hEp_iter p.1 hpΩ n, ← (oseledetsUnstableDir T A p.1).mk_rep] at h1
          exact not_lt_of_ge h1 hn)
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ by
      push Not at hp; by_cases h1 : p.1 ∈ Ω₁
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min
          (dist_pos.mpr fun h ↦
            hp.1 (Projectivization.isClosedEmbedding_planarVeronese.injective h))
          (dist_pos.mpr fun h ↦
            hp.2 (Projectivization.isClosedEmbedding_planarVeronese.injective h)))
        exact Or.inr (mem_iUnion.mpr ⟨k, h1, hk.le.trans (min_le_left _ _),
          hk.le.trans (min_le_right _ _)⟩)
      · exact Or.inl h1)
    (measure_union_null (s := Prod.fst ⁻¹' Ω₁ᶜ) ?_ (measure_iUnion_null hU_null))
  rw [← Measure.map_apply measurable_fst hΩ₁_meas.compl, hν_fst, Set.compl_inter]
  exact measure_union_null hΩ_null (ae_iff.mp hgap)

end ContractionAndSupport

/-! ### 3. Classification of invariant and ergodic projectivized lifts -/

section Classification

private lemma exists_strictly_invariant_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (h01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hinv : ∀ᵐ ω ∂μ, f (T ω) = f ω) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 ≤ ρ ω ∧ ρ ω ≤ 1) ∧ (∀ ω, ρ (T ω) = ρ ω) ∧
      ρ =ᵐ[μ] f := by
  let zpow : ℤ → Ω → Ω
    | Int.ofNat n => (T : Ω → Ω)^[n]
    | Int.negSucc m => (T.symm : Ω → Ω)^[m + 1]
  have hmp : ∀ k : ℤ, MeasurePreserving (zpow k) μ μ
    | Int.ofNat n => hT.iterate n
    | Int.negSucc m => (hT.symm T).iterate (m + 1)
  have hstep : ∀ k : ℤ, ∀ ω : Ω, zpow k (T ω) = zpow (k + 1) ω
    | Int.ofNat n, ω => (Function.iterate_succ_apply (T : Ω → Ω) n ω).symm
    | Int.negSucc 0, ω => T.symm_apply_apply ω
    | Int.negSucc (m + 1), ω => by
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      exact (Function.iterate_succ_apply (T.symm : Ω → Ω) (m + 1) (T ω)).trans
        (congrArg ((T.symm : Ω → Ω)^[m + 1]) (T.symm_apply_apply ω))
  let N₀ : Set Ω := {ω | f (T ω) ≠ f ω}; let N : Set Ω := ⋃ k : ℤ, zpow k ⁻¹' N₀
  have hN₀ : MeasurableSet N₀ := (measurableSet_eq_fun (hf.comp T.measurable) hf).compl
  have hN_inv : ∀ ω : Ω, T ω ∈ N ↔ ω ∈ N := fun ω ↦ by
    simp only [N, mem_iUnion, mem_preimage, hstep _ ω]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by simpa using hk⟩⟩
  classical
  let ρ : Ω → ℝ := fun ω ↦ if ω ∈ N then 0 else f ω
  refine ⟨ρ, Measurable.piecewise (MeasurableSet.iUnion fun k ↦ hN₀.preimage (hmp k).measurable)
      measurable_const hf,
    fun ω ↦ by dsimp only [ρ]; split_ifs; exacts [⟨le_rfl, zero_le_one⟩, h01 ω],
    fun ω ↦ by
      dsimp only [ρ]; by_cases hω : ω ∈ N
      · simp [hω, (hN_inv ω).mpr hω]
      · rw [ite_eq_right (fun h ↦ hω ((hN_inv ω).mp h)), ite_eq_right hω]
        exact not_ne_iff.mp fun h ↦ hω (mem_iUnion.mpr ⟨0, h⟩),
    (measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null fun k ↦ by
      rw [(hmp k).measure_preimage hN₀.nullMeasurableSet, ae_iff.mp hinv])).mono
      fun _ hω ↦ ite_eq_right hω⟩

private lemma restrict_graph_eq_map_fst {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (Ω × ℙ ℝ E2)} {s : Ω → ℙ ℝ E2} (hs : Measurable s) :
    ν.restrict {p : Ω × ℙ ℝ E2 | p.2 = s p.1} =
      ((ν.restrict {p : Ω × ℙ ℝ E2 | p.2 = s p.1}).map Prod.fst).map (fun ω ↦ (ω, s ω)) := by
  have hsec : Measurable (fun ω ↦ (ω, s ω)) := measurable_id.prodMk hs
  ext B hB
  rw [Measure.map_apply hsec hB, Measure.map_apply measurable_fst (hsec hB),
    Measure.restrict_apply hB, Measure.restrict_apply (measurable_fst (hsec hB))]
  congr 1; ext ⟨ω, u⟩; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact ⟨fun ⟨h, rfl⟩ ↦ ⟨h, rfl⟩, fun ⟨h, rfl⟩ ↦ ⟨h, rfl⟩⟩

private lemma ofReal_add_ofReal_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ENNReal.ofReal r + ENNReal.ofReal (1 - r) = 1 := by
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]

private lemma projCocycle_graph_decomposition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} {A : Ω → E2 ≃L[ℝ] E2} (hT : MeasurePreserving T μ μ)
    (hA : StronglyMeasurable (fun ω ↦ (A ω : E2 →L[ℝ] E2)))
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : E2 →L[ℝ] E2)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : E2 →L[ℝ] E2)‖) μ)
    (hgap : ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω)
    {ν : Measure (Ω × ℙ ℝ E2)} (hν_fst : ν.map Prod.fst = μ)
    (hν_inv : MeasurePreserving (projCocycleStep T A) ν ν) :
    let Gp : Set (Ω × ℙ ℝ E2) := {p | p.2 = oseledetsUnstableDir T A p.1}
    let Gm : Set (Ω × ℙ ℝ E2) := {p | p.2 = oseledetsStableDir T A p.1}
    MeasurableSet Gp ∧ MeasurableSet Gm ∧ ν.restrict Gp + ν.restrict Gm = ν ∧
      projCocycleStep T A ⁻¹' Gp =ᵐ[ν] Gp ∧
      MeasurePreserving T ((ν.restrict Gp).map Prod.fst) ((ν.restrict Gp).map Prod.fst) ∧
      MeasurePreserving T ((ν.restrict Gm).map Prod.fst) ((ν.restrict Gm).map Prod.fst) := by
  intro Gp Gm
  have hEp := measurable_oseledetsUnstableDir T hA
  have hEm := measurable_oseledetsStableDir T.measurable hA
  have hGp : MeasurableSet Gp := measurableSet_eq_fun measurable_snd (hEp.comp measurable_fst)
  have hGm : MeasurableSet Gm := measurableSet_eq_fun measurable_snd (hEm.comp measurable_fst)
  have hdisj : ν (Gp ∩ Gm) = 0 := by
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ hp2.symm.trans hp1 :
        Gp ∩ Gm ⊆ Prod.fst ⁻¹' {ω | oseledetsStableDir T A ω = oseledetsUnstableDir T A ω}) ?_
    rw [← Measure.map_apply measurable_fst (measurableSet_eq_fun hEm hEp), hν_fst]
    simpa only [not_not] using ae_iff.mp ((ae_oseledetsStableDir_ne_oseledetsUnstableDir hT
      hA.aestronglyMeasurable hint_A hint_symm).mp (hgap.mono fun _ hg hω ↦ hω hg))
  have hfull : ν (Gp ∪ Gm)ᶜ = 0 := ae_iff.mp
    (ae_mem_oseledetsUnstableDir_or_oseledetsStableDir hT hA hint_A hint_symm hgap hν_fst hν_inv)
  have hsum : ν.restrict Gp + ν.restrict Gm = ν := by
    ext B hB; rw [add_apply, Measure.restrict_apply hB, Measure.restrict_apply hB]
    have h1 := measure_union_add_inter (μ := ν) (B ∩ Gp) (hB.inter hGm)
    rw [measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right) hdisj,
      add_zero, ← inter_union_distrib_left] at h1
    exact h1.symm.trans (measure_congr (show (B ∩ (Gp ∪ Gm) : Set _) =ᵐ[ν] B from
      ae_eq_set.mpr ⟨measure_mono_null (fun _ h ↦ absurd h.1.1 h.2) measure_empty,
        measure_mono_null (show B \ (B ∩ (Gp ∪ Gm)) ⊆ (Gp ∪ Gm)ᶜ from
          fun _ h hm ↦ h.2 ⟨h.1, hm⟩) hfull⟩))
  have hpre_ae : ∀ {s : Ω → ℙ ℝ E2} (hs : Measurable s)
      (heqv : ∀ᵐ ω ∂μ, Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (s ω) = s (T ω)),
      projCocycleStep T A ⁻¹' {p : Ω × ℙ ℝ E2 | p.2 = s p.1} =ᵐ[ν]
        {p : Ω × ℙ ℝ E2 | p.2 = s p.1} := fun {s} hs heqv ↦ by
    have hN_ν : ν (Prod.fst ⁻¹' {ω |
        Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (s ω) ≠ s (T ω)}) = 0 := by
      have hm1 : Measurable (fun ω ↦
          Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (s ω)) :=
        measurable_snd.comp ((measurable_projCocycleStep T.measurable hA).comp
          (measurable_id.prodMk hs))
      change ν (Prod.fst ⁻¹' {ω |
        Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (s ω) = (s ∘ T) ω}ᶜ) = 0
      rw [← Measure.map_apply measurable_fst
        (measurableSet_eq_fun hm1 (hs.comp T.measurable)).compl, hν_fst]
      exact ae_iff.mp heqv
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_ν] with ⟨ω, u⟩ hω
    change (Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective u = s (T ω)) ↔ (u = s ω)
    rw [← not_ne_iff.mp hω]; refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
    have h := congrArg (Projectivization.map ((A ω).symm : E2 →ₗ[ℝ] E2) (A ω).symm.injective) heq
    induction u using Projectivization.ind with | h v₁ hv₁ =>
    induction hsu : s ω using Projectivization.ind with | h v₂ hv₂ =>
      rw [hsu] at h; simp only [Projectivization.map_mk] at h
      have h' : Projectivization.mk ℝ ((A ω).symm (A ω v₁))
            ((A ω).symm.map_ne_zero_iff.mpr ((A ω).map_ne_zero_iff.mpr hv₁)) =
          Projectivization.mk ℝ ((A ω).symm (A ω v₂))
            ((A ω).symm.map_ne_zero_iff.mpr ((A ω).map_ne_zero_iff.mpr hv₂)) := h
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using h'
  have hGp_ae := hpre_ae hEp ((ae_oseledetsUnstableDir_equivariant hT hA.aestronglyMeasurable
    hint_A hint_symm).mp (hgap.mono fun _ hg hω ↦ hω hg))
  have hGm_ae := hpre_ae hEm ((ae_oseledetsStableDir_equivariant hT hA.aestronglyMeasurable
    hint_A hint_symm).mp (hgap.mono fun _ hg hω ↦ hω hg))
  have hmp_restrict : ∀ {G : Set (Ω × ℙ ℝ E2)}, MeasurableSet G →
      projCocycleStep T A ⁻¹' G =ᵐ[ν] G →
      MeasurePreserving T ((ν.restrict G).map Prod.fst) ((ν.restrict G).map Prod.fst) :=
    fun {G} hG hG_ae ↦ by
      have hsm := measurable_projCocycleStep T.measurable hA
      have hstep_mp : MeasurePreserving (projCocycleStep T A) (ν.restrict G) (ν.restrict G) :=
        ⟨hsm, by ext B hB; rw [Measure.map_apply hsm hB, Measure.restrict_apply (hsm hB),
                  Measure.restrict_apply hB, measure_congr (show
                    (projCocycleStep T A ⁻¹' B ∩ G : Set _) =ᵐ[ν] projCocycleStep T A ⁻¹' (B ∩ G)
                    from by rw [preimage_inter]; exact EventuallyEqSet.inter .rfl hG_ae.symm),
                  hν_inv.measure_preimage (hB.inter hG).nullMeasurableSet]⟩
      refine ⟨T.measurable, ?_⟩
      rw [Measure.map_map T.measurable measurable_fst,
        show (T : Ω → Ω) ∘ Prod.fst = Prod.fst ∘ projCocycleStep T A from rfl,
        ← Measure.map_map measurable_fst hsm, hstep_mp.map_eq]
  exact ⟨hGp, hGm, hsum, hGp_ae, hmp_restrict hGp hGp_ae, hmp_restrict hGm hGm_ae⟩

private lemma measurable_lincomb_dirac_kernel {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {ρ : Ω → ℝ} (hρ : Measurable ρ) {f g : Ω → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω : Ω ↦ ENNReal.ofReal (ρ ω) • Measure.dirac (f ω) +
      ENNReal.ofReal (1 - ρ ω) • Measure.dirac (g ω)) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((ENNReal.measurable_ofReal.comp hρ).mul
      (Measurable.indicator measurable_const (hf hs))).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)).mul
        (Measurable.indicator measurable_const (hg hs)))

private lemma integral_withDensity_section {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} (hw : Measurable w) (hw_nn : ∀ ω, 0 ≤ w ω) {s : Ω → ℙ ℝ E2} (hs : Measurable s)
    {φ : Ω × ℙ ℝ E2 → ℝ}
    (hφ : Integrable φ ((μ.withDensity (fun ω ↦ ENNReal.ofReal (w ω))).map (fun ω ↦ (ω, s ω)))) :
    Integrable (fun ω ↦ w ω * φ (ω, s ω)) μ ∧
      ∫ p, φ p ∂((μ.withDensity (fun ω ↦ ENNReal.ofReal (w ω))).map (fun ω ↦ (ω, s ω))) =
        ∫ ω, w ω * φ (ω, s ω) ∂μ := by
  have hsm : AEMeasurable (fun ω ↦ (ω, s ω)) (μ.withDensity (fun ω ↦ ENNReal.ofReal (w ω))) :=
    (measurable_id.prodMk hs).aemeasurable
  have hw_fun : (fun ω ↦ (ENNReal.ofReal (w ω)).toReal • φ (ω, s ω)) = fun ω ↦ w ω * φ (ω, s ω) :=
    funext fun ω ↦ by simp [ENNReal.toReal_ofReal (hw_nn ω)]
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hw.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      ((integrable_map_measure hφ.aestronglyMeasurable hsm).mp hφ)).congr
      (Eventually.of_forall fun ω ↦ by simp [ENNReal.toReal_ofReal (hw_nn ω)]), ?_⟩
  rw [integral_map hsm hφ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
    hw.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), hw_fun]

section ClassificationMain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω ≃ᵐ Ω} {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hA : StronglyMeasurable
    (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))))
  (hint_A : Integrable
    (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
  (hint_symm : Integrable (fun ω ↦
    Real.log ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
  (hgap : ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω)

include hA hint_A hint_symm hgap

/-- **General invariant lift classification.** Under `chiBot < chiTop` a.e., every invariant lift
`ν` of a finite measure `μ` disintegrates as `ρ(ω) δ_{(ω, E⁺(ω))} + (1 - ρ(ω)) δ_{(ω, E⁻(ω))}`
for a measurable, everywhere `T`-invariant density `ρ : Ω → [0, 1]`. -/
theorem exists_invariant_density_of_measurePreserving_projCocycleStep [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ν : Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hν_fst : ν.map Prod.fst = μ) (hν_inv : MeasurePreserving (projCocycleStep T A) ν ν) :
    ∃ ρ : Ω → ℝ,
      Measurable ρ ∧ (∀ ω : Ω, 0 ≤ ρ ω ∧ ρ ω ≤ 1) ∧ (∀ ω : Ω, ρ (T ω) = ρ ω) ∧
      ν = μ.bind (fun ω ↦
        ENNReal.ofReal (ρ ω) • Measure.dirac (ω, oseledetsUnstableDir T A ω) +
        ENNReal.ofReal (1 - ρ ω) • Measure.dirac (ω, oseledetsStableDir T A ω)) ∧
      (∀ (φ : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ), Integrable φ ν →
        ∫ p, φ p ∂ν = ∫ ω, (ρ ω * φ (ω, oseledetsUnstableDir T A ω) +
          (1 - ρ ω) * φ (ω, oseledetsStableDir T A ω)) ∂μ) ∧
      (∀ (κ : Kernel Ω (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))), IsFiniteKernel κ → μ ⊗ₘ κ = ν →
        ∀ᵐ ω ∂μ, κ ω =
          ENNReal.ofReal (ρ ω) • Measure.dirac (oseledetsUnstableDir T A ω) +
          ENNReal.ofReal (1 - ρ ω) • Measure.dirac (oseledetsStableDir T A ω)) := by
  have hEp := measurable_oseledetsUnstableDir T hA
  have hEm := measurable_oseledetsStableDir T.measurable hA
  have hsecP : Measurable (fun ω ↦ (ω, oseledetsUnstableDir T A ω)) := measurable_id.prodMk hEp
  have hsecM : Measurable (fun ω ↦ (ω, oseledetsStableDir T A ω)) := measurable_id.prodMk hEm
  obtain ⟨-, -, hsum, -, hμp_mp, -⟩ :=
    projCocycle_graph_decomposition hT hA hint_A hint_symm hgap hν_fst hν_inv
  set νp := ν.restrict {p | p.2 = oseledetsUnstableDir T A p.1}
  set νm := ν.restrict {p | p.2 = oseledetsStableDir T A p.1}
  set μp := νp.map Prod.fst; set μm := νm.map Prod.fst
  have hμ_sum : μp + μm = μ := by rw [← Measure.map_add _ _ measurable_fst, hsum, hν_fst]
  have hμp_le : μp ≤ μ := hμ_sum ▸ Measure.le_add_right le_rfl
  have hμm_le : μm ≤ μ := hμ_sum ▸ Measure.le_add_left le_rfl
  have _ := isFiniteMeasure_of_le μ hμp_le; have _ := isFiniteMeasure_of_le μ hμm_le
  have hμp_ac := Measure.absolutelyContinuous_of_le hμp_le
  have hμm_ac := Measure.absolutelyContinuous_of_le hμm_le
  have hrn_add : ∀ᵐ ω ∂μ, μp.rnDeriv μ ω + μm.rnDeriv μ ω = 1 := by
    filter_upwards [Measure.rnDeriv_add μp μm μ, Measure.rnDeriv_self μ] with ω h1 h2
    rw [← Pi.add_apply, ← h1, hμ_sum, h2]
  have hrn_inv : (fun ω ↦ μp.rnDeriv μ (T ω)) =ᵐ[μ] μp.rnDeriv μ :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((μp.measurable_rnDeriv μ).comp T.measurable)
      (μp.measurable_rnDeriv μ) fun s hs _ ↦ by
        have ht := T.symm.measurable hs
        rw [show s = T ⁻¹' (T.symm ⁻¹' s) by ext; simp,
          ← setLIntegral_map ht (μp.measurable_rnDeriv μ) T.measurable, hT.map_eq,
          Measure.setLIntegral_rnDeriv hμp_ac, Measure.setLIntegral_rnDeriv hμp_ac,
          hμp_mp.measure_preimage ht.nullMeasurableSet]
  obtain ⟨ρ, hρ_meas, hρ_01, hρ_inv, hρ_ae⟩ := exists_strictly_invariant_ae_eq hT
    (measurable_const.min (μp.measurable_rnDeriv μ).ennreal_toReal)
    (fun ω ↦ ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩)
    (hrn_inv.mono fun _ hω ↦ by simp only [hω])
  have hofReal_p : (fun ω ↦ ENNReal.ofReal (ρ ω)) =ᵐ[μ] μp.rnDeriv μ := by
    filter_upwards [hρ_ae, hrn_add] with ω hω hadd
    have hle : μp.rnDeriv μ ω ≤ 1 := le_self_add.trans hadd.le
    have hne : μp.rnDeriv μ ω ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
    rw [hω, min_eq_right (ENNReal.toReal_one ▸
      (ENNReal.toReal_le_toReal hne ENNReal.one_ne_top).mpr hle), ENNReal.ofReal_toReal hne]
  have hofReal_m : (fun ω ↦ ENNReal.ofReal (1 - ρ ω)) =ᵐ[μ] μm.rnDeriv μ := by
    filter_upwards [hofReal_p, hrn_add] with ω hp hadd
    exact WithTop.add_left_cancel ENNReal.ofReal_ne_top
      ((ofReal_add_ofReal_one_sub (hρ_01 ω).1 (hρ_01 ω).2).trans (by rwa [← hp] at hadd :
        ENNReal.ofReal (ρ ω) + μm.rnDeriv μ ω = 1).symm)
  have hνp_eq : νp = (μ.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω))).map
      (fun ω ↦ (ω, oseledetsUnstableDir T A ω)) := by
    rw [← withDensity_congr_ae hofReal_p.symm, Measure.withDensity_rnDeriv_eq μp μ hμp_ac]
    exact restrict_graph_eq_map_fst hEp
  have hνm_eq : νm = (μ.withDensity (fun ω ↦ ENNReal.ofReal (1 - ρ ω))).map
      (fun ω ↦ (ω, oseledetsStableDir T A ω)) := by
    rw [← withDensity_congr_ae hofReal_m.symm, Measure.withDensity_rnDeriv_eq μm μ hμm_ac]
    exact restrict_graph_eq_map_fst hEm
  have hκ_meas := measurable_lincomb_dirac_kernel hρ_meas hsecP hsecM
  have hbind : ν = μ.bind (fun ω ↦
      ENNReal.ofReal (ρ ω) • Measure.dirac (ω, oseledetsUnstableDir T A ω) +
      ENNReal.ofReal (1 - ρ ω) • Measure.dirac (ω, oseledetsStableDir T A ω)) := by
    ext B hB
    rw [← hsum, add_apply, hνp_eq, hνm_eq, Measure.map_apply hsecP hB, Measure.map_apply hsecM hB,
      withDensity_apply _ (hsecP hB), withDensity_apply _ (hsecM hB),
      Measure.bind_apply hB hκ_meas.aemeasurable, ← lintegral_indicator (hsecP hB),
      ← lintegral_indicator (hsecM hB),
      ← lintegral_add_left (hρ_meas.ennreal_ofReal.indicator (hsecP hB))]
    refine lintegral_congr fun ω ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    by_cases h1 : (ω, oseledetsUnstableDir T A ω) ∈ B <;>
      by_cases h2 : (ω, oseledetsStableDir T A ω) ∈ B <;> simp [h1, h2]
  refine ⟨ρ, hρ_meas, hρ_01, hρ_inv, hbind, fun φ hφ ↦ ?_, fun κ _ hκ_eq ↦ ?_⟩
  · have hφp := hφ.mono_measure (hsum ▸ Measure.le_add_right le_rfl)
    have hφm := hφ.mono_measure (hsum ▸ Measure.le_add_left le_rfl)
    obtain ⟨hp_int, hp_eq⟩ := integral_withDensity_section hρ_meas (fun ω ↦ (hρ_01 ω).1) hEp
      (hνp_eq ▸ hφp)
    obtain ⟨hm_int, hm_eq⟩ := integral_withDensity_section (measurable_const.sub hρ_meas)
      (fun ω ↦ sub_nonneg.mpr (hρ_01 ω).2) hEm (hνm_eq ▸ hφm)
    rw [← hsum, integral_add_measure hφp hφm, hνp_eq, hνm_eq, hp_eq,
      show ∫ p, φ p ∂((μ.withDensity (fun ω ↦ ENNReal.ofReal (1 - ρ ω))).map
        (fun ω ↦ (ω, oseledetsStableDir T A ω))) =
      ∫ ω, (1 - ρ ω) * φ (ω, oseledetsStableDir T A ω) ∂μ from hm_eq]
    exact (integral_add hp_int hm_int).symm
  · have _ := isFiniteMeasure_of_map_fst hν_fst
    let κ₀ : Kernel Ω (ℙ ℝ E2) := Kernel.mk _ (measurable_lincomb_dirac_kernel hρ_meas hEp hEm)
    have _ : IsMarkovKernel κ₀ := ⟨fun ω ↦ ⟨by
      simpa [κ₀] using ofReal_add_ofReal_one_sub (hρ_01 ω).1 (hρ_01 ω).2⟩⟩
    have hκ₀_eq : ν = ν.fst ⊗ₘ κ₀ := by
      rw [show ν.fst = μ from hν_fst]; ext B hB
      rw [hbind, Measure.bind_apply hB hκ_meas.aemeasurable, Measure.compProd_apply hB]
      refine lintegral_congr fun ω ↦ ?_
      simp only [κ₀, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (hB.preimage measurable_prodMk_left)]; rfl
    have hae₁ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ
      (by rw [show ν.fst = μ from hν_fst, hκ_eq])
    have hae₂ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₀ hκ₀_eq
    rw [show ν.fst = μ from hν_fst] at hae₁ hae₂
    filter_upwards [hae₁, hae₂] with ω h1 h2; exact h1.trans h2.symm

/-- Fiberwise disintegration form of
`exists_invariant_density_of_measurePreserving_projCocycleStep`. -/
theorem ae_eq_of_isFiberwiseDisintegration_projCocycleStep [TopologicalSpace Ω] [T1Space Ω]
    [StandardBorelSpace Ω] [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {ν : Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} (hν_fst : ν.map Prod.fst = μ)
    (hν_inv : MeasurePreserving (projCocycleStep T A) ν ν)
    {N : Set Ω} {κ : Kernel Ω (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hdis : IsFiberwiseDisintegration (Prod.fst : Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → Ω) ν N κ) :
    ∃ ρ : Ω → ℝ,
      Measurable ρ ∧ (∀ ω : Ω, 0 ≤ ρ ω ∧ ρ ω ≤ 1) ∧ (∀ ω : Ω, ρ (T ω) = ρ ω) ∧
      ∀ᵐ ω ∂μ, κ ω =
        ENNReal.ofReal (ρ ω) • Measure.dirac (ω, oseledetsUnstableDir T A ω) +
        ENNReal.ofReal (1 - ρ ω) • Measure.dirac (ω, oseledetsStableDir T A ω) := by
  obtain ⟨ρ, hρ_meas, hρ_01, hρ_inv, hbind, -, -⟩ :=
    exists_invariant_density_of_measurePreserving_projCocycleStep hA hint_A hint_symm hgap hT
      hν_fst hν_inv
  have hκ₀_meas : Measurable (fun ω ↦
      ENNReal.ofReal (ρ ω) • Measure.dirac (ω, oseledetsUnstableDir T A ω) +
      ENNReal.ofReal (1 - ρ ω) • Measure.dirac (ω, oseledetsStableDir T A ω)) :=
    measurable_lincomb_dirac_kernel hρ_meas
      (measurable_id.prodMk (measurable_oseledetsUnstableDir T hA))
      (measurable_id.prodMk (measurable_oseledetsStableDir T.measurable hA))
  let κ₀ : Kernel Ω (Ω × ℙ ℝ E2) := Kernel.mk _ hκ₀_meas
  have hdis₀ : IsFiberwiseDisintegration (Prod.fst : Ω × ℙ ℝ E2 → Ω) ν ∅ κ₀ := by
    rw [isFiberwiseDisintegration_iff, hν_fst]
    refine ⟨MeasurableSet.empty, measure_empty, fun _ h ↦ absurd h (notMem_empty _),
      fun ω _ ↦ ?_, fun B hB ↦ by rw [hbind, Measure.bind_apply hB hκ₀_meas.aemeasurable]; rfl⟩
    have _ : IsProbabilityMeasure (κ₀ ω) := ⟨by
      simpa [κ₀] using ofReal_add_ofReal_one_sub (hρ_01 ω).1 (hρ_01 ω).2⟩
    refine ⟨inferInstance, inferInstance,
      regular_lincomb_dirac_of_t1 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _, ?_⟩
    simp [κ₀, Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton ω)).compl]
  have _ : SigmaFinite (ν.map Prod.fst) := hν_fst ▸ inferInstance
  have hae := hdis.ae_eq measurable_fst hdis₀
  rw [hν_fst] at hae; exact ⟨ρ, hρ_meas, hρ_01, hρ_inv, hae⟩

/-- **Ergodic lift dichotomy.** Under `chiBot < chiTop` a.e., every ergodic lift `ν` of `μ` for
`projCocycleStep T A` equals `oseledetsUnstableLift T A μ` or `oseledetsStableLift T A μ`. -/
theorem eq_oseledetsUnstableLift_or_oseledetsStableLift_of_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ν : Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hν_fst : ν.map Prod.fst = μ) (hν_erg : Ergodic (projCocycleStep T A) ν) :
    ν = oseledetsUnstableLift T A μ ∨ ν = oseledetsStableLift T A μ := by
  obtain ⟨hGp, -, hsum, hGp_ae, -, -⟩ :=
    projCocycle_graph_decomposition hT hA hint_A hint_symm hgap hν_fst hν_erg.toMeasurePreserving
  rcases hν_erg.measure_self_or_compl_eq_zero hGp.nullMeasurableSet hGp_ae with h0 | hc0
  · right; rw [Measure.restrict_eq_zero.mpr h0, zero_add] at hsum
    have hmap := restrict_graph_eq_map_fst (ν := ν) (measurable_oseledetsStableDir T.measurable hA)
    rwa [hsum, hν_fst] at hmap
  · left
    have hmap := restrict_graph_eq_map_fst (ν := ν) (measurable_oseledetsUnstableDir T hA)
    rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hc0), hν_fst] at hmap

/-- **Exact two-ergodic-lifts characterization.** Over an ergodic probability base with
`chiBot < chiTop` a.e., `ν` is an ergodic lift of `μ` for `projCocycleStep T A` iff `ν` equals
`oseledetsUnstableLift T A μ` or `oseledetsStableLift T A μ`. -/
theorem ergodic_projCocycleStep_lift_iff [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (ν : Measure (Ω × ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    (ν.map Prod.fst = μ ∧ Ergodic (projCocycleStep T A) ν) ↔
      (ν = oseledetsUnstableLift T A μ ∨ ν = oseledetsStableLift T A μ) :=
  ⟨fun ⟨h1, h2⟩ ↦ eq_oseledetsUnstableLift_or_oseledetsStableLift_of_ergodic hA hint_A hint_symm
      hgap hT.toMeasurePreserving h1 h2,
    fun h ↦ h.elim (fun h ↦ h ▸ ⟨map_fst_oseledetsUnstableLift hA,
        ergodic_projCocycleStep_oseledetsUnstableLift hA hint_A hint_symm hgap hT⟩)
      (fun h ↦ h ▸ ⟨map_fst_oseledetsStableLift hA T.measurable,
        ergodic_projCocycleStep_oseledetsStableLift hA hint_A hint_symm hgap hT⟩)⟩

end ClassificationMain

end Classification

/-! ### 4. Invariant-function factorization on Rokhlin's bilateral natural extension -/

section BilateralInvariantFactorization

private lemma bilateral_preimage_eq_of_le {X : Type*} {T : X → X} {j k : ℤ} (hjk : j ≤ k)
    (s : Set X) : bilateralProj T k ⁻¹' s = bilateralProj T j ⁻¹' ((T^[(k - j).toNat]) ⁻¹' s) := by
  ext x; simp only [mem_preimage, bilateralProj_eq_iterate_of_le hjk x]

private lemma lintegral_enorm_sub_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    (∫⁻ x, ‖f x - g x‖ₑ ∂ν) = ENNReal.ofReal (∫ x, ‖f x - g x‖ ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun x ↦ ‖f x - g x‖) ν from
    (hf.sub hg).norm) (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr fun x ↦ (ofReal_norm (f x - g x)).symm

private lemma summable_norm_of_tsum_enorm_lt_top {f : ℕ → ℝ} (h : (∑' n, ‖f n‖ₑ) < ⊤) :
    Summable fun n ↦ ‖f n‖ :=
  (Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp
    (by simpa only [eNorm_eq_nnNorm] using h : (∑' n, (‖f n‖₊ : ℝ≥0∞)) < ⊤).ne)).norm

private lemma exists_neg_cylinder_approx {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set (BilateralExtension T)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (k : ℕ) (s : Set X), MeasurableSet s ∧
      bilateralExtensionMeasure hT (symmDiff A (bilateralProj T (-(k : ℤ)) ⁻¹' s)) < ε := by
  let C : Set (Set (BilateralExtension T)) :=
    {E | ∃ (k : ℕ) (s : Set X), MeasurableSet s ∧ E = bilateralProj T (-(k : ℤ)) ⁻¹' s}
  have hgen : (inferInstance : MeasurableSpace (BilateralExtension T)) =
      MeasurableSpace.generateFrom C := le_antisymm (by
    change MeasurableSpace.comap (Subtype.val : BilateralExtension T → ℤ → X)
        (⨆ k : ℤ, MeasurableSpace.comap (fun x : ℤ → X ↦ x k) ‹MeasurableSpace X›) ≤ _
    rw [MeasurableSpace.comap_iSup]; refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]; rintro E ⟨s, hs, rfl⟩
    let m : ℕ := (-k).toNat
    exact MeasurableSpace.measurableSet_generateFrom ⟨m, T^[(k - -(m : ℤ)).toNat] ⁻¹' s,
      hT.measurable.iterate _ hs, bilateral_preimage_eq_of_le (T := T) (by omega) s⟩)
    (MeasurableSpace.generateFrom_le fun _ ⟨k, _, hs, h⟩ ↦
      h ▸ measurable_bilateralProj T (-(k : ℤ)) hs)
  have hlift : ∀ k₁ k₂ : ℕ, ∀ s : Set X, bilateralProj T (-(k₁ : ℤ)) ⁻¹' s =
      bilateralProj T (-((max k₁ k₂ : ℕ) : ℤ)) ⁻¹' (T^[max k₁ k₂ - k₁] ⁻¹' s) := fun k₁ k₂ s ↦ by
    have h := bilateral_preimage_eq_of_le (T := T) (by omega : -((max k₁ k₂ : ℕ) : ℤ) ≤ -(k₁ : ℤ)) s
    rwa [show (-(k₁ : ℤ) - -((max k₁ k₂ : ℕ) : ℤ)).toNat = max k₁ k₂ - k₁ by omega] at h
  have hring : IsSetRing C := ⟨⟨0, ∅, MeasurableSet.empty, rfl⟩,
    by rintro _ _ ⟨k₁, s₁, hs₁, rfl⟩ ⟨k₂, s₂, hs₂, rfl⟩
       exact ⟨max k₁ k₂, T^[max k₁ k₂ - k₁] ⁻¹' s₁ ∪ T^[max k₁ k₂ - k₂] ⁻¹' s₂,
         (hT.measurable.iterate _ hs₁).union (hT.measurable.iterate _ hs₂),
         by rw [preimage_union, ← hlift k₁ k₂ s₁, max_comm k₁ k₂, ← hlift k₂ k₁ s₂]⟩,
    by rintro _ _ ⟨k₁, s₁, hs₁, rfl⟩ ⟨k₂, s₂, hs₂, rfl⟩
       exact ⟨max k₁ k₂, T^[max k₁ k₂ - k₁] ⁻¹' s₁ \ T^[max k₁ k₂ - k₂] ⁻¹' s₂,
         (hT.measurable.iterate _ hs₁).diff (hT.measurable.iterate _ hs₂),
         by rw [preimage_sdiff, ← hlift k₁ k₂ s₁, max_comm k₁ k₂, ← hlift k₂ k₁ s₂]⟩⟩
  obtain ⟨_, ⟨k, s, hs, rfl⟩, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := bilateralExtensionMeasure hT) hring
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr ⟨0, univ, MeasurableSet.univ, rfl⟩,
      by simp⟩ hgen hA hε
  exact ⟨k, s, hs, by rwa [symmDiff_comm]⟩

private lemma exists_base_approx_of_ae_invariant {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {ρ : BilateralExtension T → ℝ}
    (hρ_int : Integrable ρ (bilateralExtensionMeasure hT))
    (hρ_inv : (ρ ∘ bilateralShift T) =ᵐ[bilateralExtensionMeasure hT] ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X → ℝ, Measurable φ ∧ Integrable φ μ ∧
      ∫ x, ‖ρ x - φ (bilateralProj T 0 x)‖ ∂(bilateralExtensionMeasure hT) < ε := by
  let μh := bilateralExtensionMeasure hT
  obtain ⟨g, hg_dist, -⟩ := (memLp_one_iff_integrable.mpr hρ_int).exists_simpleFunc_eLpNorm_sub_lt
    (by norm_num) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hg_L1 : ∫ x, ‖ρ x - g x‖ ∂μh < ε / 2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (half_pos hε),
      ← lintegral_enorm_sub_eq hρ_int g.integrable_of_isFiniteMeasure]
    simpa only [eLpNorm_one_eq_lintegral_eNorm
      (hρ_int.sub g.integrable_of_isFiniteMeasure).aestronglyMeasurable, Pi.sub_apply] using hg_dist
  let S : Finset ℝ := g.range; let M : ℝ := S.sum fun c ↦ |c|
  let δ_real : ℝ := (ε / 2) / (2 * (M + 1) * ((S.card : ℝ) + 1))
  have hδ_pos : 0 < δ_real := by positivity
  choose k s hs hlt using fun c : ℝ ↦
    exists_neg_cylinder_approx hT (g.measurableSet_fiber c) (ENNReal.ofReal_pos.mpr hδ_pos)
  let K : ℕ := S.sup k
  let φ : X → ℝ := fun y ↦ ∑ c ∈ S, c * (T^[(K - k c)] ⁻¹' (s c)).indicator 1 y
  let φ_neg : BilateralExtension T → ℝ := fun x ↦ φ (bilateralProj T (-(K : ℤ)) x)
  have hφ_meas : Measurable φ := Finset.measurable_sum S fun c _ ↦
    measurable_const.mul (measurable_const.indicator (hT.measurable.iterate _ (hs c)))
  have hφ_bound : ∀ y, |φ y| ≤ M := fun y ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
      rw [abs_mul]; refine mul_le_of_le_one_right (abs_nonneg c) ?_
      by_cases hy : y ∈ T^[(K - k c)] ⁻¹' (s c) <;> simp [hy])
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable M (Eventually.of_forall hφ_bound)
  have hφ_neg_int :=
    (measurePreserving_bilateralProj hT (-(K : ℤ))).integrable_comp_of_integrable hφ_int
  let D : Set (BilateralExtension T) :=
    ⋃ c ∈ S, symmDiff (g ⁻¹' {c}) (bilateralProj T (-(k c : ℤ)) ⁻¹' (s c))
  have hD_meas : MeasurableSet D := MeasurableSet.biUnion S.countable_toSet fun c _ ↦
    (g.measurableSet_fiber c).symmDiff ((measurable_bilateralProj T _) (hs c))
  have houtside : ∀ x ∉ D, g x = φ_neg x := fun x hx ↦ by
    have hg_sum : g x = ∑ c ∈ S, c * (g ⁻¹' {c}).indicator 1 x := by
      rw [Finset.sum_eq_single (g x)
        (fun c _ hne ↦ by rw [Set.indicator_of_notMem (by simp [hne.symm]), mul_zero])
        (fun hnot ↦ absurd (g.mem_range_self x) hnot),
        Set.indicator_of_mem (by simp), Pi.one_apply, mul_one]
    rw [hg_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hmem : (x ∈ g ⁻¹' {c}) ↔ (x ∈ bilateralProj T (-(k c : ℤ)) ⁻¹' (s c)) := by
      have hnot := fun h ↦ hx (mem_biUnion hc h); simp only [mem_symmDiff] at hnot; tauto
    have hle : k c ≤ K := Finset.le_sup hc
    have heq := bilateral_preimage_eq_of_le (T := T) (by omega : -(K : ℤ) ≤ -(k c : ℤ)) (s c)
    rw [show (-(k c : ℤ) - -(K : ℤ)).toNat = K - k c by omega] at heq
    change c * (g ⁻¹' {c}).indicator 1 x =
      c * (bilateralProj T (-(K : ℤ)) ⁻¹' (T^[(K - k c)] ⁻¹' (s c))).indicator 1 x
    rw [← heq]; by_cases h : x ∈ g ⁻¹' {c}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]
  have hdiff_bound : ∫ x, ‖g x - φ_neg x‖ ∂μh < ε / 2 := by
    have hD_real : μh.real D ≤ (S.card : ℝ) * δ_real := by
      simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hδ_pos.le] using ENNReal.toReal_mono (by finiteness)
        ((measure_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun c _ ↦ (hlt c).le).trans_eq (by simp)) :
          μh D ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal δ_real)
    have hle_ind : ∀ x, ‖g x - φ_neg x‖ ≤ D.indicator (fun _ ↦ 2 * M) x := fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]
        have hgx : |g x| ≤ M := Finset.single_le_sum (fun c _ ↦ abs_nonneg c) (g.mem_range_self x)
        exact (abs_sub _ _).trans (by linarith [hφ_bound (bilateralProj T (-(K : ℤ)) x)])
      · rw [Set.indicator_of_notMem hx, houtside x hx, sub_self, abs_zero]
    calc ∫ x, ‖g x - φ_neg x‖ ∂μh
        ≤ ∫ x, D.indicator (fun _ ↦ 2 * M) x ∂μh :=
          integral_mono (g.integrable_of_isFiniteMeasure.sub hφ_neg_int).norm
            ((integrable_const (2 * M)).indicator hD_meas) hle_ind
      _ = (μh.real D) * (2 * M) := by rw [integral_indicator_const _ hD_meas, smul_eq_mul]
      _ ≤ ((S.card : ℝ) * δ_real) * (2 * M) := mul_le_mul_of_nonneg_right hD_real (by positivity)
      _ < ε / 2 := by
          have hM_nn : 0 ≤ M := Finset.sum_nonneg fun c _ ↦ abs_nonneg c
          rw [show ((S.card : ℝ) * δ_real) * (2 * M) =
            (ε / 2) * (2 * M * S.card) / (2 * (M + 1) * ((S.card : ℝ) + 1)) by
            dsimp only [δ_real]; ring, div_lt_iff₀ (by positivity)]
          nlinarith [half_pos hε, Nat.cast_nonneg (α := ℝ) S.card]
  have hshift_eq : ∫ x, ‖ρ x - φ (bilateralProj T 0 x)‖ ∂μh = ∫ x, ‖ρ x - φ_neg x‖ ∂μh := by
    have hae_shift : (fun x ↦ ρ ((bilateralShift T)^[K] x)) =ᵐ[μh] ρ := by
      induction K with
      | zero => exact EventuallyEq.rfl
      | succ k ih =>
        filter_upwards [((measurePreserving_bilateralShift hT).iterate k).quasiMeasurePreserving
          |>.ae_eq_comp hρ_inv, ih] with x hx1 hx2
        rw [Function.iterate_succ_apply']; exact hx1.trans hx2
    have hcm := (measurePreserving_bilateralShift hT).iterate K
    have him := (integral_map (f := fun y ↦ ‖ρ y - φ_neg y‖) hcm.measurable.aemeasurable
      (by rw [hcm.map_eq]; exact (hρ_int.sub hφ_neg_int).norm.aestronglyMeasurable)).symm
    rw [hcm.map_eq] at him
    exact (him.symm.trans (integral_congr_ae (hae_shift.mono fun x hx ↦ by
      dsimp only; change ρ ((bilateralShift T)^[K] x) = ρ x at hx
      rw [hx, show φ_neg ((bilateralShift T)^[K] x) = φ (bilateralProj T 0 x) from congrArg φ <| by
        rw [bilateralProj_apply, bilateralShift_iterate_val, bilateralProj_apply,
          neg_add_cancel]]))).symm
  have h1 := (hρ_int.sub g.integrable_of_isFiniteMeasure).norm
  have h2 := (g.integrable_of_isFiniteMeasure.sub hφ_neg_int).norm
  have htri : ∫ x, ‖ρ x - φ_neg x‖ ∂μh ≤ ∫ x, ‖ρ x - g x‖ ∂μh + ∫ x, ‖g x - φ_neg x‖ ∂μh :=
    (integral_mono (hρ_int.sub hφ_neg_int).norm (h1.add h2)
      fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (integral_add h1 h2)
  exact ⟨φ, hφ_meas, hφ_int, by linarith⟩

/-- **Bilateral natural-extension invariant factorization.** -/
theorem exists_measurable_comp_bilateralProj_of_ae_invariant {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {ρ : BilateralExtension T → ℝ}
    (hρ_int : Integrable ρ (bilateralExtensionMeasure hT))
    (hρ_inv : (ρ ∘ bilateralShift T) =ᵐ[bilateralExtensionMeasure hT] ρ) :
    ∃ ρ₀ : X → ℝ,
      Measurable ρ₀ ∧ Integrable ρ₀ μ ∧ (ρ₀ ∘ T) =ᵐ[μ] ρ₀ ∧
      ρ =ᵐ[bilateralExtensionMeasure hT] ρ₀ ∘ bilateralProj T 0 := by
  let μh := bilateralExtensionMeasure hT; have hmp0 := measurePreserving_bilateralProj hT 0
  choose φ hφ_meas hφ_int hφ_lt using fun n : ℕ ↦
    exists_base_approx_of_ae_invariant hT hρ_int hρ_inv
      (by positivity : (0 : ℝ) < (1 / 2) ^ (n + 1))
  have hL1_diff : ∀ n : ℕ, ∫⁻ y, ‖φ (n + 1) y - φ n y‖ₑ ∂μ <
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2)) := fun n ↦ by
    have hnorm : Integrable (fun y ↦ ‖φ (n + 1) y - φ n y‖) μ :=
      ((hφ_int (n + 1)).sub (hφ_int n)).norm
    have him := (integral_map (f := fun y ↦ ‖φ (n + 1) y - φ n y‖)
      (measurable_bilateralProj T 0).aemeasurable
      (by rw [hmp0.map_eq]; exact hnorm.aestronglyMeasurable)).symm
    rw [hmp0.map_eq] at him
    rw [lintegral_enorm_sub_eq (hφ_int (n + 1)) (hφ_int n),
      ENNReal.ofReal_lt_ofReal_iff (by positivity), ← him]
    have hi1 : Integrable (fun x ↦ ‖ρ x - φ (n + 1) (bilateralProj T 0 x)‖) μh :=
      (hρ_int.sub (hmp0.integrable_comp_of_integrable (hφ_int (n + 1)))).norm
    have hi2 : Integrable (fun x ↦ ‖ρ x - φ n (bilateralProj T 0 x)‖) μh :=
      (hρ_int.sub (hmp0.integrable_comp_of_integrable (hφ_int n))).norm
    have htri : ∫ x, ‖φ (n + 1) (bilateralProj T 0 x) - φ n (bilateralProj T 0 x)‖ ∂μh ≤
        ∫ x, ‖ρ x - φ (n + 1) (bilateralProj T 0 x)‖ ∂μh +
        ∫ x, ‖ρ x - φ n (bilateralProj T 0 x)‖ ∂μh :=
      (integral_mono (hmp0.integrable_comp_of_integrable hnorm) (hi1.add hi2) fun x ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply]; rw [norm_sub_rev (ρ x)]
        exact norm_sub_le_norm_sub_add_norm_sub _ (ρ x) _).trans_eq (integral_add hi1 hi2)
    have hlt1 := hφ_lt (n + 1); rw [show n + 1 + 1 = n + 2 by ring] at hlt1; linarith [hφ_lt n]
  have hm_enorm : ∀ n : ℕ, Measurable (fun y ↦ ‖φ (n + 1) y - φ n y‖ₑ) := fun n ↦
    ((hφ_meas (n + 1)).sub (hφ_meas n)).eNorm
  have hgeo : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_geometric_two.comp_injective (fun _ _ h ↦ by omega)
  have hsum_ae : ∀ᵐ y ∂μ, Summable (fun n : ℕ ↦ ‖φ (n + 1) y - φ n y‖) :=
    (ae_lt_top (Measurable.tsum hm_enorm) (by
      rw [lintegral_tsum fun n ↦ (hm_enorm n).aemeasurable]
      have hgeo2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2)) :=
        hgeo.add (summable_geometric_two.comp_injective (fun _ _ h ↦ by omega))
      refine ((tsum_le_tsum fun n ↦ (hL1_diff n).le).trans_lt ?_).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeo2]
      exact ENNReal.ofReal_lt_top)).mono fun _ ↦ summable_norm_of_tsum_enorm_lt_top
  let ρ₀ : X → ℝ := fun y ↦ limUnder atTop (fun n : ℕ ↦ φ n y)
  have hρ₀_meas : Measurable ρ₀ :=
    (StronglyMeasurable.limUnder fun n ↦ (hφ_meas n).stronglyMeasurable).measurable
  have hρ₀_lim : ∀ᵐ y ∂μ, Tendsto (fun n : ℕ ↦ φ n y) atTop (𝓝 (ρ₀ y)) :=
    hsum_ae.mono fun y hy ↦ by
      have hsd : Summable (fun n : ℕ ↦ dist (φ n y) (φ (n + 1) y)) := by
        simpa only [dist_eq_norm, norm_sub_rev] using hy
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsd)
      change Tendsto (fun n ↦ φ n y) atTop (𝓝 (limUnder atTop fun n ↦ φ n y)); rwa [hl.limUnder_eq]
  have hρ_ae : ρ =ᵐ[μh] ρ₀ ∘ bilateralProj T 0 := by
    have hlift_aem : ∀ n : ℕ, AEMeasurable (fun x ↦ ‖ρ x - φ n (bilateralProj T 0 x)‖ₑ) μh :=
      fun n ↦ (hρ_int.aestronglyMeasurable.sub
        ((hφ_meas n).comp (measurable_bilateralProj T 0)).aestronglyMeasurable).eNorm
    have hle_n : ∀ n : ℕ, ∫⁻ x, ‖ρ x - φ n (bilateralProj T 0 x)‖ₑ ∂μh ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
      rw [lintegral_enorm_sub_eq (g := fun x ↦ φ n (bilateralProj T 0 x)) hρ_int
        (hmp0.integrable_comp_of_integrable (hφ_int n))]
      exact ENNReal.ofReal_le_ofReal (hφ_lt n).le
    filter_upwards [hmp0.quasiMeasurePreserving.ae hρ₀_lim,
      ae_lt_top' (AEMeasurable.tsum hlift_aem) (by
        rw [lintegral_tsum hlift_aem]; refine ((tsum_le_tsum hle_n).trans_lt ?_).ne
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeo]
        exact ENNReal.ofReal_lt_top)] with x hlim hx_lt
    exact tendsto_nhds_unique (by
      simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := ρ x)).sub
        (tendsto_zero_iff_norm_tendsto_zero.mpr
          (summable_norm_of_tsum_enorm_lt_top hx_lt).tendsto_atTop_zero)) hlim
  refine ⟨ρ₀, hρ₀_meas, (integrable_map_measure (by rw [hmp0.map_eq]; exact
    hρ₀_meas.aestronglyMeasurable) (measurable_bilateralProj T 0).aemeasurable).mpr
    (hρ_int.congr hρ_ae) |> (hmp0.map_eq ▸ ·), ae_iff.mpr ?_, hρ_ae⟩
  have hshift : (ρ₀ ∘ T) ∘ bilateralProj T 0 =ᵐ[μh] ρ₀ ∘ bilateralProj T 0 :=
    (((measurePreserving_bilateralShift hT).quasiMeasurePreserving.ae_eq_comp hρ_ae.symm).trans
      (hρ_inv.trans hρ_ae)).mono fun x hx ↦ by
      simpa only [Function.comp_apply, ← bilateralProj_semiconj T 0 x] using hx
  rw [show {a : X | ¬(ρ₀ ∘ T) a = ρ₀ a} = {x : X | (ρ₀ ∘ T) x = ρ₀ x}ᶜ from rfl,
    ← hmp0.measure_preimage
      (measurableSet_eq_fun (hρ₀_meas.comp hT.measurable) hρ₀_meas).compl.nullMeasurableSet]
  exact ae_iff.mp hshift

/-- Unit-interval specialization of `exists_measurable_comp_bilateralProj_of_ae_invariant`. -/
theorem exists_measurable_Icc_comp_bilateralProj_of_ae_invariant {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {ρ : BilateralExtension T → ℝ}
    (hρ_int : Integrable ρ (bilateralExtensionMeasure hT))
    (hρ_inv : (ρ ∘ bilateralShift T) =ᵐ[bilateralExtensionMeasure hT] ρ)
    (hρ_01 : ∀ᵐ x ∂(bilateralExtensionMeasure hT), 0 ≤ ρ x ∧ ρ x ≤ 1) :
    ∃ ρ₀ : X → ℝ,
      Measurable ρ₀ ∧ (∀ x : X, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ 1) ∧ (ρ₀ ∘ T) =ᵐ[μ] ρ₀ ∧
      ρ =ᵐ[bilateralExtensionMeasure hT] ρ₀ ∘ bilateralProj T 0 := by
  obtain ⟨ρ₁, hρ₁_meas, -, hρ₁_inv, hρ₁_ae⟩ :=
    exists_measurable_comp_bilateralProj_of_ae_invariant hT hρ_int hρ_inv
  refine ⟨fun x ↦ max 0 (min 1 (ρ₁ x)), measurable_const.max (measurable_const.min hρ₁_meas),
    fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    hρ₁_inv.mono fun x hx ↦ by simp only [Function.comp_apply] at hx ⊢; rw [hx], ?_⟩
  filter_upwards [hρ₁_ae, hρ_01] with x hx ⟨h0, h1⟩
  change ρ x = max 0 (min 1 (ρ₁ (bilateralProj T 0 x)))
  rw [← show ρ x = ρ₁ (bilateralProj T 0 x) from hx, min_eq_right h1, max_eq_right h0]

end BilateralInvariantFactorization

/-! ### 5. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- **Concrete `[Nontrivial]` positive witness for projectivized cocycle lifts.** -/
theorem exists_nontrivial_projectiveCocycle_witnesses :
    let μ := uniformBoolMeasure; let T := boolNotMeasurableEquiv; let A := hyperbolicBoolCocycle
    let νp := oseledetsUnstableLift T A μ; let νm := oseledetsStableLift T A μ
    let νmid : Measure (Bool × ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
      (2 : ℝ≥0∞)⁻¹ • νp + (2 : ℝ≥0∞)⁻¹ • νm
    Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ νp ≠ νm ∧
      Ergodic (projCocycleStep T A) νp ∧ Ergodic (projCocycleStep T A) νm ∧
      IsProbabilityMeasure νmid ∧ νmid.map Prod.fst = μ ∧
      MeasurePreserving (projCocycleStep T A) νmid νmid ∧ ¬ Ergodic (projCocycleStep T A) νmid ∧
      νmid = μ.bind (fun b ↦
        ENNReal.ofReal ((1 : ℝ) / 2) • Measure.dirac (b, oseledetsUnstableDir T A b) +
        ENNReal.ofReal (1 - (1 : ℝ) / 2) • Measure.dirac (b, oseledetsStableDir T A b)) := by
  intro μ T A νp νm νmid
  have hA : StronglyMeasurable (fun b : Bool ↦ (A b : E2 →L[ℝ] E2)) := .of_discrete
  have hgap : ∀ᵐ b ∂μ, chiBot T A μ b < chiTop T A μ b := .of_forall fun b ↦ by
    rw [chiBot_hyperbolicBoolCocycle b, chiTop_hyperbolicBoolCocycle b]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hergp := ergodic_projCocycleStep_oseledetsUnstableLift hA .of_finite .of_finite hgap
    ergodic_boolNotMeasurableEquiv
  have hergm := ergodic_projCocycleStep_oseledetsStableLift hA .of_finite .of_finite hgap
    ergodic_boolNotMeasurableEquiv
  have : IsProbabilityMeasure νp := isProbabilityMeasure_oseledetsUnstableLift hA
  have : IsProbabilityMeasure νm := isProbabilityMeasure_oseledetsStableLift hA T.measurable
  have hfst_mid : νmid.map Prod.fst = μ := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, map_fst_oseledetsUnstableLift hA,
      map_fst_oseledetsStableLift hA T.measurable, ← add_smul, ENNReal.inv_two_add_inv_two,
      one_smul]
  have hsecP : Measurable (fun b : Bool ↦ (b, oseledetsUnstableDir T A b)) := .of_discrete
  have hsecM : Measurable (fun b : Bool ↦ (b, oseledetsStableDir T A b)) := .of_discrete
  refine ⟨inferInstance, inferInstance, oseledetsUnstableLift_ne_oseledetsStableLift hA .of_finite
      .of_finite hgap (IsProbabilityMeasure.ne_zero μ) measurePreserving_boolNotMeasurableEquiv,
    hergp, hergm, ⟨by simp [νmid, ENNReal.inv_two_add_inv_two]⟩, hfst_mid,
    ⟨measurable_projCocycleStep T.measurable hA, by
      have hs := measurable_projCocycleStep T.measurable hA
      rw [Measure.map_add _ _ hs, Measure.map_smul _ hs.aemeasurable,
        Measure.map_smul _ hs.aemeasurable, hergp.toMeasurePreserving.map_eq,
        hergm.toMeasurePreserving.map_eq]⟩, fun herg ↦ ?_, ?_⟩
  · let Gp : Set (Bool × ℙ ℝ E2) := {p | p.2 = oseledetsUnstableDir T A p.1}
    have hGp : MeasurableSet Gp := measurableSet_eq_fun measurable_snd
      ((measurable_oseledetsUnstableDir T hA).comp measurable_fst)
    have hνp_Gp : νp Gp = 1 := by
      rw [show νp = μ.map (fun b ↦ (b, oseledetsUnstableDir T A b)) from rfl,
        Measure.map_apply hsecP hGp,
        show (fun b ↦ (b, oseledetsUnstableDir T A b)) ⁻¹' Gp = Set.univ from by ext; simp [Gp],
        measure_univ]
    have hνm_Gp : νm Gp = 0 := by
      rw [show νm = μ.map (fun b ↦ (b, oseledetsStableDir T A b)) from rfl,
        Measure.map_apply hsecM hGp, show (fun b ↦ (b, oseledetsStableDir T A b)) ⁻¹' Gp =
          {b | oseledetsStableDir T A b = oseledetsUnstableDir T A b} from by ext; simp [Gp]]
      simpa only [not_not] using ae_iff.mp (.of_forall fun b ↦
        (isCompl_oseledets_hyperbolicBoolCocycle b).1)
    rcases (ergodic_projCocycleStep_lift_iff hA .of_finite .of_finite hgap
      ergodic_boolNotMeasurableEquiv νmid).mp ⟨hfst_mid, herg⟩ with h | h <;>
    · have h' := congrArg (fun m : Measure (Bool × ℙ ℝ E2) ↦ m Gp) h
      dsimp only [νmid, νp, νm] at h' hνp_Gp hνm_Gp
      simp only [add_apply, smul_apply, smul_eq_mul, hνp_Gp, hνm_Gp] at h'; norm_num at h'
  · have hhalf : ENNReal.ofReal ((1 : ℝ) / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    simp_rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hhalf]; ext B hB
    rw [Measure.bind_apply hB Measurable.of_discrete.aemeasurable]
    simp only [νmid, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    rw [lintegral_add_left .of_discrete, lintegral_const_mul _ .of_discrete,
      lintegral_const_mul _ .of_discrete,
      show (fun a : Bool ↦ B.indicator 1 (a, oseledetsUnstableDir T A a)) =
        ((fun b : Bool ↦ (b, oseledetsUnstableDir T A b)) ⁻¹' B).indicator 1 from rfl,
      show (fun a : Bool ↦ B.indicator 1 (a, oseledetsStableDir T A a)) =
        ((fun b : Bool ↦ (b, oseledetsStableDir T A b)) ⁻¹' B).indicator 1 from rfl,
      lintegral_indicator_one (hsecP hB), lintegral_indicator_one (hsecM hB),
      ← Measure.map_apply hsecP hB, ← Measure.map_apply hsecM hB]; rfl

/-- **Negative sharpness witness (zero Lyapunov gap).** For the identity cocycle over
`(Bool, uniformBoolMeasure, boolNotMeasurableEquiv)`, there are at least three distinct ergodic
lifts. -/
theorem exists_three_ergodic_lifts_refl_bool :
    let μ := uniformBoolMeasure; let T := boolNotMeasurableEquiv
    let A : Bool → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ ν₁ ν₂ ν₃ : Measure (Bool × ℙ ℝ (EuclideanSpace ℝ (Fin 2))),
      ν₁ ≠ ν₂ ∧ ν₁ ≠ ν₃ ∧ ν₂ ≠ ν₃ ∧ ν₁.map Prod.fst = μ ∧ Ergodic (projCocycleStep T A) ν₁ ∧
      ν₂.map Prod.fst = μ ∧ Ergodic (projCocycleStep T A) ν₂ ∧
      ν₃.map Prod.fst = μ ∧ Ergodic (projCocycleStep T A) ν₃ := by
  intro μ T A
  let mkU (a b : ℝ) (h : (WithLp.toLp 2 ![a, b] : E2) ≠ 0) :=
    Projectivization.mk ℝ (WithLp.toLp 2 ![a, b]) h
  let u₁ := mkU 1 0 fun h ↦ by simpa using congrArg (fun x : E2 ↦ x 0) h
  let u₂ := mkU 0 1 fun h ↦ by simpa using congrArg (fun x : E2 ↦ x 1) h
  let u₃ := mkU 1 1 fun h ↦ by simpa using congrArg (fun x : E2 ↦ x 0) h
  have hmk_ne : ∀ {x y : E2} {hx : x ≠ 0} {hy : y ≠ 0},
      x 0 * y 1 ≠ x 1 * y 0 → Projectivization.mk ℝ x hx ≠ Projectivization.mk ℝ y hy :=
    fun {x y _ _} hdet heq ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp heq
      have h0 := congrArg (fun z : E2 ↦ z 0) hc; have h1 := congrArg (fun z : E2 ↦ z 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
      exact hdet (by linear_combination -y 1 * h0 + y 0 * h1)
  have hcl (u : ℙ ℝ E2) : (μ.map (fun b : Bool ↦ (b, u))).map Prod.fst = μ ∧
      Ergodic (projCocycleStep T A) (μ.map (fun b : Bool ↦ (b, u))) :=
    ⟨map_fst_sectionLift measurable_const,
      ergodic_sectionLift ergodic_boolNotMeasurableEquiv stronglyMeasurable_const measurable_const
        (.of_forall fun _ ↦ by induction u using Projectivization.ind with | h _ _ => rfl)⟩
  have hne {u v : ℙ ℝ E2} (huv : u ≠ v) :
      μ.map (fun b : Bool ↦ (b, u)) ≠ μ.map (fun b : Bool ↦ (b, v)) := fun heq ↦ by
    have h := congrArg (fun m : Measure (Bool × ℙ ℝ E2) ↦ m (Prod.snd ⁻¹' {u})) heq
    have hs : MeasurableSet (Prod.snd ⁻¹' ({u} : Set (ℙ ℝ E2)) : Set (Bool × ℙ ℝ E2)) :=
      measurable_snd (measurableSet_singleton u)
    rw [Measure.map_apply (f := fun b : Bool ↦ (b, u)) .of_discrete hs,
      Measure.map_apply (f := fun b : Bool ↦ (b, v)) .of_discrete hs,
      show (fun b : Bool ↦ (b, u)) ⁻¹' (Prod.snd ⁻¹' {u}) = Set.univ from by ext; simp,
      show (fun b : Bool ↦ (b, v)) ⁻¹' (Prod.snd ⁻¹' {u}) = ∅ from by ext; simp [huv.symm],
      measure_univ, measure_empty] at h; exact one_ne_zero h
  exact ⟨_, _, _, hne (hmk_ne (by norm_num) : u₁ ≠ u₂), hne (hmk_ne (by norm_num) : u₁ ≠ u₃),
    hne (hmk_ne (by norm_num) : u₂ ≠ u₃), (hcl u₁).1, (hcl u₁).2, (hcl u₂).1, (hcl u₂).2,
    (hcl u₃).1, (hcl u₃).2⟩
end Witnesses
end MeasureTheory
