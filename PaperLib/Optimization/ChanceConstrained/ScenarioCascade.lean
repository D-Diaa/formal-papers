module

public import PaperLib.Optimization.ChanceConstrained.PerturbedRiskLevel
public import PaperLib.Optimization.ChanceConstrained.ScenarioBetaBound
public import PaperLib.Optimization.ChanceConstrained.ScenarioSubproblem
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Optimization.ChanceConstrained.ScenarioApproach
import PaperLib.Optimization.ChanceConstrained.ScenarioBetaMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Iterative Support-Discarding Cascade in Scenario Optimization

Reusable theory for **iterative support-discarding cascades** in fully-supported non-degenerate
scenario optimization (Romao, Papachristodoulou, and Margellos, *On the exact feasibility of
convex scenario programs with discarded constraints*, IEEE Trans. Autom. Control 68(4), 1986–2001,
2023):

1. **Subproblem support constraints and iterative cascade**: `supportConstraintsOn`,
   `cascadeKeptFrom`, `cascadeKept`, `cascadeSupportFrom`, `cascadeSupport`, `cascadeSolutionFrom`,
   `cascadeSolution`, `cascadeDiscarded`, `cascadeTotalSupport`, `cascadeCombinedViolationEvent`,
   `cascadeCombinedViolationProb`, and `IsScenarioFullySupported`.
2. **Deterministic cascade factorization**: `cascadeTotalSupport_eq_iff` and stage-wise support,
   solution, and violation-probability invariance.
3. **Moment-uniqueness Beta identity and Beta density bridge**:
   `measureReal_Icc_eq_pow_of_binom_moments`, `eq_withDensity_pow_of_binom_moments`,
   `binom_integral_Icc_eq_one_sub_scenarioTailBound_of_binom_moments`, and
   `betaPDFReal_nat_eq_scenarioBetaDensity`.
4. **Exact finite-sample Beta law and violation guarantees**:
   `aemeasurable_cascadeSolution_of_measurable_scenarioSolution`,
   `measurable_cascadeSolution_of_measurable_scenarioSolution`,
   `prob_cascadeCombinedViolationProb_le_eq`, `prob_cascadeViolationProb_le_ge`,
   `prob_cascadeViolationProb_le_eq_of_nested`, `map_cascadeCombinedViolationProb_eq_beta`, and
   `map_cascadeViolationProb_eq_beta_of_nested`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### 1. Subproblem support constraints and iterative support-discarding cascade -/

section CascadeDefs
variable {X Ξ : Type*} [Nonempty X]

private lemma orderIsoOfFin_val_injective {m : ℕ} (I : Finset (Fin m)) :
    Function.Injective (fun j : Fin I.card ↦ (I.orderIsoOfFin rfl j : Fin m)) :=
  Subtype.val_injective.comp (I.orderIsoOfFin rfl).injective

section ExplicitParams
variable (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)

/-- Support constraints of sample `D : Fin m → Ξ` restricted to subproblem index set `I`:
indices `i ∈ I` whose removal invalidates `scenarioSolution Xset J g D I` as unique minimizer on
`I.erase i`. -/
noncomputable def supportConstraintsOn {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    Finset (Fin m) :=
  @Finset.filter (Fin m)
    (fun i ↦ ¬ IsScenarioUniqueMinimizer Xset J g D (I.erase i) (scenarioSolution Xset J g D I))
    (fun _ ↦ Classical.propDecidable _) I
theorem supportConstraintsOn_def {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    supportConstraintsOn Xset J g D I = @Finset.filter (Fin m)
      (fun i ↦ ¬ IsScenarioUniqueMinimizer Xset J g D (I.erase i) (scenarioSolution Xset J g D I))
      (fun _ ↦ Classical.propDecidable _) I := by rfl
theorem supportConstraintsOn_subset {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    supportConstraintsOn Xset J g D I ⊆ I :=
  @Finset.filter_subset _ _ (fun _ ↦ Classical.propDecidable _) I
@[simp, grind =] theorem supportConstraintsOn_univ {m : ℕ} (D : Fin m → Ξ) :
    supportConstraintsOn Xset J g D Finset.univ = supportConstraints Xset J g D := by
  ext i; simp [supportConstraintsOn_def]
theorem supportConstraintsOn_comp_eq {k m : ℕ} (D : Fin m → Ξ) {e : Fin k → Fin m}
    (he : Function.Injective e) (I : Finset (Fin k)) :
    supportConstraintsOn Xset J g D (I.image e) =
      (supportConstraintsOn Xset J g (D ∘ e) I).image e := by
  ext x; simp only [supportConstraintsOn_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨j, hj, rfl⟩, hnot⟩; refine ⟨j, ⟨hj, ?_⟩, rfl⟩
    rwa [scenarioSolution_comp_eq, isScenarioUniqueMinimizer_comp_iff, Finset.image_erase he]
  · rintro ⟨j, ⟨hj, hnot⟩, rfl⟩; refine ⟨⟨j, hj, rfl⟩, ?_⟩
    rwa [scenarioSolution_comp_eq, isScenarioUniqueMinimizer_comp_iff,
      Finset.image_erase he] at hnot
theorem supportConstraintsOn_eq_image_subsample {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    supportConstraintsOn Xset J g D I = (supportConstraints Xset J g (subsample D I)).image
      (fun j : Fin I.card ↦ (I.orderIsoOfFin rfl j : Fin m)) := by
  have h := supportConstraintsOn_comp_eq Xset J g D (orderIsoOfFin_val_injective I) Finset.univ
  rwa [image_univ_orderIsoOfFin, supportConstraintsOn_univ] at h
theorem card_supportConstraintsOn_eq_subsample {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    (supportConstraintsOn Xset J g D I).card =
      (supportConstraints Xset J g (subsample D I)).card := by
  rw [supportConstraintsOn_eq_image_subsample,
    Finset.card_image_of_injective _ (orderIsoOfFin_val_injective I)]

/-- Remaining constraint indices after `t` rounds of support removal starting from `I`. -/
noncomputable def cascadeKeptFrom {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => I
  | t + 1 => let K := cascadeKeptFrom D I t; K \ supportConstraintsOn Xset J g D K
@[simp, grind =] theorem cascadeKeptFrom_zero {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    cascadeKeptFrom Xset J g D I 0 = I := by rfl
@[simp, grind =] theorem cascadeKeptFrom_succ {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m))
    (t : ℕ) : cascadeKeptFrom Xset J g D I (t + 1) = cascadeKeptFrom Xset J g D I t \
      supportConstraintsOn Xset J g D (cascadeKeptFrom Xset J g D I t) := by rfl
theorem cascadeKeptFrom_antitone {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    Antitone (cascadeKeptFrom Xset J g D I) := antitone_nat_of_succ_le fun _ ↦ Finset.sdiff_subset
theorem cascadeKeptFrom_subset {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeKeptFrom Xset J g D I t ⊆ I := cascadeKeptFrom_antitone Xset J g D I (Nat.zero_le t)
theorem cascadeKeptFrom_comp_eq {k m : ℕ} (D : Fin m → Ξ) {e : Fin k → Fin m}
    (he : Function.Injective e) (I : Finset (Fin k)) (t : ℕ) :
    cascadeKeptFrom Xset J g D (I.image e) t = (cascadeKeptFrom Xset J g (D ∘ e) I t).image e := by
  induction t with
  | zero => simp
  | succ t ih => rw [cascadeKeptFrom_succ, ih, supportConstraintsOn_comp_eq Xset J g D he,
      ← Finset.image_sdiff _ _ he, cascadeKeptFrom_succ]

/-- Remaining constraint indices after `q` cascade removals starting from the full sample. -/
noncomputable def cascadeKept {m : ℕ} (D : Fin m → Ξ) (q : ℕ) : Finset (Fin m) :=
  cascadeKeptFrom Xset J g D Finset.univ q
theorem cascadeKept_def {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeKept Xset J g D q = cascadeKeptFrom Xset J g D Finset.univ q := by rfl
@[simp, grind =] theorem cascadeKept_zero {m : ℕ} (D : Fin m → Ξ) :
    cascadeKept Xset J g D 0 = Finset.univ := by rfl
theorem cascadeKept_succ {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeKept Xset J g D (q + 1) =
      cascadeKept Xset J g D q \ supportConstraintsOn Xset J g D (cascadeKept Xset J g D q) := by
  rfl
theorem cascadeKept_antitone {m : ℕ} (D : Fin m → Ξ) : Antitone (cascadeKept Xset J g D) :=
  cascadeKeptFrom_antitone Xset J g D Finset.univ
theorem cascadeKeptFrom_eq_image_subsample {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeKeptFrom Xset J g D I t = (cascadeKept Xset J g (subsample D I) t).image
      (fun j : Fin I.card ↦ (I.orderIsoOfFin rfl j : Fin m)) := by
  have h := cascadeKeptFrom_comp_eq Xset J g D (orderIsoOfFin_val_injective I) Finset.univ t
  rwa [image_univ_orderIsoOfFin] at h

/-- Stage-`t` support constraints in the cascade starting from `I`. -/
noncomputable def cascadeSupportFrom {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    Finset (Fin m) := supportConstraintsOn Xset J g D (cascadeKeptFrom Xset J g D I t)
theorem cascadeSupportFrom_def {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeSupportFrom Xset J g D I t =
      supportConstraintsOn Xset J g D (cascadeKeptFrom Xset J g D I t) := by rfl
theorem cascadeSupportFrom_subset_kept {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeSupportFrom Xset J g D I t ⊆ cascadeKeptFrom Xset J g D I t :=
  supportConstraintsOn_subset Xset J g D _
theorem cascadeSupportFrom_subset {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeSupportFrom Xset J g D I t ⊆ I :=
  (cascadeSupportFrom_subset_kept Xset J g D I t).trans (cascadeKeptFrom_subset Xset J g D I t)
theorem cascadeSupportFrom_comp_eq {k m : ℕ} (D : Fin m → Ξ) {e : Fin k → Fin m}
    (he : Function.Injective e) (I : Finset (Fin k)) (t : ℕ) :
    cascadeSupportFrom Xset J g D (I.image e) t =
      (cascadeSupportFrom Xset J g (D ∘ e) I t).image e := by
  simp only [cascadeSupportFrom_def, cascadeKeptFrom_comp_eq Xset J g D he,
    supportConstraintsOn_comp_eq Xset J g D he]
theorem disjoint_cascadeSupportFrom {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) {s t : ℕ}
    (hst : s ≠ t) :
    Disjoint (cascadeSupportFrom Xset J g D I s) (cascadeSupportFrom Xset J g D I t) := by
  wlog hlt : s < t generalizing s t
  · exact (this hst.symm (lt_of_le_of_ne (not_lt.mp hlt) hst.symm)).symm
  rw [Finset.disjoint_left]; intro i his hit
  have hkept := cascadeKeptFrom_antitone Xset J g D I (Nat.succ_le_of_lt hlt)
    (cascadeSupportFrom_subset_kept Xset J g D I t hit)
  rw [cascadeKeptFrom_succ, Finset.mem_sdiff] at hkept; exact hkept.2 his

/-- Stage-`t` support constraints in the full-sample cascade. -/
noncomputable def cascadeSupport {m : ℕ} (D : Fin m → Ξ) (t : ℕ) : Finset (Fin m) :=
  cascadeSupportFrom Xset J g D Finset.univ t
theorem cascadeSupport_def {m : ℕ} (D : Fin m → Ξ) (t : ℕ) :
    cascadeSupport Xset J g D t = cascadeSupportFrom Xset J g D Finset.univ t := by rfl
theorem cascadeSupport_subset_kept {m : ℕ} (D : Fin m → Ξ) (t : ℕ) :
    cascadeSupport Xset J g D t ⊆ cascadeKept Xset J g D t :=
  cascadeSupportFrom_subset_kept Xset J g D Finset.univ t
theorem disjoint_cascadeSupport {m : ℕ} (D : Fin m → Ξ) {s t : ℕ} (hst : s ≠ t) :
    Disjoint (cascadeSupport Xset J g D s) (cascadeSupport Xset J g D t) :=
  disjoint_cascadeSupportFrom Xset J g D Finset.univ hst
theorem cascadeSupportFrom_eq_image_subsample {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m))
    (t : ℕ) : cascadeSupportFrom Xset J g D I t = (cascadeSupport Xset J g (subsample D I) t).image
      (fun j : Fin I.card ↦ (I.orderIsoOfFin rfl j : Fin m)) := by
  have h := cascadeSupportFrom_comp_eq Xset J g D (orderIsoOfFin_val_injective I) Finset.univ t
  rwa [image_univ_orderIsoOfFin] at h

/-- Stage-`t` scenario solution in the cascade starting from `I`. -/
noncomputable def cascadeSolutionFrom {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) : X :=
  scenarioSolution Xset J g D (cascadeKeptFrom Xset J g D I t)
theorem cascadeSolutionFrom_def {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeSolutionFrom Xset J g D I t =
      scenarioSolution Xset J g D (cascadeKeptFrom Xset J g D I t) := by rfl
theorem cascadeSolutionFrom_comp_eq {k m : ℕ} (D : Fin m → Ξ) {e : Fin k → Fin m}
    (he : Function.Injective e) (I : Finset (Fin k)) (t : ℕ) :
    cascadeSolutionFrom Xset J g D (I.image e) t = cascadeSolutionFrom Xset J g (D ∘ e) I t := by
  simp only [cascadeSolutionFrom_def, cascadeKeptFrom_comp_eq Xset J g D he,
    scenarioSolution_comp_eq]

/-- Stage-`t` scenario solution in the full-sample cascade. -/
noncomputable def cascadeSolution {m : ℕ} (D : Fin m → Ξ) (t : ℕ) : X :=
  cascadeSolutionFrom Xset J g D Finset.univ t
theorem cascadeSolution_def {m : ℕ} (D : Fin m → Ξ) (t : ℕ) :
    cascadeSolution Xset J g D t = cascadeSolutionFrom Xset J g D Finset.univ t := by rfl
@[simp, grind =] theorem cascadeSolution_zero {m : ℕ} (D : Fin m → Ξ) :
    cascadeSolution Xset J g D 0 = scenarioSolution Xset J g D Finset.univ := by rfl
theorem cascadeSolutionFrom_eq_subsample {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeSolutionFrom Xset J g D I t = cascadeSolution Xset J g (subsample D I) t := by
  have h := cascadeSolutionFrom_comp_eq Xset J g D (orderIsoOfFin_val_injective I) Finset.univ t
  rwa [image_univ_orderIsoOfFin] at h

/-- Constraints discarded prior to stage `q` of the full-sample cascade. -/
noncomputable def cascadeDiscarded {m : ℕ} (D : Fin m → Ξ) (q : ℕ) : Finset (Fin m) :=
  Finset.univ \ cascadeKept Xset J g D q
theorem cascadeDiscarded_def {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeDiscarded Xset J g D q = Finset.univ \ cascadeKept Xset J g D q := by rfl
@[simp, grind =] theorem cascadeDiscarded_zero {m : ℕ} (D : Fin m → Ξ) :
    cascadeDiscarded Xset J g D 0 = ∅ := by simp [cascadeDiscarded_def]

private lemma sdiff_cascadeKeptFrom_eq_biUnion {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m))
    (q : ℕ) : I \ cascadeKeptFrom Xset J g D I q =
      (Finset.range q).biUnion (cascadeSupportFrom Xset J g D I) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih, cascadeKeptFrom_succ,
      ← cascadeSupportFrom_def]
    ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
    have hK := cascadeKeptFrom_subset Xset J g D I q
    have hS := cascadeSupportFrom_subset_kept Xset J g D I q
    exact ⟨fun ⟨hI, hn⟩ ↦ if h : i ∈ cascadeKeptFrom Xset J g D I q
        then Or.inl (by_contra fun h2 ↦ hn ⟨h, h2⟩) else Or.inr ⟨hI, h⟩,
      fun h ↦ h.elim (fun h2 ↦ ⟨hK (hS h2), fun h3 ↦ h3.2 h2⟩)
        (fun ⟨hI, h2⟩ ↦ ⟨hI, fun h3 ↦ h2 h3.1⟩)⟩

theorem cascadeDiscarded_eq_biUnion {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeDiscarded Xset J g D q = (Finset.range q).biUnion (cascadeSupport Xset J g D) :=
  sdiff_cascadeKeptFrom_eq_biUnion Xset J g D Finset.univ q

/-- Combined discarded and active support constraints through stage `q` (stages `0, ..., q`). -/
noncomputable def cascadeTotalSupport {m : ℕ} (D : Fin m → Ξ) (q : ℕ) : Finset (Fin m) :=
  Finset.univ \ cascadeKept Xset J g D (q + 1)
theorem cascadeTotalSupport_def {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeTotalSupport Xset J g D q = Finset.univ \ cascadeKept Xset J g D (q + 1) := by rfl
theorem cascadeTotalSupport_eq_biUnion {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeTotalSupport Xset J g D q = (Finset.range (q + 1)).biUnion (cascadeSupport Xset J g D) :=
  sdiff_cascadeKeptFrom_eq_biUnion Xset J g D Finset.univ (q + 1)
theorem cascadeTotalSupport_eq_union {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeTotalSupport Xset J g D q =
      cascadeDiscarded Xset J g D q ∪ cascadeSupport Xset J g D q := by
  rw [cascadeTotalSupport_eq_biUnion, Finset.range_add_one, Finset.biUnion_insert,
    ← cascadeDiscarded_eq_biUnion, Finset.union_comm]

/-- Combined violation event across all cascade stages `0, ..., q`. -/
noncomputable def cascadeCombinedViolationEvent {m : ℕ} (D : Fin m → Ξ) (q : ℕ) : Set Ξ :=
  ⋃ t : Fin (q + 1), violationEvent g (cascadeSolution Xset J g D t)
theorem cascadeCombinedViolationEvent_def {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeCombinedViolationEvent Xset J g D q =
      ⋃ t : Fin (q + 1), violationEvent g (cascadeSolution Xset J g D t) := by rfl
theorem compl_cascadeCombinedViolationEvent {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    (cascadeCombinedViolationEvent Xset J g D q)ᶜ =
      {δ | ∀ t : Fin (q + 1), g (cascadeSolution Xset J g D t) δ ≤ 0} := by
  ext δ; simp [cascadeCombinedViolationEvent_def]
theorem measurableSet_cascadeCombinedViolationEvent [MeasurableSpace X] [MeasurableSpace Ξ]
    (hm_joint : Measurable (Function.uncurry g)) {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    MeasurableSet (cascadeCombinedViolationEvent Xset J g D q) :=
  MeasurableSet.iUnion fun _ ↦
    measurableSet_violationEvent g _ (hm_joint.comp (measurable_const.prodMk measurable_id))
theorem violationEvent_cascadeSolution_subset_combined {m : ℕ} (D : Fin m → Ξ) (q : ℕ)
    (t : Fin (q + 1)) : violationEvent g (cascadeSolution Xset J g D t) ⊆
      cascadeCombinedViolationEvent Xset J g D q :=
  subset_iUnion (fun s : Fin (q + 1) ↦ violationEvent g (cascadeSolution Xset J g D s)) t

/-- Full-support condition at dimension `d`: for every `m ≥ d`, `P^m`-a.e. sample `D : Fin m → Ξ`
has exactly `d` support constraints. -/
def IsScenarioFullySupported [MeasurableSpace Ξ] (P : Measure Ξ) (d : ℕ) : Prop :=
  ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P), (supportConstraints Xset J g D).card = d
theorem isScenarioFullySupported_def [MeasurableSpace Ξ] (P : Measure Ξ) (d : ℕ) :
    IsScenarioFullySupported Xset J g P d ↔
      ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P),
        (supportConstraints Xset J g D).card = d := by rfl

end ExplicitParams

section CombinedProb

variable [MeasurableSpace Ξ] (P : Measure Ξ) (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)

/-- Real-valued probability of the combined cascade violation event through stage `q`. -/
noncomputable def cascadeCombinedViolationProb {m : ℕ} (D : Fin m → Ξ) (q : ℕ) : ℝ :=
  P.real (cascadeCombinedViolationEvent Xset J g D q)
theorem cascadeCombinedViolationProb_def {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    cascadeCombinedViolationProb P Xset J g D q =
      P.real (cascadeCombinedViolationEvent Xset J g D q) := by rfl
theorem violationProb_cascadeSolution_le_combined [IsFiniteMeasure P] {m : ℕ} (D : Fin m → Ξ)
    (q : ℕ) (t : Fin (q + 1)) :
    violationProb P g (cascadeSolution Xset J g D t) ≤
      cascadeCombinedViolationProb P Xset J g D q :=
  measureReal_mono (violationEvent_cascadeSolution_subset_combined Xset J g D q t)
    (measure_ne_top P _)
theorem cascadeCombinedViolationProb_nonneg {m : ℕ} (D : Fin m → Ξ) (q : ℕ) :
    0 ≤ cascadeCombinedViolationProb P Xset J g D q := measureReal_nonneg
theorem cascadeCombinedViolationProb_le_one [IsProbabilityMeasure P] {m : ℕ} (D : Fin m → Ξ)
    (q : ℕ) : cascadeCombinedViolationProb P Xset J g D q ≤ 1 :=
  (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
theorem cascadeCombinedViolationProb_eq_violationProb_of_nested {m : ℕ} (D : Fin m → Ξ) (q : ℕ)
    (hnested : ∀ t : Fin (q + 1),
      violationEvent g (cascadeSolution Xset J g D t) ⊆
        violationEvent g (cascadeSolution Xset J g D q)) :
    cascadeCombinedViolationProb P Xset J g D q =
      violationProb P g (cascadeSolution Xset J g D q) := by
  rw [cascadeCombinedViolationProb_def, violationProb_def]; congr 1
  exact Subset.antisymm (iUnion_subset hnested)
    (violationEvent_cascadeSolution_subset_combined Xset J g D q (Fin.last q))
theorem measurable_cascadeCombinedViolationProb [MeasurableSpace X] [IsFiniteMeasure P]
    (hm_joint : Measurable (Function.uncurry g)) {m : ℕ} (q : ℕ)
    (hsol : ∀ t : Fin (q + 1), Measurable fun D : Fin m → Ξ ↦ cascadeSolution Xset J g D t) :
    Measurable fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q := by
  let S : Set ((Fin m → Ξ) × Ξ) :=
    ⋃ t : Fin (q + 1), {p | 0 < g (cascadeSolution Xset J g p.1 t) p.2}
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun t ↦ measurableSet_lt measurable_const
    (hm_joint.comp (((hsol t).comp measurable_fst).prodMk measurable_snd))
  rw [show (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q) =
      fun D ↦ (P (Prod.mk D ⁻¹' S)).toReal by
    ext D; rw [cascadeCombinedViolationProb_def, Measure.real]; congr 2; ext δ
    simp [S, cascadeCombinedViolationEvent_def]]
  exact (measurable_measure_prodMk_left_finite hSm).ennreal_toReal

end CombinedProb

section ImplicitParams

variable {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}

@[simp, grind =] theorem mem_supportConstraintsOn_iff {m : ℕ} {D : Fin m → Ξ} {I : Finset (Fin m)}
    {i : Fin m} : i ∈ supportConstraintsOn Xset J g D I ↔
      i ∈ I ∧ ¬ IsScenarioUniqueMinimizer Xset J g D (I.erase i)
        (scenarioSolution Xset J g D I) := by
  simp [supportConstraintsOn_def]
@[simp, grind =] theorem mem_cascadeCombinedViolationEvent_iff {m : ℕ} {D : Fin m → Ξ} {q : ℕ}
    {δ : Ξ} : δ ∈ cascadeCombinedViolationEvent Xset J g D q ↔
      ∃ t : Fin (q + 1), 0 < g (cascadeSolution Xset J g D t) δ := by
  simp [cascadeCombinedViolationEvent_def]
@[simp, grind =] theorem isScenarioFullySupported_iff [MeasurableSpace Ξ] {P : Measure Ξ} {d : ℕ} :
    IsScenarioFullySupported Xset J g P d ↔
      ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P),
        (supportConstraints Xset J g D).card = d := by rfl
theorem card_cascadeKeptFrom {m d : ℕ} {D : Fin m → Ξ} {I : Finset (Fin m)} {t : ℕ}
    (hcard : ∀ s < t, (cascadeSupportFrom Xset J g D I s).card = d) :
    (cascadeKeptFrom Xset J g D I t).card = I.card - t * d := by
  induction t with
  | zero => simp
  | succ t ih => rw [cascadeKeptFrom_succ, ← cascadeSupportFrom_def,
      Finset.card_sdiff_of_subset (cascadeSupportFrom_subset_kept ..),
      ih (fun s hs ↦ hcard s (Nat.lt_succ_of_lt hs)),
      hcard t (Nat.lt_succ_self t), Nat.sub_sub, Nat.succ_mul]
theorem card_cascadeKept {m d : ℕ} {D : Fin m → Ξ} {t : ℕ}
    (hcard : ∀ s < t, (cascadeSupport Xset J g D s).card = d) :
    (cascadeKept Xset J g D t).card = m - t * d := by
  simpa [cascadeKept_def] using
    (card_cascadeKeptFrom (Xset := Xset) (J := J) (g := g) (D := D) (I := Finset.univ) hcard)
theorem card_cascadeDiscarded {m d : ℕ} {D : Fin m → Ξ} {q : ℕ}
    (hcard : ∀ t < q, (cascadeSupport Xset J g D t).card = d) :
    (cascadeDiscarded Xset J g D q).card = q * d := by
  rw [cascadeDiscarded_eq_biUnion, Finset.card_biUnion
    (fun s _ t _ hst ↦ disjoint_cascadeSupport Xset J g D hst),
    Finset.sum_congr rfl fun t ht ↦ hcard t (Finset.mem_range.mp ht)]; simp
theorem card_cascadeTotalSupport {m d : ℕ} {D : Fin m → Ξ} {q : ℕ}
    (hcard : ∀ t ≤ q, (cascadeSupport Xset J g D t).card = d) :
    (cascadeTotalSupport Xset J g D q).card = (q + 1) * d := by
  rw [cascadeTotalSupport_def, ← cascadeDiscarded_def]
  exact card_cascadeDiscarded fun t ht ↦ hcard t (Nat.lt_succ_iff.mp ht)

end ImplicitParams

end CascadeDefs

/-! ### 2. Deterministic cascade factorization -/

section DeterministicFactorization

variable {X Ξ : Type*} [Nonempty X] {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}

private lemma card_cascadeSupportFrom_eq_of_good {m d q : ℕ} {D : Fin m → Ξ} {K : Finset (Fin m)}
    (hKcard : K.card = (q + 1) * d)
    (hcard : ∀ J' : Finset (Fin m), d ≤ J'.card → (supportConstraintsOn Xset J g D J').card = d) :
    ∀ t ≤ q, (cascadeKeptFrom Xset J g D K t).card = (q + 1 - t) * d ∧
      (cascadeSupportFrom Xset J g D K t).card = d := fun t ht ↦ by
  induction t with
  | zero => exact ⟨by simp [hKcard], hcard _
      (by rw [cascadeKeptFrom_zero, hKcard]; exact Nat.le_mul_of_pos_left d (Nat.succ_pos q))⟩
  | succ t ih =>
    obtain ⟨hK_prev, hS_prev⟩ := ih (Nat.le_of_succ_le ht)
    have hK_cur : (cascadeKeptFrom Xset J g D K (t + 1)).card = (q + 1 - (t + 1)) * d := by
      rw [cascadeKeptFrom_succ, ← cascadeSupportFrom_def,
        Finset.card_sdiff_of_subset (cascadeSupportFrom_subset_kept ..), hK_prev, hS_prev]
      have : (q + 1 - (t + 1)) * d + d = (q + 1 - t) * d := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    exact ⟨hK_cur, hcard _ (by rw [hK_cur]; exact Nat.le_mul_of_pos_left d (by omega))⟩

private lemma cascade_stage_eq_of_totalSupport_eq {m d q : ℕ} {D : Fin m → Ξ} {K : Finset (Fin m)}
    (hKcard : K.card = (q + 1) * d)
    (huniq : ∀ J' : Finset (Fin m), d ≤ J'.card → ∃ x, IsScenarioUniqueMinimizer Xset J g D J' x)
    (hcard : ∀ J' : Finset (Fin m), d ≤ J'.card → (supportConstraintsOn Xset J g D J').card = d)
    (hnd : ∀ J' : Finset (Fin m), d ≤ J'.card →
      IsScenarioUniqueMinimizer Xset J g D (supportConstraintsOn Xset J g D J')
        (scenarioSolution Xset J g D J'))
    (hKeq : cascadeTotalSupport Xset J g D q = K) :
    ∀ t ≤ q, cascadeKeptFrom Xset J g D K t = K ∩ cascadeKept Xset J g D t ∧
      cascadeSupport Xset J g D t = cascadeSupportFrom Xset J g D K t ∧
      cascadeSolution Xset J g D t = cascadeSolutionFrom Xset J g D K t := by
  have hS_sub_K : ∀ t ≤ q, cascadeSupport Xset J g D t ⊆ K := fun t ht ↦ by
    rw [← hKeq, cascadeTotalSupport_eq_biUnion]
    exact Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hstep : ∀ t ≤ q, cascadeKeptFrom Xset J g D K t = K ∩ cascadeKept Xset J g D t →
      cascadeSupport Xset J g D t = cascadeSupportFrom Xset J g D K t ∧
      cascadeSolution Xset J g D t = cascadeSolutionFrom Xset J g D K t := fun t ht hRt ↦ by
    have hKt_ge : d ≤ (cascadeKeptFrom Xset J g D K t).card := by
      rw [(card_cascadeSupportFrom_eq_of_good hKcard hcard t ht).1]
      exact Nat.le_mul_of_pos_left d (by omega)
    have hKt_sub : cascadeKeptFrom Xset J g D K t ⊆ cascadeKept Xset J g D t :=
      hRt ▸ Finset.inter_subset_right
    have hRt_ge : d ≤ (cascadeKept Xset J g D t).card := hKt_ge.trans (Finset.card_le_card hKt_sub)
    have hS_sub_Kt : cascadeSupport Xset J g D t ⊆ cascadeKeptFrom Xset J g D K t :=
      hRt ▸ Finset.subset_inter (hS_sub_K t ht) (cascadeSupport_subset_kept ..)
    have hx_feas := scenarioFeasibleSet_antitone hKt_sub (scenarioSolution_spec (huniq _ hRt_ge)).1
    have hsol_eq : cascadeSolution Xset J g D t = cascadeSolutionFrom Xset J g D K t :=
      (scenarioSolution_eq_of_isScenarioUniqueMinimizer
        ((hnd _ hRt_ge).mono_of_mem hS_sub_Kt hx_feas)).symm
    have hS_sub : cascadeSupport Xset J g D t ⊆ cascadeSupportFrom Xset J g D K t := fun i hi ↦ by
      rw [cascadeSupportFrom_def, mem_supportConstraintsOn_iff]
      refine ⟨hS_sub_Kt hi, fun hmin_er ↦ ?_⟩
      rw [← cascadeSolutionFrom_def, ← hsol_eq] at hmin_er
      exact (mem_supportConstraintsOn_iff.mp hi).2 (hmin_er.mono_of_mem
        (Finset.erase_subset_erase i hKt_sub)
        (scenarioFeasibleSet_antitone (Finset.erase_subset i _)
          (scenarioSolution_spec (huniq _ hRt_ge)).1))
    exact ⟨Finset.eq_of_subset_of_card_le hS_sub (by
      rw [cascadeSupport_def, cascadeSupportFrom_def, cascadeSupportFrom_def, ← cascadeKept_def,
        hcard _ hRt_ge, hcard _ hKt_ge]), hsol_eq⟩
  intro t ht
  induction t with
  | zero => have hR0 : cascadeKeptFrom Xset J g D K 0 = K ∩ cascadeKept Xset J g D 0 := by simp
            exact ⟨hR0, hstep 0 ht hR0⟩
  | succ t ih =>
    obtain ⟨hRt, hSt, _⟩ := ih (Nat.le_of_succ_le ht)
    have hR_cur : cascadeKeptFrom Xset J g D K (t + 1) = K ∩ cascadeKept Xset J g D (t + 1) := by
      rw [cascadeKeptFrom_succ, cascadeKept_succ, cascadeKept_def, ← cascadeSupportFrom_def,
        ← cascadeSupportFrom_def, ← cascadeSupport_def, ← cascadeKept_def, hRt, ← hSt,
        Finset.inter_sdiff_assoc]
    exact ⟨hR_cur, hstep (t + 1) ht hR_cur⟩

/-- **Exact deterministic cascade factorization**: under unique minimizers, full support of size
`d`, and non-degeneracy on every subproblem `J'` with `d ≤ J'.card`, a subset `K : Finset (Fin m)`
of cardinality `(q + 1) * d` equals `cascadeTotalSupport Xset J g D q` iff every remaining
constraint `j ∉ K` is satisfied by all stage solutions computed from `K`. -/
theorem cascadeTotalSupport_eq_iff {m d q : ℕ} {D : Fin m → Ξ} {K : Finset (Fin m)}
    (hKcard : K.card = (q + 1) * d)
    (huniq : ∀ J' : Finset (Fin m), d ≤ J'.card → ∃ x, IsScenarioUniqueMinimizer Xset J g D J' x)
    (hcard : ∀ J' : Finset (Fin m), d ≤ J'.card → (supportConstraintsOn Xset J g D J').card = d)
    (hnd : ∀ J' : Finset (Fin m), d ≤ J'.card →
      IsScenarioUniqueMinimizer Xset J g D (supportConstraintsOn Xset J g D J')
        (scenarioSolution Xset J g D J')) :
    cascadeTotalSupport Xset J g D q = K ↔
      ∀ j ∉ K, ∀ t : Fin (q + 1), g (cascadeSolutionFrom Xset J g D K t) (D j) ≤ 0 := by
  refine ⟨fun hKeq j hjK t ↦ ?_, fun hfeas ↦ ?_⟩
  · have ht : t.1 ≤ q := Nat.lt_succ_iff.mp t.2
    obtain ⟨hRt, _, hsolt⟩ :=
      cascade_stage_eq_of_totalSupport_eq hKcard huniq hcard hnd hKeq t.1 ht
    have hKt_ge : d ≤ (cascadeKeptFrom Xset J g D K t.1).card := by
      rw [(card_cascadeSupportFrom_eq_of_good hKcard hcard t.1 ht).1]
      exact Nat.le_mul_of_pos_left d (by omega)
    rw [← hsolt]
    exact (scenarioSolution_spec (huniq _
        (hKt_ge.trans (Finset.card_le_card (hRt ▸ Finset.inter_subset_right))))).1.2 j
      (cascadeKept_antitone Xset J g D (Nat.le_succ_of_le ht)
        (by_contra fun hn ↦ hjK (hKeq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hn⟩)))
  · have hinv : ∀ t ≤ q + 1, cascadeKept Xset J g D t =
        cascadeKeptFrom Xset J g D K t ∪ (Finset.univ \ K) := fun t ht ↦ by
      induction t with
      | zero => ext i; simp
      | succ t ih =>
        have htq : t ≤ q := Nat.succ_le_succ_iff.mp ht
        have hRt := ih (Nat.le_of_succ_le ht)
        have hKt_ge : d ≤ (cascadeKeptFrom Xset J g D K t).card := by
          rw [(card_cascadeSupportFrom_eq_of_good hKcard hcard t htq).1]
          exact Nat.le_mul_of_pos_left d (by omega)
        have hKt_sub : cascadeKeptFrom Xset J g D K t ⊆ cascadeKept Xset J g D t :=
          hRt ▸ Finset.subset_union_left
        have hRt_ge : d ≤ (cascadeKept Xset J g D t).card :=
          hKt_ge.trans (Finset.card_le_card hKt_sub)
        have hxK_min := scenarioSolution_spec (huniq _ hKt_ge)
        have hxK_feas : cascadeSolutionFrom Xset J g D K t ∈
            scenarioFeasibleSet Xset g D (cascadeKept Xset J g D t) := ⟨hxK_min.1.1, fun j hj ↦ by
          rw [hRt, Finset.mem_union, Finset.mem_sdiff] at hj
          exact hj.elim (hxK_min.1.2 j) fun ⟨_, hjnotK⟩ ↦ hfeas j hjnotK ⟨t, Nat.lt_succ_of_le htq⟩⟩
        have hsol_eq : cascadeSolution Xset J g D t = cascadeSolutionFrom Xset J g D K t :=
          scenarioSolution_eq_of_isScenarioUniqueMinimizer (hxK_min.mono_of_mem hKt_sub hxK_feas)
        have hS_sub : cascadeSupport Xset J g D t ⊆ cascadeSupportFrom Xset J g D K t := by
          intro i hi; by_contra hi_not
          have hfeas_er := scenarioFeasibleSet_antitone (Finset.erase_subset i _) hxK_feas
          have hmin_er : IsScenarioUniqueMinimizer Xset J g D
              ((cascadeKept Xset J g D t).erase i) (cascadeSolutionFrom Xset J g D K t) := by
            by_cases hiK : i ∈ cascadeKeptFrom Xset J g D K t
            · exact (by_contra fun hnot ↦ hi_not (mem_supportConstraintsOn_iff.mpr ⟨hiK, hnot⟩) :
                IsScenarioUniqueMinimizer Xset J g D ((cascadeKeptFrom Xset J g D K t).erase i)
                  (cascadeSolutionFrom Xset J g D K t)).mono_of_mem
                (Finset.erase_subset_erase i hKt_sub) hfeas_er
            · exact hxK_min.mono_of_mem (fun j hj ↦
                Finset.mem_erase.mpr ⟨fun heq ↦ hiK (by rwa [← heq]), hKt_sub hj⟩) hfeas_er
          rw [← hsol_eq] at hmin_er; exact (mem_supportConstraintsOn_iff.mp hi).2 hmin_er
        have hS_eq : cascadeSupport Xset J g D t = cascadeSupportFrom Xset J g D K t :=
          Finset.eq_of_subset_of_card_le hS_sub (by
            rw [cascadeSupport_def, cascadeSupportFrom_def, cascadeSupportFrom_def,
              ← cascadeKept_def, hcard _ hRt_ge, hcard _ hKt_ge])
        rw [cascadeKept_succ, cascadeKept_def, ← cascadeSupportFrom_def, ← cascadeSupport_def,
          ← cascadeKept_def, hRt, hS_eq, Finset.union_sdiff_distrib,
          Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun i hi hiS ↦
            (Finset.mem_sdiff.mp hi).2 (cascadeSupportFrom_subset Xset J g D K t hiS)),
          cascadeKeptFrom_succ, cascadeSupportFrom_def]
    have hEmpty : cascadeKeptFrom Xset J g D K (q + 1) = ∅ := by
      rw [← Finset.card_eq_zero, card_cascadeKeptFrom
        fun s hs ↦ (card_cascadeSupportFrom_eq_of_good hKcard hcard s (Nat.lt_succ_iff.mp hs)).2,
        hKcard, Nat.sub_self]
    have hlast := hinv (q + 1) le_rfl
    rw [hEmpty, Finset.empty_union] at hlast
    rw [cascadeTotalSupport_def, hlast]; ext i; simp

section TotalSupportInvariance

variable {m d q : ℕ} {D : Fin m → Ξ} {K : Finset (Fin m)}
  (hKcard : K.card = (q + 1) * d)
  (huniq : ∀ J' : Finset (Fin m), d ≤ J'.card → ∃ x, IsScenarioUniqueMinimizer Xset J g D J' x)
  (hcard : ∀ J' : Finset (Fin m), d ≤ J'.card → (supportConstraintsOn Xset J g D J').card = d)
  (hnd : ∀ J' : Finset (Fin m), d ≤ J'.card →
    IsScenarioUniqueMinimizer Xset J g D (supportConstraintsOn Xset J g D J')
      (scenarioSolution Xset J g D J'))
  (hKeq : cascadeTotalSupport Xset J g D q = K)
include hKcard huniq hcard hnd hKeq
theorem cascadeSupport_eq_cascadeSupportFrom_of_totalSupport_eq {t : ℕ} (ht : t ≤ q) :
    cascadeSupport Xset J g D t = cascadeSupportFrom Xset J g D K t :=
  (cascade_stage_eq_of_totalSupport_eq hKcard huniq hcard hnd hKeq t ht).2.1
theorem cascadeSolution_eq_cascadeSolutionFrom_of_totalSupport_eq {t : ℕ} (ht : t ≤ q) :
    cascadeSolution Xset J g D t = cascadeSolutionFrom Xset J g D K t :=
  (cascade_stage_eq_of_totalSupport_eq hKcard huniq hcard hnd hKeq t ht).2.2
theorem cascadeCombinedViolationProb_eq_subsample_of_totalSupport_eq [MeasurableSpace Ξ]
    (P : Measure Ξ) : cascadeCombinedViolationProb P Xset J g D q =
      cascadeCombinedViolationProb P Xset J g (subsample D K) q := by
  rw [cascadeCombinedViolationProb_def, cascadeCombinedViolationProb_def]
  congr 1; ext δ; simp only [mem_cascadeCombinedViolationEvent_iff]
  exact exists_congr fun t ↦ by
    rw [cascadeSolution_eq_cascadeSolutionFrom_of_totalSupport_eq hKcard huniq hcard hnd hKeq
      (Nat.lt_succ_iff.mp t.2), cascadeSolutionFrom_eq_subsample]
theorem violationProb_cascadeSolution_eq_subsample_of_totalSupport_eq [MeasurableSpace Ξ]
    (P : Measure Ξ) : violationProb P g (cascadeSolution Xset J g D q) =
      violationProb P g (cascadeSolution Xset J g (subsample D K) q) := by
  rw [cascadeSolution_eq_cascadeSolutionFrom_of_totalSupport_eq hKcard huniq hcard hnd hKeq le_rfl,
    cascadeSolutionFrom_eq_subsample]

end TotalSupportInvariance
end DeterministicFactorization

/-! ### 3. Moment-uniqueness Beta identity and Beta density bridge -/

section MomentUniqueness

private lemma one_sub_scenarioTailBound_self (k : ℕ) (t : ℝ) :
    1 - scenarioTailBound k k t = t ^ k := by
  rw [← sum_binomPMF_eq_one k t, scenarioTailBound_def, Finset.sum_range_succ, binomPMF_def,
    Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]; ring

private lemma fubini_measureReal_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ t in (0 : ℝ)..1, μ.real (Set.Icc 0 t) = ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  let ν₁ := volume.restrict (Set.Ioc (0 : ℝ) 1); let ν₂ := μ.restrict (Set.Icc (0 : ℝ) 1)
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}; let F : ℝ × ℝ → ℝ := S.indicator fun _ ↦ 1
  have hFm : Measurable F :=
    measurable_const.indicator (measurableSet_le measurable_snd measurable_fst)
  have hFint : Integrable F (ν₁.prod ν₂) := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ by dsimp only [F]; by_cases hp : p ∈ S <;> simp [hp])
  have hL : ∫ t, (∫ u, F (t, u) ∂ν₂) ∂ν₁ = ∫ t in Set.Ioc (0 : ℝ) 1, μ.real (Set.Icc 0 t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [show (fun u ↦ F (t, u)) = (Set.Iic t).indicator fun _ ↦ 1 by
            ext u; by_cases h : u ≤ t <;> simp [F, S, h],
        integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply measurableSet_Iic]
      congr 2; ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩
  have hR : ∫ u, (∫ t, F (t, u) ∂ν₁) ∂ν₂ = ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ∂μ :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      rw [show (fun t ↦ F (t, u)) = (Set.Ici u).indicator fun _ ↦ 1 by
            ext t; by_cases h : u ≤ t <;> simp [F, S, h],
        integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply measurableSet_Ici]
      have hvol : volume (Set.Ici u ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (1 - u) :=
        le_antisymm
          ((measure_mono (s := Set.Ici u ∩ Set.Ioc (0 : ℝ) 1) (t := Set.Icc u 1)
            fun _ hx ↦ ⟨hx.1, hx.2.2⟩).trans_eq Real.volume_Icc)
          (Real.volume_Ioc.symm.trans_le
            (measure_mono (s := Set.Ioc u 1) (t := Set.Ici u ∩ Set.Ioc (0 : ℝ) 1)
              fun _ hx ↦ ⟨hx.1.le, hu.1.trans_lt hx.1, hx.2⟩))
      rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
  rw [← hL, ← hR, (MeasureTheory.integral_prod F hFint).symm,
    MeasureTheory.integral_prod_symm F hFint]

/-- **Moment-uniqueness CDF identity**: if a finite Borel measure `μ` on `[0, 1]` satisfies
`m.choose k * ∫ u in [0, 1], (1 - u)^(m - k) dμ = 1` for every `m ≥ k` (`k ≥ 1`), then
`μ.real [0, t] = t ^ k` for all `t ∈ [0, 1]`. -/
theorem measureReal_Icc_eq_pow_of_binom_moments {k : ℕ} (hk : 1 ≤ k) {μ : Measure ℝ}
    [IsFiniteMeasure μ]
    (hmom : ∀ m ≥ k, (m.choose k : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k) ∂μ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real (Set.Icc (0 : ℝ) t) = t ^ k := by
  classical
  let μ_vec : Fin (k + 1) → Measure ℝ := fun i ↦ if i = Fin.last k then μ else 0
  have hfin : ∀ i, IsFiniteMeasure (μ_vec i) := fun i ↦ by
    dsimp [μ_vec]; split_ifs <;> infer_instance
  have hmom_vec : ∀ m ≥ k, (∑ i : Fin (k + 1), (m.choose i.1 : ℝ) *
      ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - i.1) ∂(μ_vec i)) = 1 := fun m hm ↦ by
    rw [Finset.sum_eq_single (Fin.last k)]
    · simpa [μ_vec] using hmom m hm
    · intro i _ hi; simp [μ_vec, hi]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hlow : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ^ k ≤ μ.real (Set.Icc (0 : ℝ) s) := fun s hs ↦ by
    have htb := scenario_measure_tail_bound (d := k) (N := k) le_rfl hfin hmom_vec hs
    rw [one_sub_scenarioTailBound_self, Finset.sum_eq_single (Fin.last k)] at htb
    · simpa [μ_vec, measureReal_restrict_apply_univ] using htb
    · intro i _ hi; simp [μ_vec, hi]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  by_cases ht1 : t = 1
  · subst ht1; simpa [measureReal_restrict_apply_univ] using hmom k le_rfl
  have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hfub : ∫ s in (0 : ℝ)..1, μ.real (Set.Icc 0 s) = 1 / ((k : ℝ) + 1) := by
    rw [fubini_measureReal_Icc]
    have hm1 := hmom (k + 1) (Nat.le_succ k)
    rw [show ((k + 1).choose k : ℝ) = (k : ℝ) + 1 by simp [Nat.choose_succ_self_right],
      Nat.add_sub_cancel_left] at hm1; simp only [pow_one] at hm1
    rw [eq_div_iff (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne', mul_comm, hm1]
  have hg_mono : Monotone fun s : ℝ ↦ μ.real (Set.Icc 0 s) :=
    fun _ _ hab ↦ measureReal_mono (Set.Icc_subset_Icc_right hab) (measure_ne_top μ _)
  have hg_int1 : IntegrableOn (fun s : ℝ ↦ μ.real (Set.Icc 0 s)) (Set.Ioc (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hg_mono.measurable.aestronglyMeasurable
      (μ.real Set.univ) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _) (measure_ne_top μ _))
  have hg_int2 : IntegrableOn (fun s : ℝ ↦ s ^ k) (Set.Ioc (0 : ℝ) 1) volume :=
    (continuous_pow k).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), μ.real (Set.Icc 0 s) - s ^ k = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact sub_nonneg.mpr (hlow s (Set.Ioc_subset_Icc_self hs))) (hg_int1.sub hg_int2)).mp (by
        change ∫ s in Set.Ioc (0 : ℝ) 1, (μ.real (Set.Icc 0 s) - s ^ k) = 0
        rw [integral_sub hg_int1 hg_int2, ← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_of_le zero_le_one, hfub, integral_pow,
          zero_pow (by omega : k + 1 ≠ 0), one_pow, sub_zero, sub_self])
  have hex : ∀ n : ℕ, ∃ s ∈ Set.Ioo t (t + (1 - t) / ((n : ℝ) + 2)),
      μ.real (Set.Icc (0 : ℝ) s) = s ^ k := fun n ↦ by
    have hsub : Set.Ioo t (t + (1 - t) / ((n : ℝ) + 2)) ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs ↦ by
      have hle : (1 - t) / ((n : ℝ) + 2) ≤ 1 - t :=
        div_le_self (sub_pos.mpr ht_lt).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨ht.1.trans_lt hs.1, by linarith [hs.2]⟩
    have hpos : 0 < volume (Set.Ioo t (t + (1 - t) / ((n : ℝ) + 2))) := by
      rw [Real.volume_Ioo]; refine ENNReal.ofReal_pos.mpr ?_
      rw [add_sub_cancel_left]; have := sub_pos.mpr ht_lt; positivity
    by_contra hnone; push Not at hnone
    have hnull := measure_mono_null (fun s hs ↦ sub_ne_zero.mpr (hnone s hs)) (ae_iff.mp hg_ae)
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub] at hnull
    exact hpos.ne' hnull
  choose seq hseq_mem hseq_eq using hex
  have hseq_tendsto : Tendsto seq atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ (1 - t) / ((n : ℝ) + 2)) atTop (𝓝 0)))
      (fun n ↦ (hseq_mem n).1.le) (fun n ↦ (hseq_mem n).2.le)
  exact le_antisymm (ge_of_tendsto (((continuous_pow k).tendsto t).comp hseq_tendsto)
    (Eventually.of_forall fun n ↦ by
      dsimp only [Function.comp_apply]; rw [← hseq_eq n]; exact hg_mono (hseq_mem n).1.le))
    (hlow t ht)

private lemma measure_Iic_eq_Icc_of_compl_zero {μ : Measure ℝ}
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (t : ℝ) : μ (Set.Iic t) = μ (Set.Icc (0 : ℝ) t) := by
  refine le_antisymm ?_ (measure_mono fun _ hx ↦ hx.2)
  exact ((measure_mono (fun x hx ↦ if h0 : 0 ≤ x then Or.inl ⟨h0, hx⟩
    else Or.inr fun hI ↦ h0 hI.1 : Set.Iic t ⊆ Set.Icc (0 : ℝ) t ∪ (Set.Icc (0 : ℝ) 1)ᶜ)).trans
    (measure_union_le _ _)).trans_eq (by rw [hsupp, add_zero])

private lemma measure_Iic_eq_Icc_one_of_compl_zero {μ : Measure ℝ}
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {t : ℝ} (ht : 1 < t) :
    μ (Set.Iic t) = μ (Set.Icc (0 : ℝ) 1) :=
  le_antisymm ((measure_mono (subset_univ _)).trans_eq (by
    rw [← measure_add_measure_compl measurableSet_Icc, hsupp, add_zero]))
    (measure_mono fun _ hx ↦ hx.2.trans ht.le)

/-- **Moment-uniqueness measure identification**: under the binomial moment normalization for
`m ≥ k` (`k ≥ 1`) and support inside `[0, 1]`, `μ` equals the `Beta(k, 1)` measure with density
`u ↦ k * u ^ (k - 1)` on `[0, 1]`. -/
theorem eq_withDensity_pow_of_binom_moments {k : ℕ} (hk : 1 ≤ k) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ m ≥ k, (m.choose k : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k) ∂μ = 1) :
    μ = volume.withDensity (fun u ↦ ENNReal.ofReal
      ((Set.Icc (0 : ℝ) 1).indicator (fun x ↦ (k : ℝ) * x ^ (k - 1)) u)) := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun x ↦ (k : ℝ) * x ^ (k - 1)
  let ν : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (f u)
  have hν_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ν (Set.Icc (0 : ℝ) t) = ENNReal.ofReal (t ^ k) :=
    fun t ht ↦ by
      have hcongr : ∫⁻ u in Set.Icc (0 : ℝ) t, ENNReal.ofReal (f u) =
          ∫⁻ u in Set.Icc (0 : ℝ) t, ENNReal.ofReal ((k : ℝ) * u ^ (k - 1)) :=
        setLIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
          dsimp only [f]; rw [Set.indicator_of_mem (Set.Icc_subset_Icc_right ht.2 hu)]
      have hint : IntegrableOn (fun u : ℝ ↦ (k : ℝ) * u ^ (k - 1)) (Set.Icc (0 : ℝ) t) volume :=
        (continuous_const.mul (continuous_pow (k - 1))).continuousOn.integrableOn_Icc
      rw [withDensity_apply _ measurableSet_Icc, hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦
          mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hu.1 (k - 1)))]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hk,
        zero_pow (by omega : k ≠ 0), sub_zero,
        show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one]; ring,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hν_compl : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_eq_zero measurableSet_Icc.compl fun _ hu ↦ by
      simp [f, Set.indicator_of_notMem hu]
  have _ : IsFiniteMeasure ν := ⟨by
    have hadd := measure_add_measure_compl (μ := ν) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    rw [hν_Icc 1 ⟨zero_le_one, le_rfl⟩, one_pow, ENNReal.ofReal_one, hν_compl, add_zero] at hadd
    rw [← hadd]; exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic μ ν fun t ↦ ?_
  by_cases ht0 : t < 0
  · have hsub : Set.Iic t ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := fun _ hx hI ↦ (hx.trans_lt ht0).not_ge hI.1
    rw [measure_mono_null hsub hsupp, measure_mono_null hsub hν_compl]
  · push Not at ht0; by_cases ht1 : t ≤ 1
    · rw [measure_Iic_eq_Icc_of_compl_zero hsupp t, measure_Iic_eq_Icc_of_compl_zero hν_compl t,
        hν_Icc t ⟨ht0, ht1⟩, ← ofReal_measureReal (μ := μ),
        measureReal_Icc_eq_pow_of_binom_moments hk hmom ⟨ht0, ht1⟩]
    · push Not at ht1
      rw [measure_Iic_eq_Icc_one_of_compl_zero hsupp ht1,
        measure_Iic_eq_Icc_one_of_compl_zero hν_compl ht1, hν_Icc 1 ⟨zero_le_one, le_rfl⟩,
        ← ofReal_measureReal (μ := μ),
        measureReal_Icc_eq_pow_of_binom_moments hk hmom ⟨zero_le_one, le_rfl⟩]

/-- **Exact binomial-tail evaluation from moment uniqueness**: for `k ≥ 1`, `m ≥ k`, and
`ε ∈ [0, 1]`, `m.choose k * ∫ u in [0, ε], (1 - u)^(m - k) dμ = 1 - scenarioTailBound m k ε`. -/
theorem binom_integral_Icc_eq_one_sub_scenarioTailBound_of_binom_moments {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n ≥ k, (n.choose k : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (n - k) ∂μ = 1)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (m.choose k : ℝ) * ∫ u in Set.Icc (0 : ℝ) ε, (1 - u) ^ (m - k) ∂μ =
      1 - scenarioTailBound m k ε := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun x ↦ (k : ℝ) * x ^ (k - 1)
  have hf_meas : Measurable f :=
    (measurable_const.mul (measurable_id.pow_const (k - 1))).indicator measurableSet_Icc
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx.1 (k - 1))
    · rw [Set.indicator_of_notMem hx]
  have hwd : ∫ u in Set.Icc (0 : ℝ) ε, (1 - u) ^ (m - k) ∂μ =
      ∫ u in Set.Icc (0 : ℝ) ε, f u * (1 - u) ^ (m - k) := by
    rw [eq_withDensity_pow_of_binom_moments hk hsupp hmom,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
      rw [ENNReal.toReal_ofReal (hf_nn u), smul_eq_mul]
  have hcongr : ∫ u in Set.Icc (0 : ℝ) ε, (m.choose k : ℝ) * (f u * (1 - u) ^ (m - k)) =
      ∫ u in Set.Icc (0 : ℝ) ε, scenarioBetaDensity m k u :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      dsimp only [f]
      rw [Set.indicator_of_mem (Set.Icc_subset_Icc_right hε.2 hu), scenarioBetaDensity_def]; ring
  rw [hwd, ← integral_const_mul, hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hε.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_one_sub_scenarioTailBound hk hkm u)
      ((continuous_scenarioBetaDensity m k).intervalIntegrable 0 ε),
    scenarioTailBound_at_zero hk, sub_self, sub_zero]

/-- On `(0, 1)`, Mathlib's `ProbabilityTheory.betaPDFReal k (m + 1 - k)` coincides with
`scenarioBetaDensity m k`. -/
theorem betaPDFReal_nat_eq_scenarioBetaDensity {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal (k : ℝ) ((m + 1 - k : ℕ) : ℝ) x =
      scenarioBetaDensity m k x := by
  have hG : ∀ n : ℕ, 1 ≤ n → Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := fun n hn ↦ by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel],
      Real.Gamma_nat_eq_factorial]
  rw [ProbabilityTheory.betaPDFReal]; simp only [hx.1, hx.2, and_self, ↓reduceIte]
  rw [ProbabilityTheory.beta, scenarioBetaDensity_def, hG k hk,
    hG (m + 1 - k) (by omega), show m + 1 - k - 1 = m - k by omega,
    show (k : ℝ) + ((m + 1 - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : k + (m + 1 - k) = m + 1),
    hG (m + 1) (Nat.succ_pos m), Nat.add_sub_cancel,
    show x ^ ((k : ℝ) - 1) = x ^ (k - 1) by
      rw [← Nat.cast_one, ← Nat.cast_sub hk, Real.rpow_natCast],
    show (1 - x) ^ (((m + 1 - k : ℕ) : ℝ) - 1) = (1 - x) ^ (m - k) by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ m + 1 - k),
        show m + 1 - k - 1 = m - k by omega, Real.rpow_natCast]]
  have hfac_k : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  have hch_fac : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hne : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show 1 / (((k - 1).factorial : ℝ) * ((m - k).factorial : ℝ) / (m.factorial : ℝ)) =
      (k : ℝ) * (m.choose k : ℝ) by
    field_simp [hne (k - 1), hne (m - k), hne m]; rw [← hch_fac, ← hfac_k]; ring]

end MomentUniqueness

/-! ### 4. Measurability transfer and main cascade theorems (Romao et al. 2023, Theorem 4) -/

section CascadeTheorems
variable {X Ξ : Type*} [Nonempty X] [MeasurableSpace X] [MeasurableSpace Ξ]

private lemma card_compl_mem {m k : ℕ} (K : Finset (Fin m)) (hKk : K.card = k) :
    Fintype.card {j : Fin m // j ∉ K} = m - k := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hKk]

private noncomputable def subsetSplitEquiv {m k : ℕ} (K : Finset (Fin m)) (hKk : K.card = k) :
    (Fin m → Ξ) ≃ᵐ ((Fin k → Ξ) × (Fin (m - k) → Ξ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Ξ) (fun j ↦ j ∈ K)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) (K.orderIsoOfFin hKk).toEquiv).symm.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ)
        (Fintype.equivFinOfCardEq (card_compl_mem K hKk)).symm).symm)

private lemma measurePreserving_subsetSplitEquiv (P : Measure Ξ) [IsProbabilityMeasure P]
    {m k : ℕ} (K : Finset (Fin m)) (hKk : K.card = k) :
    MeasurePreserving (subsetSplitEquiv (Ξ := Ξ) K hKk) (Measure.pi fun _ : Fin m ↦ P)
      ((Measure.pi fun _ : Fin k ↦ P).prod (Measure.pi fun _ : Fin (m - k) ↦ P)) := by
  let mp₁ : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Ξ) (fun j ↦ j ∈ K))
      (Measure.pi fun _ : Fin m ↦ P)
      ((Measure.pi fun _ : {j : Fin m // j ∈ K} ↦ P).prod
        (Measure.pi fun _ : {j : Fin m // j ∉ K} ↦ P)) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ P) (fun j ↦ j ∈ K)
  exact ((measurePreserving_piCongrLeft (fun _ : {j : Fin m // j ∈ K} ↦ P)
      (K.orderIsoOfFin hKk).toEquiv).symm.prod
    (measurePreserving_piCongrLeft (fun _ : {j : Fin m // j ∉ K} ↦ P)
      (Fintype.equivFinOfCardEq (card_compl_mem K hKk)).symm).symm).comp mp₁

private lemma subsetSplitEquiv_snd_forall_iff {m k : ℕ} (K : Finset (Fin m)) (hKk : K.card = k)
    (D : Fin m → Ξ) (Q : Ξ → Prop) :
    (∀ r : Fin (m - k), Q ((subsetSplitEquiv (Ξ := Ξ) K hKk D).2 r)) ↔ (∀ j ∉ K, Q (D j)) := by
  let eKc : Fin (m - k) ≃ {j : Fin m // j ∉ K} :=
    (Fintype.equivFinOfCardEq (card_compl_mem K hKk)).symm
  refine ⟨fun h j hj ↦ ?_, fun h r ↦ h (eKc r).1 (eKc r).2⟩
  have hr := h (eKc.symm ⟨j, hj⟩)
  change Q (D (eKc (eKc.symm ⟨j, hj⟩)).1) at hr; rwa [eKc.apply_symm_apply] at hr

private lemma measurePreserving_subsample (P : Measure Ξ) [IsProbabilityMeasure P]
    {m : ℕ} (J' : Finset (Fin m)) :
    MeasurePreserving (fun D : Fin m → Ξ ↦ subsample D J')
      (Measure.pi fun _ : Fin m ↦ P) (Measure.pi fun _ : Fin J'.card ↦ P) := by
  rw [show (fun D : Fin m → Ξ ↦ subsample D J') =
      Prod.fst ∘ subsetSplitEquiv (Ξ := Ξ) J' rfl by ext; rfl]
  exact (measurePreserving_fst (μ := Measure.pi fun _ : Fin J'.card ↦ P)
    (ν := Measure.pi fun _ : Fin (m - J'.card) ↦ P)).comp
    (measurePreserving_subsetSplitEquiv P J' rfl)

omit [MeasurableSpace X] in
private lemma ae_good_uniq_and_card {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} (P : Measure Ξ)
    [IsProbabilityMeasure P] {d m : ℕ}
    (huniq : ∀ n ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ P),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hfull : IsScenarioFullySupported Xset J g P d) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P), ∀ J' : Finset (Fin m), d ≤ J'.card →
      (∃ x, IsScenarioUniqueMinimizer Xset J g D J' x) ∧
      (supportConstraintsOn Xset J g D J').card = d := by
  rw [ae_all_iff]; intro J'
  by_cases hJ : d ≤ J'.card
  · have hmp := measurePreserving_subsample P J'
    filter_upwards [hmp.quasiMeasurePreserving.ae (huniq J'.card hJ),
      hmp.quasiMeasurePreserving.ae (hfull J'.card hJ)] with D ⟨x, hx⟩ hD2 _
    simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_subsample_univ] at hx
    exact ⟨⟨x, hx⟩, by rwa [card_supportConstraintsOn_eq_subsample]⟩
  · exact Eventually.of_forall fun _ h ↦ absurd h hJ

omit [MeasurableSpace X] in
private lemma ae_good_subproblems {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} (P : Measure Ξ)
    [IsProbabilityMeasure P] {d m : ℕ}
    (huniq : ∀ n ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ P),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hfull : IsScenarioFullySupported Xset J g P d) (hnd : IsScenarioNonDegenerate Xset J g P d) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P), ∀ J' : Finset (Fin m), d ≤ J'.card →
      (∃ x, IsScenarioUniqueMinimizer Xset J g D J' x) ∧
      (supportConstraintsOn Xset J g D J').card = d ∧
      IsScenarioUniqueMinimizer Xset J g D (supportConstraintsOn Xset J g D J')
        (scenarioSolution Xset J g D J') := by
  have hnd_all : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P), ∀ J' : Finset (Fin m), d ≤ J'.card →
      IsScenarioUniqueMinimizer Xset J g D (supportConstraintsOn Xset J g D J')
        (scenarioSolution Xset J g D J') := by
    rw [ae_all_iff]; intro J'
    by_cases hJ : d ≤ J'.card
    · filter_upwards [(measurePreserving_subsample P J').quasiMeasurePreserving.ae
        (hnd J'.card hJ)] with D hD3 _
      rw [scenarioSolution_subsample_univ] at hD3
      have hc := (isScenarioUniqueMinimizer_comp_iff Xset J g D
        (fun j : Fin J'.card ↦ (J'.orderIsoOfFin rfl j : Fin m))
        (supportConstraints Xset J g (subsample D J')) (scenarioSolution Xset J g D J')).mp hD3
      rwa [← supportConstraintsOn_eq_image_subsample] at hc
    · exact Eventually.of_forall fun _ h ↦ absurd h hJ
  filter_upwards [ae_good_uniq_and_card P huniq hfull, hnd_all] with D h1 h2 J' hJ
  exact ⟨(h1 J' hJ).1, (h1 J' hJ).2, h2 J' hJ⟩

private noncomputable def measurableSupportStep (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {k : ℕ} (d : ℕ) (D : Fin k → Ξ) (I : Finset (Fin k)) : Finset (Fin k) :=
  if d + 1 ≤ I.card then @Finset.filter (Fin k)
    (fun i ↦ scenarioSolution Xset J g D (I.erase i) ≠ scenarioSolution Xset J g D I)
    (fun _ ↦ Classical.propDecidable _) I else ∅

private noncomputable def measurableCascadeKept (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {k : ℕ} (d : ℕ) (D : Fin k → Ξ) : ℕ → Finset (Fin k)
  | 0 => Finset.univ
  | t + 1 => let K := measurableCascadeKept Xset J g d D t; K \ measurableSupportStep Xset J g d D K

omit [MeasurableSpace X] [MeasurableSpace Ξ] in
private lemma measurableSupportStep_eq_supportConstraintsOn {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {k d : ℕ} {D : Fin k → Ξ} {I : Finset (Fin k)} (hI : d + 1 ≤ I.card)
    (her : ∀ i ∈ I, ∃ x, IsScenarioUniqueMinimizer Xset J g D (I.erase i) x) :
    measurableSupportStep Xset J g d D I = supportConstraintsOn Xset J g D I := by
  ext i; simp only [measurableSupportStep, hI, ↓reduceIte, Finset.mem_filter,
    mem_supportConstraintsOn_iff]
  refine and_congr_right fun hi ↦ ?_; have hmin := scenarioSolution_spec (her i hi)
  exact ⟨fun hne h ↦ hne (hmin.eq_of_isScenarioUniqueMinimizer h), fun hnot h ↦ hnot (h ▸ hmin)⟩

private lemma measurable_scenarioSolution_of_card_ge {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {k d : ℕ} (hsol : ∀ n, d ≤ n → n ≤ k →
      Measurable fun D' : Fin n → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    {J' : Finset (Fin k)} (hJ' : d ≤ J'.card) :
    Measurable fun D : Fin k → Ξ ↦ scenarioSolution Xset J g D J' := by
  rw [show (fun D : Fin k → Ξ ↦ scenarioSolution Xset J g D J') =
      (fun D' : Fin J'.card → Ξ ↦ scenarioSolution Xset J g D' Finset.univ) ∘
        (fun D : Fin k → Ξ ↦ subsample D J') by
    ext D; exact (scenarioSolution_subsample_univ ..).symm]
  exact (hsol J'.card hJ' (by simpa using Finset.card_le_univ J')).comp (measurable_subsample J')

private lemma measurableSet_measurableCascadeKept_eq {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {k d : ℕ} (hdiag : MeasurableSet (Set.diagonal X))
    (hsol : ∀ n, d ≤ n → n ≤ k →
      Measurable fun D' : Fin n → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (t : ℕ) (I : Finset (Fin k)) :
    MeasurableSet {D : Fin k → Ξ | measurableCascadeKept Xset J g d D t = I} := by
  have hstep : ∀ (K : Finset (Fin k)) (i : Fin k),
      MeasurableSet {D : Fin k → Ξ | i ∈ measurableSupportStep Xset J g d D K} := fun K i ↦ by
    by_cases hK : d + 1 ≤ K.card
    · by_cases hiK : i ∈ K
      · rw [show {D : Fin k → Ξ | i ∈ measurableSupportStep Xset J g d D K} = (fun D ↦
            (scenarioSolution Xset J g D (K.erase i), scenarioSolution Xset J g D K)) ⁻¹'
              (Set.diagonal X)ᶜ by
          ext D; simp [measurableSupportStep, hK, hiK, Set.mem_diagonal_iff]]
        exact hdiag.compl.preimage ((measurable_scenarioSolution_of_card_ge hsol
          (by rw [Finset.card_erase_of_mem hiK]; omega)).prodMk
          (measurable_scenarioSolution_of_card_ge hsol (by omega)))
      · convert MeasurableSet.empty using 1; ext D; simp [measurableSupportStep, hK, hiK]
    · convert MeasurableSet.empty using 1; ext D; simp [measurableSupportStep, hK]
  induction t generalizing I with
  | zero => by_cases h : (Finset.univ : Finset (Fin k)) = I
            · convert MeasurableSet.univ using 1; ext D; simp [measurableCascadeKept, h]
            · convert MeasurableSet.empty using 1; ext D; simp [measurableCascadeKept, h]
  | succ t ih =>
    rw [show {D : Fin k → Ξ | measurableCascadeKept Xset J g d D (t + 1) = I} =
        ⋃ K : Finset (Fin k), ({D : Fin k → Ξ | measurableCascadeKept Xset J g d D t = K} ∩
          ⋂ i : Fin k, if i ∈ I
            then {D : Fin k → Ξ | i ∈ K ∧ i ∉ measurableSupportStep Xset J g d D K}
            else {D : Fin k → Ξ | ¬ (i ∈ K ∧ i ∉ measurableSupportStep Xset J g d D K)}) by
      ext D; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, measurableCascadeKept]
      refine ⟨fun h ↦ ⟨measurableCascadeKept Xset J g d D t, rfl, fun i ↦ ?_⟩,
        fun ⟨K, hKeq, hK⟩ ↦ by
          rw [hKeq]; ext i; rw [Finset.mem_sdiff]; have hi := hK i; split_ifs at hi with hiI
          · exact ⟨fun _ ↦ hiI, fun _ ↦ hi⟩
          · exact ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hiI⟩⟩
      split_ifs with hiI
      · exact Finset.mem_sdiff.mp (h ▸ hiI)
      · exact fun hmem ↦ hiI (h ▸ Finset.mem_sdiff.mpr hmem)]
    refine MeasurableSet.iUnion fun K ↦ (ih K).inter (MeasurableSet.iInter fun i ↦ ?_)
    have hmem :
        MeasurableSet {D : Fin k → Ξ | i ∈ K ∧ i ∉ measurableSupportStep Xset J g d D K} := by
      by_cases hiK : i ∈ K
      · convert (hstep K i).compl using 1; ext D; simp [hiK]
      · convert MeasurableSet.empty using 1; ext D; simp [hiK]
    split_ifs
    · exact hmem
    · exact hmem.compl

private lemma measurable_guarded_cascadeSolution {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {k d : ℕ} (hdiag : MeasurableSet (Set.diagonal X))
    (hsol : ∀ n, d ≤ n → n ≤ k →
      Measurable fun D' : Fin n → Ξ ↦ scenarioSolution Xset J g D' Finset.univ) (t : ℕ) :
    Measurable fun D : Fin k → Ξ ↦
      if d ≤ (measurableCascadeKept Xset J g d D t).card then
        scenarioSolution Xset J g D (measurableCascadeKept Xset J g d D t)
      else Classical.arbitrary X := by
  classical
  intro s hs
  rw [show (fun D : Fin k → Ξ ↦
      if d ≤ (measurableCascadeKept Xset J g d D t).card then
        scenarioSolution Xset J g D (measurableCascadeKept Xset J g d D t)
      else Classical.arbitrary X) ⁻¹' s =
      ⋃ I : Finset (Fin k), {D : Fin k → Ξ | measurableCascadeKept Xset J g d D t = I} ∩
        (if d ≤ I.card then (fun D : Fin k → Ξ ↦ scenarioSolution Xset J g D I) ⁻¹' s
        else if Classical.arbitrary X ∈ s then Set.univ else ∅) by
    ext D; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hD ↦ ⟨measurableCascadeKept Xset J g d D t, rfl, by split_ifs at hD ⊢ <;> simp_all⟩,
      fun ⟨_, h, hD⟩ ↦ by subst h; split_ifs at hD ⊢ <;> simp_all⟩]
  refine MeasurableSet.iUnion fun I ↦
    (measurableSet_measurableCascadeKept_eq hdiag hsol t I).inter ?_
  split_ifs with hI
  · exact hs.preimage (measurable_scenarioSolution_of_card_ge hsol hI)
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

/-- **Almost-everywhere measurability of cascade solutions from subproblem solution measurability**:
every cascade stage solution `t : Fin (q + 1)` on `Fin ((q + 1) * d) → Ξ` is `AEMeasurable`. -/
theorem aemeasurable_cascadeSolution_of_measurable_scenarioSolution {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} (P : Measure Ξ) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) (q : ℕ)
    (huniq : ∀ n ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ P),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hfull : IsScenarioFullySupported Xset J g P d) (hdiag : MeasurableSet (Set.diagonal X))
    (hsol : ∀ n, d ≤ n → n ≤ (q + 1) * d →
      Measurable fun D' : Fin n → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (t : Fin (q + 1)) :
    AEMeasurable (fun D' : Fin ((q + 1) * d) → Ξ ↦ cascadeSolution Xset J g D' t)
      (Measure.pi fun _ : Fin ((q + 1) * d) ↦ P) := by
  refine ⟨_, measurable_guarded_cascadeSolution hdiag hsol t.1, ?_⟩
  filter_upwards [ae_good_uniq_and_card P huniq hfull] with D hD
  have hstep : ∀ s ≤ q, measurableCascadeKept Xset J g d D s = cascadeKept Xset J g D s ∧
      (cascadeKept Xset J g D s).card = (q + 1 - s) * d := fun s hs ↦ by
    induction s with
    | zero => simp [measurableCascadeKept]
    | succ s ih =>
      obtain ⟨hKs, hCs⟩ := ih (Nat.le_of_succ_le hs)
      have hge : d + 1 ≤ (cascadeKept Xset J g D s).card := by
        rw [hCs]; have : 2 * d ≤ (q + 1 - s) * d := Nat.mul_le_mul_right d (by omega); omega
      have hS := measurableSupportStep_eq_supportConstraintsOn hge fun i hi ↦
        (hD _ (by rw [Finset.card_erase_of_mem hi]; omega)).1
      refine ⟨by simp only [measurableCascadeKept, hKs, hS, cascadeKept_succ], ?_⟩
      rw [cascadeKept_succ, Finset.card_sdiff_of_subset (supportConstraintsOn_subset ..),
        hCs, (hD _ (by omega)).2]
      have : (q + 1 - (s + 1)) * d + d = (q + 1 - s) * d := by rw [← Nat.succ_mul]; congr 1; omega
      omega
  obtain ⟨hKt, hCt⟩ := hstep t.1 (Nat.lt_succ_iff.mp t.2)
  have hge_t : d ≤ (cascadeKept Xset J g D t.1).card := hCt ▸ Nat.le_mul_of_pos_left d (by omega)
  rw [cascadeSolution_def, cascadeSolutionFrom_def, ← cascadeKept_def]
  simp only [hKt, hge_t, ↓reduceIte]

/-- **Everywhere measurability of cascade solutions**: when every subproblem of size `n ≤ m` has a
unique measurable minimizer and `Set.diagonal X` is measurable, `cascadeSolution` is measurable. -/
theorem measurable_cascadeSolution_of_measurable_scenarioSolution {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {m : ℕ}
    (huniq_all : ∀ n ≤ m, ∀ D' : Fin n → Ξ,
      ∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x)
    (hdiag : MeasurableSet (Set.diagonal X))
    (hsol : ∀ n ≤ m, Measurable fun D' : Fin n → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (t : ℕ) :
    Measurable fun D : Fin m → Ξ ↦ cascadeSolution Xset J g D t := by
  have hKept : ∀ (D : Fin m → Ξ) (s : ℕ),
      measurableCascadeKept Xset J g 0 D s = cascadeKept Xset J g D s := fun D s ↦ by
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [measurableCascadeKept, ih, cascadeKept_succ]; congr 1
      by_cases hK : 1 ≤ (cascadeKept Xset J g D s).card
      · exact measurableSupportStep_eq_supportConstraintsOn (d := 0) hK fun i _ ↦ by
          obtain ⟨x, hx⟩ := huniq_all ((cascadeKept Xset J g D s).erase i).card
            (by simpa using Finset.card_le_univ ((cascadeKept Xset J g D s).erase i))
            (subsample D ((cascadeKept Xset J g D s).erase i))
          simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_subsample_univ] at hx
          exact ⟨x, hx⟩
      · have hE : cascadeKept Xset J g D s = ∅ := Finset.card_eq_zero.mp (by omega)
        ext i; simp [measurableSupportStep, hE]
  convert measurable_guarded_cascadeSolution (Xset := Xset) (J := J) (g := g) (k := m) (d := 0)
    hdiag (fun n _ hn ↦ hsol n hn) t using 1
  ext D; simp [hKept D t, cascadeSolution_def, cascadeSolutionFrom_def, cascadeKept_def]

omit [Nonempty X] in
private lemma measurable_combinedProb_of_meas {g : X → Ξ → ℝ} (P : Measure Ξ) [IsFiniteMeasure P]
    (hm_joint : Measurable (Function.uncurry g)) {k q : ℕ}
    (f : Fin (q + 1) → (Fin k → Ξ) → X) (hf_meas : ∀ t, Measurable (f t)) :
    Measurable fun D' : Fin k → Ξ ↦ P.real (⋃ t : Fin (q + 1), violationEvent g (f t D')) := by
  let S : Set ((Fin k → Ξ) × Ξ) := ⋃ t : Fin (q + 1), {p | 0 < g (f t p.1) p.2}
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun t ↦ measurableSet_lt measurable_const
    (hm_joint.comp (((hf_meas t).comp measurable_fst).prodMk measurable_snd))
  rw [show (fun D' : Fin k → Ξ ↦ P.real (⋃ t : Fin (q + 1), violationEvent g (f t D'))) =
      fun D' ↦ (P (Prod.mk D' ⁻¹' S)).toReal by ext D'; rw [Measure.real]; congr 2; ext δ; simp [S]]
  exact (measurable_measure_prodMk_left_finite hSm).ennreal_toReal

omit [Nonempty X] in
private lemma measureReal_cascade_subsetSplit {g : X → Ξ → ℝ} (P : Measure Ξ)
    [IsProbabilityMeasure P] (hm_joint : Measurable (Function.uncurry g))
    {m d q : ℕ} (K : Finset (Fin m)) (hKk : K.card = (q + 1) * d)
    (f : Fin (q + 1) → (Fin ((q + 1) * d) → Ξ) → X) (hf_meas : ∀ t, Measurable (f t))
    {B : Set ℝ} (hBm : MeasurableSet B) :
    let k := (q + 1) * d
    let V : (Fin k → Ξ) → ℝ := fun D' ↦ P.real (⋃ t : Fin (q + 1), violationEvent g (f t D'))
    let E_K : Set (Fin m → Ξ) :=
      {D | V (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 ∈ B ∧
        ∀ j ∉ K, ∀ t : Fin (q + 1), g (f t (subsetSplitEquiv (Ξ := Ξ) K hKk D).1) (D j) ≤ 0}
    MeasurableSet E_K ∧
      (Measure.pi fun _ : Fin m ↦ P).real E_K =
        ∫ D' in V ⁻¹' B, (1 - V D') ^ (m - k) ∂(Measure.pi fun _ : Fin k ↦ P) := by
  intro k V E_K
  let μk := Measure.pi fun _ : Fin k ↦ P; let μmk := Measure.pi fun _ : Fin (m - k) ↦ P
  let Φ := subsetSplitEquiv (Ξ := Ξ) K hKk
  have hV_meas : Measurable V := measurable_combinedProb_of_meas P hm_joint f hf_meas
  let W : Set ((Fin k → Ξ) × (Fin (m - k) → Ξ)) :=
    {p | V p.1 ∈ B ∧ ∀ r : Fin (m - k), ∀ t : Fin (q + 1), g (f t p.1) (p.2 r) ≤ 0}
  have hW_meas : MeasurableSet W := by
    rw [show W = (Prod.fst ⁻¹' (V ⁻¹' B)) ∩ ⋂ r : Fin (m - k), ⋂ t : Fin (q + 1),
        {p : (Fin k → Ξ) × (Fin (m - k) → Ξ) | g (f t p.1) (p.2 r) ≤ 0} by ext p; simp [W]]
    exact ((hBm.preimage hV_meas).preimage measurable_fst).inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun t ↦ measurableSet_le
        (hm_joint.comp (((hf_meas t).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp measurable_snd))) measurable_const)
  have hpre : E_K = Φ ⁻¹' W := by
    ext D; simp only [E_K, W, mem_preimage, mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      (subsetSplitEquiv_snd_forall_iff K hKk D (fun δ ↦ ∀ t, g (f t (Φ D).1) δ ≤ 0)).symm
  refine ⟨hpre ▸ Φ.measurable hW_meas, ?_⟩
  rw [hpre, Measure.real, (measurePreserving_subsetSplitEquiv P K hKk).measure_preimage
    hW_meas.nullMeasurableSet, Measure.prod_apply hW_meas]
  classical
  have hV_le : ∀ D', V D' ≤ 1 := fun _ ↦
    (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  have hsec : ∀ D', μmk (Prod.mk D' ⁻¹' W) =
      (V ⁻¹' B).indicator (fun D' ↦ ENNReal.ofReal ((1 - V D') ^ (m - k))) D' := fun D' ↦ by
    by_cases hDB : D' ∈ V ⁻¹' B
    · have hm_ev : MeasurableSet (⋃ t : Fin (q + 1), violationEvent g (f t D')) :=
        MeasurableSet.iUnion fun _ ↦
          measurableSet_violationEvent g _ (hm_joint.comp (measurable_const.prodMk measurable_id))
      rw [Set.indicator_of_mem hDB, show Prod.mk D' ⁻¹' W = Set.univ.pi fun _ : Fin (m - k) ↦
          (⋃ t : Fin (q + 1), violationEvent g (f t D'))ᶜ by ext D2; simp [W, mem_preimage.mp hDB],
        Measure.pi_pi, Finset.prod_const, Finset.card_fin, prob_compl_eq_one_sub hm_ev,
        ← ofReal_measureReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 measureReal_nonneg,
        ENNReal.ofReal_pow (sub_nonneg.mpr (hV_le D'))]
    · rw [Set.indicator_of_notMem hDB,
        show Prod.mk D' ⁻¹' W = ∅ by ext D2; simp [W, mem_preimage.not.mp hDB], measure_empty]
  have hnn : ∀ D', 0 ≤ (1 - V D') ^ (m - k) := fun D' ↦ pow_nonneg (sub_nonneg.mpr (hV_le D')) _
  have hint : IntegrableOn (fun D' ↦ (1 - V D') ^ (m - k)) (V ⁻¹' B) μk :=
    IntegrableOn.of_bound (measure_lt_top μk _)
      ((measurable_const.sub hV_meas).pow_const (m - k)).aestronglyMeasurable 1 (by
        filter_upwards [ae_restrict_mem (hBm.preimage hV_meas)] with D' _
        rw [Real.norm_of_nonneg (hnn D')]
        exact pow_le_one₀ (sub_nonneg.mpr (hV_le D')) (sub_le_self 1 measureReal_nonneg))
  rw [lintegral_congr hsec, lintegral_indicator (hBm.preimage hV_meas),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrable (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hBm.preimage hV_meas) fun D' _ ↦ hnn D')]

omit [MeasurableSpace X] [MeasurableSpace Ξ] in
private lemma card_cascadeTotalSupport_of_good {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {m d q : ℕ} (hm : (q + 1) * d ≤ m) {D : Fin m → Ξ}
    (hcardD : ∀ J' : Finset (Fin m), d ≤ J'.card → (supportConstraintsOn Xset J g D J').card = d) :
    (cascadeTotalSupport Xset J g D q).card = (q + 1) * d := by
  have hS : ∀ t ≤ q, (cascadeKept Xset J g D t).card = m - t * d ∧
      (cascadeSupport Xset J g D t).card = d := fun t ht ↦ by
    have hd_le : ∀ s ≤ q, (s + 1) * d ≤ m := fun s hs ↦
      (Nat.mul_le_mul_right d (Nat.succ_le_succ hs)).trans hm
    induction t with
    | zero => exact ⟨by simp, hcardD _ (by simpa using hd_le 0 (Nat.zero_le q))⟩
    | succ t ih =>
      obtain ⟨hp, hsp⟩ := ih (Nat.le_of_succ_le ht)
      have hcur : (cascadeKept Xset J g D (t + 1)).card = m - (t + 1) * d := by
        rw [cascadeKept_succ, Finset.card_sdiff_of_subset (supportConstraintsOn_subset ..),
          hp, cascadeKept_def, ← cascadeSupportFrom_def, ← cascadeSupport_def,
          hsp, Nat.sub_sub, Nat.succ_mul]
      refine ⟨hcur, hcardD _ (by
        rw [← cascadeKept_def, hcur]; have := hd_le (t + 1) ht
        have : (t + 1 + 1) * d = (t + 1) * d + d := Nat.succ_mul (t + 1) d; omega)⟩
  exact card_cascadeTotalSupport fun t ht ↦ (hS t ht).2

private lemma cascade_prob_partition {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} (P : Measure Ξ)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) (q : ℕ)
    (huniq : ∀ n ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ P),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hfull : IsScenarioFullySupported Xset J g P d) (hnd : IsScenarioNonDegenerate Xset J g P d)
    (hm_joint : Measurable (Function.uncurry g))
    (hsol_k : ∀ t : Fin (q + 1),
      AEMeasurable (fun D' : Fin ((q + 1) * d) → Ξ ↦ cascadeSolution Xset J g D' t)
        (Measure.pi fun _ : Fin ((q + 1) * d) ↦ P)) :
    let k := (q + 1) * d
    ∀ {m : ℕ}, k ≤ m →
      AEMeasurable (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q)
        (Measure.pi fun _ : Fin m ↦ P) ∧
      ∀ {ε : ℝ}, ε ∈ Set.Icc (0 : ℝ) 1 → (Measure.pi fun _ : Fin m ↦ P).real
          {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ≤ ε} =
        1 - scenarioTailBound m k ε := by
  intro k; let μk := Measure.pi fun _ : Fin k ↦ P
  let f : Fin (q + 1) → (Fin k → Ξ) → X := fun t ↦ (hsol_k t).mk _
  have hf_meas : ∀ t, Measurable (f t) := fun t ↦ (hsol_k t).measurable_mk
  have hf_ae : ∀ᵐ D' ∂μk, ∀ t : Fin (q + 1), cascadeSolution Xset J g D' t = f t D' :=
    ae_all_iff.mpr fun t ↦ (hsol_k t).ae_eq_mk
  let V : (Fin k → Ξ) → ℝ := fun D' ↦ P.real (⋃ t : Fin (q + 1), violationEvent g (f t D'))
  have hV_meas : Measurable V := measurable_combinedProb_of_meas P hm_joint f hf_meas
  let ν : Measure ℝ := Measure.map V μk
  have _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μk V
  have hν_supp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hV_meas measurableSet_Icc.compl,
      show V ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ by ext D'; simp [V, measureReal_nonneg,
        (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ],
      measure_empty]
  have hcast_sol : ∀ {m : ℕ} (K : Finset (Fin m)) (hKk : K.card = k) (D : Fin m → Ξ) (t : ℕ),
      cascadeSolutionFrom Xset J g D K t =
        cascadeSolution Xset J g (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 t := fun K hKk D t ↦ by
    have hc := cascadeSolutionFrom_comp_eq Xset J g D
      (Subtype.val_injective.comp (K.orderIsoOfFin hKk).injective) Finset.univ t
    rwa [show Finset.univ.image (Subtype.val ∘ ⇑(K.orderIsoOfFin hKk)) = K by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨_, hj⟩ ↦ hj ▸ (K.orderIsoOfFin hKk _).2,
        fun hi ↦ ⟨(K.orderIsoOfFin hKk).symm ⟨i, hi⟩, by simp⟩⟩] at hc
  let E_of : {m : ℕ} → Set ℝ → Finset (Fin m) → Set (Fin m → Ξ) := fun {_m} B K ↦
    if hKk : K.card = k then {D | V (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 ∈ B ∧
      ∀ j ∉ K, ∀ t : Fin (q + 1), g (f t (subsetSplitEquiv (Ξ := Ξ) K hKk D).1) (D j) ≤ 0} else ∅
  have hE_meas : ∀ {m : ℕ} {B : Set ℝ}, MeasurableSet B → ∀ K : Finset (Fin m),
      MeasurableSet (E_of B K) := fun hBm K ↦ by
    dsimp only [E_of]; split_ifs with hKk
    · exact (measureReal_cascade_subsetSplit P hm_joint K hKk f hf_meas hBm).1
    · exact MeasurableSet.empty
  have hae_good_K : ∀ {m : ℕ}, k ≤ m → ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P),
      (cascadeTotalSupport Xset J g D q).card = k ∧
      ∀ K ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∀ (hKk : K.card = k),
        (∀ B : Set ℝ, D ∈ E_of B K ↔ cascadeTotalSupport Xset J g D q = K ∧
          cascadeCombinedViolationProb P Xset J g D q ∈ B) ∧
        (cascadeTotalSupport Xset J g D q = K → V (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 =
          cascadeCombinedViolationProb P Xset J g D q) := fun {m} hm ↦ by
    have hK_all : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P),
        ∀ K ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∀ (hKk : K.card = k),
          (∀ t : Fin (q + 1),
            cascadeSolutionFrom Xset J g D K t = f t (subsetSplitEquiv (Ξ := Ξ) K hKk D).1) ∧
          cascadeCombinedViolationProb P Xset J g (subsample D K) q =
            V (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 := by
      rw [ae_all_iff]; intro K
      by_cases hK : K ∈ (Finset.univ : Finset (Fin m)).powersetCard k
      · have hKk : K.card = k := (Finset.mem_powersetCard.mp hK).2
        have hmp : MeasurePreserving (Prod.fst ∘ subsetSplitEquiv (Ξ := Ξ) K hKk)
            (Measure.pi fun _ : Fin m ↦ P) μk :=
          (measurePreserving_fst (μ := μk) (ν := Measure.pi fun _ : Fin (m - k) ↦ P)).comp
            (measurePreserving_subsetSplitEquiv P K hKk)
        filter_upwards [hmp.quasiMeasurePreserving.ae hf_ae] with D hD _ hKk'
        have hsol_K : ∀ t : Fin (q + 1),
            cascadeSolutionFrom Xset J g D K t = f t (subsetSplitEquiv (Ξ := Ξ) K hKk' D).1 :=
          fun t ↦ (hcast_sol K hKk' D t).trans (hD t)
        refine ⟨hsol_K, ?_⟩
        rw [cascadeCombinedViolationProb_def]; dsimp only [V]; congr 1; ext δ
        simp only [mem_cascadeCombinedViolationEvent_iff, mem_iUnion, mem_violationEvent_iff]
        exact exists_congr fun t ↦ by rw [← cascadeSolutionFrom_eq_subsample, hsol_K t]
      · exact Eventually.of_forall fun _ h ↦ absurd h hK
    filter_upwards [ae_good_subproblems P huniq hfull hnd, hK_all] with D hGood hKeqs
    have hu := fun J' hJ' ↦ (hGood J' hJ').1; have hc := fun J' hJ' ↦ (hGood J' hJ').2.1
    have hn := fun J' hJ' ↦ (hGood J' hJ').2.2
    refine ⟨card_cascadeTotalSupport_of_good hm hc, fun K hK hKk ↦ ?_⟩
    obtain ⟨hsol_K, hV_K⟩ := hKeqs K hK hKk
    have hV_eq : cascadeTotalSupport Xset J g D q = K → V (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 =
        cascadeCombinedViolationProb P Xset J g D q := fun hEq ↦ by
      rw [← hV_K, cascadeCombinedViolationProb_eq_subsample_of_totalSupport_eq hKk hu hc hn hEq P]
    refine ⟨fun B ↦ ?_, hV_eq⟩
    dsimp only [E_of]; simp only [hKk, ↓reduceDIte]
    have hEq_iff :
        (∀ j ∉ K, ∀ t : Fin (q + 1), g (f t (subsetSplitEquiv (Ξ := Ξ) K hKk D).1) (D j) ≤ 0) ↔
          cascadeTotalSupport Xset J g D q = K := by
      rw [cascadeTotalSupport_eq_iff hKk hu hc hn]
      exact forall₂_congr fun _ _ ↦ forall_congr' fun t ↦ by rw [hsol_K t]
    exact ⟨fun ⟨hB, hF⟩ ↦ let hEq := hEq_iff.mp hF; ⟨hEq, hV_eq hEq ▸ hB⟩,
      fun ⟨hEq, hB⟩ ↦ ⟨(hV_eq hEq).symm ▸ hB, hEq_iff.mpr hEq⟩⟩
  have hsplit : ∀ {m : ℕ} (hm : k ≤ m) {B : Set ℝ} (hBm : MeasurableSet B),
      (Measure.pi fun _ : Fin m ↦ P).real
          {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ∈ B} =
        (m.choose k : ℝ) * ∫ u in B, (1 - u) ^ (m - k) ∂ν := fun {m} hm B hBm ↦ by
    let μm := Measure.pi fun _ : Fin m ↦ P; let P_k := (Finset.univ : Finset (Fin m)).powersetCard k
    have hset_ae : {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ∈ B} =ᵐ[μm]
        ⋃ K ∈ P_k, E_of B K := by
      filter_upwards [hae_good_K hm] with D ⟨hcardT, hKiff⟩
      simp only [mem_iUnion]
      exact ⟨fun hB ↦ let K := cascadeTotalSupport Xset J g D q
          let hKm : K ∈ P_k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hcardT⟩
          ⟨K, hKm, (hKiff K hKm hcardT).1 B |>.mpr ⟨rfl, hB⟩⟩,
        fun ⟨K, hKm, hE⟩ ↦ ((hKiff K hKm (Finset.mem_powersetCard.mp hKm).2).1 B |>.mp hE).2⟩
    have haedisj : Set.Pairwise (P_k : Set (Finset (Fin m)))
        (Function.onFun (AEDisjoint μm) (E_of B)) := fun K₁ hK₁ K₂ hK₂ hne ↦ by
      change μm (E_of B K₁ ∩ E_of B K₂) = 0
      refine measure_mono_null (fun D ⟨h₁, h₂⟩ ↦ ?_) (ae_iff.mp (hae_good_K hm))
      rintro ⟨_, hKiff⟩
      exact hne ((((hKiff K₁ hK₁ (Finset.mem_powersetCard.mp hK₁).2).1 B).mp h₁).1.symm.trans
        (((hKiff K₂ hK₂ (Finset.mem_powersetCard.mp hK₂).2).1 B).mp h₂).1)
    have hterm : ∀ K ∈ P_k, μm.real (E_of B K) = ∫ u in B, (1 - u) ^ (m - k) ∂ν := fun K hK ↦ by
      have hKk : K.card = k := (Finset.mem_powersetCard.mp hK).2
      dsimp only [E_of]; simp only [hKk, ↓reduceDIte]
      rw [(measureReal_cascade_subsetSplit P hm_joint K hKk f hf_meas hBm).2]
      exact (setIntegral_map hBm
        ((continuous_const.sub continuous_id).pow (m - k)).aestronglyMeasurable
        hV_meas.aemeasurable).symm
    rw [show μm.real {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ∈ B} =
        μm.real (⋃ K ∈ P_k, E_of B K) by rw [Measure.real, Measure.real, measure_congr hset_ae],
      measureReal_biUnion_finset₀ haedisj
        (fun K _ ↦ (hE_meas hBm K).nullMeasurableSet) (fun _ _ ↦ measure_ne_top _ _),
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      nsmul_eq_mul]
  have hmom : ∀ m ≥ k, (m.choose k : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k) ∂ν = 1 :=
    fun m hm ↦ by
      rw [← hsplit hm measurableSet_Icc,
        show {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ∈ Set.Icc (0 : ℝ) 1} =
          Set.univ by ext D; exact ⟨fun _ ↦ trivial, fun _ ↦
            ⟨cascadeCombinedViolationProb_nonneg .., cascadeCombinedViolationProb_le_one ..⟩⟩,
        probReal_univ]
  intro m hm; refine ⟨?_, fun {ε} hε ↦ ?_⟩
  · let P_k := (Finset.univ : Finset (Fin m)).powersetCard k
    let g_all : Finset (Fin m) → (Fin m → Ξ) → ℝ := fun K D ↦
      if hKk : K.card = k then V (subsetSplitEquiv (Ξ := Ξ) K hKk D).1 else 0
    have hg_meas : ∀ K, Measurable (g_all K) := fun K ↦ by
      dsimp only [g_all]; split_ifs with hKk
      · exact hV_meas.comp (measurable_fst.comp (subsetSplitEquiv (Ξ := Ξ) K hKk).measurable)
      · exact measurable_const
    refine ⟨fun D ↦ ∑ K ∈ P_k, (E_of Set.univ K).indicator (g_all K) D,
      Finset.measurable_sum P_k fun K _ ↦ (hg_meas K).indicator (hE_meas MeasurableSet.univ K), ?_⟩
    filter_upwards [hae_good_K hm] with D ⟨hcardT, hKiff⟩
    let K₀ := cascadeTotalSupport Xset J g D q
    have hK₀m : K₀ ∈ P_k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K₀, hcardT⟩
    rw [Finset.sum_eq_single K₀]
    · rw [Set.indicator_of_mem ((hKiff K₀ hK₀m hcardT).1 Set.univ |>.mpr ⟨rfl, trivial⟩)]
      dsimp only [g_all, K₀]; simp only [hcardT, ↓reduceDIte]
      exact ((hKiff K₀ hK₀m hcardT).2 rfl).symm
    · intro K hK hne; exact Set.indicator_of_notMem (fun hDK ↦ hne
        ((((hKiff K hK (Finset.mem_powersetCard.mp hK).2).1 Set.univ).mp hDK).1.symm)) _
    · exact fun h ↦ absurd hK₀m h
  · rw [show {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ≤ ε} =
        {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ∈ Set.Icc (0 : ℝ) ε} by
      ext D; simp [cascadeCombinedViolationProb_nonneg], hsplit hm measurableSet_Icc]
    exact binom_integral_Icc_eq_one_sub_scenarioTailBound_of_binom_moments
      (Nat.mul_pos (Nat.succ_pos q) hd) hm hν_supp hmom hε

section MainTheorems

variable {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} (P : Measure Ξ) [IsProbabilityMeasure P]
  {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {m : ℕ} (hm : (q + 1) * d ≤ m)
  (huniq : ∀ n ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ P),
    ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
  (hfull : IsScenarioFullySupported Xset J g P d) (hnd : IsScenarioNonDegenerate Xset J g P d)
  (hm_joint : Measurable (Function.uncurry g))
  (hsol_k : ∀ t : Fin (q + 1),
    AEMeasurable (fun D' : Fin ((q + 1) * d) → Ξ ↦ cascadeSolution Xset J g D' t)
      (Measure.pi fun _ : Fin ((q + 1) * d) ↦ P))
include hd hm huniq hfull hnd hm_joint hsol_k

/-- **Exact combined violation CDF of the iterative support-discarding cascade**. -/
theorem prob_cascadeCombinedViolationProb_le_eq {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ≤ ε} =
      1 - scenarioTailBound m ((q + 1) * d) ε :=
  (cascade_prob_partition P hd q huniq hfull hnd hm_joint hsol_k hm).2 hε

/-- **Romao–Papachristodoulou–Margellos (2023) Theorem 4**: discarding `q` rounds of `d` support
constraints from `m ≥ (q + 1) * d` samples yields `1 - scenarioTailBound m ((q+1)*d) ε ≤ P^m{V≤ε}`.
-/
theorem prob_cascadeViolationProb_le_ge {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    1 - scenarioTailBound m ((q + 1) * d) ε ≤
      (Measure.pi fun _ : Fin m ↦ P).real
        {D : Fin m → Ξ | violationProb P g (cascadeSolution Xset J g D q) ≤ ε} := by
  rw [← prob_cascadeCombinedViolationProb_le_eq P hd q hm huniq hfull hnd hm_joint hsol_k hε]
  exact measureReal_mono (fun D hD ↦
    (violationProb_cascadeSolution_le_combined P Xset J g D q (Fin.last q)).trans hD)
    (measure_ne_top _ _)

/-- **Exact stage-`q` violation CDF under nested violation events**. -/
theorem prob_cascadeViolationProb_le_eq_of_nested
    (hnested : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P), ∀ t : Fin (q + 1),
      violationEvent g (cascadeSolution Xset J g D t) ⊆
        violationEvent g (cascadeSolution Xset J g D q))
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {D : Fin m → Ξ | violationProb P g (cascadeSolution Xset J g D q) ≤ ε} =
      1 - scenarioTailBound m ((q + 1) * d) ε := by
  have hae : {D : Fin m → Ξ | violationProb P g (cascadeSolution Xset J g D q) ≤ ε} =ᵐ[
      Measure.pi fun _ : Fin m ↦ P]
      {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ≤ ε} := by
    filter_upwards [hnested] with D hD
    simp only [cascadeCombinedViolationProb_eq_violationProb_of_nested P Xset J g D q hD]
  rw [Measure.real, measure_congr hae, ← Measure.real]
  exact prob_cascadeCombinedViolationProb_le_eq P hd q hm huniq hfull hnd hm_joint hsol_k hε

/-- **Exact Beta law of the combined cascade violation probability**:
`Beta((q + 1) * d, m + 1 - (q + 1) * d)`. -/
theorem map_cascadeCombinedViolationProb_eq_beta :
    Measure.map (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q)
        (Measure.pi fun _ : Fin m ↦ P) =
      volume.withDensity
        (ProbabilityTheory.betaPDF (((q + 1) * d : ℕ) : ℝ) ((m + 1 - (q + 1) * d : ℕ) : ℝ)) := by
  let k := (q + 1) * d; have hk1 : 1 ≤ k := Nat.mul_pos (Nat.succ_pos q) hd
  obtain ⟨hVm_ae, hcdf⟩ := cascade_prob_partition P hd q huniq hfull hnd hm_joint hsol_k hm
  let μL := Measure.map (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q)
    (Measure.pi fun _ : Fin m ↦ P)
  let μR := volume.withDensity (ProbabilityTheory.betaPDF (k : ℝ) ((m + 1 - k : ℕ) : ℝ))
  have _ : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff hVm_ae).mpr inferInstance
  have _ : IsProbabilityMeasure μR :=
    ProbabilityTheory.isProbabilityMeasureBeta (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega))
  refine Measure.ext_of_Iic μL μR fun ε ↦ ?_
  by_cases hε0 : ε < 0
  · rw [Measure.map_apply_of_aemeasurable hVm_ae measurableSet_Iic,
      show (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q) ⁻¹' Set.Iic ε = ∅ by
        ext D; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hε0.trans_le (cascadeCombinedViolationProb_nonneg ..),
      measure_empty, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero measurableSet_Iic fun _ hx ↦
        ProbabilityTheory.betaPDF_eq_zero_of_nonpos (hx.trans hε0.le)]
  · push Not at hε0
    by_cases hε1 : ε ≤ 1
    · rw [Measure.map_apply_of_aemeasurable hVm_ae measurableSet_Iic,
        ← ofReal_measureReal (μ := Measure.pi fun _ : Fin m ↦ P)]
      change ENNReal.ofReal ((Measure.pi fun _ : Fin m ↦ P).real
          {D : Fin m → Ξ | cascadeCombinedViolationProb P Xset J g D q ≤ ε}) = μR (Set.Iic ε)
      rw [hcdf ⟨hε0, hε1⟩, withDensity_apply _ measurableSet_Iic,
        show Set.Iic ε = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) ε by
          ext x; simp only [mem_Iic, mem_union, mem_Ioc]
          exact ⟨fun h ↦ if hx : x ≤ 0 then Or.inl hx else Or.inr ⟨not_le.mp hx, h⟩,
            fun h ↦ h.elim (fun hx ↦ hx.trans hε0) And.right⟩,
        lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1),
        setLIntegral_eq_zero measurableSet_Iic fun _ hx ↦
          ProbabilityTheory.betaPDF_eq_zero_of_nonpos hx, zero_add,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
        setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [ProbabilityTheory.betaPDF,
            betaPDFReal_nat_eq_scenarioBetaDensity hk1 hm ⟨hx.1, hx.2.trans_le hε1⟩],
        MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_scenarioBetaDensity m k).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            scenarioBetaDensity_nonneg hx.1.le (hx.2.trans hε1)),
        ← intervalIntegral.integral_of_le hε0,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ hasDerivAt_one_sub_scenarioTailBound hk1 hm u)
          ((continuous_scenarioBetaDensity m k).intervalIntegrable 0 ε),
        scenarioTailBound_at_zero hk1, sub_self, sub_zero]
    · push Not at hε1
      rw [Measure.map_apply_of_aemeasurable hVm_ae measurableSet_Iic,
        show (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q) ⁻¹'
          Set.Iic ε = Set.univ by ext D; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
                                  exact (cascadeCombinedViolationProb_le_one ..).trans hε1.le,
        measure_univ]
      have hadd := measure_add_measure_compl (μ := μR) (s := Set.Iic ε) measurableSet_Iic
      rw [withDensity_apply _ measurableSet_Iic.compl,
        setLIntegral_eq_zero measurableSet_Iic.compl fun _ hx ↦
          ProbabilityTheory.betaPDF_eq_zero_of_one_le (hε1.le.trans (not_le.mp hx).le),
        add_zero, measure_univ] at hadd; exact hadd.symm

/-- **Exact Beta law of stage-`q` violation probability under nested violation events**. -/
theorem map_cascadeViolationProb_eq_beta_of_nested
    (hnested : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ P), ∀ t : Fin (q + 1),
      violationEvent g (cascadeSolution Xset J g D t) ⊆
        violationEvent g (cascadeSolution Xset J g D q)) :
    Measure.map (fun D : Fin m → Ξ ↦ violationProb P g (cascadeSolution Xset J g D q))
        (Measure.pi fun _ : Fin m ↦ P) =
      volume.withDensity
        (ProbabilityTheory.betaPDF (((q + 1) * d : ℕ) : ℝ) ((m + 1 - (q + 1) * d : ℕ) : ℝ)) := by
  have hae : (fun D : Fin m → Ξ ↦ violationProb P g (cascadeSolution Xset J g D q)) =ᵐ[
      Measure.pi fun _ : Fin m ↦ P]
      (fun D : Fin m → Ξ ↦ cascadeCombinedViolationProb P Xset J g D q) := by
    filter_upwards [hnested] with D hD
    exact (cascadeCombinedViolationProb_eq_violationProb_of_nested P Xset J g D q hD).symm
  rw [Measure.map_congr hae]
  exact map_cascadeCombinedViolationProb_eq_beta P hd q hm huniq hfull hnd hm_joint hsol_k

end MainTheorems
end CascadeTheorems
end ChanceConstrained
