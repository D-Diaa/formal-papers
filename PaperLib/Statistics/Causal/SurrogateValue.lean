module

public import PaperLib.Statistics.Causal.DynamicTreatmentRegime
public import PaperLib.Statistics.Classification.RelativeMargin
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# Multi-Stage Surrogate Value Functionals and DTR Fisher Consistency

Reusable measure-theoretic framework for multi-stage surrogate value functionals, empirical IPW
and surrogate estimators, relative-margin reductions, single-stage IPW surrogate risk identities,
and Fisher consistency for Dynamic Treatment Regimes (DTRs), built on
`PaperLib.Statistics.Causal.DynamicTreatmentRegime` and
`PaperLib.Statistics.Classification.RelativeMargin`.

## Main definitions

* `Statistics.Causal.MultiStageSurrogate`, `separableSurrogate`, `discontinuousMultiSurrogate`,
  `IsRelativeMarginMultiSurrogate`: multi-stage surrogate functions, separable products of
  stagewise surrogates, the discontinuous multi-stage indicator surrogate, and shift-invariant
  relative-margin multi-stage surrogates.
* `Statistics.Causal.DynamicTreatmentSpace.surrogateValueFun`, `optimalSurrogateValue`,
  `optimalSurrogateValueReal`, `relSurrogateValueFun`, `optimalRelSurrogateValue`: population IPW
  surrogate value functionals and their relative-margin reductions.
* `Statistics.Causal.DynamicTreatmentSpace.empiricalValueFun`, `empiricalScoreValueFun`,
  `empiricalSurrogateValueFun`, `empiricalRelSurrogateValueFun`: finite-sample empirical IPW and
  surrogate value estimators.
* `Statistics.Causal.DynamicTreatmentSpace.IsFisherConsistentAt`,
  `Statistics.Causal.IsDTRFisherConsistent`, `Statistics.Causal.IsSingleStageFisherConsistent`:
  sequential DTR Fisher consistency at a space, across a model class, and in the single-stage
  specialization.
-/

public section

namespace Statistics.Causal

open MeasureTheory
open scoped BigOperators ENNReal

universe u v u' v'

/-! ### Multi-stage surrogates -/

/-- A multi-stage surrogate function mapping stagewise score vectors `x t : Fin (k t) → ℝ` and
stagewise observed actions `a t : Fin (k t)` to a real weight. -/
abbrev MultiStageSurrogate (T : ℕ) (k : Fin T → ℕ) : Type :=
  ((t : Fin T) → Fin (k t) → ℝ) → ((t : Fin T) → Fin (k t)) → ℝ

/-- Separable (product-form) multi-stage surrogate constructed from stagewise surrogates `φ t`. -/
def separableSurrogate {T : ℕ} {k : Fin T → ℕ}
    (φ : (t : Fin T) → (Fin (k t) → ℝ) → Fin (k t) → ℝ) : MultiStageSurrogate T k :=
  fun x a ↦ ∏ t : Fin T, φ t (x t) (a t)

/-- Definitional expansion of `separableSurrogate`. -/
theorem separableSurrogate_def {T : ℕ} {k : Fin T → ℕ}
    (φ : (t : Fin T) → (Fin (k t) → ℝ) → Fin (k t) → ℝ) :
    separableSurrogate φ = fun x a ↦ ∏ t : Fin T, φ t (x t) (a t) := by rfl

/-- Evaluation of `separableSurrogate` at score vectors `x` and actions `a`. -/
@[simp, grind =] theorem separableSurrogate_apply {T : ℕ} {k : Fin T → ℕ}
    (φ : (t : Fin T) → (Fin (k t) → ℝ) → Fin (k t) → ℝ)
    (x : (t : Fin T) → Fin (k t) → ℝ) (a : (t : Fin T) → Fin (k t)) :
    separableSurrogate φ x a = ∏ t : Fin T, φ t (x t) (a t) := by rfl

/-- The discontinuous multi-stage indicator surrogate given by the product of stagewise
`Statistics.Classification.discontinuousSurrogate` indicators. -/
noncomputable def discontinuousMultiSurrogate {T : ℕ} {k : Fin T → ℕ} [∀ t, NeZero (k t)] :
    MultiStageSurrogate T k :=
  separableSurrogate (fun _ ↦ Statistics.Classification.discontinuousSurrogate)

/-- Definitional expansion of `discontinuousMultiSurrogate`. -/
theorem discontinuousMultiSurrogate_def {T : ℕ} {k : Fin T → ℕ} [∀ t, NeZero (k t)] :
    discontinuousMultiSurrogate (T := T) (k := k) =
      separableSurrogate (fun _ ↦ Statistics.Classification.discontinuousSurrogate) := by rfl

/-- Evaluation of `discontinuousMultiSurrogate` at score vectors `x` and actions `a`. -/
@[simp, grind =] theorem discontinuousMultiSurrogate_apply {T : ℕ} {k : Fin T → ℕ}
    [∀ t, NeZero (k t)] (x : (t : Fin T) → Fin (k t) → ℝ) (a : (t : Fin T) → Fin (k t)) :
    discontinuousMultiSurrogate x a =
      ∏ t : Fin T, if a t = Statistics.Classification.pred (x t) then (1 : ℝ) else 0 := by
  simp [discontinuousMultiSurrogate_def]

/-- A multi-stage surrogate `ψ` is relative-margin-based if it is invariant under adding an
arbitrary stage-dependent constant `c t` to every coordinate of `x t`. -/
def IsRelativeMarginMultiSurrogate {T : ℕ} {k' : Fin T → ℕ}
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) : Prop :=
  ∀ (x : (t : Fin T) → Fin (k' t + 1) → ℝ) (c : Fin T → ℝ) (a : (t : Fin T) → Fin (k' t + 1)),
    ψ (fun t i ↦ x t i + c t) a = ψ x a

/-- Definitional expansion of `IsRelativeMarginMultiSurrogate`. -/
theorem isRelativeMarginMultiSurrogate_def {T : ℕ} {k' : Fin T → ℕ}
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) :
    IsRelativeMarginMultiSurrogate ψ ↔
      ∀ (x : (t : Fin T) → Fin (k' t + 1) → ℝ) (c : Fin T → ℝ)
        (a : (t : Fin T) → Fin (k' t + 1)),
        ψ (fun t i ↦ x t i + c t) a = ψ x a := Iff.rfl

/-- Simp characterization of `IsRelativeMarginMultiSurrogate`. -/
@[simp, grind =] theorem isRelativeMarginMultiSurrogate_iff {T : ℕ} {k' : Fin T → ℕ}
    {ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)} :
    IsRelativeMarginMultiSurrogate ψ ↔
      ∀ (x : (t : Fin T) → Fin (k' t + 1) → ℝ) (c : Fin T → ℝ)
        (a : (t : Fin T) → Fin (k' t + 1)),
        ψ (fun t i ↦ x t i + c t) a = ψ x a := Iff.rfl

/-- Any separable product of relative-margin stagewise surrogates is a relative-margin multi-stage
surrogate. -/
theorem isRelativeMarginMultiSurrogate_separable {T : ℕ} {k' : Fin T → ℕ}
    {φ : (t : Fin T) → (Fin (k' t + 1) → ℝ) → Fin (k' t + 1) → ℝ}
    (hφ : ∀ t, Statistics.Classification.IsRelativeMarginSurrogate (φ t)) :
    IsRelativeMarginMultiSurrogate (separableSurrogate φ) := by
  intro x c a
  simp only [separableSurrogate_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  exact (Statistics.Classification.isRelativeMarginSurrogate_iff_shift_invariant.mp (hφ t))
    (x t) (c t) (a t)

/-! ### Population surrogate value functionals -/

namespace DynamicTreatmentSpace

variable {Ω : Type u} [MeasurableSpace Ω] {T : ℕ} {k : Fin T → ℕ}
  {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]

/-- Population IPW surrogate value functional of a class-score function `f` under a multi-stage
surrogate `ψ`. -/
noncomputable def surrogateValueFun (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) (f : M.ClassScore) : ℝ :=
  ∫ ω, ψ (fun t ↦ f t (M.history t ω)) (fun t ↦ M.action t ω) * M.ipwWeight ω ∂M.P

/-- Definitional expansion of `surrogateValueFun`. -/
theorem surrogateValueFun_def (M : DynamicTreatmentSpace Ω k H) (ψ : MultiStageSurrogate T k) :
    M.surrogateValueFun ψ =
      fun f ↦ ∫ ω, ψ (fun t ↦ f t (M.history t ω)) (fun t ↦ M.action t ω) * M.ipwWeight ω ∂M.P :=
  by rfl

/-- Evaluation of `surrogateValueFun` at `f`. -/
theorem surrogateValueFun_apply (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) (f : M.ClassScore) :
    M.surrogateValueFun ψ f =
      ∫ ω, ψ (fun t ↦ f t (M.history t ω)) (fun t ↦ M.action t ω) * M.ipwWeight ω ∂M.P := by rfl

/-- Optimal population surrogate value in `EReal` over all measurable class-score functions. -/
noncomputable def optimalSurrogateValue (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) : EReal :=
  ⨆ f : {f : M.ClassScore // M.IsMeasurableClassScore f}, (M.surrogateValueFun ψ f.1 : EReal)

/-- Definitional expansion of `optimalSurrogateValue`. -/
theorem optimalSurrogateValue_def (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    M.optimalSurrogateValue ψ =
      ⨆ f : {f : M.ClassScore // M.IsMeasurableClassScore f},
        (M.surrogateValueFun ψ f.1 : EReal) := by rfl

/-- Optimal real-valued population surrogate value over all measurable class-score functions. -/
noncomputable def optimalSurrogateValueReal (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) : ℝ :=
  sSup (Set.range fun f : {f : M.ClassScore // M.IsMeasurableClassScore f} ↦
    M.surrogateValueFun ψ f.1)

/-- Definitional expansion of `optimalSurrogateValueReal`. -/
theorem optimalSurrogateValueReal_def (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    M.optimalSurrogateValueReal ψ =
      sSup (Set.range fun f : {f : M.ClassScore // M.IsMeasurableClassScore f} ↦
        M.surrogateValueFun ψ f.1) := by rfl

/-- The population surrogate value under `discontinuousMultiSurrogate` coincides with
`scoreValueFun`. -/
theorem surrogateValueFun_discontinuousMultiSurrogate [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) (f : M.ClassScore) :
    M.surrogateValueFun discontinuousMultiSurrogate f = M.scoreValueFun f := by
  rw [surrogateValueFun_apply, scoreValueFun_apply, valueFun_apply]
  congr 1; ext ω; congr 1
  simp only [discontinuousMultiSurrogate_apply, policyIndicator_apply, policyOfScore_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases h : M.action t ω = Statistics.Classification.pred (f t (M.history t ω))
  · simp [h]
  · simp [h, Ne.symm h]

/-- Population IPW surrogate value functional evaluated on a reduced relative class-score function
`g` via `embedRelClassScore`. -/
noncomputable def relSurrogateValueFun {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) (g : M.RelClassScore) : ℝ :=
  M.surrogateValueFun ψ (M.embedRelClassScore g)

/-- Definitional expansion of `relSurrogateValueFun`. -/
theorem relSurrogateValueFun_def {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) :
    M.relSurrogateValueFun ψ = fun g ↦ M.surrogateValueFun ψ (M.embedRelClassScore g) := by rfl

/-- Evaluation of `relSurrogateValueFun` at `g`. -/
@[simp, grind =] theorem relSurrogateValueFun_apply {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) (g : M.RelClassScore) :
    M.relSurrogateValueFun ψ g = M.surrogateValueFun ψ (M.embedRelClassScore g) := by rfl

/-- Optimal population surrogate value in `EReal` over all measurable relative class-score
functions. -/
noncomputable def optimalRelSurrogateValue {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) : EReal :=
  ⨆ g : {g : M.RelClassScore // M.IsMeasurableRelClassScore g},
    (M.relSurrogateValueFun ψ g.1 : EReal)

/-- Definitional expansion of `optimalRelSurrogateValue`. -/
theorem optimalRelSurrogateValue_def {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) :
    M.optimalRelSurrogateValue ψ =
      ⨆ g : {g : M.RelClassScore // M.IsMeasurableRelClassScore g},
        (M.relSurrogateValueFun ψ g.1 : EReal) := by rfl

/-- For a separable surrogate whose stagewise factors admit relative-margin templates `Γ t`,
`relSurrogateValueFun` is the IPW integral of the template product. -/
theorem relSurrogateValueFun_separable_eq_template {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    {φ : (t : Fin T) → (Fin (k' t + 1) → ℝ) → Fin (k' t + 1) → ℝ}
    {Γ : (t : Fin T) → (Fin (k' t) → ℝ) → Fin (k' t + 1) → ℝ}
    (hΓ : ∀ t, Statistics.Classification.HasRelativeMarginTemplate (φ t) (Γ t))
    (g : M.RelClassScore) :
    M.relSurrogateValueFun (separableSurrogate φ) g =
      ∫ ω, (∏ t : Fin T, Γ t (g t (M.history t ω)) (M.action t ω)) * M.ipwWeight ω ∂M.P := by
  rw [relSurrogateValueFun_apply, surrogateValueFun_apply]
  congr 1; ext ω; congr 1
  simp only [separableSurrogate_apply, embedRelClassScore_apply]
  exact Finset.prod_congr rfl fun t _ ↦ (hΓ t).apply_embedRelScore _ _

/-- For any relative-margin multi-stage surrogate `ψ`, optimizing over measurable relative class
scores achieves the same extended-real supremum as optimizing over all measurable full class
scores. -/
theorem optimalRelSurrogateValue_eq_optimalSurrogateValue {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    {ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)}
    (hψ : IsRelativeMarginMultiSurrogate ψ) :
    M.optimalRelSurrogateValue ψ = M.optimalSurrogateValue ψ := by
  rw [optimalRelSurrogateValue_def, optimalSurrogateValue_def]
  apply le_antisymm
  · refine iSup_le fun ⟨g, hg⟩ ↦ ?_
    rw [relSurrogateValueFun_apply]
    exact le_iSup (fun f : {f : M.ClassScore // M.IsMeasurableClassScore f} ↦
      (M.surrogateValueFun ψ f.1 : EReal)) ⟨M.embedRelClassScore g, hg.embedRelClassScore⟩
  · refine iSup_le fun ⟨f, hf⟩ ↦ ?_
    have hval : M.surrogateValueFun ψ f = M.relSurrogateValueFun ψ (M.relDiffClassScore f) := by
      rw [relSurrogateValueFun_apply, surrogateValueFun_apply, surrogateValueFun_apply]
      congr 1; ext ω; congr 1
      have hshift :
          (fun t ↦ M.embedRelClassScore (M.relDiffClassScore f) t (M.history t ω)) =
          fun t i ↦ f t (M.history t ω) i + (-f t (M.history t ω) 0) := by
        funext t
        simp only [embedRelClassScore_apply, relDiffClassScore_apply]
        exact Statistics.Classification.embedRelScore_relDiffFirst (f t (M.history t ω))
      rw [hshift]
      exact (hψ (fun t ↦ f t (M.history t ω)) (fun t ↦ -f t (M.history t ω) 0)
        (fun t ↦ M.action t ω)).symm
    rw [hval]
    exact le_iSup (fun g : {g : M.RelClassScore // M.IsMeasurableRelClassScore g} ↦
      (M.relSurrogateValueFun ψ g.1 : EReal)) ⟨M.relDiffClassScore f, hf.relDiffClassScore⟩

/-! ### Empirical IPW and surrogate value functionals -/

/-- Empirical IPW value estimator of a policy `d` on a sample `D : Fin n → Ω` of `n` trajectories.
-/
noncomputable def empiricalValueFun (M : DynamicTreatmentSpace Ω k H) {n : ℕ}
    (D : Fin n → Ω) (d : M.Policy) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, M.policyIndicator d (D i) * M.ipwWeight (D i)

/-- Definitional expansion of `empiricalValueFun`. -/
theorem empiricalValueFun_def (M : DynamicTreatmentSpace Ω k H) {n : ℕ} (D : Fin n → Ω) :
    M.empiricalValueFun D =
      fun d ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, M.policyIndicator d (D i) * M.ipwWeight (D i) := by rfl

/-- Evaluation of `empiricalValueFun` at `d`. -/
theorem empiricalValueFun_apply (M : DynamicTreatmentSpace Ω k H) {n : ℕ}
    (D : Fin n → Ω) (d : M.Policy) :
    M.empiricalValueFun D d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, M.policyIndicator d (D i) * M.ipwWeight (D i) := by rfl

/-- Empirical IPW value estimator of the policy induced by a class-score function `f`. -/
noncomputable def empiricalScoreValueFun [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    {n : ℕ} (D : Fin n → Ω) (f : M.ClassScore) : ℝ :=
  M.empiricalValueFun D (M.policyOfScore f)

/-- Definitional expansion of `empiricalScoreValueFun`. -/
theorem empiricalScoreValueFun_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    {n : ℕ} (D : Fin n → Ω) :
    M.empiricalScoreValueFun D = fun f ↦ M.empiricalValueFun D (M.policyOfScore f) := by rfl

/-- Evaluation of `empiricalScoreValueFun` at `f`. -/
@[simp, grind =] theorem empiricalScoreValueFun_apply [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) {n : ℕ} (D : Fin n → Ω) (f : M.ClassScore) :
    M.empiricalScoreValueFun D f = M.empiricalValueFun D (M.policyOfScore f) := by rfl

/-- Empirical IPW surrogate value estimator of a class-score function `f` on a sample `D` under a
multi-stage surrogate `ψ`. -/
noncomputable def empiricalSurrogateValueFun (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) {n : ℕ} (D : Fin n → Ω) (f : M.ClassScore) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ψ (fun t ↦ f t (M.history t (D i))) (fun t ↦ M.action t (D i)) * M.ipwWeight (D i)

/-- Definitional expansion of `empiricalSurrogateValueFun`. -/
theorem empiricalSurrogateValueFun_def (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) {n : ℕ} (D : Fin n → Ω) :
    M.empiricalSurrogateValueFun ψ D =
      fun f ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ψ (fun t ↦ f t (M.history t (D i))) (fun t ↦ M.action t (D i)) * M.ipwWeight (D i) := by
  rfl

/-- Evaluation of `empiricalSurrogateValueFun` at `f`. -/
theorem empiricalSurrogateValueFun_apply (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) {n : ℕ} (D : Fin n → Ω) (f : M.ClassScore) :
    M.empiricalSurrogateValueFun ψ D f =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ψ (fun t ↦ f t (M.history t (D i))) (fun t ↦ M.action t (D i)) * M.ipwWeight (D i) := by
  rfl

/-- Empirical IPW surrogate value estimator evaluated on a reduced relative class-score function
`g` via `embedRelClassScore`. -/
noncomputable def empiricalRelSurrogateValueFun {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) {n : ℕ} (D : Fin n → Ω)
    (g : M.RelClassScore) : ℝ :=
  M.empiricalSurrogateValueFun ψ D (M.embedRelClassScore g)

/-- Definitional expansion of `empiricalRelSurrogateValueFun`. -/
theorem empiricalRelSurrogateValueFun_def {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) {n : ℕ} (D : Fin n → Ω) :
    M.empiricalRelSurrogateValueFun ψ D =
      fun g ↦ M.empiricalSurrogateValueFun ψ D (M.embedRelClassScore g) := by rfl

/-- Evaluation of `empiricalRelSurrogateValueFun` at `g`. -/
@[simp, grind =] theorem empiricalRelSurrogateValueFun_apply {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    (ψ : MultiStageSurrogate T (fun t ↦ k' t + 1)) {n : ℕ} (D : Fin n → Ω)
    (g : M.RelClassScore) :
    M.empiricalRelSurrogateValueFun ψ D g =
      M.empiricalSurrogateValueFun ψ D (M.embedRelClassScore g) := by rfl

/-- The empirical surrogate value under `discontinuousMultiSurrogate` coincides with
`empiricalScoreValueFun`. -/
theorem empiricalSurrogateValueFun_discontinuousMultiSurrogate [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) {n : ℕ} (D : Fin n → Ω) (f : M.ClassScore) :
    M.empiricalSurrogateValueFun discontinuousMultiSurrogate D f =
      M.empiricalScoreValueFun D f := by
  rw [empiricalSurrogateValueFun_apply, empiricalScoreValueFun_apply, empiricalValueFun_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [discontinuousMultiSurrogate_apply, policyIndicator_apply, policyOfScore_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases h : M.action t (D i) = Statistics.Classification.pred (f t (M.history t (D i)))
  · simp [h]
  · simp [h, Ne.symm h]

/-- For a separable surrogate whose stagewise factors admit relative-margin templates `Γ t`,
`empiricalRelSurrogateValueFun` is the empirical average of the IPW-weighted template product. -/
theorem empiricalRelSurrogateValueFun_separable_eq_template {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H)
    {φ : (t : Fin T) → (Fin (k' t + 1) → ℝ) → Fin (k' t + 1) → ℝ}
    {Γ : (t : Fin T) → (Fin (k' t) → ℝ) → Fin (k' t + 1) → ℝ}
    (hΓ : ∀ t, Statistics.Classification.HasRelativeMarginTemplate (φ t) (Γ t))
    {n : ℕ} (D : Fin n → Ω) (g : M.RelClassScore) :
    M.empiricalRelSurrogateValueFun (separableSurrogate φ) D g =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∏ t : Fin T, Γ t (g t (M.history t (D i))) (M.action t (D i))) * M.ipwWeight (D i) := by
  rw [empiricalRelSurrogateValueFun_apply, empiricalSurrogateValueFun_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [separableSurrogate_apply, embedRelClassScore_apply]
  exact Finset.prod_congr rfl fun t _ ↦ (hΓ t).apply_embedRelScore _ _

/-! ### DTR Fisher consistency -/

/-- Sequential DTR Fisher consistency of a multi-stage surrogate `ψ` at a dynamic treatment space
`M`: every measurable sequence of class-score functions whose surrogate value converges to
`optimalSurrogateValue ψ` in `EReal` has score value converging to `optimalValue` in `ℝ`. -/
def IsFisherConsistentAt [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) : Prop :=
  ∀ f : ℕ → M.ClassScore, (∀ m, M.IsMeasurableClassScore (f m)) →
    Filter.Tendsto (fun m ↦ (M.surrogateValueFun ψ (f m) : EReal)) Filter.atTop
      (nhds (M.optimalSurrogateValue ψ)) →
    Filter.Tendsto (fun m ↦ M.scoreValueFun (f m)) Filter.atTop (nhds M.optimalValue)

/-- Definitional expansion of `IsFisherConsistentAt`. -/
theorem isFisherConsistentAt_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    M.IsFisherConsistentAt ψ ↔
      ∀ f : ℕ → M.ClassScore, (∀ m, M.IsMeasurableClassScore (f m)) →
        Filter.Tendsto (fun m ↦ (M.surrogateValueFun ψ (f m) : EReal)) Filter.atTop
          (nhds (M.optimalSurrogateValue ψ)) →
        Filter.Tendsto (fun m ↦ M.scoreValueFun (f m)) Filter.atTop (nhds M.optimalValue) :=
  Iff.rfl

/-- Characterization of `IsFisherConsistentAt`. -/
theorem isFisherConsistentAt_iff [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    M.IsFisherConsistentAt ψ ↔
      ∀ f : ℕ → M.ClassScore, (∀ m, M.IsMeasurableClassScore (f m)) →
        Filter.Tendsto (fun m ↦ (M.surrogateValueFun ψ (f m) : EReal)) Filter.atTop
          (nhds (M.optimalSurrogateValue ψ)) →
        Filter.Tendsto (fun m ↦ M.scoreValueFun (f m)) Filter.atTop (nhds M.optimalValue) :=
  Iff.rfl

end DynamicTreatmentSpace

/-- DTR Fisher consistency of a multi-stage surrogate `ψ` over a class `C` of dynamic treatment
spaces. -/
def IsDTRFisherConsistent {T : ℕ} {k : Fin T → ℕ} [∀ t, NeZero (k t)]
    (ψ : MultiStageSurrogate T k)
    (C : ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)],
      DynamicTreatmentSpace Ω k H → Prop) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]
    (M : DynamicTreatmentSpace Ω k H), C M → M.IsFisherConsistentAt ψ

/-- Definitional expansion of `IsDTRFisherConsistent`. -/
theorem isDTRFisherConsistent_def {T : ℕ} {k : Fin T → ℕ} [∀ t, NeZero (k t)]
    (ψ : MultiStageSurrogate T k)
    (C : ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)],
      DynamicTreatmentSpace Ω k H → Prop) :
    IsDTRFisherConsistent.{u, v} ψ C ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]
        (M : DynamicTreatmentSpace Ω k H), C M → M.IsFisherConsistentAt ψ := Iff.rfl

/-- Simp characterization of `IsDTRFisherConsistent`. -/
@[simp, grind =] theorem isDTRFisherConsistent_iff {T : ℕ} {k : Fin T → ℕ} [∀ t, NeZero (k t)]
    {ψ : MultiStageSurrogate T k}
    {C : ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)],
      DynamicTreatmentSpace Ω k H → Prop} :
    IsDTRFisherConsistent.{u, v} ψ C ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]
        (M : DynamicTreatmentSpace Ω k H), C M → M.IsFisherConsistentAt ψ := Iff.rfl

/-- Single-stage DTR Fisher consistency of a multiclass surrogate `φ` over a class `C` of
single-stage dynamic treatment spaces. -/
def IsSingleStageFisherConsistent {k : ℕ} [NeZero k] (φ : (Fin k → ℝ) → Fin k → ℝ)
    (C : ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin 1 → Type v} [∀ t, MeasurableSpace (H t)],
      DynamicTreatmentSpace Ω (fun _ ↦ k) H → Prop) : Prop :=
  IsDTRFisherConsistent.{u, v} (separableSurrogate (T := 1) (k := fun _ ↦ k) (fun _ ↦ φ)) C

/-- Definitional expansion of `IsSingleStageFisherConsistent`. -/
theorem isSingleStageFisherConsistent_def {k : ℕ} [NeZero k] (φ : (Fin k → ℝ) → Fin k → ℝ)
    (C : ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin 1 → Type v} [∀ t, MeasurableSpace (H t)],
      DynamicTreatmentSpace Ω (fun _ ↦ k) H → Prop) :
    IsSingleStageFisherConsistent.{u, v} φ C ↔
      IsDTRFisherConsistent.{u, v} (separableSurrogate (T := 1) (k := fun _ ↦ k) (fun _ ↦ φ)) C :=
  Iff.rfl

/-- Characterization of `IsSingleStageFisherConsistent`. -/
theorem isSingleStageFisherConsistent_iff {k : ℕ} [NeZero k] {φ : (Fin k → ℝ) → Fin k → ℝ}
    {C : ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Fin 1 → Type v} [∀ t, MeasurableSpace (H t)],
      DynamicTreatmentSpace Ω (fun _ ↦ k) H → Prop} :
    IsSingleStageFisherConsistent.{u, v} φ C ↔
      IsDTRFisherConsistent.{u, v} (separableSurrogate (T := 1) (k := fun _ ↦ k) (fun _ ↦ φ)) C :=
  Iff.rfl

/-! ### Single-stage IPW surrogate risk identity -/

namespace DynamicTreatmentSpace

variable {Ω : Type u} [MeasurableSpace Ω] {T : ℕ} {k : Fin T → ℕ}
  {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]

private theorem measure_preimage_eq_zero_of_inter_action_eq_zero
    {M : DynamicTreatmentSpace Ω k H}
    (hpos : M.SatisfiesPositivity) (t : Fin T) (a : Fin (k t)) {E : Set (H t)}
    (hE : MeasurableSet E)
    (hzero : M.P ((M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}) = 0) :
    M.P ((M.history t) ⁻¹' E) = 0 := by
  obtain ⟨Cπ, hCπ_pos, _, hprop⟩ := M.satisfiesPositivity_iff.mp hpos
  let S : Set Ω := (M.action t) ⁻¹' {a}
  have hS : MeasurableSet S := M.measurable_action t (measurableSet_singleton a)
  have hpre : MeasurableSet ((M.history t) ⁻¹' E) := M.measurable_history t hE
  have hlhs_zero :
      ∫ ω in (M.history t) ⁻¹' E, (if M.action t ω = a then (1 : ℝ) else 0) ∂M.P = 0 := by
    have hind : (fun ω ↦ if M.action t ω = a then (1 : ℝ) else 0) =
        S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : M.action t ω = a <;> simp [S, hω]
    rw [hind, integral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]
    simp [Measure.real, S, hzero]
  have hp_int : IntegrableOn (fun ω ↦ M.propensity t (M.history t ω) a)
      ((M.history t) ⁻¹' E) M.P :=
    (M.integrable_of_abs_le (C := 1) ((M.measurable_propensity t a).comp (M.measurable_history t))
      fun ω ↦ by
        rw [Function.comp_apply, abs_of_nonneg (M.propensity_nonneg t (M.history t ω) a)]
        exact M.propensity_le_one t (M.history t ω) a).integrableOn
  have hge : Cπ * M.P.real ((M.history t) ⁻¹' E) ≤ 0 := by
    calc Cπ * M.P.real ((M.history t) ⁻¹' E)
        = ∫ _ω in (M.history t) ⁻¹' E, Cπ ∂M.P := by simp [mul_comm]
      _ ≤ ∫ ω in (M.history t) ⁻¹' E, M.propensity t (M.history t ω) a ∂M.P :=
          setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top M.P _).ne)) hp_int hpre
            fun ω _ ↦ (hprop t (M.history t ω) a).le
      _ = 0 := by rw [← M.propensity_spec t a E hE, hlhs_zero]
  have hreal_zero : M.P.real ((M.history t) ⁻¹' E) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hge hCπ_pos) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal_zero).resolve_right (measure_lt_top M.P _).ne

private theorem ae_le_of_isCondExp {M : DynamicTreatmentSpace Ω k H}
    (hpos : M.SatisfiesPositivity) {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C : ℝ}
    (hZ_bdd : ∀ ω, |Z ω| ≤ C) {t : Fin T} {q : H t → Fin (k t) → ℝ}
    (hq : M.IsCondExpGivenHistoryAction Z t q) (a : Fin (k t)) :
    ∀ᵐ ω ∂M.P, q (M.history t ω) a ≤ C := by
  obtain ⟨hq_meas_all, hq_int_eq⟩ := (M.isCondExpGivenHistoryAction_iff Z t q).mp hq
  have hq_meas : Measurable (fun h ↦ q h a) := hq_meas_all a
  have hS : MeasurableSet ((M.action t) ⁻¹' {a}) :=
    M.measurable_action t (measurableSet_singleton a)
  have hC0 : 0 ≤ C := by
    have := M.nonempty_omega
    exact (abs_nonneg (Z (Classical.arbitrary Ω))).trans (hZ_bdd _)
  have hgt_zero : M.P ((M.history t) ⁻¹' {h : H t | C < q h a}) = 0 := by
    refine M.measure_preimage_eq_zero_of_inter_action_eq_zero hpos t a
      (measurableSet_lt measurable_const hq_meas) ?_
    have hunion : {h : H t | C < q h a} = ⋃ n : ℕ, {h : H t | C < q h a ∧ q h a ≤ n} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hgt
        obtain ⟨n, hn⟩ := exists_nat_ge (q h a)
        exact ⟨n, hgt, hn⟩
      · rintro ⟨_, hgt, _⟩
        exact hgt
    rw [hunion, Set.preimage_iUnion, Set.iUnion_inter]
    refine measure_iUnion_null fun n ↦ ?_
    let En : Set (H t) := {h : H t | C < q h a ∧ q h a ≤ n}
    have hEn : MeasurableSet En :=
      (measurableSet_lt measurable_const hq_meas).inter (measurableSet_le hq_meas measurable_const)
    let Sn : Set Ω := (M.history t) ⁻¹' En ∩ (M.action t) ⁻¹' {a}
    have hSn : MeasurableSet Sn := (M.measurable_history t hEn).inter hS
    have hZ_int : IntegrableOn Z Sn M.P := (M.integrable_of_abs_le hZ_meas hZ_bdd).integrableOn
    have hq_int : IntegrableOn (fun ω ↦ q (M.history t ω) a) Sn M.P := by
      refine IntegrableOn.of_bound (measure_lt_top M.P Sn)
        (hq_meas.comp (M.measurable_history t)).aestronglyMeasurable (max C n) ?_
      filter_upwards [ae_restrict_mem hSn] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hC0.trans hω.1.1.le)]
      exact hω.1.2.trans (le_max_right C n)
    have hdiff_zero : ∫ ω in Sn, (q (M.history t ω) a - Z ω) ∂M.P = 0 := by
      rw [integral_sub hq_int hZ_int, hq_int_eq a En hEn, sub_self]
    have hdiff_ae : (fun ω ↦ q (M.history t ω) a - Z ω) =ᵐ[M.P.restrict Sn] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hq_int.sub hZ_int)).mp hdiff_zero
      filter_upwards [ae_restrict_mem hSn] with ω hω
      have hle : Z ω ≤ C := (le_abs_self (Z ω)).trans (hZ_bdd ω)
      change 0 ≤ q (M.history t ω) a - Z ω
      linarith [hω.1.1]
    have hfalse : ∀ᵐ ω ∂(M.P.restrict Sn), False := by
      filter_upwards [ae_restrict_mem hSn, hdiff_ae] with ω hω h0
      have hle : Z ω ≤ C := (le_abs_self (Z ω)).trans (hZ_bdd ω)
      have h0' : q (M.history t ω) a - Z ω = 0 := h0
      linarith [hω.1.1]
    have hSn0 : M.P Sn = 0 := by
      have := ae_iff.mp hfalse
      simpa [Measure.restrict_apply_univ] using this
    exact hSn0
  rw [ae_iff]; simpa [not_le] using hgt_zero

private theorem ae_abs_le_of_isCondExpGivenHistoryAction {M : DynamicTreatmentSpace Ω k H}
    (hpos : M.SatisfiesPositivity) {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C : ℝ}
    (hZ_bdd : ∀ ω, |Z ω| ≤ C) {t : Fin T} {q : H t → Fin (k t) → ℝ}
    (hq : M.IsCondExpGivenHistoryAction Z t q) (a : Fin (k t)) :
    ∀ᵐ ω ∂M.P, |q (M.history t ω) a| ≤ C := by
  obtain ⟨hq_meas_all, hq_int_eq⟩ := (M.isCondExpGivenHistoryAction_iff Z t q).mp hq
  have h1 := M.ae_le_of_isCondExp hpos hZ_meas hZ_bdd hq a
  have hneg : M.IsCondExpGivenHistoryAction (fun ω ↦ -Z ω) t (fun h b ↦ -q h b) :=
    (M.isCondExpGivenHistoryAction_iff _ t _).mpr
      ⟨fun b ↦ (hq_meas_all b).neg, fun b E hE ↦ by
        rw [integral_neg, integral_neg, hq_int_eq b E hE]⟩
  have h2 := M.ae_le_of_isCondExp hpos hZ_meas.neg (fun ω ↦ by simpa using hZ_bdd ω) hneg a
  filter_upwards [h1, h2] with ω hω1 hω2
  exact abs_le.mpr ⟨by linarith, hω1⟩

private theorem setIntegral_mul_eq_condExp_mul {M : DynamicTreatmentSpace Ω k H}
    (hpos : M.SatisfiesPositivity) {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C : ℝ}
    (hZ_bdd : ∀ ω, |Z ω| ≤ C) {t : Fin T} {q : H t → Fin (k t) → ℝ}
    (hq : M.IsCondExpGivenHistoryAction Z t q) (a : Fin (k t))
    {w : H t → ℝ} (hw_meas : Measurable w) (hw_bdd : ∃ Cw : ℝ, ∀ h, |w h| ≤ Cw) :
    ∫ ω in (M.action t) ⁻¹' {a}, Z ω * w (M.history t ω) ∂M.P =
      ∫ ω in (M.action t) ⁻¹' {a}, q (M.history t ω) a * w (M.history t ω) ∂M.P := by
  obtain ⟨hq_meas_all, hq_int_eq⟩ := (M.isCondExpGivenHistoryAction_iff Z t q).mp hq
  let S : Set Ω := (M.action t) ⁻¹' {a}
  have hS : MeasurableSet S := M.measurable_action t (measurableSet_singleton a)
  have hC0 : 0 ≤ C := by
    have := M.nonempty_omega; exact (abs_nonneg (Z (Classical.arbitrary Ω))).trans (hZ_bdd _)
  let qC : H t → ℝ := fun h ↦ max (-C) (min C (q h a))
  have hqC_meas : Measurable qC := measurable_const.max (measurable_const.min (hq_meas_all a))
  have hqC_ae : ∀ᵐ ω ∂M.P, qC (M.history t ω) = q (M.history t ω) a := by
    filter_upwards [M.ae_abs_le_of_isCondExpGivenHistoryAction hpos hZ_meas hZ_bdd hq a] with ω hω
    have hp := abs_le.mp hω
    simp [qC, min_eq_right hp.2, max_eq_right hp.1]
  have hqC_bdd : ∀ h, |qC h| ≤ C := fun h ↦
    abs_le.mpr ⟨le_max_left (-C) _, max_le (by linarith) (min_le_left C _)⟩
  have hZ_nn : ∀ ω, 0 ≤ Z ω + C := fun ω ↦ by linarith [neg_le_of_abs_le (hZ_bdd ω)]
  have hqC_nn : ∀ h, 0 ≤ qC h + C := fun h ↦ by linarith [neg_le_of_abs_le (hqC_bdd h)]
  let fZ : Ω → ℝ := fun ω ↦ Z ω + C
  let fq : Ω → ℝ := fun ω ↦ qC (M.history t ω) + C
  have hfZ_meas : Measurable fZ := hZ_meas.add measurable_const
  have hfq_meas : Measurable fq := (hqC_meas.comp (M.measurable_history t)).add measurable_const
  let ν₁ : Measure (H t) :=
    ((M.P.restrict S).withDensity (fun ω ↦ ENNReal.ofReal (fZ ω))).map (M.history t)
  let ν₂ : Measure (H t) :=
    ((M.P.restrict S).withDensity (fun ω ↦ ENNReal.ofReal (fq ω))).map (M.history t)
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext fun E hE ↦ ?_
    have hpre : MeasurableSet ((M.history t) ⁻¹' E) := M.measurable_history t hE
    rw [Measure.map_apply (M.measurable_history t) hE,
      Measure.map_apply (M.measurable_history t) hE,
      withDensity_apply _ hpre, withDensity_apply _ hpre, Measure.restrict_restrict hpre]
    have hZ_int : IntegrableOn fZ ((M.history t) ⁻¹' E ∩ S) M.P :=
      (M.integrable_of_abs_le (C := 2 * C) hfZ_meas fun ω ↦ by
        rw [abs_of_nonneg (hZ_nn ω)]; linarith [(le_abs_self (Z ω)).trans (hZ_bdd ω)]).integrableOn
    have hq_int : IntegrableOn fq ((M.history t) ⁻¹' E ∩ S) M.P :=
      (M.integrable_of_abs_le (C := 2 * C) hfq_meas fun ω ↦ by
        rw [abs_of_nonneg (hqC_nn (M.history t ω))]
        linarith [(le_abs_self (qC (M.history t ω))).trans (hqC_bdd _)]).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (Filter.Eventually.of_forall hZ_nn),
      ← ofReal_integral_eq_lintegral_ofReal hq_int
        (Filter.Eventually.of_forall fun ω ↦ hqC_nn (M.history t ω))]
    congr 1
    have hc_int : IntegrableOn (fun _ : Ω ↦ C) ((M.history t) ⁻¹' E ∩ S) M.P :=
      integrableOn_const (hs := (measure_lt_top M.P _).ne)
    dsimp only [fZ, fq]
    have hqC_int : IntegrableOn (fun ω ↦ qC (M.history t ω)) ((M.history t) ⁻¹' E ∩ S) M.P :=
      (M.integrable_of_abs_le (f := fun ω ↦ qC (M.history t ω))
        (hqC_meas.comp (M.measurable_history t)) (fun ω ↦ hqC_bdd (M.history t ω))).integrableOn
    rw [integral_add (M.integrable_of_abs_le hZ_meas hZ_bdd).integrableOn hc_int,
      integral_add hqC_int hc_int]
    congr 1
    rw [hq_int_eq a E hE]
    refine setIntegral_congr_ae (hpre.inter hS) ?_
    filter_upwards [hqC_ae] with ω hω _; exact hω.symm
  have hlhs : ∫ h, w h ∂ν₁ = ∫ ω in S, fZ ω * w (M.history t ω) ∂M.P := by
    rw [integral_map (M.measurable_history t).aemeasurable hw_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hfZ_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext ω; rw [ENNReal.toReal_ofReal (hZ_nn ω), smul_eq_mul]
  have hrhs : ∫ h, w h ∂ν₂ = ∫ ω in S, fq ω * w (M.history t ω) ∂M.P := by
    rw [integral_map (M.measurable_history t).aemeasurable hw_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hfq_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext ω; rw [ENNReal.toReal_ofReal (hqC_nn (M.history t ω)), smul_eq_mul]
  have hshift_eq : ∫ ω in S, fZ ω * w (M.history t ω) ∂M.P =
      ∫ ω in S, fq ω * w (M.history t ω) ∂M.P :=
    hlhs.symm.trans ((by rw [hν_eq] : ∫ h, w h ∂ν₁ = ∫ h, w h ∂ν₂).trans hrhs)
  obtain ⟨Cw, hCw⟩ := hw_bdd
  have hZw_int : IntegrableOn (fun ω ↦ Z ω * w (M.history t ω)) S M.P :=
    (M.integrable_of_abs_le (C := C * Cw) (hZ_meas.mul (hw_meas.comp (M.measurable_history t)))
      fun ω ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, abs_mul]
        exact mul_le_mul (hZ_bdd ω) (hCw _) (abs_nonneg _) hC0).integrableOn
  have hqCw_int : IntegrableOn (fun ω ↦ qC (M.history t ω) * w (M.history t ω)) S M.P :=
    (M.integrable_of_abs_le (C := C * Cw)
      ((hqC_meas.comp (M.measurable_history t)).mul (hw_meas.comp (M.measurable_history t)))
      fun ω ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, abs_mul]
        exact mul_le_mul (hqC_bdd _) (hCw _) (abs_nonneg _) hC0).integrableOn
  have hCw_int : IntegrableOn (fun ω ↦ C * w (M.history t ω)) S M.P :=
    (M.integrable_of_abs_le (C := C * Cw)
      (measurable_const.mul (hw_meas.comp (M.measurable_history t))) fun ω ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, abs_mul, abs_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_left (hCw _) hC0).integrableOn
  simp only [fZ, fq, add_mul] at hshift_eq
  rw [integral_add hZw_int hCw_int, integral_add hqCw_int hCw_int] at hshift_eq
  rw [add_right_cancel hshift_eq]
  refine setIntegral_congr_ae hS ?_
  filter_upwards [hqC_ae] with ω hω _; rw [hω]

/-- Single-stage IPW surrogate risk identity: weighting a bounded measurable outcome `Z` with
conditional expectation `q = E[Z | H_t, A_t]` against a bounded measurable surrogate `φ` via
inverse propensity scores yields the expected conditional surrogate risk. -/
theorem integral_ipw_singleStage_eq_surrogateRisk (M : DynamicTreatmentSpace Ω k H) (t : Fin T)
    (hpos : M.SatisfiesPositivity)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ C_Z : ℝ, ∀ ω, |Z ω| ≤ C_Z)
    {q : H t → Fin (k t) → ℝ} (hq : M.IsCondExpGivenHistoryAction Z t q)
    {φ : (Fin (k t) → ℝ) → Fin (k t) → ℝ} (hφ_meas : ∀ a, Measurable (fun x ↦ φ x a))
    (hφ_bdd : ∃ C_φ : ℝ, ∀ x a, |φ x a| ≤ C_φ)
    {f : H t → Fin (k t) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, Z ω * (φ (f (M.history t ω)) (M.action t ω) /
        M.propensity t (M.history t ω) (M.action t ω)) ∂M.P =
      ∫ ω, Statistics.Classification.surrogateRisk φ (f (M.history t ω))
        (q (M.history t ω)) ∂M.P := by
  obtain ⟨Cπ, hCπ_pos, _, hprop⟩ := M.satisfiesPositivity_iff.mp hpos
  obtain ⟨hq_meas_all, _⟩ := (M.isCondExpGivenHistoryAction_iff Z t q).mp hq
  obtain ⟨C_Z, hC_Z⟩ := hZ_bdd
  obtain ⟨C_φ, hC_φ⟩ := hφ_bdd
  have := M.nonempty_omega
  have hC_Z0 : 0 ≤ C_Z := (abs_nonneg (Z (Classical.arbitrary Ω))).trans (hC_Z _)
  have hC_φ0 : 0 ≤ C_φ :=
    (abs_nonneg (φ 0 (M.action t (Classical.arbitrary Ω)))).trans (hC_φ 0 _)
  let termL : Fin (k t) → Ω → ℝ := fun a ω ↦
    (if M.action t ω = a then (1 : ℝ) else 0) *
      (Z ω * (φ (f (M.history t ω)) a / M.propensity t (M.history t ω) a))
  have hlhs_sum : ∀ ω : Ω,
      Z ω * (φ (f (M.history t ω)) (M.action t ω) /
          M.propensity t (M.history t ω) (M.action t ω)) =
        ∑ a : Fin (k t), termL a ω := fun ω ↦ by
    rw [Finset.sum_eq_single (M.action t ω)]
    · simp [termL]
    · intro a _ ha; simp [termL, ha.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hdiv_bdd : ∀ (a : Fin (k t)) (h : H t),
      |φ (f h) a / M.propensity t h a| ≤ C_φ / Cπ := fun a h ↦ by
    have hp_pos : 0 < M.propensity t h a := hCπ_pos.trans (hprop t h a)
    rw [abs_div, abs_of_pos hp_pos]
    exact (div_le_div_of_nonneg_right (hC_φ _ a) hp_pos.le).trans
      (div_le_div_of_nonneg_left hC_φ0 hCπ_pos (hprop t h a).le)
  have htermL_int : ∀ a : Fin (k t), Integrable (termL a) M.P := fun a ↦ by
    have hS : MeasurableSet ((M.action t) ⁻¹' {a}) :=
      M.measurable_action t (measurableSet_singleton a)
    have hmeas : Measurable (termL a) :=
      (measurable_const.ite hS measurable_const).mul
        (hZ_meas.mul ((((hφ_meas a).comp hf_meas).div
          (M.measurable_propensity t a)).comp (M.measurable_history t)))
    refine M.integrable_of_abs_le (C := C_Z * (C_φ / Cπ)) hmeas fun ω ↦ ?_
    simp only [termL, abs_mul]
    have hind_le : |(if M.action t ω = a then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    exact (mul_le_mul hind_le
      (mul_le_mul (hC_Z ω) (hdiv_bdd a (M.history t ω)) (abs_nonneg _) hC_Z0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
  have htermR_int : ∀ a : Fin (k t),
      Integrable (fun ω ↦ q (M.history t ω) a * φ (f (M.history t ω)) a) M.P := fun a ↦ by
    have hq_ae := M.ae_abs_le_of_isCondExpGivenHistoryAction hpos hZ_meas hC_Z hq a
    refine Integrable.of_bound
      (((hq_meas_all a).comp (M.measurable_history t)).mul
        (((hφ_meas a).comp hf_meas).comp (M.measurable_history t))).aestronglyMeasurable
      (C_Z * C_φ) ?_
    filter_upwards [hq_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hω (hC_φ _ a) (abs_nonneg _) hC_Z0
  have hstep : ∀ a : Fin (k t),
      ∫ ω, termL a ω ∂M.P = ∫ ω, q (M.history t ω) a * φ (f (M.history t ω)) a ∂M.P := fun a ↦ by
    let w : H t → ℝ := fun h ↦ φ (f h) a / M.propensity t h a
    have hw_meas : Measurable w := ((hφ_meas a).comp hf_meas).div (M.measurable_propensity t a)
    let S : Set Ω := (M.action t) ⁻¹' {a}
    have hS : MeasurableSet S := M.measurable_action t (measurableSet_singleton a)
    let qC : H t → ℝ := fun h ↦ max (-C_Z) (min C_Z (q h a))
    have hqC_meas : Measurable qC := measurable_const.max (measurable_const.min (hq_meas_all a))
    have hqC_ae : ∀ᵐ ω ∂M.P, qC (M.history t ω) = q (M.history t ω) a := by
      filter_upwards [M.ae_abs_le_of_isCondExpGivenHistoryAction hpos hZ_meas hC_Z hq a] with ω hω
      have hp := abs_le.mp hω; simp [qC, min_eq_right hp.2, max_eq_right hp.1]
    have h1 : ∫ ω, termL a ω ∂M.P = ∫ ω in S, Z ω * w (M.history t ω) ∂M.P := by
      rw [← integral_indicator hS]
      congr 1; ext ω; by_cases hω : M.action t ω = a <;> simp [termL, S, w, hω]
    have h2 := M.setIntegral_mul_eq_condExp_mul hpos hZ_meas hC_Z hq a hw_meas
      ⟨C_φ / Cπ, hdiv_bdd a⟩
    have h3 : ∫ ω in S, q (M.history t ω) a * w (M.history t ω) ∂M.P =
        ∫ ω, (qC (M.history t ω) * w (M.history t ω)) *
          (if M.action t ω = a then (1 : ℝ) else 0) ∂M.P := by
      have hcongr : ∫ ω in S, q (M.history t ω) a * w (M.history t ω) ∂M.P =
          ∫ ω in S, qC (M.history t ω) * w (M.history t ω) ∂M.P := by
        refine setIntegral_congr_ae hS ?_
        filter_upwards [hqC_ae] with ω hω _
        rw [hω]
      rw [hcongr, ← integral_indicator hS]
      congr 1; ext ω; by_cases hω : M.action t ω = a <;> simp [S, hω]
    have h4 := M.integral_mul_indicator_eq_propensity t a (g := fun h ↦ qC h * w h)
      (hqC_meas.mul hw_meas)
    have h5 : ∫ ω, (qC (M.history t ω) * w (M.history t ω)) *
          M.propensity t (M.history t ω) a ∂M.P =
        ∫ ω, q (M.history t ω) a * φ (f (M.history t ω)) a ∂M.P := by
      refine integral_congr_ae (hqC_ae.mono fun ω hω ↦ ?_)
      have hp_ne : M.propensity t (M.history t ω) a ≠ 0 := (hCπ_pos.trans (hprop t _ a)).ne'
      dsimp only; rw [hω]; simp only [w]; field_simp [hp_ne]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  calc ∫ ω, Z ω * (φ (f (M.history t ω)) (M.action t ω) /
          M.propensity t (M.history t ω) (M.action t ω)) ∂M.P
      = ∫ ω, ∑ a : Fin (k t), termL a ω ∂M.P := by congr 1; ext ω; exact hlhs_sum ω
    _ = ∑ a : Fin (k t), ∫ ω, termL a ω ∂M.P :=
        integral_finsetSum Finset.univ fun a _ ↦ htermL_int a
    _ = ∑ a : Fin (k t), ∫ ω, q (M.history t ω) a * φ (f (M.history t ω)) a ∂M.P :=
        Finset.sum_congr rfl fun a _ ↦ hstep a
    _ = ∫ ω, ∑ a : Fin (k t), q (M.history t ω) a * φ (f (M.history t ω)) a ∂M.P :=
        (integral_finsetSum Finset.univ fun a _ ↦ htermR_int a).symm
    _ = ∫ ω, Statistics.Classification.surrogateRisk φ (f (M.history t ω))
          (q (M.history t ω)) ∂M.P := by
        congr 1; ext ω; rw [Statistics.Classification.surrogateRisk_def]

end DynamicTreatmentSpace

/-! ### Fisher consistency of the discontinuous multi-stage surrogate -/

/-- The discontinuous multi-stage surrogate is DTR Fisher consistent under relaxed assumptions. -/
theorem isDTRFisherConsistent_discontinuousMultiSurrogate {T : ℕ} {k : Fin T → ℕ}
    [∀ t, NeZero (k t)] :
    IsDTRFisherConsistent.{u, v} (discontinuousMultiSurrogate (T := T) (k := k))
      (fun M ↦ M.SatisfiesRelaxedAssumptions) := by
  intro Ω _ H _ M hrel f hf htend
  have hopt_eq :
      M.optimalSurrogateValue discontinuousMultiSurrogate = (M.optimalValue : EReal) := by
    rw [DynamicTreatmentSpace.optimalSurrogateValue_def, DynamicTreatmentSpace.optimalValue_def]
    simp_rw [DynamicTreatmentSpace.surrogateValueFun_discontinuousMultiSurrogate]
    have hbdd := M.scoreValueFun_bddAbove hrel
    let g0 : {g : M.ClassScore // M.IsMeasurableClassScore g} :=
      ⟨fun _ _ _ ↦ 0, (M.isMeasurableClassScore_iff _).mpr fun _ ↦ measurable_const⟩
    have hle : (⨆ g : {g : M.ClassScore // M.IsMeasurableClassScore g},
        (M.scoreValueFun g.1 : EReal)) ≤
        ((sSup (Set.range fun g : {g : M.ClassScore // M.IsMeasurableClassScore g} ↦
          M.scoreValueFun g.1) : ℝ) : EReal) :=
      iSup_le fun g ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨g, rfl⟩)
    apply le_antisymm hle
    have hbot : (⨆ g : {g : M.ClassScore // M.IsMeasurableClassScore g},
        (M.scoreValueFun g.1 : EReal)) ≠ ⊥ := fun heq ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp (heq ▸ le_iSup
        (fun g : {g : M.ClassScore // M.IsMeasurableClassScore g} ↦
          (M.scoreValueFun g.1 : EReal)) g0))
    have htop : (⨆ g : {g : M.ClassScore // M.IsMeasurableClassScore g},
        (M.scoreValueFun g.1 : EReal)) ≠ ⊤ := fun heq ↦
      EReal.coe_ne_top _ (top_le_iff.mp (heq ▸ hle))
    have hcoe := EReal.coe_toReal htop hbot
    rw [← hcoe, EReal.coe_le_coe_iff]
    refine csSup_le ⟨M.scoreValueFun g0.1, ⟨g0, rfl⟩⟩ ?_
    rintro _ ⟨g, rfl⟩
    refine EReal.coe_le_coe_iff.mp ?_
    rw [hcoe]
    exact le_iSup (fun g : {g : M.ClassScore // M.IsMeasurableClassScore g} ↦
      (M.scoreValueFun g.1 : EReal)) g
  simp_rw [DynamicTreatmentSpace.surrogateValueFun_discontinuousMultiSurrogate] at htend
  rw [hopt_eq] at htend
  exact EReal.tendsto_coe.mp htend

/-- The discontinuous multi-stage surrogate is DTR Fisher consistent under standard assumptions. -/
theorem isDTRFisherConsistent_discontinuousMultiSurrogate_standard {T : ℕ} {k : Fin T → ℕ}
    [∀ t, NeZero (k t)] :
    IsDTRFisherConsistent.{u, v} (discontinuousMultiSurrogate (T := T) (k := k))
      (fun M ↦ M.SatisfiesStandardAssumptions) :=
  fun _ hstd ↦ isDTRFisherConsistent_discontinuousMultiSurrogate _ hstd.toRelaxed

/-! ### Universe lifting of surrogate functionals and Fisher consistency -/

namespace DynamicTreatmentSpace

variable {Ω : Type u} [MeasurableSpace Ω] {T : ℕ} {k : Fin T → ℕ}
  {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]

/-- `ulift` preserves the surrogate IPW value function for every surrogate and class score. -/
theorem ulift_surrogateValueFun (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) (f : (M.ulift.{u, v, u', v'}).ClassScore) :
    (M.ulift.{u, v, u', v'}).surrogateValueFun ψ f =
      M.surrogateValueFun ψ (fun t h ↦ f t (ULift.up h)) := by
  rw [surrogateValueFun_apply, surrogateValueFun_apply, ulift_P]
  rw [(@MeasurableEquiv.ulift.{u, u'} Ω _).symm.measurableEmbedding.integral_map]
  simp only [ulift_history, ulift_action, ulift_ipwWeight]
  rfl

/-- `ulift` preserves `optimalSurrogateValue`. -/
@[simp] theorem ulift_optimalSurrogateValue (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    (M.ulift.{u, v, u', v'}).optimalSurrogateValue ψ = M.optimalSurrogateValue ψ := by
  rw [optimalSurrogateValue_def, optimalSurrogateValue_def]
  apply le_antisymm
  · refine iSup_le fun ⟨f, hf⟩ ↦ ?_
    rw [M.ulift_surrogateValueFun ψ f]
    exact le_iSup (fun g : {g : M.ClassScore // M.IsMeasurableClassScore g} ↦
      (M.surrogateValueFun ψ g.1 : EReal))
      ⟨fun t h ↦ f t (ULift.up h), isMeasurableClassScore_ulift_down hf⟩
  · refine iSup_le fun ⟨f, hf⟩ ↦ ?_
    have heq := M.ulift_surrogateValueFun ψ (fun t h ↦ f t h.down)
    dsimp only at heq; rw [← heq]
    exact le_iSup (fun g : {g : (M.ulift.{u, v, u', v'}).ClassScore //
        (M.ulift.{u, v, u', v'}).IsMeasurableClassScore g} ↦
      ((M.ulift.{u, v, u', v'}).surrogateValueFun ψ g.1 : EReal))
      ⟨fun t h ↦ f t h.down, isMeasurableClassScore_ulift_up hf⟩

/-- `ulift` preserves `optimalSurrogateValueReal`. -/
@[simp] theorem ulift_optimalSurrogateValueReal (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    (M.ulift.{u, v, u', v'}).optimalSurrogateValueReal ψ = M.optimalSurrogateValueReal ψ := by
  rw [optimalSurrogateValueReal_def, optimalSurrogateValueReal_def]
  congr 1; ext r; simp only [Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨f, hf, hr⟩ ↦ ⟨fun t h ↦ f t (ULift.up h), isMeasurableClassScore_ulift_down hf,
      hr ▸ (M.ulift_surrogateValueFun ψ f).symm⟩,
    fun ⟨f, hf, hr⟩ ↦ ⟨fun t h ↦ f t h.down, isMeasurableClassScore_ulift_up hf,
      hr ▸ M.ulift_surrogateValueFun ψ (fun t h ↦ f t h.down)⟩⟩

/-- `ulift` preserves DTR Fisher consistency at `M`. -/
@[simp] theorem ulift_isFisherConsistentAt [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (ψ : MultiStageSurrogate T k) :
    (M.ulift.{u, v, u', v'}).IsFisherConsistentAt ψ ↔ M.IsFisherConsistentAt ψ := by
  constructor
  · intro h f hf htend
    have hup := h (fun m t h' ↦ f m t h'.down)
      (fun m ↦ isMeasurableClassScore_ulift_up (hf m))
    simp_rw [M.ulift_surrogateValueFun ψ, M.ulift_scoreValueFun,
      M.ulift_optimalSurrogateValue ψ, M.ulift_optimalValue] at hup
    exact hup htend
  · intro h f hf htend
    have hdn := h (fun m t h0 ↦ f m t (ULift.up h0))
      (fun m ↦ isMeasurableClassScore_ulift_down (hf m))
    simp_rw [M.ulift_surrogateValueFun ψ, M.ulift_scoreValueFun,
      M.ulift_optimalSurrogateValue ψ, M.ulift_optimalValue] at htend ⊢
    exact hdn htend

end DynamicTreatmentSpace

/-! ### Non-triviality negative witness -/

/-- The identically zero multi-stage surrogate is not DTR Fisher consistent under standard
assumptions for `(k₀, k₁) = (3, 2)`. -/
theorem not_isDTRFisherConsistent_const_zero :
    ¬ IsDTRFisherConsistent.{u, v} (T := 2) (k := fun t : Fin 2 ↦ (if t = 0 then 2 else 1) + 1)
      (fun _ _ ↦ (0 : ℝ)) (fun M ↦ M.SatisfiesStandardAssumptions) := by
  intro hfc
  obtain ⟨Ω, _, H, _, M, _, hstd, _, _, f₁, f₂, hf₁, hf₂, hlt⟩ :=
    exists_dynamicTreatmentSpace_twoStage_three_two
  have hstd_up : (M.ulift.{0, 0, u, v}).SatisfiesStandardAssumptions :=
    M.ulift_satisfiesStandardAssumptions.mpr hstd
  have hM : M.IsFisherConsistentAt (fun _ _ ↦ (0 : ℝ)) :=
    (M.ulift_isFisherConsistentAt (fun _ _ ↦ (0 : ℝ))).mp (hfc (M.ulift.{0, 0, u, v}) hstd_up)
  have hzero : ∀ f : M.ClassScore, M.surrogateValueFun (fun _ _ ↦ (0 : ℝ)) f = 0 := fun f ↦ by
    rw [DynamicTreatmentSpace.surrogateValueFun_apply]
    simp
  have hopt_zero : M.optimalSurrogateValue (fun _ _ ↦ (0 : ℝ)) = (0 : EReal) := by
    rw [DynamicTreatmentSpace.optimalSurrogateValue_def]
    simp_rw [hzero]
    have : Nonempty {f : M.ClassScore // M.IsMeasurableClassScore f} := ⟨⟨f₁, hf₁⟩⟩
    exact ciSup_const
  have htend : Filter.Tendsto (fun _ : ℕ ↦ M.scoreValueFun f₁) Filter.atTop (nhds M.optimalValue) :=
    hM (fun _ ↦ f₁) (fun _ ↦ hf₁) (by simp only [hzero, hopt_zero]; exact tendsto_const_nhds)
  have heq : M.scoreValueFun f₁ = M.optimalValue :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have hle : M.scoreValueFun f₂ ≤ M.optimalValue := by
    rw [DynamicTreatmentSpace.optimalValue_def]
    exact le_csSup (M.scoreValueFun_bddAbove hstd.toRelaxed) ⟨⟨f₂, hf₂⟩, rfl⟩
  linarith

end Statistics.Causal
