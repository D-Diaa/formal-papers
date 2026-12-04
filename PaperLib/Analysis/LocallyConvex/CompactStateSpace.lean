module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Compact Weak-* State Spaces on Continuous Functions

For a topological space `Z`, this module defines the weak-$*$ state space
`PaperLib.Analysis.StateSpace Z` of normalized positive continuous linear functionals on
`C(Z, ℝ)` inside `WeakDual ℝ C(Z, ℝ)`, proves its weak-$*$ closedness, convexity, Banach--Alaoglu
compactness (for compact `Z`), second countability (for compact Hausdorff second-countable `Z`),
conversion to and from positive linear maps `C(Z, ℝ) →ₚ[ℝ] ℝ`, Dirac point-evaluation states,
and the jointly continuous pushforward action induced by a continuous group or monoid action on `Z`.

## Main declarations

- `PaperLib.Analysis.StateSpace`, `PaperLib.Analysis.mem_stateSpace_iff`,
  `PaperLib.Analysis.stateSpace_nonneg`, `PaperLib.Analysis.stateSpace_apply_one`,
  `PaperLib.Analysis.isClosed_stateSpace`, `PaperLib.Analysis.convex_stateSpace`:
  state space definition, closedness, and convexity.
- `PaperLib.Analysis.pos_of_norm_le_one_of_apply_one`, `PaperLib.Analysis.norm_le_one_of_state`,
  `PaperLib.Analysis.stateSpace_norm_le_one`, `PaperLib.Analysis.abs_stateSpace_apply_le`,
  `PaperLib.Analysis.stateSpace_subset_closedBall`, `PaperLib.Analysis.isCompact_stateSpace`,
  `PaperLib.Analysis.instCompactSpaceStateSpace`:
  operator-norm characterization and weak-$*$ compactness.
- `PaperLib.Analysis.evalState`, `PaperLib.Analysis.stateSpace_nonempty`,
  `PaperLib.Analysis.stateToPositiveLinearMap`, `PaperLib.Analysis.positiveLinearMapToState`:
  Dirac states and correspondence with normalized positive linear maps.
- `PaperLib.Analysis.stateEvalOn`, `PaperLib.Analysis.isClosedEmbedding_stateEvalOn`,
  `PaperLib.Analysis.instSecondCountableTopologyStateSpace`:
  dense-evaluation closed embedding and second countability.
- `PaperLib.Analysis.stateCompSMul`, `PaperLib.Analysis.stateCompCLM`,
  `PaperLib.Analysis.weakDualPushCLM`, `PaperLib.Analysis.instMulActionStateSpace`,
  `PaperLib.Analysis.instContinuousSMulStateSpace`,
  `PaperLib.Analysis.instContinuousConstSMulStateSpace`:
  jointly continuous pushforward action on `StateSpace Z`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.Analysis

/-- The set of normalized positive continuous linear functionals (states) on `C(Z, ℝ)`, equipped
with the weak-$*$ topology inherited from `WeakDual ℝ C(Z, ℝ)`. -/
@[expose] public def StateSpace (Z : Type*) [TopologicalSpace Z] : Set (WeakDual ℝ C(Z, ℝ)) :=
  {L | (∀ f : C(Z, ℝ), 0 ≤ f → 0 ≤ L f) ∧ L 1 = 1}

section StateSpace

variable {Z : Type*} [TopologicalSpace Z]

/-- Membership characterization for `StateSpace Z`. -/
public lemma mem_stateSpace_iff {L : WeakDual ℝ C(Z, ℝ)} :
    L ∈ StateSpace Z ↔ (∀ f : C(Z, ℝ), 0 ≤ f → 0 ≤ L f) ∧ L 1 = 1 := Iff.rfl

/-- States are nonnegative on nonnegative continuous functions. -/
public lemma stateSpace_nonneg (μ : StateSpace Z) {f : C(Z, ℝ)} (hf : 0 ≤ f) : 0 ≤ μ.1 f :=
  μ.2.1 f hf

/-- Every state sends the constant function `1` to `1`. -/
@[simp] public lemma stateSpace_apply_one (μ : StateSpace Z) : μ.1 1 = 1 :=
  μ.2.2

/-- `StateSpace Z` is weak-$*$ closed in `WeakDual ℝ C(Z, ℝ)`. -/
public lemma isClosed_stateSpace : IsClosed (StateSpace Z) := by
  have h1 : IsClosed {L : WeakDual ℝ C(Z, ℝ) | ∀ f : C(Z, ℝ), 0 ≤ f → 0 ≤ L f} := by
    have heq : {L : WeakDual ℝ C(Z, ℝ) | ∀ f : C(Z, ℝ), 0 ≤ f → 0 ≤ L f} =
        ⋂ f : C(Z, ℝ), ⋂ _ : 0 ≤ f, {L : WeakDual ℝ C(Z, ℝ) | 0 ≤ L f} := by
      ext L; simp
    rw [heq]
    refine isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) f)
  have h2 : IsClosed {L : WeakDual ℝ C(Z, ℝ) | L 1 = 1} :=
    isClosed_eq (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) 1) continuous_const
  exact h1.inter h2

/-- `StateSpace Z` is a convex subset of `WeakDual ℝ C(Z, ℝ)`. -/
public lemma convex_stateSpace : Convex ℝ (StateSpace Z) := by
  intro L₁ hL₁ L₂ hL₂ a b ha hb hab
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · change 0 ≤ a * L₁ f + b * L₂ f
    exact add_nonneg (mul_nonneg ha (hL₁.1 f hf)) (mul_nonneg hb (hL₂.1 f hf))
  · change a * L₁ 1 + b * L₂ 1 = 1
    rw [hL₁.2, hL₂.2, mul_one, mul_one, hab]

/-- Convert a state `μ : StateSpace Z` into a positive `ℝ`-linear map `C(Z, ℝ) →ₚ[ℝ] ℝ`. -/
public noncomputable def stateToPositiveLinearMap (μ : StateSpace Z) : C(Z, ℝ) →ₚ[ℝ] ℝ where
  toFun f := μ.1 f
  map_add' f g := map_add μ.1 f g
  map_smul' c f := map_smul μ.1 c f
  monotone' f g hfg := by
    have h0 : 0 ≤ g - f := fun z ↦ sub_nonneg.mpr (hfg z)
    have h := μ.2.1 (g - f) h0
    rw [map_sub] at h
    linarith

/-- Evaluation of `stateToPositiveLinearMap`. -/
@[simp] public lemma stateToPositiveLinearMap_apply (μ : StateSpace Z) (f : C(Z, ℝ)) :
    stateToPositiveLinearMap μ f = μ.1 f := by rfl

/-- Borel measurable space on `StateSpace Z`. -/
public noncomputable instance instMeasurableSpaceStateSpace : MeasurableSpace (StateSpace Z) :=
  borel (StateSpace Z)

/-- The Borel measurable space on `StateSpace Z` is a `BorelSpace`. -/
public instance instBorelSpaceStateSpace : BorelSpace (StateSpace Z) := ⟨rfl⟩

/-- Evaluation map from `StateSpace Z` to `S → ℝ` along a subset `S ⊆ C(Z, ℝ)`. -/
public noncomputable def stateEvalOn (S : Set C(Z, ℝ)) (μ : StateSpace Z) : S → ℝ :=
  fun f ↦ μ.1 f.1

/-- Evaluation formula for `stateEvalOn`. -/
@[simp] public lemma stateEvalOn_apply (S : Set C(Z, ℝ)) (μ : StateSpace Z) (f : S) :
    stateEvalOn S μ f = μ.1 f.1 := by rfl

/-- `stateEvalOn S` is continuous with respect to the weak-$*$ topology on `StateSpace Z`. -/
public lemma continuous_stateEvalOn (S : Set C(Z, ℝ)) : Continuous (stateEvalOn (Z := Z) S) :=
  continuous_pi fun f ↦
    (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) f.1).comp continuous_subtype_val

/-- Evaluation along a dense subset `S ⊆ C(Z, ℝ)` is injective on `StateSpace Z`. -/
public lemma injective_stateEvalOn {S : Set C(Z, ℝ)} (hS : Dense S) :
    Function.Injective (stateEvalOn (Z := Z) S) := by
  intro μ₁ μ₂ h
  apply Subtype.ext
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  have heq : Set.EqOn (WeakDual.toStrongDual μ₁.1) (WeakDual.toStrongDual μ₂.1) S :=
    fun f hf ↦ congrFun h ⟨f, hf⟩
  exact congrFun ((WeakDual.toStrongDual μ₁.1).continuous.ext_on hS
    (WeakDual.toStrongDual μ₂.1).continuous heq)

/-- Precomposition of `f : C(Z, ℝ)` with `z ↦ q • z`. -/
public def stateCompSMul {Q : Type*} [SMul Q Z] [ContinuousConstSMul Q Z]
    (q : Q) (f : C(Z, ℝ)) : C(Z, ℝ) :=
  f.comp ⟨(q • ·), continuous_const_smul q⟩

/-- Pointwise evaluation of `stateCompSMul`. -/
@[simp] public lemma stateCompSMul_apply {Q : Type*} [SMul Q Z] [ContinuousConstSMul Q Z]
    (q : Q) (f : C(Z, ℝ)) (z : Z) : stateCompSMul q f z = f (q • z) := by rfl

/-- Precomposition by `1 : Q` is the identity on `C(Z, ℝ)`. -/
public lemma stateCompSMul_one {Q : Type*} [Monoid Q] [MulAction Q Z] [ContinuousConstSMul Q Z]
    (f : C(Z, ℝ)) : stateCompSMul (1 : Q) f = f := by
  ext z; simp

/-- Precomposition is contravariant in the monoid action. -/
public lemma stateCompSMul_mul {Q : Type*} [Monoid Q] [MulAction Q Z] [ContinuousConstSMul Q Z]
    (q₁ q₂ : Q) (f : C(Z, ℝ)) :
    stateCompSMul (q₁ * q₂) f = stateCompSMul q₂ (stateCompSMul q₁ f) := by
  ext z; simp [mul_smul]

/-- Joint continuity of the action implies continuity of `q ↦ stateCompSMul q f`. -/
public lemma continuous_stateCompSMul {Q : Type*} [TopologicalSpace Q] [SMul Q Z]
    [ContinuousSMul Q Z] (f : C(Z, ℝ)) :
    Continuous (fun q : Q ↦ stateCompSMul q f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp continuous_smul)

variable [CompactSpace Z]

/-- Any bounded linear functional `L : StrongDual ℝ C(Z, ℝ)` with `‖L‖ ≤ 1` and `L 1 = 1`
is positive on nonnegative continuous functions. -/
public lemma pos_of_norm_le_one_of_apply_one {L : StrongDual ℝ C(Z, ℝ)}
    (hnorm : ‖L‖ ≤ 1) (hone : L 1 = 1) {f : C(Z, ℝ)} (hf : 0 ≤ f) : 0 ≤ L f := by
  let c : ℝ := ‖f‖
  have hc : 0 ≤ c := norm_nonneg f
  have hsub_le : ‖c • (1 : C(Z, ℝ)) - f‖ ≤ c := by
    rw [ContinuousMap.norm_le _ hc]
    intro z
    have hfz0 : 0 ≤ f z := hf z
    have hfz_le : f z ≤ c := (le_abs_self (f z)).trans (ContinuousMap.norm_coe_le_norm f z)
    have hval : (c • (1 : C(Z, ℝ)) - f) z = c - f z := by simp
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hL : L (c • (1 : C(Z, ℝ)) - f) ≤ c := by
    calc L (c • (1 : C(Z, ℝ)) - f) ≤ ‖L (c • (1 : C(Z, ℝ)) - f)‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖c • (1 : C(Z, ℝ)) - f‖ := L.le_opNorm _
      _ ≤ 1 * c := mul_le_mul hnorm hsub_le (norm_nonneg _) zero_le_one
      _ = c := one_mul c
  have heq : L (c • (1 : C(Z, ℝ)) - f) = c - L f := by
    rw [map_sub, map_smul, hone, smul_eq_mul, mul_one]
  linarith

/-- Every normalized positive continuous linear functional on `C(Z, ℝ)` has operator norm `≤ 1`. -/
public lemma norm_le_one_of_state {L : StrongDual ℝ C(Z, ℝ)}
    (hpos : ∀ f : C(Z, ℝ), 0 ≤ f → 0 ≤ L f) (hone : L 1 = 1) : ‖L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun f ↦ ?_
  rw [one_mul, Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ ‖f‖ • (1 : C(Z, ℝ)) - f := fun z ↦ by
    have hz : f z ≤ ‖f‖ := (le_abs_self (f z)).trans (ContinuousMap.norm_coe_le_norm f z)
    simpa using sub_nonneg.mpr hz
  have h2 : 0 ≤ ‖f‖ • (1 : C(Z, ℝ)) + f := fun z ↦ by
    have hz : -‖f‖ ≤ f z := by
      have habs : |f z| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f z
      exact (abs_le.mp habs).1
    simpa using add_nonneg (norm_nonneg f) (le_refl (0 : ℝ)) |> fun _ ↦ by linarith
  have hL1 := hpos _ h1
  have hL2 := hpos _ h2
  rw [map_sub, map_smul, hone, smul_eq_mul, mul_one] at hL1
  rw [map_add, map_smul, hone, smul_eq_mul, mul_one] at hL2
  exact ⟨by linarith, by linarith⟩

/-- Every state in `StateSpace Z` has operator norm at most `1`. -/
public lemma stateSpace_norm_le_one (μ : StateSpace Z) : ‖WeakDual.toStrongDual μ.1‖ ≤ 1 :=
  norm_le_one_of_state μ.2.1 μ.2.2

/-- Pointwise norm bound `|μ f| ≤ ‖f‖` for any state `μ : StateSpace Z`. -/
public lemma abs_stateSpace_apply_le (μ : StateSpace Z) (f : C(Z, ℝ)) : |μ.1 f| ≤ ‖f‖ := by
  have h := (WeakDual.toStrongDual μ.1).le_opNorm f
  have hn := stateSpace_norm_le_one μ
  calc |μ.1 f| = ‖(WeakDual.toStrongDual μ.1) f‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖WeakDual.toStrongDual μ.1‖ * ‖f‖ := h
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- `StateSpace Z` lies inside the closed unit ball of the dual of `C(Z, ℝ)`. -/
public lemma stateSpace_subset_closedBall :
    StateSpace Z ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Z, ℝ)) 1 := by
  intro L hL
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one_of_state hL.1 hL.2

/-- `StateSpace Z` is weak-$*$ compact when `Z` is compact. -/
public lemma isCompact_stateSpace : IsCompact (StateSpace Z) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(Z, ℝ)) 1).of_isClosed_subset
    isClosed_stateSpace stateSpace_subset_closedBall

/-- `StateSpace Z` is a compact space when `Z` is compact. -/
public instance instCompactSpaceStateSpace : CompactSpace (StateSpace Z) :=
  isCompact_iff_compactSpace.mp isCompact_stateSpace

/-- Point-evaluation Dirac state `f ↦ f z` in `StateSpace Z`. -/
public noncomputable def evalState (z : Z) : StateSpace Z :=
  let L : StrongDual ℝ C(Z, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f z
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by
        rw [one_mul]
        exact ContinuousMap.norm_coe_le_norm f z
  ⟨WeakDual.toStrongDual.symm L, ⟨fun _ hf ↦ hf z, rfl⟩⟩

/-- Evaluation formula for `evalState`. -/
@[simp] public lemma evalState_apply (z : Z) (f : C(Z, ℝ)) : (evalState z).1 f = f z := by rfl

/-- `StateSpace Z` is nonempty whenever `Z` is compact and nonempty. -/
public lemma stateSpace_nonempty [Nonempty Z] : (StateSpace Z).Nonempty :=
  ⟨(evalState (Classical.arbitrary Z)).1, (evalState (Classical.arbitrary Z)).2⟩

/-- `Nonempty` instance for `StateSpace Z` when `Z` is compact and nonempty. -/
public instance instNonemptyStateSpace [Nonempty Z] : Nonempty (StateSpace Z) :=
  stateSpace_nonempty.to_subtype

/-- Convert a normalized positive `ℝ`-linear map `Λ : C(Z, ℝ) →ₚ[ℝ] ℝ` into a state in
`StateSpace Z`. -/
public noncomputable def positiveLinearMapToState (Λ : C(Z, ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    StateSpace Z :=
  let L : StrongDual ℝ C(Z, ℝ) :=
    LinearMap.mkContinuous Λ.toLinearMap 1 fun f ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      have hpos : ∀ g : C(Z, ℝ), 0 ≤ g → 0 ≤ Λ g := fun g hg ↦ map_nonneg Λ hg
      have hle1 : 0 ≤ ‖f‖ • (1 : C(Z, ℝ)) - f := fun z ↦ by
        have hz : f z ≤ ‖f‖ := (le_abs_self (f z)).trans (ContinuousMap.norm_coe_le_norm f z)
        simpa using sub_nonneg.mpr hz
      have hle2 : 0 ≤ ‖f‖ • (1 : C(Z, ℝ)) + f := fun z ↦ by
        have hz : -‖f‖ ≤ f z := (abs_le.mp (ContinuousMap.norm_coe_le_norm f z)).1
        simpa using (by linarith : 0 ≤ ‖f‖ + f z)
      have ha := hpos _ hle1
      have hb := hpos _ hle2
      rw [map_sub, map_smul, h1, smul_eq_mul, mul_one] at ha
      rw [map_add, map_smul, h1, smul_eq_mul, mul_one] at hb
      change -‖f‖ ≤ Λ f ∧ Λ f ≤ ‖f‖
      exact ⟨by linarith, by linarith⟩
  ⟨WeakDual.toStrongDual.symm L, ⟨fun f hf ↦ map_nonneg Λ hf, h1⟩⟩

/-- Evaluation formula for `positiveLinearMapToState`. -/
@[simp] public lemma positiveLinearMapToState_apply (Λ : C(Z, ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1)
    (f : C(Z, ℝ)) : (positiveLinearMapToState Λ h1).1 f = Λ f := by rfl

/-- Evaluation along a dense subset `S ⊆ C(Z, ℝ)` is a closed embedding `StateSpace Z → (S → ℝ)`. -/
public lemma isClosedEmbedding_stateEvalOn {S : Set C(Z, ℝ)} (hS : Dense S) :
    Topology.IsClosedEmbedding (stateEvalOn (Z := Z) S) :=
  (continuous_stateEvalOn S).isClosedEmbedding (injective_stateEvalOn hS)

/-- `StateSpace Z` is second countable whenever `Z` is compact Hausdorff second countable. -/
public instance instSecondCountableTopologyStateSpace [T2Space Z] [SecondCountableTopology Z] :
    SecondCountableTopology (StateSpace Z) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense C(Z, ℝ)
  have _ : Countable S := hSc.to_subtype
  exact (isClosedEmbedding_stateEvalOn (Z := Z) hSd).isInducing.secondCountableTopology

/-- Continuous linear map `f ↦ f ∘ (q • ·)` on `C(Z, ℝ)`. -/
public noncomputable def stateCompCLM {Q : Type*} [SMul Q Z] [ContinuousConstSMul Q Z] (q : Q) :
    C(Z, ℝ) →L[ℝ] C(Z, ℝ) :=
  LinearMap.mkContinuous
    { toFun := stateCompSMul q
      map_add' := fun _ _ ↦ by ext z; rfl
      map_smul' := fun _ _ ↦ by ext z; rfl }
    1 fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro z
      exact ContinuousMap.norm_coe_le_norm f (q • z)

/-- Evaluation formula for `stateCompCLM`. -/
@[simp] public lemma stateCompCLM_apply {Q : Type*} [SMul Q Z] [ContinuousConstSMul Q Z]
    (q : Q) (f : C(Z, ℝ)) : stateCompCLM q f = stateCompSMul q f := by rfl

/-- Weak-$*$ pushforward continuous linear map on `WeakDual ℝ C(Z, ℝ)`. -/
public noncomputable def weakDualPushCLM {Q : Type*} [SMul Q Z] [ContinuousConstSMul Q Z]
    (q : Q) : WeakDual ℝ C(Z, ℝ) →L[ℝ] WeakDual ℝ C(Z, ℝ) where
  toFun L := WeakDual.toStrongDual.symm ((WeakDual.toStrongDual L).comp (stateCompCLM q))
  map_add' _ _ := WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ ↦ rfl)
  cont := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ C(Z, ℝ)) fun f ↦ ?_
    exact WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) (stateCompCLM q f)

/-- Evaluation formula for `weakDualPushCLM`. -/
@[simp] public lemma weakDualPushCLM_apply {Q : Type*} [SMul Q Z] [ContinuousConstSMul Q Z]
    (q : Q) (L : WeakDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) :
    weakDualPushCLM q L f = L (stateCompSMul q f) := by rfl

/-- Left action of `Q` on `StateSpace Z` by pushforward: `(q • μ) f = μ (z ↦ f (q • z))`. -/
public noncomputable instance instMulActionStateSpace {Q : Type*} [Monoid Q] [MulAction Q Z]
    [ContinuousConstSMul Q Z] : MulAction Q (StateSpace Z) where
  smul q μ := ⟨weakDualPushCLM q μ.1,
    mem_stateSpace_iff.mpr ⟨fun f hf ↦ by
      rw [weakDualPushCLM_apply]
      exact stateSpace_nonneg μ (f := stateCompSMul q f) fun z ↦ by
        change 0 ≤ stateCompSMul q f z
        rw [stateCompSMul_apply]
        exact hf (q • z), by
      have h1 : stateCompSMul q (1 : C(Z, ℝ)) = 1 := by
        ext z; rw [stateCompSMul_apply]; rfl
      rw [weakDualPushCLM_apply, h1, stateSpace_apply_one μ]⟩⟩
  one_smul μ := by
    apply Subtype.ext
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro f
    change μ.1 (stateCompSMul (1 : Q) f) = μ.1 f
    rw [stateCompSMul_one]
  mul_smul q₁ q₂ μ := by
    apply Subtype.ext
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro f
    change μ.1 (stateCompSMul (q₁ * q₂) f) = μ.1 (stateCompSMul q₂ (stateCompSMul q₁ f))
    rw [stateCompSMul_mul]

/-- Evaluation formula for the pushforward action on `StateSpace Z`. -/
@[simp] public lemma smul_stateSpace_apply {Q : Type*} [Monoid Q] [MulAction Q Z]
    [ContinuousConstSMul Q Z] (q : Q) (μ : StateSpace Z) (f : C(Z, ℝ)) :
    (q • μ).1 f = μ.1 (stateCompSMul q f) := by rfl

/-- Joint continuity of the pushforward action `(q, μ) ↦ q • μ` on `Q × StateSpace Z`. -/
public instance instContinuousSMulStateSpace {Q : Type*} [Monoid Q] [TopologicalSpace Q]
    [MulAction Q Z] [ContinuousSMul Q Z] : ContinuousSMul Q (StateSpace Z) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ C(Z, ℝ)) fun f ↦ ?_
    change Continuous (fun p : Q × StateSpace Z ↦ p.2.1 (stateCompSMul p.1 f))
    rw [continuous_iff_continuousAt]
    rintro ⟨q₀, μ₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_f : Continuous (fun q : Q ↦ stateCompSMul q f) := continuous_stateCompSMul f
    have hq_nhds :
        {q : Q | dist (stateCompSMul q f) (stateCompSMul q₀ f) < ε / 2} ∈ 𝓝 q₀ :=
      (isOpen_lt (hcont_f.dist continuous_const) continuous_const).mem_nhds
        (by simp [half_pos hε])
    have hμ_cont : Continuous (fun μ : StateSpace Z ↦ μ.1 (stateCompSMul q₀ f)) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ))
        (stateCompSMul q₀ f)).comp continuous_subtype_val
    have hμ_nhds : {μ : StateSpace Z |
        dist (μ.1 (stateCompSMul q₀ f)) (μ₀.1 (stateCompSMul q₀ f)) < ε / 2} ∈
        𝓝 μ₀ :=
      (isOpen_lt (hμ_cont.dist continuous_const) continuous_const).mem_nhds
        (by simp [half_pos hε])
    have hprod : ({q : Q | dist (stateCompSMul q f) (stateCompSMul q₀ f) < ε / 2} ×ˢ
        {μ : StateSpace Z |
          dist (μ.1 (stateCompSMul q₀ f)) (μ₀.1 (stateCompSMul q₀ f)) < ε / 2}) ∈
        𝓝 (q₀, μ₀) :=
      prod_mem_nhds hq_nhds hμ_nhds
    filter_upwards [hprod] with ⟨q, μ⟩ ⟨hq, hμ⟩
    change dist (stateCompSMul q f) (stateCompSMul q₀ f) < ε / 2 at hq
    change dist (μ.1 (stateCompSMul q₀ f)) (μ₀.1 (stateCompSMul q₀ f)) < ε / 2 at hμ
    change dist (μ.1 (stateCompSMul q f)) (μ₀.1 (stateCompSMul q₀ f)) < ε
    rw [Real.dist_eq] at hμ ⊢
    have htri : |μ.1 (stateCompSMul q f) - μ₀.1 (stateCompSMul q₀ f)| ≤
        |μ.1 (stateCompSMul q f - stateCompSMul q₀ f)| +
        |μ.1 (stateCompSMul q₀ f) - μ₀.1 (stateCompSMul q₀ f)| := by
      rw [map_sub]
      exact abs_sub_le _ _ _
    have h1 : |μ.1 (stateCompSMul q f - stateCompSMul q₀ f)| < ε / 2 := by
      calc |μ.1 (stateCompSMul q f - stateCompSMul q₀ f)|
          ≤ ‖stateCompSMul q f - stateCompSMul q₀ f‖ := abs_stateSpace_apply_le μ _
        _ = dist (stateCompSMul q f) (stateCompSMul q₀ f) := (dist_eq_norm _ _).symm
        _ < ε / 2 := hq
    linarith

/-- Separate continuity of the pushforward action `μ ↦ q • μ` on `StateSpace Z`. -/
public instance instContinuousConstSMulStateSpace {Q : Type*} [Monoid Q] [MulAction Q Z]
    [ContinuousConstSMul Q Z] : ContinuousConstSMul Q (StateSpace Z) where
  continuous_const_smul q :=
    Continuous.subtype_mk ((weakDualPushCLM q).continuous.comp continuous_subtype_val) _

end StateSpace

end PaperLib.Analysis
