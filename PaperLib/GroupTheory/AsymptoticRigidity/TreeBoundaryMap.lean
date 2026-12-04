module

public import PaperLib.Analysis.LocallyConvex.CompactStateSpace
public import PaperLib.GroupTheory.Amenable.CompactMetrizable
public import PaperLib.GroupTheory.Amenable.FixedPoint
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryMeasure
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeQuotientMeasure
public import PaperLib.MeasureTheory.Decomposition.CocycleDisintegration

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Linfty
import TauCeti.GroupTheory.Amenable.Prod

/-!
# Burger--Mozes Induced Boundary Actions, End-Stabilizer Measures, and Disintegration

This module specializes the general weak-$*$ compact state space (`PaperLib.Analysis.StateSpace`),
the compact-metrizable amenability reduction
(`PaperLib.GroupTheory.Amenable.amenable_of_forall_compact_secondCountable_exists_isInvariantState`
), and the cocycle-induced action and Radon--Nikodym disintegration framework
(`PaperLib.MeasureTheory.cocycleInducedSMul`, `PaperLib.MeasureTheory.exists_state_disintegration`,
`PaperLib.MeasureTheory.state_disintegration_equivariant`) to Burger--Mozes tree-product lattices:

1. **Induced Action `bmInducedSMul`**:
   For a subgroup `Λ ≤ burgerMozesAmbient f₀` and normal subgroup `N ⊴ Λ`, the lattice cocycle
   `bmCocycle Λ` induces a jointly continuous action `bmInducedSMul Λ N` of `BMGroup f₀` on
   `bmFundDom f₀ Λ × W`.
2. **End Stabilizer Amenability and `P`-Invariant Measure**:
   The horospherical subgroup `endStab₀ X x₀` is amenable as a directed union of compact subgroups.
   Combining Day's fixed-point theorem with the Markov--Kakutani theorem for the commuting
   hyperbolic shifts yields a regular Borel probability measure on `bmFundDom f₀ Λ × Z` projecting
   to `bmQuotMeasure f₀ Λ` and invariant under `bmEndStab f₀ x₀ y₀`.
3. **Disintegration and Equivariance**:
   Any Borel probability measure `μ'` on `bmFundDom f₀ Λ × Z` projecting to `bmQuotMeasure f₀ Λ`
   disintegrates into a Borel measurable map `φ : bmFundDom f₀ Λ → StateSpace Z` that is
   almost-everywhere equivariant under every `g : BMGroup f₀` preserving `μ'`.
-/

open Filter MeasureTheory PaperLib.Analysis PaperLib.GroupTheory.Amenable PaperLib.MeasureTheory
open Set Topology Group.BurgerMozes
open scoped ENNReal NNReal Pointwise

namespace PaperLib.Group.BurgerMozes

/-! ### 1. Induced `BMGroup f₀`-Action and `P`-Invariant Measure -/

section InducedAction

variable {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀)) (N : Subgroup Λ) [N.Normal]

private noncomputable def bmQuotCocycle (g : BMGroup f₀) (x : bmFundDom f₀ Λ) : Λ ⧸ N :=
  QuotientGroup.mk (bmCocycle Λ g x)

private lemma bmQuotCocycle_one (x : bmFundDom f₀ Λ) : bmQuotCocycle Λ N 1 x = 1 := by
  simp [bmQuotCocycle, bmCocycle_one]

private lemma bmQuotCocycle_mul (g₁ g₂ : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    bmQuotCocycle Λ N (g₁ * g₂) x =
      bmQuotCocycle Λ N g₁ (g₂ • x) * bmQuotCocycle Λ N g₂ x := by
  change (QuotientGroup.mk (bmCocycle Λ (g₁ * g₂) x) : Λ ⧸ N) =
    QuotientGroup.mk (bmCocycle Λ g₁ (bmFundAction Λ g₂ x)) *
      QuotientGroup.mk (bmCocycle Λ g₂ x)
  rw [bmCocycle_mul, QuotientGroup.mk_mul]

omit [N.Normal] in
private lemma isLocallyConstant_bmQuotCocycle :
    IsLocallyConstant (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ bmQuotCocycle Λ N p.1 p.2) :=
  (isLocallyConstant_bmCocycle Λ).comp (QuotientGroup.mk : Λ → Λ ⧸ N)

omit [N.Normal] in
private lemma continuous_bmQuotCocycle [TopologicalSpace (Λ ⧸ N)] :
    Continuous (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ bmQuotCocycle Λ N p.1 p.2) :=
  (isLocallyConstant_bmQuotCocycle Λ N).continuous

omit [N.Normal] in
private lemma continuous_bmQuotCocycle_const [TopologicalSpace (Λ ⧸ N)] (g : BMGroup f₀) :
    Continuous (bmQuotCocycle Λ N g) :=
  (continuous_bmQuotCocycle Λ N).comp (continuous_const.prodMk continuous_id)

/-- Induced left action of `BMGroup f₀` on `bmFundDom f₀ Λ × W` twisted by the lattice cocycle
`bmCocycle Λ` modulo `N`. -/
public noncomputable def bmInducedSMul {W : Type*} [MulAction (Λ ⧸ N) W]
    (g : BMGroup f₀) (p : bmFundDom f₀ Λ × W) : bmFundDom f₀ Λ × W :=
  cocycleInducedSMul (bmQuotCocycle Λ N) g p

/-- First coordinate of `bmInducedSMul`. -/
@[simp] public lemma bmInducedSMul_fst {W : Type*} [MulAction (Λ ⧸ N) W]
    (g : BMGroup f₀) (p : bmFundDom f₀ Λ × W) :
    (bmInducedSMul Λ N g p).1 = g • p.1 :=
  cocycleInducedSMul_fst _ _ _

/-- Second coordinate of `bmInducedSMul`. -/
@[simp] public lemma bmInducedSMul_snd {W : Type*} [MulAction (Λ ⧸ N) W]
    (g : BMGroup f₀) (p : bmFundDom f₀ Λ × W) :
    (bmInducedSMul Λ N g p).2 =
      (QuotientGroup.mk (bmCocycle Λ g p.1) : Λ ⧸ N) • p.2 :=
  cocycleInducedSMul_snd _ _ _

/-- Identity law for `bmInducedSMul`. -/
public lemma bmInducedSMul_one {W : Type*} [MulAction (Λ ⧸ N) W] (p : bmFundDom f₀ Λ × W) :
    bmInducedSMul Λ N 1 p = p :=
  cocycleInducedSMul_one (bmQuotCocycle Λ N) (bmQuotCocycle_one Λ N) p

/-- Multiplicativity law for `bmInducedSMul`. -/
public lemma bmInducedSMul_mul {W : Type*} [MulAction (Λ ⧸ N) W]
    (g₁ g₂ : BMGroup f₀) (p : bmFundDom f₀ Λ × W) :
    bmInducedSMul Λ N (g₁ * g₂) p = bmInducedSMul Λ N g₁ (bmInducedSMul Λ N g₂ p) :=
  cocycleInducedSMul_mul (bmQuotCocycle Λ N) (bmQuotCocycle_mul Λ N) g₁ g₂ p

/-- `MulAction` structure for `bmInducedSMul Λ N` on `bmFundDom f₀ Λ × W`. -/
@[instance_reducible]
public noncomputable def bmInducedMulAction (W : Type*) [MulAction (Λ ⧸ N) W] :
    MulAction (BMGroup f₀) (bmFundDom f₀ Λ × W) :=
  cocycleInducedMulAction W (bmQuotCocycle Λ N) (bmQuotCocycle_one Λ N)
    (bmQuotCocycle_mul Λ N)

/-- Joint continuity of `bmInducedSMul Λ N` on `BMGroup f₀ × (bmFundDom f₀ Λ × W)`. -/
public lemma continuous_bmInducedSMul {W : Type*} [TopologicalSpace W] [MulAction (Λ ⧸ N) W]
    [ContinuousConstSMul (Λ ⧸ N) W] :
    Continuous
      (fun p : BMGroup f₀ × (bmFundDom f₀ Λ × W) ↦ bmInducedSMul Λ N p.1 p.2) := by
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥
  have _ : DiscreteTopology (Λ ⧸ N) := ⟨rfl⟩
  exact continuous_cocycleInducedSMul (bmQuotCocycle Λ N) (continuous_bmQuotCocycle Λ N)

/-- Continuity of `bmInducedSMul Λ N g` for a fixed `g : BMGroup f₀`. -/
public lemma continuous_bmInducedSMul_const {W : Type*} [TopologicalSpace W] [MulAction (Λ ⧸ N) W]
    [ContinuousConstSMul (Λ ⧸ N) W] (g : BMGroup f₀) :
    Continuous (bmInducedSMul Λ N g : bmFundDom f₀ Λ × W → bmFundDom f₀ Λ × W) :=
  (continuous_bmInducedSMul Λ N).comp (continuous_const.prodMk continuous_id)

/-- Homeomorphism of `bmFundDom f₀ Λ × W` given by `bmInducedSMul Λ N g`. -/
public noncomputable def bmInducedHomeomorph {W : Type*} [TopologicalSpace W]
    [MulAction (Λ ⧸ N) W] [ContinuousConstSMul (Λ ⧸ N) W] (g : BMGroup f₀) :
    (bmFundDom f₀ Λ × W) ≃ₜ (bmFundDom f₀ Λ × W) where
  toFun := bmInducedSMul Λ N g
  invFun := bmInducedSMul Λ N g⁻¹
  left_inv p := by rw [← bmInducedSMul_mul, inv_mul_cancel, bmInducedSMul_one]
  right_inv p := by rw [← bmInducedSMul_mul, mul_inv_cancel, bmInducedSMul_one]
  continuous_toFun := continuous_bmInducedSMul_const Λ N g
  continuous_invFun := continuous_bmInducedSMul_const Λ N g⁻¹

/-- The product end stabilizer `endStab BMA x₀ × endStab (BMB f₀) y₀ ≤ BMGroup f₀`. -/
public def bmEndStab (f₀ : ℕ) (x₀ : BMA) (y₀ : BMB f₀) : Subgroup (BMGroup f₀) :=
  (TreeBoundary.endStab BMA x₀).prod (TreeBoundary.endStab (BMB f₀) y₀)

/-- Membership characterization for `bmEndStab`. -/
public lemma mem_bmEndStab_iff {x₀ : BMA} {y₀ : BMB f₀} {g : BMGroup f₀} :
    g ∈ bmEndStab f₀ x₀ y₀ ↔
      g.1 ∈ TreeBoundary.endStab BMA x₀ ∧
        g.2 ∈ TreeBoundary.endStab (BMB f₀) y₀ := Iff.rfl

/-- The horospherical subgroup `endStab₀ X x₀` is amenable as a directed union of compact
subgroups. -/
public theorem amenable_endStab₀ {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    TauCeti.Amenable ↥(TreeBoundary.endStab₀ X x₀) := by
  have hcomp : ∀ r : ℕ, CompactSpace ↥(TreeBoundary.endStabCompact X x₀ r) := fun r ↦
    isCompact_iff_compactSpace.mp (TreeBoundary.isCompact_endStabCompact hX x₀ r)
  have ham : ∀ r : ℕ, TauCeti.Amenable ↥(TreeBoundary.endStabCompact X x₀ r) := fun r ↦
    @TauCeti.Amenable.of_compactSpace _ _ _ _ (hcomp r)
  have hdir : Directed (· ≤ ·) (TreeBoundary.endStabCompact X x₀) := fun r₁ r₂ ↦
    ⟨max r₁ r₂, TreeBoundary.endStabCompact_mono (le_max_left _ _),
      TreeBoundary.endStabCompact_mono (le_max_right _ _)⟩
  exact @TauCeti.amenable_iSup_of_directed _ _ _ _ _ _ hdir ham

/-- Convert an `H`-invariant state on `C(bmFundDom f₀ Λ × Z, ℝ)` projecting to `bmQuotMeasure f₀ Λ`
into a regular `H`-invariant Borel probability measure projecting to `bmQuotMeasure f₀ Λ`. -/
public theorem exists_measure_of_invariantState [Λ.FiniteIndex]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {H : Subgroup (BMGroup f₀)} (L : StateSpace (bmFundDom f₀ Λ × Z))
    (hmarg : ∀ h : C(bmFundDom f₀ Λ, ℝ),
      L.1 (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂(bmQuotMeasure f₀ Λ))
    (hinv : ∀ g ∈ H, ∀ F : C(bmFundDom f₀ Λ × Z, ℝ),
      L.1 (F.comp ⟨bmInducedSMul Λ N g, continuous_bmInducedSMul_const Λ N g⟩) = L.1 F) :
    ∃ μ' : Measure (bmFundDom f₀ Λ × Z), IsProbabilityMeasure μ' ∧ μ'.Regular ∧
      μ'.map Prod.fst = bmQuotMeasure f₀ Λ ∧
      (∀ F : C(bmFundDom f₀ Λ × Z, ℝ), ∫ p, F p ∂μ' = L.1 F) ∧
      ∀ g ∈ H, μ'.map (bmInducedSMul Λ N g) = μ' := by
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥
  have _ : DiscreteTopology (Λ ⧸ N) := ⟨rfl⟩
  exact exists_measure_of_cocycleInvariantState (bmQuotMeasure f₀ Λ) (bmQuotCocycle Λ N)
    (bmQuotCocycle_one Λ N) (bmQuotCocycle_mul Λ N) (continuous_bmQuotCocycle_const Λ N)
    L hmarg hinv

/-- Existence of a regular Borel probability measure on `bmFundDom f₀ Λ × Z` projecting to
`bmQuotMeasure f₀ Λ` and invariant under the induced action of `bmEndStab f₀ x₀ y₀`. -/
public theorem exists_pInvariant_measure [Λ.FiniteIndex] (x₀ : BMA) (y₀ : BMB f₀)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z] :
    ∃ μ' : Measure (bmFundDom f₀ Λ × Z), IsProbabilityMeasure μ' ∧ μ'.Regular ∧
      μ'.map Prod.fst = bmQuotMeasure f₀ Λ ∧
      ∀ g ∈ bmEndStab f₀ x₀ y₀, μ'.map (bmInducedSMul Λ N g) = μ' := by
  let X := bmFundDom f₀ Λ
  let E := WeakDual ℝ C(X × Z, ℝ)
  let actBM : MulAction (BMGroup f₀) (X × Z) := bmInducedMulAction Λ N Z
  have hcontBM : @ContinuousSMul (BMGroup f₀) (X × Z) actBM.toSMul _ _ :=
    ⟨continuous_bmInducedSMul Λ N⟩
  have hccBM : @ContinuousConstSMul (BMGroup f₀) (X × Z) _ actBM.toSMul :=
    ⟨continuous_bmInducedSMul_const Λ N⟩
  let A : BMGroup f₀ → E →ᴬ[ℝ] E := fun g ↦
    (@weakDualPushCLM (X × Z) _ _ (BMGroup f₀) actBM.toSMul hccBM g).toContinuousAffineMap
  have hA_apply : ∀ (g : BMGroup f₀) (L : E) (F : C(X × Z, ℝ)),
      A g L F = L (F.comp ⟨bmInducedSMul Λ N g, continuous_bmInducedSMul_const Λ N g⟩) := by
    intro g L F
    change (@weakDualPushCLM (X × Z) _ _ (BMGroup f₀) actBM.toSMul hccBM g L) F = _
    rw [weakDualPushCLM_apply]
    congr 1
    ext p
    exact stateCompSMul_apply (Q := BMGroup f₀) g F p
  have hA_one : A 1 = ContinuousAffineMap.id ℝ E := by
    ext L
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro F
    change A 1 L F = L F
    rw [hA_apply]
    have hcomp : F.comp ⟨bmInducedSMul Λ N 1, continuous_bmInducedSMul_const Λ N 1⟩ = F := by
      ext p; exact congrArg F (bmInducedSMul_one Λ N p)
    rw [hcomp]
  have hA_mul : ∀ g₁ g₂ : BMGroup f₀, A (g₁ * g₂) = (A g₁).comp (A g₂) := by
    intro g₁ g₂
    ext L
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro F
    change A (g₁ * g₂) L F = A g₁ (A g₂ L) F
    rw [hA_apply, hA_apply, hA_apply]
    congr 1; ext p; exact congrArg F (bmInducedSMul_mul Λ N g₁ g₂ p)
  let M₁ : Set E := {L ∈ StateSpace (X × Z) |
    ∀ h : C(X, ℝ),
      L (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂(bmQuotMeasure f₀ Λ)}
  have hM₁_ne : M₁.Nonempty := by
    let z₀ : Z := Classical.arbitrary Z
    have hcont_z₀ : ∀ F : C(X × Z, ℝ),
        Integrable (fun x : X ↦ F (x, z₀)) (bmQuotMeasure f₀ Λ) := fun F ↦
      (F.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let Λ₀ : C(X × Z, ℝ) →ₚ[ℝ] ℝ :=
      { toFun F := ∫ x, F (x, z₀) ∂(bmQuotMeasure f₀ Λ)
        map_add' F₁ F₂ := integral_add (hcont_z₀ F₁) (hcont_z₀ F₂)
        map_smul' c F := by simpa using integral_smul c (fun x : X ↦ F (x, z₀))
        monotone' F₁ F₂ hle :=
          integral_mono (hcont_z₀ F₁) (hcont_z₀ F₂) fun x ↦ hle (x, z₀) }
    have h1 : Λ₀ 1 = 1 := by
      change ∫ _ : X, (1 : ℝ) ∂(bmQuotMeasure f₀ Λ) = 1
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one]
    refine ⟨(positiveLinearMapToState Λ₀ h1).1, (positiveLinearMapToState Λ₀ h1).2, fun h ↦ ?_⟩
    rw [positiveLinearMapToState_apply]
    rfl
  have hM₁_closed : IsClosed M₁ := by
    have heq : M₁ = StateSpace (X × Z) ∩
        ⋂ h : C(X, ℝ), {L : E | L (h.comp ⟨Prod.fst, continuous_fst⟩) =
          ∫ x, h x ∂(bmQuotMeasure f₀ Λ)} := by
      ext L; simp [M₁]
    rw [heq]
    refine isClosed_stateSpace.inter (isClosed_iInter fun h ↦ ?_)
    exact isClosed_eq
      (WeakBilin.eval_continuous (topDualPairing ℝ C(X × Z, ℝ))
        (h.comp ⟨Prod.fst, continuous_fst⟩))
      continuous_const
  have hM₁_comp : IsCompact M₁ :=
    isCompact_stateSpace.of_isClosed_subset hM₁_closed (fun _ hL ↦ hL.1)
  have hM₁_conv : Convex ℝ M₁ := by
    intro L₁ hL₁ L₂ hL₂ a b ha hb hab
    refine ⟨convex_stateSpace hL₁.1 hL₂.1 ha hb hab, fun h ↦ ?_⟩
    change a * L₁ (h.comp ⟨Prod.fst, continuous_fst⟩) +
      b * L₂ (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂(bmQuotMeasure f₀ Λ)
    rw [hL₁.2 h, hL₂.2 h, ← add_mul, hab, one_mul]
  have hA_maps : ∀ g : BMGroup f₀, Set.MapsTo (A g) M₁ M₁ := fun g L hL ↦ by
    refine ⟨mem_stateSpace_iff.mpr ⟨fun F hF ↦ ?_, ?_⟩, fun h ↦ ?_⟩
    · rw [hA_apply]
      exact stateSpace_nonneg ⟨L, hL.1⟩ (f := F.comp ⟨bmInducedSMul Λ N g,
        continuous_bmInducedSMul_const Λ N g⟩) (fun p ↦ hF (bmInducedSMul Λ N g p))
    · have h1 : (1 : C(X × Z, ℝ)).comp
          ⟨bmInducedSMul Λ N g, continuous_bmInducedSMul_const Λ N g⟩ = 1 := by ext p; rfl
      rw [hA_apply, h1, stateSpace_apply_one ⟨L, hL.1⟩]
    · rw [hA_apply]
      have hcomp : (h.comp ⟨(Prod.fst : X × Z → X), continuous_fst⟩).comp
          ⟨bmInducedSMul Λ N g, continuous_bmInducedSMul_const Λ N g⟩ =
          (h.comp ⟨fun x : X ↦ g • x, continuous_const_smul g⟩).comp
            ⟨(Prod.fst : X × Z → X), continuous_fst⟩ := by
        ext p; rfl
      rw [hcomp, hL.2]
      exact MeasureTheory.integral_smul_eq_self h
  let U := ↥(TreeBoundary.endStab₀ BMA x₀) × ↥(TreeBoundary.endStab₀ (BMB f₀) y₀)
  have _ : TauCeti.Amenable ↥(TreeBoundary.endStab₀ BMA x₀) :=
    amenable_endStab₀ card_BMA_ge x₀
  have _ : TauCeti.Amenable ↥(TreeBoundary.endStab₀ (BMB f₀) y₀) :=
    amenable_endStab₀ (by have := card_BMB_ge f₀; omega) y₀
  let ιU : U → BMGroup f₀ := fun u ↦ (u.1.1, u.2.1)
  have hιU_cont : Continuous ιU :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let AU : U → E →ᴬ[ℝ] E := fun u ↦ A (ιU u)
  have hAU_act : ContinuousAffineMap.IsContinuousAffineAction AU :=
    ContinuousAffineMap.isContinuousAffineAction_iff.mpr
      ⟨by change A (1, 1) = _; exact hA_one, fun u₁ u₂ ↦ hA_mul (ιU u₁) (ιU u₂)⟩
  have hAU_cont :
      Continuous (fun p : U × M₁ ↦ (⟨AU p.1 p.2.1, hA_maps (ιU p.1) p.2.2⟩ : M₁)) := by
    have hsmul_st : @ContinuousSMul (BMGroup f₀) (StateSpace (X × Z))
        (@instMulActionStateSpace (X × Z) _ _ (BMGroup f₀) _ actBM hccBM).toSMul _ _ :=
      @instContinuousSMulStateSpace (X × Z) _ _ (BMGroup f₀) _ _ actBM hcontBM
    have hcont_val : Continuous (fun p : U × M₁ ↦ AU p.1 p.2.1) := by
      have h1 : Continuous
          (fun p : U × M₁ ↦ (ιU p.1, (⟨p.2.1, p.2.2.1⟩ : StateSpace (X × Z)))) :=
        (hιU_cont.comp continuous_fst).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
      exact continuous_subtype_val.comp (hsmul_st.continuous_smul.comp h1)
    exact Continuous.subtype_mk hcont_val _
  obtain ⟨L_U, hLU_mem, hLU_fix⟩ :=
    TauCeti.Amenable.exists_fixedPoint_continuousAffineMap hM₁_ne hM₁_comp hM₁_conv AU
      hAU_act (fun u ↦ hA_maps (ιU u)) hAU_cont
  let M_U : Set E := {L ∈ M₁ | ∀ u : U, AU u L = L}
  have hMU_ne : M_U.Nonempty := ⟨L_U, hLU_mem, hLU_fix⟩
  have hMU_closed : IsClosed M_U := by
    have heq : M_U = M₁ ∩ ⋂ u : U, {L : E | AU u L = L} := by ext L; simp [M_U]
    rw [heq]
    exact hM₁_closed.inter (isClosed_iInter fun u ↦ isClosed_eq (AU u).continuous continuous_id)
  have hMU_comp : IsCompact M_U := hM₁_comp.of_isClosed_subset hMU_closed (fun _ hL ↦ hL.1)
  have hMU_conv : Convex ℝ M_U := by
    intro L₁ hL₁ L₂ hL₂ a b ha hb hab
    refine ⟨hM₁_conv hL₁.1 hL₂.1 ha hb hab, fun u ↦ ?_⟩
    have haff : ∀ L : E, AU u L = (AU u).contLinear L := fun L ↦ by
      have h0 : AU u 0 = 0 := by
        apply WeakDual.toStrongDual.injective
        apply ContinuousLinearMap.ext
        intro F
        change A (ιU u) 0 F = (0 : E) F
        rw [hA_apply]
        rfl
      simpa [h0] using congrFun (AU u).decomp L
    rw [haff, map_add, map_smul, map_smul, ← haff, ← haff, hL₁.2 u, hL₂.2 u]
  let a₁ : BMGroup f₀ := (AltTreeGroup.hypShift x₀, 1)
  let a₂ : BMGroup f₀ := (1, AltTreeGroup.hypShift y₀)
  let T : Bool → E →ᴬ[ℝ] E := fun b ↦ if b then A a₂ else A a₁
  have hT_maps : ∀ b : Bool, Set.MapsTo (T b) M_U M_U := by
    intro b L hL
    cases b
    · refine ⟨hA_maps a₁ hL.1, fun u ↦ ?_⟩
      let u₁' : AltTreeGroup BMA :=
        (AltTreeGroup.hypShift x₀ ^ (-1 : ℤ)) * u.1.1 *
          (AltTreeGroup.hypShift x₀ ^ (-1 : ℤ))⁻¹
      have hu₁' : u₁' ∈ TreeBoundary.endStab₀ BMA x₀ :=
        TreeBoundary.endStab₀_conj_hypShift x₀ (-1) u.1.2
      have hconj : ιU u * a₁ = a₁ * ιU (⟨u₁', hu₁'⟩, u.2) := by
        apply Prod.ext
        · change u.1.1 * AltTreeGroup.hypShift x₀ =
            AltTreeGroup.hypShift x₀ * ((AltTreeGroup.hypShift x₀ ^ (-1 : ℤ)) * u.1.1 *
              (AltTreeGroup.hypShift x₀ ^ (-1 : ℤ))⁻¹)
          simp [mul_assoc]
        · simp [ιU, a₁]
      change A (ιU u) (A a₁ L) = A a₁ L
      have h1 : A (ιU u) (A a₁ L) = A (ιU u * a₁) L :=
        (congrFun (congrArg DFunLike.coe (hA_mul (ιU u) a₁)) L).symm
      have h2 : A (a₁ * ιU (⟨u₁', hu₁'⟩, u.2)) L =
          A a₁ (A (ιU (⟨u₁', hu₁'⟩, u.2)) L) :=
        congrFun (congrArg DFunLike.coe (hA_mul a₁ (ιU (⟨u₁', hu₁'⟩, u.2)))) L
      rw [h1, hconj, h2, hL.2 (⟨u₁', hu₁'⟩, u.2)]
    · refine ⟨hA_maps a₂ hL.1, fun u ↦ ?_⟩
      let u₂' : AltTreeGroup (BMB f₀) :=
        (AltTreeGroup.hypShift y₀ ^ (-1 : ℤ)) * u.2.1 *
          (AltTreeGroup.hypShift y₀ ^ (-1 : ℤ))⁻¹
      have hu₂' : u₂' ∈ TreeBoundary.endStab₀ (BMB f₀) y₀ :=
        TreeBoundary.endStab₀_conj_hypShift y₀ (-1) u.2.2
      have hconj : ιU u * a₂ = a₂ * ιU (u.1, ⟨u₂', hu₂'⟩) := by
        apply Prod.ext
        · simp [ιU, a₂]
        · change u.2.1 * AltTreeGroup.hypShift y₀ =
            AltTreeGroup.hypShift y₀ * ((AltTreeGroup.hypShift y₀ ^ (-1 : ℤ)) * u.2.1 *
              (AltTreeGroup.hypShift y₀ ^ (-1 : ℤ))⁻¹)
          simp [mul_assoc]
      change A (ιU u) (A a₂ L) = A a₂ L
      have h1 : A (ιU u) (A a₂ L) = A (ιU u * a₂) L :=
        (congrFun (congrArg DFunLike.coe (hA_mul (ιU u) a₂)) L).symm
      have h2 : A (a₂ * ιU (u.1, ⟨u₂', hu₂'⟩)) L =
          A a₂ (A (ιU (u.1, ⟨u₂', hu₂'⟩)) L) :=
        congrFun (congrArg DFunLike.coe (hA_mul a₂ (ιU (u.1, ⟨u₂', hu₂'⟩)))) L
      rw [h1, hconj, h2, hL.2 (u.1, ⟨u₂', hu₂'⟩)]
  have hT_comm : ∀ b₁ b₂ : Bool, (T b₁).comp (T b₂) = (T b₂).comp (T b₁) := by
    intro b₁ b₂
    have ha_comm : a₁ * a₂ = a₂ * a₁ := by ext <;> simp [a₁, a₂]
    cases b₁ <;> cases b₂
    · rfl
    · simp only [T, Bool.false_eq_true, ↓reduceIte, ← hA_mul, ha_comm]
    · simp only [T, Bool.false_eq_true, ↓reduceIte, ← hA_mul, ha_comm]
    · rfl
  obtain ⟨L_P, hLP_mem, hLP_T⟩ :=
    exists_common_fixedPoint_commuting_continuousAffineMap hMU_ne hMU_comp hMU_conv T hT_maps
      hT_comm
  have hfix_mul : ∀ {g₁ g₂ : BMGroup f₀}, A g₁ L_P = L_P → A g₂ L_P = L_P →
      A (g₁ * g₂) L_P = L_P := fun {g₁ g₂} h1 h2 ↦ by
    rw [hA_mul]; change A g₁ (A g₂ L_P) = L_P; rw [h2, h1]
  have hfix_inv : ∀ {g : BMGroup f₀}, A g L_P = L_P → A g⁻¹ L_P = L_P := fun {g} hg ↦ by
    have h1 : A (g⁻¹ * g) L_P = L_P := by rw [inv_mul_cancel, hA_one]; rfl
    rw [hA_mul] at h1
    change A g⁻¹ (A g L_P) = L_P at h1
    rwa [hg] at h1
  have hfix_zpow : ∀ {g : BMGroup f₀}, A g L_P = L_P → ∀ k : ℤ, A (g ^ k) L_P = L_P := by
    intro g hg k
    induction k with
    | zero => rw [zpow_zero, hA_one]; rfl
    | succ n ih =>
      rw [zpow_add, zpow_one]
      exact hfix_mul ih hg
    | pred n ih =>
      have hsub : (-(n : ℤ) - 1) = (-(n : ℤ)) + (-1 : ℤ) := by ring
      rw [hsub, zpow_add, zpow_neg_one]
      exact hfix_mul ih (hfix_inv hg)
  have hLP_a₁ : A a₁ L_P = L_P := by simpa [T] using hLP_T false
  have hLP_a₂ : A a₂ L_P = L_P := by simpa [T] using hLP_T true
  have hLP_P : ∀ g ∈ bmEndStab f₀ x₀ y₀, A g L_P = L_P := by
    intro g hg
    obtain ⟨k₁, u₁, hu₁, hg₁⟩ := TreeBoundary.endStab_decomp x₀ hg.1
    obtain ⟨k₂, u₂, hu₂, hg₂⟩ := TreeBoundary.endStab_decomp y₀ hg.2
    have hfact : g = a₁ ^ k₁ * a₂ ^ k₂ * ιU (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩) := by
      apply Prod.ext
      · simp [a₁, a₂, ιU, hg₁]
      · simp [a₁, a₂, ιU, hg₂]
    rw [hfact]
    exact hfix_mul (hfix_mul (hfix_zpow hLP_a₁ k₁) (hfix_zpow hLP_a₂ k₂))
      (hLP_mem.2 (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩))
  obtain ⟨μ', hprob, hreg, hmarg, -, hmap⟩ :=
    exists_measure_of_invariantState Λ N (H := bmEndStab f₀ x₀ y₀)
      ⟨L_P, hLP_mem.1.1⟩ hLP_mem.1.2 fun g hg F ↦ by
        have hF : A g L_P F = L_P F := congrFun (congrArg DFunLike.coe (hLP_P g hg)) F
        rw [hA_apply] at hF
        exact hF
  exact ⟨μ', hprob, hreg, hmarg, hmap⟩

end InducedAction

/-! ### 2. Burger--Mozes Radon--Nikodym Disintegration and Equivariance -/

section Disintegration

variable {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀))

/-- Existence of a Borel measurable disintegration `φ : bmFundDom f₀ Λ → StateSpace Z` for any
Borel probability measure `μ'` on `bmFundDom f₀ Λ × Z` projecting to `bmQuotMeasure f₀ Λ`. -/
public theorem exists_disintegration
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ' : Measure (bmFundDom f₀ Λ × Z)) [IsProbabilityMeasure μ']
    (hmarg : μ'.map Prod.fst = bmQuotMeasure f₀ Λ) :
    ∃ φ : bmFundDom f₀ Λ → StateSpace Z, Measurable φ ∧
      ∀ (f : C(Z, ℝ)) (A : Set (bmFundDom f₀ Λ)), MeasurableSet A →
        ∫ x in A, (φ x).1 f ∂(bmQuotMeasure f₀ Λ) =
          ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' :=
  exists_state_disintegration (bmQuotMeasure f₀ Λ) μ' hmarg

/-- Almost-everywhere equivariance of a disintegration `φ : bmFundDom f₀ Λ → StateSpace Z`
under any `g : BMGroup f₀` that preserves the measure `μ'` via `bmInducedSMul Λ N g`. -/
public theorem disintegration_equivariant [Λ.FiniteIndex] (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {μ' : Measure (bmFundDom f₀ Λ × Z)}
    {φ : bmFundDom f₀ Λ → StateSpace Z} (hφ_meas : Measurable φ)
    (hφ : ∀ (f : C(Z, ℝ)) (A : Set (bmFundDom f₀ Λ)), MeasurableSet A →
      ∫ x in A, (φ x).1 f ∂(bmQuotMeasure f₀ Λ) = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ')
    {g : BMGroup f₀} (hg : μ'.map (bmInducedSMul Λ N g) = μ') :
    ∀ᵐ x ∂(bmQuotMeasure f₀ Λ),
      φ (g • x) = (QuotientGroup.mk (bmCocycle Λ g x) : Λ ⧸ N) • φ x := by
  have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
  have _ : Countable (Λ ⧸ N) := Function.Surjective.countable QuotientGroup.mk_surjective
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥
  have _ : DiscreteTopology (Λ ⧸ N) := ⟨rfl⟩
  have hfib : ∀ h : BMGroup f₀, ∀ q : Λ ⧸ N,
      MeasurableSet {x : bmFundDom f₀ Λ | bmQuotCocycle Λ N h x = q} := fun h q ↦
    ((continuous_bmQuotCocycle_const Λ N h).isOpen_preimage {q} (isOpen_discrete _)).measurableSet
  exact state_disintegration_equivariant (bmQuotMeasure f₀ Λ) (bmQuotCocycle Λ N)
    (bmQuotCocycle_one Λ N) (bmQuotCocycle_mul Λ N) hφ_meas hφ
    (MeasureTheory.measurePreserving_smul g (bmQuotMeasure f₀ Λ))
    (continuous_const_smul g⁻¹).measurable
    (hfib g) (hfib g⁻¹) hg

end Disintegration

end PaperLib.Group.BurgerMozes
