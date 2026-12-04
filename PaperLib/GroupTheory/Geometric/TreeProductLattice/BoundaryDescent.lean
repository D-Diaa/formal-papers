/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.TreeProductLattice.FundDom

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.UniformEmbedding
import PaperLib.GroupTheory.Amenable.FixedPoint
import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryDescent
import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryMap
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Prod

/-!
# End-Stabilizer Invariant Measures and Equivariant Boundary Maps for Tree-Product Lattices

Construction (under standard Lean axioms) of end-stabilizer invariant measures, equivariant lifts,
and Borel lattice-equivariant boundary maps for general tree-product lattices `Λ` in
`AltTreeGroup X × AltTreeGroup Y` (`3 ≤ |X|`, `3 ≤ |Y|`) admitting a compact open fundamental
domain `Ω : TreeProdFundDom X Y Λ`:

1. **End-Stabilizer Invariant Measure**: Combining Day's fixed-point theorem for the amenable
   horospherical product `endStab₀ X x₀ × endStab₀ Y y₀` with the Markov–Kakutani fixed-point
   theorem for the commuting hyperbolic shifts `(hypShift x₀, 1)` and `(1, hypShift y₀)` yields a
   regular Borel probability measure on `Ω.Dom × Z` projecting to `Ω.quotMeasure` and invariant
   under the cocycle-induced action of `treeProdEndStab x₀ y₀`.
2. **Equivariant Lift**: Using unique factorization `g⁻¹ = x(g) * λ(g)` with `x(g) ∈ Ω.Dom` and
   `λ(g) ∈ Λ`, any `Ω.quotMeasure`-a.e. `H`-equivariant Borel map `φ : Ω.Dom → StateSpace Z` lifts
   to a Borel map `ψ₀ : AltTreeGroup X × AltTreeGroup Y → StateSpace Z` that is everywhere
   left-`Λ`-equivariant and `treeProdHaar X Y`-a.e. right-`H`-invariant.
3. **Borel Boundary Map**: Disintegrating the `treeProdEndStab x₀ y₀`-invariant measure over
   `Ω.quotMeasure`, lifting to `AltTreeGroup X × AltTreeGroup Y`, descending bounded Borel
   coordinates along `treeProdK X Y → treeProdK X Y / (treeProdK X Y ∩ P) ≃ TreeBoundary X ×
   TreeBoundary Y` via `L¹` continuous approximation and averaging, and extending from a countable
   dense `ℚ`-submodule of `C(Z, ℝ)` yields a Borel `Λ`-equivariant boundary map
   `ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z`.

## Main results

- `PaperLib.GroupTheory.Geometric.exists_treeProd_pInvariant_measure`
- `PaperLib.GroupTheory.Geometric.exists_treeProd_lift_of_equivariant`
- `PaperLib.GroupTheory.Geometric.exists_treeProd_boundaryMap_of_pEquivariant`

## References

- M. Burger and S. Mozes, *Lattices in product of trees*, Publ. Math. IHÉS **92** (2000),
  151–194, DOI `10.1007/bf02698916`.
- U. Bader and Y. Shalom, *Factor and normal subgroup theorems for lattices in products of
  groups*, Invent. Math. **163** (2006), 415–454, DOI `10.1007/s00222-005-0469-5`.
- B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press
  (2008), DOI `10.1017/cbo9780511542749`.
-/

public section

open Filter Group.BurgerMozes MeasureTheory PaperLib.Analysis PaperLib.MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators ContinuousMap Pointwise

namespace PaperLib.GroupTheory.Geometric

/-! ### 1. End-Stabilizer Invariant Probability Measure on `Ω.Dom × Z` -/

section PInvariantMeasure

private lemma exists_measure_of_treeProdInvariantState
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {H : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (L : StateSpace (Ω.Dom × Z))
    (hmarg : ∀ h : C(Ω.Dom, ℝ),
      L.1 (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂Ω.quotMeasure)
    (hinv : ∀ g ∈ H, ∀ F : C(Ω.Dom × Z, ℝ),
      L.1 (F.comp ⟨Ω.inducedSMul N g, Ω.continuous_inducedSMul_const N g⟩) = L.1 F) :
    ∃ μ' : Measure (Ω.Dom × Z), IsProbabilityMeasure μ' ∧ μ'.Regular ∧
      μ'.map Prod.fst = Ω.quotMeasure ∧
      (∀ F : C(Ω.Dom × Z, ℝ), ∫ p, F p ∂μ' = L.1 F) ∧
      ∀ g ∈ H, μ'.map (Ω.inducedSMul N g) = μ' := by
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥
  have _ : DiscreteTopology (Λ ⧸ N) := ⟨rfl⟩
  have hc_cont : ∀ g : AltTreeGroup X × AltTreeGroup Y, Continuous (Ω.quotCocycle N g) := fun g ↦
    (Ω.isLocallyConstant_quotCocycle N).continuous.comp (continuous_const.prodMk continuous_id)
  exact exists_measure_of_cocycleInvariantState Ω.quotMeasure (Ω.quotCocycle N)
    (Ω.quotCocycle_one N) (Ω.quotCocycle_mul N) hc_cont L hmarg hinv

/-- Existence of a regular Borel probability measure on `Ω.Dom × Z` projecting to `Ω.quotMeasure`
and invariant under the cocycle-induced action of `treeProdEndStab x₀ y₀`. -/
theorem exists_treeProd_pInvariant_measure
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] (x₀ : X) (y₀ : Y)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z] :
    ∃ μ' : Measure (Ω.Dom × Z), IsProbabilityMeasure μ' ∧ μ'.Regular ∧
      μ'.map Prod.fst = Ω.quotMeasure ∧
      ∀ g ∈ treeProdEndStab x₀ y₀, μ'.map (Ω.inducedSMul N g) = μ' := by
  let G := AltTreeGroup X × AltTreeGroup Y
  let E := WeakDual ℝ C(Ω.Dom × Z, ℝ)
  let actG : MulAction G (Ω.Dom × Z) := Ω.inducedMulAction N
  have hcontG : @ContinuousSMul G (Ω.Dom × Z) actG.toSMul _ _ := ⟨Ω.continuous_inducedSMul N⟩
  have hccG : @ContinuousConstSMul G (Ω.Dom × Z) _ actG.toSMul :=
    ⟨Ω.continuous_inducedSMul_const N⟩
  let A : G → E →ᴬ[ℝ] E := fun g ↦
    (@weakDualPushCLM (Ω.Dom × Z) _ _ G actG.toSMul hccG g).toContinuousAffineMap
  have hA_apply : ∀ (g : G) (L : E) (F : C(Ω.Dom × Z, ℝ)),
      A g L F = L (F.comp ⟨Ω.inducedSMul N g, Ω.continuous_inducedSMul_const N g⟩) := by
    intro g L F
    change (@weakDualPushCLM (Ω.Dom × Z) _ _ G actG.toSMul hccG g L) F = _
    rw [weakDualPushCLM_apply]; congr 1; ext p; exact stateCompSMul_apply (Q := G) g F p
  have hA_one : A 1 = ContinuousAffineMap.id ℝ E := by
    ext L; apply WeakDual.toStrongDual.injective; apply ContinuousLinearMap.ext; intro F
    change A 1 L F = L F; rw [hA_apply]
    rw [show F.comp ⟨Ω.inducedSMul N 1, Ω.continuous_inducedSMul_const N 1⟩ = F from
      by ext p; exact congrArg F (Ω.inducedSMul_one N p)]
  have hA_mul : ∀ g₁ g₂ : G, A (g₁ * g₂) = (A g₁).comp (A g₂) := by
    intro g₁ g₂; ext L; apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext; intro F
    change A (g₁ * g₂) L F = A g₁ (A g₂ L) F; rw [hA_apply, hA_apply, hA_apply]
    congr 1; ext p; exact congrArg F (Ω.inducedSMul_mul N g₁ g₂ p)
  let M₁ : Set E := {L ∈ StateSpace (Ω.Dom × Z) |
    ∀ h : C(Ω.Dom, ℝ), L (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂Ω.quotMeasure}
  have hM₁_ne : M₁.Nonempty := by
    let z₀ : Z := Classical.arbitrary Z
    have hcont_z₀ : ∀ F : C(Ω.Dom × Z, ℝ),
        Integrable (fun x : Ω.Dom ↦ F (x, z₀)) Ω.quotMeasure := fun F ↦
      (F.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let Λ₀ : C(Ω.Dom × Z, ℝ) →ₚ[ℝ] ℝ :=
      { toFun F := ∫ x, F (x, z₀) ∂Ω.quotMeasure
        map_add' F₁ F₂ := integral_add (hcont_z₀ F₁) (hcont_z₀ F₂)
        map_smul' c F := by simpa using integral_smul c (fun x : Ω.Dom ↦ F (x, z₀))
        monotone' F₁ F₂ hle := integral_mono (hcont_z₀ F₁) (hcont_z₀ F₂) fun x ↦ hle (x, z₀) }
    have h1 : Λ₀ 1 = 1 := by
      change ∫ _ : Ω.Dom, (1 : ℝ) ∂Ω.quotMeasure = 1
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one]
    exact ⟨(positiveLinearMapToState Λ₀ h1).1, (positiveLinearMapToState Λ₀ h1).2,
      fun h ↦ by rw [positiveLinearMapToState_apply]; rfl⟩
  have hM₁_closed : IsClosed M₁ := by
    rw [show M₁ = StateSpace (Ω.Dom × Z) ∩ ⋂ h : C(Ω.Dom, ℝ),
        {L : E | L (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂Ω.quotMeasure} from
      by ext L; simp [M₁]]
    exact isClosed_stateSpace.inter (isClosed_iInter fun h ↦ isClosed_eq
      (WeakBilin.eval_continuous (topDualPairing ℝ C(Ω.Dom × Z, ℝ))
        (h.comp ⟨Prod.fst, continuous_fst⟩)) continuous_const)
  have hM₁_comp : IsCompact M₁ :=
    isCompact_stateSpace.of_isClosed_subset hM₁_closed (fun _ hL ↦ hL.1)
  have hM₁_conv : Convex ℝ M₁ := fun L₁ hL₁ L₂ hL₂ a b ha hb hab ↦
    ⟨convex_stateSpace hL₁.1 hL₂.1 ha hb hab, fun h ↦ by
      change a * L₁ (h.comp ⟨Prod.fst, continuous_fst⟩) +
        b * L₂ (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂Ω.quotMeasure
      rw [hL₁.2 h, hL₂.2 h, ← add_mul, hab, one_mul]⟩
  have hA_maps : ∀ g : G, Set.MapsTo (A g) M₁ M₁ := fun g L hL ↦ by
    refine ⟨mem_stateSpace_iff.mpr ⟨fun F hF ↦ ?_, ?_⟩, fun h ↦ ?_⟩
    · rw [hA_apply]
      exact stateSpace_nonneg ⟨L, hL.1⟩ (f := F.comp ⟨Ω.inducedSMul N g,
        Ω.continuous_inducedSMul_const N g⟩) (fun p ↦ hF (Ω.inducedSMul N g p))
    · have h1 : (1 : C(Ω.Dom × Z, ℝ)).comp
          ⟨Ω.inducedSMul N g, Ω.continuous_inducedSMul_const N g⟩ = 1 := by ext p; rfl
      rw [hA_apply, h1, stateSpace_apply_one ⟨L, hL.1⟩]
    · rw [hA_apply]
      have hcomp : (h.comp ⟨(Prod.fst : Ω.Dom × Z → Ω.Dom), continuous_fst⟩).comp
          ⟨Ω.inducedSMul N g, Ω.continuous_inducedSMul_const N g⟩ =
          (h.comp ⟨fun x : Ω.Dom ↦ g • x, continuous_const_smul g⟩).comp
            ⟨(Prod.fst : Ω.Dom × Z → Ω.Dom), continuous_fst⟩ := by ext p; rfl
      rw [hcomp, hL.2]
      have _ := Ω.smulInvariantMeasure_quotMeasure hX hY
      exact MeasureTheory.integral_smul_eq_self h
  let U := ↥(TreeBoundary.endStab₀ X x₀) × ↥(TreeBoundary.endStab₀ Y y₀)
  have _ := PaperLib.Group.BurgerMozes.amenable_endStab₀ hX x₀
  have _ := PaperLib.Group.BurgerMozes.amenable_endStab₀ hY y₀
  let ιU : U → G := fun u ↦ (u.1.1, u.2.1)
  have hιU_cont : Continuous ιU :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let AU : U → E →ᴬ[ℝ] E := fun u ↦ A (ιU u)
  have hAU_act : ContinuousAffineMap.IsContinuousAffineAction AU :=
    ContinuousAffineMap.isContinuousAffineAction_iff.mpr
      ⟨by change A (1, 1) = _; exact hA_one, fun u₁ u₂ ↦ hA_mul (ιU u₁) (ιU u₂)⟩
  have hAU_cont :
      Continuous (fun p : U × M₁ ↦ (⟨AU p.1 p.2.1, hA_maps (ιU p.1) p.2.2⟩ : M₁)) := by
    have hsmul_st : @ContinuousSMul G (StateSpace (Ω.Dom × Z))
        (@instMulActionStateSpace (Ω.Dom × Z) _ _ G _ actG hccG).toSMul _ _ :=
      @instContinuousSMulStateSpace (Ω.Dom × Z) _ _ G _ _ actG hcontG
    have h1 : Continuous
        (fun p : U × M₁ ↦ (ιU p.1, (⟨p.2.1, p.2.2.1⟩ : StateSpace (Ω.Dom × Z)))) :=
      (hιU_cont.comp continuous_fst).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
    exact Continuous.subtype_mk (continuous_subtype_val.comp (hsmul_st.continuous_smul.comp h1)) _
  obtain ⟨L_U, hLU_mem, hLU_fix⟩ :=
    TauCeti.Amenable.exists_fixedPoint_continuousAffineMap hM₁_ne hM₁_comp hM₁_conv AU
      hAU_act (fun u ↦ hA_maps (ιU u)) hAU_cont
  let M_U : Set E := {L ∈ M₁ | ∀ u : U, AU u L = L}
  have hMU_ne : M_U.Nonempty := ⟨L_U, hLU_mem, hLU_fix⟩
  have hMU_closed : IsClosed M_U := by
    rw [show M_U = M₁ ∩ ⋂ u : U, {L : E | AU u L = L} from by ext L; simp [M_U]]
    exact hM₁_closed.inter (isClosed_iInter fun u ↦ isClosed_eq (AU u).continuous continuous_id)
  have hMU_comp : IsCompact M_U := hM₁_comp.of_isClosed_subset hMU_closed (fun _ hL ↦ hL.1)
  have hMU_conv : Convex ℝ M_U := fun L₁ hL₁ L₂ hL₂ a b ha hb hab ↦
    ⟨hM₁_conv hL₁.1 hL₂.1 ha hb hab, fun u ↦ by
      have haff : ∀ L : E, AU u L = (AU u).contLinear L := fun L ↦ by
        have h0 : AU u 0 = 0 := by
          apply WeakDual.toStrongDual.injective; apply ContinuousLinearMap.ext; intro F
          change A (ιU u) 0 F = (0 : E) F; rw [hA_apply]; rfl
        simpa [h0] using congrFun (AU u).decomp L
      rw [haff, map_add, map_smul, map_smul, ← haff, ← haff, hL₁.2 u, hL₂.2 u]⟩
  let a₁ : G := (AltTreeGroup.hypShift x₀, 1)
  let a₂ : G := (1, AltTreeGroup.hypShift y₀)
  let T : Bool → E →ᴬ[ℝ] E := fun b ↦ if b then A a₂ else A a₁
  have hT_maps : ∀ b : Bool, Set.MapsTo (T b) M_U M_U := by
    intro b L hL
    cases b
    · refine ⟨hA_maps a₁ hL.1, fun u ↦ ?_⟩
      let u₁' : AltTreeGroup X :=
        (AltTreeGroup.hypShift x₀ ^ (-1 : ℤ)) * u.1.1 *
          (AltTreeGroup.hypShift x₀ ^ (-1 : ℤ))⁻¹
      have hu₁' : u₁' ∈ TreeBoundary.endStab₀ X x₀ :=
        TreeBoundary.endStab₀_conj_hypShift x₀ (-1) u.1.2
      have hconj : ιU u * a₁ = a₁ * ιU (⟨u₁', hu₁'⟩, u.2) := by
        apply Prod.ext
        · change u.1.1 * AltTreeGroup.hypShift x₀ = AltTreeGroup.hypShift x₀ *
            ((AltTreeGroup.hypShift x₀ ^ (-1 : ℤ)) * u.1.1 *
              (AltTreeGroup.hypShift x₀ ^ (-1 : ℤ))⁻¹)
          simp [mul_assoc]
        · change u.2.1 * 1 = 1 * u.2.1; simp
      change A (ιU u) (A a₁ L) = A a₁ L
      have h1 : A (ιU u) (A a₁ L) = A (ιU u * a₁) L :=
        (congrFun (congrArg DFunLike.coe (hA_mul (ιU u) a₁)) L).symm
      have h2 : A (a₁ * ιU (⟨u₁', hu₁'⟩, u.2)) L = A a₁ (A (ιU (⟨u₁', hu₁'⟩, u.2)) L) :=
        congrFun (congrArg DFunLike.coe (hA_mul a₁ (ιU (⟨u₁', hu₁'⟩, u.2)))) L
      rw [h1, hconj, h2, hL.2 (⟨u₁', hu₁'⟩, u.2)]
    · refine ⟨hA_maps a₂ hL.1, fun u ↦ ?_⟩
      let u₂' : AltTreeGroup Y :=
        (AltTreeGroup.hypShift y₀ ^ (-1 : ℤ)) * u.2.1 *
          (AltTreeGroup.hypShift y₀ ^ (-1 : ℤ))⁻¹
      have hu₂' : u₂' ∈ TreeBoundary.endStab₀ Y y₀ :=
        TreeBoundary.endStab₀_conj_hypShift y₀ (-1) u.2.2
      have hconj : ιU u * a₂ = a₂ * ιU (u.1, ⟨u₂', hu₂'⟩) := by
        apply Prod.ext
        · change u.1.1 * 1 = 1 * u.1.1; simp
        · change u.2.1 * AltTreeGroup.hypShift y₀ = AltTreeGroup.hypShift y₀ *
            ((AltTreeGroup.hypShift y₀ ^ (-1 : ℤ)) * u.2.1 *
              (AltTreeGroup.hypShift y₀ ^ (-1 : ℤ))⁻¹)
          simp [mul_assoc]
      change A (ιU u) (A a₂ L) = A a₂ L
      have h1 : A (ιU u) (A a₂ L) = A (ιU u * a₂) L :=
        (congrFun (congrArg DFunLike.coe (hA_mul (ιU u) a₂)) L).symm
      have h2 : A (a₂ * ιU (u.1, ⟨u₂', hu₂'⟩)) L = A a₂ (A (ιU (u.1, ⟨u₂', hu₂'⟩)) L) :=
        congrFun (congrArg DFunLike.coe (hA_mul a₂ (ιU (u.1, ⟨u₂', hu₂'⟩)))) L
      rw [h1, hconj, h2, hL.2 (u.1, ⟨u₂', hu₂'⟩)]
  have hT_comm : ∀ b₁ b₂ : Bool, (T b₁).comp (T b₂) = (T b₂).comp (T b₁) := by
    intro b₁ b₂
    have ha_comm : a₁ * a₂ = a₂ * a₁ := Prod.ext
      (by change AltTreeGroup.hypShift x₀ * 1 = 1 * AltTreeGroup.hypShift x₀; simp)
      (by change 1 * AltTreeGroup.hypShift y₀ = AltTreeGroup.hypShift y₀ * 1; simp)
    cases b₁ <;> cases b₂
    · rfl
    · simp only [T, Bool.false_eq_true, ↓reduceIte, ← hA_mul, ha_comm]
    · simp only [T, Bool.false_eq_true, ↓reduceIte, ← hA_mul, ha_comm]
    · rfl
  obtain ⟨L_P, hLP_mem, hLP_T⟩ :=
    exists_common_fixedPoint_commuting_continuousAffineMap hMU_ne hMU_comp hMU_conv T hT_maps
      hT_comm
  have hfix_mul : ∀ {g₁ g₂ : G}, A g₁ L_P = L_P → A g₂ L_P = L_P →
      A (g₁ * g₂) L_P = L_P := fun {g₁ g₂} h1 h2 ↦ by
    rw [hA_mul]; change A g₁ (A g₂ L_P) = L_P; rw [h2, h1]
  have hfix_inv : ∀ {g : G}, A g L_P = L_P → A g⁻¹ L_P = L_P := fun {g} hg ↦ by
    have h1 : A (g⁻¹ * g) L_P = L_P := by rw [inv_mul_cancel, hA_one]; rfl
    rw [hA_mul] at h1; change A g⁻¹ (A g L_P) = L_P at h1; rwa [hg] at h1
  have hfix_zpow : ∀ {g : G}, A g L_P = L_P → ∀ k : ℤ, A (g ^ k) L_P = L_P := by
    intro g hg k
    induction k with
    | zero => rw [zpow_zero, hA_one]; rfl
    | succ n ih => rw [zpow_add, zpow_one]; exact hfix_mul ih hg
    | pred n ih =>
      rw [show (-(n : ℤ) - 1) = (-(n : ℤ)) + (-1 : ℤ) from by ring, zpow_add, zpow_neg_one]
      exact hfix_mul ih (hfix_inv hg)
  have hLP_a₁ : A a₁ L_P = L_P := by simpa [T] using hLP_T false
  have hLP_a₂ : A a₂ L_P = L_P := by simpa [T] using hLP_T true
  have hLP_P : ∀ g ∈ treeProdEndStab x₀ y₀, A g L_P = L_P := by
    intro g hg
    obtain ⟨k₁, u₁, hu₁, hg₁⟩ := TreeBoundary.endStab_decomp x₀ hg.1
    obtain ⟨k₂, u₂, hu₂, hg₂⟩ := TreeBoundary.endStab_decomp y₀ hg.2
    have hfact : g = a₁ ^ k₁ * a₂ ^ k₂ * ιU (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩) := Prod.ext
      (by
        change g.1 = (AltTreeGroup.hypShift x₀ ^ k₁) * ((1 : AltTreeGroup X) ^ k₂) * u₁
        simp [hg₁])
      (by
        change g.2 = ((1 : AltTreeGroup Y) ^ k₁) * (AltTreeGroup.hypShift y₀ ^ k₂) * u₂
        simp [hg₂])
    rw [hfact]
    exact hfix_mul (hfix_mul (hfix_zpow hLP_a₁ k₁) (hfix_zpow hLP_a₂ k₂))
      (hLP_mem.2 (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩))
  obtain ⟨μ', hprob, hreg, hmarg, -, hmap⟩ :=
    exists_measure_of_treeProdInvariantState Ω N (H := treeProdEndStab x₀ y₀)
      ⟨L_P, hLP_mem.1.1⟩ hLP_mem.1.2 fun g hg F ↦ by
        have hF : A g L_P F = L_P F := congrFun (congrArg DFunLike.coe (hLP_P g hg)) F
        rw [hA_apply] at hF; exact hF
  exact ⟨μ', hprob, hreg, hmarg, hmap⟩

end PInvariantMeasure

/-! ### 2. Equivariant Lift to `AltTreeGroup X × AltTreeGroup Y` -/

section EquivariantLift

/-- Lift a Borel map `φ : Ω.Dom → StateSpace Z` that is `Ω.quotMeasure`-a.e. `H`-equivariant
to a Borel map `ψ₀ : AltTreeGroup X × AltTreeGroup Y → StateSpace Z` that is everywhere
left-`Λ`-equivariant and `treeProdHaar X Y`-a.e. right-`H`-invariant. -/
theorem exists_treeProd_lift_of_equivariant
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {H : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    {φ : Ω.Dom → StateSpace Z} (hφ_meas : Measurable φ)
    (hφ_eq : ∀ h ∈ H, ∀ᵐ x ∂Ω.quotMeasure,
      φ (h • x) = (QuotientGroup.mk (Ω.cocycle h x) : Λ ⧸ N) • φ x) :
    ∃ ψ₀ : AltTreeGroup X × AltTreeGroup Y → StateSpace Z, Measurable ψ₀ ∧
      (∀ (γ : Λ) (g : AltTreeGroup X × AltTreeGroup Y),
        ψ₀ (γ.1 * g) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ₀ g) ∧
      (∀ h ∈ H, ∀ᵐ g ∂treeProdHaar X Y, ψ₀ (g * h) = ψ₀ g) := by
  classical
  have _ : Countable Λ := Ω.countable_lattice
  have _ := isInvInvariant_treeProdHaar hX hY
  have _ := isMulRightInvariant_treeProdHaar hX hY
  let G := AltTreeGroup X × AltTreeGroup Y
  let decomp : G → Ω.Dom × Λ := fun g ↦
    let p := (Ω.unique_decomp g⁻¹).choose
    (⟨p.fst.val, p.fst.property⟩, p.snd)
  have hdecomp_spec : ∀ g : G, g⁻¹ = (decomp g).1.val * (decomp g).2.1 := fun g ↦
    (Ω.unique_decomp g⁻¹).choose_spec.1
  have hdecomp_uniq : ∀ (g : G) (x : Ω.Dom) (lam : Λ),
      g⁻¹ = x.val * lam.1 → decomp g = (x, lam) := fun g x lam h ↦ by
    have huniq := (Ω.unique_decomp g⁻¹).choose_spec.2 (⟨x.val, x.mem⟩, lam) h
    refine Prod.ext (TreeProdFundDom.Dom.ext ?_) (Subtype.ext ?_)
    · exact congrArg (fun q ↦ q.fst.val) huniq.symm
    · exact congrArg (fun q ↦ q.snd.val) huniq.symm
  let ψ₀ : G → StateSpace Z := fun g ↦
    (QuotientGroup.mk (decomp g).2⁻¹ : Λ ⧸ N) • φ (decomp g).1
  have hψ₀_meas : Measurable ψ₀ := by
    let V : Λ → Set G := fun lam ↦ {g : G | g⁻¹ * (lam.1)⁻¹ ∈ Ω.carrier}
    have hV_open : ∀ lam : Λ, IsOpen (V lam) := fun lam ↦
      Ω.isOpen.preimage (continuous_inv.mul continuous_const)
    have hV_eq : ∀ (lam : Λ) (g : G), g ∈ V lam ↔ (decomp g).2 = lam := fun lam g ↦ by
      constructor
      · intro hg
        have heq : g⁻¹ = (⟨g⁻¹ * (lam.1)⁻¹, hg⟩ : Ω.Dom).val * lam.1 := by simp [mul_assoc]
        exact congrArg Prod.snd (hdecomp_uniq g ⟨g⁻¹ * (lam.1)⁻¹, hg⟩ lam heq)
      · intro hlam
        change g⁻¹ * (lam.1)⁻¹ ∈ Ω.carrier
        rw [hdecomp_spec g, hlam, mul_inv_cancel_right]
        exact (decomp g).1.mem
    let ι : ∀ lam : Λ, ↥(V lam) → Ω.Dom := fun lam g ↦ ⟨g.1⁻¹ * (lam.1)⁻¹, g.2⟩
    have hι_cont : ∀ lam : Λ, Continuous (ι lam) := fun lam ↦
      continuous_induced_rng.mpr ((continuous_inv.comp continuous_subtype_val).mul continuous_const)
    intro A hA
    have hpre : ψ₀ ⁻¹' A = ⋃ lam : Λ, Subtype.val ''
        ((fun g : ↥(V lam) ↦ (QuotientGroup.mk lam⁻¹ : Λ ⧸ N) • φ (ι lam g)) ⁻¹' A) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hg
        have hmem : g ∈ V (decomp g).2 := (hV_eq _ _).mpr rfl
        refine ⟨(decomp g).2, ⟨g, hmem⟩, ?_, rfl⟩
        have hx : ι (decomp g).2 ⟨g, hmem⟩ = (decomp g).1 := TreeProdFundDom.Dom.ext (by
          change g⁻¹ * ((decomp g).2.1)⁻¹ = (decomp g).1.val
          rw [hdecomp_spec g, mul_inv_cancel_right])
        rwa [hx]
      · rintro ⟨lam, ⟨g, hmem⟩, hA', rfl⟩
        have hlam : (decomp g).2 = lam := (hV_eq lam g).mp hmem
        have hx : ι lam ⟨g, hmem⟩ = (decomp g).1 := TreeProdFundDom.Dom.ext (by
          change g⁻¹ * (lam.1)⁻¹ = (decomp g).1.val
          rw [hdecomp_spec g, hlam, mul_inv_cancel_right])
        rw [hx] at hA'
        simpa only [ψ₀, hlam] using hA'
    rw [hpre]
    refine MeasurableSet.iUnion fun lam ↦
      (MeasurableEmbedding.subtype_coe (hV_open lam).measurableSet).measurableSet_image.mpr ?_
    exact ((continuous_const_smul (QuotientGroup.mk lam⁻¹ : Λ ⧸ N)).measurable.comp
      (hφ_meas.comp (hι_cont lam).measurable)) hA
  have hψ₀_left : ∀ (γ : Λ) (g : G),
      ψ₀ (γ.1 * g) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ₀ g := fun γ g ↦ by
    have hinv : (γ.1 * g)⁻¹ = (decomp g).1.val * ((decomp g).2 * γ⁻¹).1 := by
      rw [mul_inv_rev, hdecomp_spec g, mul_assoc]; rfl
    have hd := hdecomp_uniq (γ.1 * g) (decomp g).1 ((decomp g).2 * γ⁻¹) hinv
    dsimp only [ψ₀]
    rw [hd, mul_inv_rev, inv_inv, QuotientGroup.mk_mul, mul_smul]
  have hψ₀_right : ∀ h ∈ H, ∀ᵐ g ∂treeProdHaar X Y, ψ₀ (g * h) = ψ₀ g := fun h hh ↦ by
    have hae_x := hφ_eq h⁻¹ (inv_mem hh)
    let E : Set Ω.Dom :=
      {x : Ω.Dom | φ (h⁻¹ • x) ≠ (QuotientGroup.mk (Ω.cocycle h⁻¹ x) : Λ ⧸ N) • φ x}
    have hE_null : Ω.quotMeasure E = 0 := by rw [ae_iff] at hae_x; exact hae_x
    obtain ⟨E', hEE', hE'_meas, hE'_null⟩ := exists_measurable_superset_of_null hE_null
    have hE'_haar : treeProdHaar X Y (TreeProdFundDom.Dom.val '' E') = 0 := by
      rw [Ω.quotMeasure_apply hE'_meas] at hE'_null
      rcases mul_eq_zero.mp hE'_null with hinv0 | h0
      · exact absurd hinv0 (ENNReal.inv_ne_zero.mpr Ω.haar_carrier_ne_top)
      · exact h0
    let bad : Set G :=
      ⋃ lam : Λ, Inv.inv ⁻¹' ((· * lam.1) '' (TreeProdFundDom.Dom.val '' E'))
    have hbad_null : treeProdHaar X Y bad = 0 := by
      refine measure_iUnion_null fun lam ↦ ?_
      have himg : (· * lam.1) '' (TreeProdFundDom.Dom.val '' E') =
          (· * (lam.1)⁻¹) ⁻¹' (TreeProdFundDom.Dom.val '' E') := by
        ext g; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨u, hu, rfl⟩; simpa [mul_assoc] using hu,
          fun hg ↦ ⟨g * (lam.1)⁻¹, hg, by simp [mul_assoc]⟩⟩
      rw [Measure.measure_preimage_inv, himg, measure_preimage_mul_right, hE'_haar]
    refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hbad_null) fun g hg ↦ ?_
    have hx_not : (decomp g).1 ∉ E := fun hxE ↦ hg (Set.mem_iUnion.mpr ⟨(decomp g).2,
      ⟨(decomp g).1.val, ⟨(decomp g).1, hEE' hxE, rfl⟩, (hdecomp_spec g).symm⟩⟩)
    have hφ_at : φ (h⁻¹ • (decomp g).1) =
        (QuotientGroup.mk (Ω.cocycle h⁻¹ (decomp g).1) : Λ ⧸ N) • φ (decomp g).1 :=
      not_not.mp hx_not
    have hinv_gh : (g * h)⁻¹ =
        (h⁻¹ • (decomp g).1).val * (Ω.cocycle h⁻¹ (decomp g).1 * (decomp g).2).1 := by
      calc (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
        _ = h⁻¹ * ((decomp g).1.val * (decomp g).2.1) := by rw [hdecomp_spec g]
        _ = (h⁻¹ * (decomp g).1.val) * (decomp g).2.1 := (mul_assoc _ _ _).symm
        _ = ((h⁻¹ • (decomp g).1).val * (Ω.cocycle h⁻¹ (decomp g).1).1) * (decomp g).2.1 := by
              rw [Ω.fundAction_mul_cocycle, Ω.smul_def]
        _ = _ := by rw [mul_assoc]; rfl
    have hd := hdecomp_uniq (g * h) (h⁻¹ • (decomp g).1)
      (Ω.cocycle h⁻¹ (decomp g).1 * (decomp g).2) hinv_gh
    change (QuotientGroup.mk (decomp (g * h)).2⁻¹ : Λ ⧸ N) • φ (decomp (g * h)).1 = _
    rw [hd, hφ_at, mul_inv_rev, QuotientGroup.mk_mul, mul_smul,
      ← mul_smul (QuotientGroup.mk (Ω.cocycle h⁻¹ (decomp g).1)⁻¹ : Λ ⧸ N),
      ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul]
  exact ⟨ψ₀, hψ₀_meas, hψ₀_left, hψ₀_right⟩

end EquivariantLift

/-! ### 3. Borel Descent on `treeProdK` and Construction of the Equivariant Boundary Map -/

section BoundaryDescent

private lemma treeProdHaar_eq_prod
    (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    treeProdHaar X Y =
      (AltTreeGroup.altHaar (X := X)).prod (AltTreeGroup.altHaar (X := Y)) := by
  let ν : Measure (AltTreeGroup X × AltTreeGroup Y) :=
    (AltTreeGroup.altHaar (X := X)).prod (AltTreeGroup.altHaar (X := Y))
  have _ := isHaarMeasure_treeProdHaar X Y
  have _ := isMulLeftInvariant_treeProdHaar X Y
  have _ : TopologicalSpace.MetrizableSpace (AltTreeGroup X × AltTreeGroup Y) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (AltTreeGroup X × AltTreeGroup Y)
  have _ : (treeProdHaar X Y).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (treeProdHaar X Y)
  have _ : ν.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have heq : treeProdHaar X Y = (Measure.haarScalarFactor (treeProdHaar X Y) ν : ℝ≥0∞) • ν :=
    Measure.isMulLeftInvariant_eq_smul_of_regular (treeProdHaar X Y) ν
  have hKset : (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) =
      (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X)) ×ˢ
        (AltTreeGroup.ballStab Y 0 : Set (AltTreeGroup Y)) := by
    ext g
    simp only [SetLike.mem_coe, mem_treeProdK_iff, Set.mem_prod, AltTreeGroup.mem_ballStab_zero_iff]
  have hνK : ν (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) = 1 := by
    rw [hKset, Measure.prod_prod, AltTreeGroup.altHaar_ballStab_zero,
      AltTreeGroup.altHaar_ballStab_zero, mul_one]
  have h1 := congrArg (fun μ : Measure (AltTreeGroup X × AltTreeGroup Y) ↦
    μ (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y))) heq
  rw [treeProdHaar_treeProdK, smul_apply, smul_eq_mul, hνK, mul_one] at h1
  rwa [← h1, one_smul] at heq

private lemma restrict_treeProdHaar_treeProdK_eq_prod_kHaar
    (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    (treeProdHaar X Y).restrict (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) =
      (TreeBoundary.kHaar X).prod (TreeBoundary.kHaar Y) := by
  have hKset : (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) =
      (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X)) ×ˢ
        (AltTreeGroup.ballStab Y 0 : Set (AltTreeGroup Y)) := by
    ext g
    simp only [SetLike.mem_coe, mem_treeProdK_iff, Set.mem_prod, AltTreeGroup.mem_ballStab_zero_iff]
  rw [treeProdHaar_eq_prod, hKset, ← Measure.prod_restrict]
  rfl

private lemma comap_treeProdK_apply
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (s : Set ↥(treeProdK X Y)) (hs : MeasurableSet s) :
    (treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y) s =
      treeProdHaar X Y (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦
      (MeasurableEmbedding.subtype_coe (isOpen_treeProdK X Y).measurableSet).measurableSet_image.mpr
        ht)
    (treeProdHaar X Y) hs

private lemma exists_borel_descent_of_right_inv
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) (x₀ : X) (y₀ : Y)
    {h : ↥(treeProdK X Y) → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M)
    (hh_bdd : ∀ k, |h k| ≤ M)
    (hh_inv : ∀ p ∈ treeProdEndStab x₀ y₀, ∀ hp : p ∈ treeProdK X Y,
      ∀ᵐ k ∂((treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)),
        h (k * ⟨p, hp⟩) = h k) :
    ∃ g : TreeBoundary X × TreeBoundary Y → ℝ,
      Measurable g ∧ (∀ b, |g b| ≤ M) ∧
      ∀ᵐ k ∂((treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)),
        g (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = h k := by
  let K := ↥(treeProdK X Y)
  let B₁ := TreeBoundary X
  let B₂ := TreeBoundary Y
  let μK : Measure K := (treeProdHaar X Y).comap (Subtype.val : K → AltTreeGroup X × AltTreeGroup Y)
  have _ := isMulRightInvariant_treeProdHaar hX hY
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_treeProdK X Y)
  have _ : IsProbabilityMeasure μK := ⟨by
    rw [comap_treeProdK_apply Set.univ .univ, Set.image_univ, Subtype.range_coe,
      treeProdHaar_treeProdK]⟩
  have _ : μK.IsMulRightInvariant := by
    refine ⟨fun k₀ ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_mul_const k₀).measurable hs,
      comap_treeProdK_apply _ (hs.preimage (continuous_mul_const k₀).measurable),
      comap_treeProdK_apply s hs]
    have himg : Subtype.val '' ((· * k₀) ⁻¹' s) = (· * k₀.1) ⁻¹' (Subtype.val '' s) := by
      ext g
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k * k₀, hk, rfl⟩
      · rintro ⟨k, hk, hgk⟩
        have hg_mem : g ∈ treeProdK X Y := by
          rw [show g = k.1 * k₀.1⁻¹ from by rw [hgk, mul_inv_cancel_right]]
          exact mul_mem k.2 (inv_mem k₀.2)
        refine ⟨⟨g, hg_mem⟩, ?_, rfl⟩
        rwa [show (⟨g, hg_mem⟩ : K) * k₀ = k from Subtype.ext hgk.symm]
    rw [himg, measure_preimage_mul_right]
  have _ : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : TopologicalSpace.MetrizableSpace K :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable K
  have _ : μK.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μK
  let KP : Subgroup K := (treeProdEndStab x₀ y₀).comap (treeProdK X Y).subtype
  have hKP_closed : IsClosed (KP : Set K) :=
    (isClosed_treeProdEndStab x₀ y₀).preimage continuous_subtype_val
  have _ : CompactSpace KP :=
    isCompact_iff_compactSpace.mp (isCompact_univ.of_isClosed_subset hKP_closed (subset_univ _))
  let μKP : Measure KP := Measure.haarMeasure
    (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts KP)
  have _ : IsProbabilityMeasure μKP := ⟨Measure.haarMeasure_self⟩
  let πK : K → B₁ × B₂ := fun k ↦
    (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)
  have hπK_cont : Continuous πK :=
    (continuous_smul.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)).prodMk
      (continuous_smul.comp
        ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))
  have hπK_surj : Function.Surjective πK := fun ⟨ξ₁, ξ₂⟩ ↦ by
    obtain ⟨k₁, hk₁, hξ₁⟩ := ballStab_zero_transitive_boundary hX x₀ ξ₁
    obtain ⟨k₂, hk₂, hξ₂⟩ := ballStab_zero_transitive_boundary hY y₀ ξ₂
    refine ⟨⟨(k₁, k₂), mem_treeProdK_iff.mpr
      ⟨AltTreeGroup.mem_ballStab_zero_iff.mp hk₁,
        AltTreeGroup.mem_ballStab_zero_iff.mp hk₂⟩⟩, Prod.ext hξ₁ hξ₂⟩
  have hπK_quot : Topology.IsQuotientMap πK :=
    hπK_cont.isClosedMap.isQuotientMap hπK_cont hπK_surj
  have hstep : ∀ n : ℕ, ∃ gn : B₁ × B₂ → ℝ,
      Continuous gn ∧ (∀ b, |gn b| ≤ M) ∧
      ∫ k, |h k - gn (πK k)| ∂μK ≤ (4 : ℝ)⁻¹ ^ n := fun n ↦ by
    have hh_int : Integrable h μK :=
      Integrable.of_bound hh_meas.aestronglyMeasurable M (ae_of_all _ fun k ↦ by
        rw [Real.norm_eq_abs]; exact hh_bdd k)
    obtain ⟨c, -, hc_err, hc_cont, -⟩ :=
      hh_int.exists_hasCompactSupport_integral_sub_le (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) n)
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : K, ‖c x‖ ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_range hc_cont.norm).isBounded.subset_closedBall (0 : ℝ)
      refine ⟨B, fun x ↦ ?_⟩
      simpa [Metric.mem_closedBall, Real.dist_eq] using hB (Set.mem_range_self x)
    let cAvg : K → ℝ := fun k ↦ ∫ q : KP, c (k * q.1) ∂μKP
    have hcAvg_cont : Continuous cAvg :=
      continuous_of_dominated (F := fun k (q : KP) ↦ c (k * q.1)) (bound := fun _ ↦ max B 0)
        (fun k ↦ (hc_cont.comp
          ((continuous_const_mul k).comp continuous_subtype_val)).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun q ↦ (hB _).trans (le_max_left _ _))
        (integrable_const _) (ae_of_all _ fun q ↦ hc_cont.comp (continuous_mul_const q.1))
    have hcAvg_inv : ∀ (k : K) (q₀ : KP), cAvg (k * q₀.1) = cAvg k := fun k q₀ ↦ by
      dsimp only [cAvg]
      rw [show (fun q : KP ↦ c (k * q₀.1 * q.1)) = fun q : KP ↦ c (k * (q₀ * q).1) from
        funext fun q ↦ by simp [mul_assoc]]
      exact integral_mul_left_eq_self (fun q : KP ↦ c (k * q.1)) q₀
    let gRaw : B₁ × B₂ → ℝ := fun b ↦ cAvg (Function.surjInv hπK_surj b)
    have hgRaw_comp : ∀ k : K, gRaw (πK k) = cAvg k := fun k ↦ by
      let k₀ := Function.surjInv hπK_surj (πK k)
      have hk₀ : πK k₀ = πK k := Function.surjInv_eq hπK_surj (πK k)
      have hmem_KP : k⁻¹ * k₀ ∈ KP := by
        have h1 : k₀.1.1 • TreeBoundary.posEnd x₀ = k.1.1 • TreeBoundary.posEnd x₀ :=
          congrArg Prod.fst hk₀
        have h2 : k₀.1.2 • TreeBoundary.posEnd y₀ = k.1.2 • TreeBoundary.posEnd y₀ :=
          congrArg Prod.snd hk₀
        exact mem_treeProdEndStab_iff.mpr
          ⟨show (k.1.1⁻¹ * k₀.1.1) • TreeBoundary.posEnd x₀ = TreeBoundary.posEnd x₀ by
              rw [mul_smul, h1, inv_smul_smul],
            show (k.1.2⁻¹ * k₀.1.2) • TreeBoundary.posEnd y₀ = TreeBoundary.posEnd y₀ by
              rw [mul_smul, h2, inv_smul_smul]⟩
      change cAvg k₀ = cAvg k
      rw [show k₀ = k * (⟨k⁻¹ * k₀, hmem_KP⟩ : KP).1 from by simp]
      exact hcAvg_inv k ⟨k⁻¹ * k₀, hmem_KP⟩
    have hgRaw_cont : Continuous gRaw := by
      rw [hπK_quot.continuous_iff]
      convert hcAvg_cont using 1; funext k; exact hgRaw_comp k
    let gn : B₁ × B₂ → ℝ := fun b ↦ max (-M) (min M (gRaw b))
    have hgn_cont : Continuous gn := continuous_const.max (continuous_const.min hgRaw_cont)
    have hgn_bdd : ∀ b, |gn b| ≤ M := fun b ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_le : ∀ k : K, |h k - gn (πK k)| ≤ |h k - cAvg k| := fun k ↦ by
      have hkM : -M ≤ h k ∧ h k ≤ M := abs_le.mp (hh_bdd k)
      rw [← hgRaw_comp k]
      dsimp only [gn]
      rcases le_total (gRaw (πK k)) (-M) with hle1 | hge1
      · rw [min_eq_right (by linarith), max_eq_left hle1, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rcases le_total (gRaw (πK k)) M with hle2 | hge2
        · rw [min_eq_right hle2, max_eq_right hge1]
        · rw [min_eq_left hge2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
    have hint_prod :
        Integrable (fun p : K × KP ↦ |h p.1 - c (p.1 * p.2.1)|) (μK.prod μKP) := by
      have hm : Measurable (fun p : K × KP ↦ |h p.1 - c (p.1 * p.2.1)|) :=
        continuous_abs.measurable.comp ((hh_meas.comp measurable_fst).sub
          (hc_cont.measurable.comp
            (continuous_mul.measurable.comp
              (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd)))))
      refine Integrable.of_bound hm.aestronglyMeasurable (M + max B 0) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hh_bdd p.1)
        (by rw [← Real.norm_eq_abs]; exact (hB _).trans (le_max_left _ _)))
    have hpt_jensen :
        ∀ k : K, |h k - cAvg k| ≤ ∫ q : KP, |h k - c (k * q.1)| ∂μKP := fun k ↦ by
      have hc_int_k : Integrable (fun q : KP ↦ c (k * q.1)) μKP :=
        (hc_cont.comp ((continuous_const_mul k).comp
          continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub : h k - cAvg k = ∫ q : KP, (h k - c (k * q.1)) ∂μKP := by
        rw [integral_sub (integrable_const (h k)) hc_int_k, integral_const, probReal_univ,
          one_smul]
      rw [hsub, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq
        (congrArg (fun f ↦ ∫ q : KP, f q ∂μKP) (funext fun q ↦ Real.norm_eq_abs _))
    have hcAvg_int : Integrable (fun k : K ↦ |h k - cAvg k|) μK :=
      Integrable.of_bound
        (continuous_abs.measurable.comp (hh_meas.sub hcAvg_cont.measurable)).aestronglyMeasurable
        (M + max B 0) (ae_of_all _ fun k ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          refine (abs_sub _ _).trans (add_le_add (hh_bdd k) ?_)
          rw [← Real.norm_eq_abs]
          calc ‖∫ q : KP, c (k * q.1) ∂μKP‖ ≤ ∫ q : KP, ‖c (k * q.1)‖ ∂μKP :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : KP, max B 0 ∂μKP := integral_mono_of_nonneg
                (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun q ↦ (hB _).trans (le_max_left _ _))
            _ = max B 0 := by rw [integral_const, probReal_univ, one_smul])
    have hI1 : ∫ k, |h k - gn (πK k)| ∂μK ≤ ∫ k, |h k - cAvg k| ∂μK := by
      refine integral_mono ?_ hcAvg_int hclamp_le
      refine Integrable.of_bound
        (continuous_abs.measurable.comp
          (hh_meas.sub (hgn_cont.measurable.comp hπK_cont.measurable))).aestronglyMeasurable
        (2 * M) (ae_of_all _ fun k ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      calc |h k - gn (πK k)| ≤ |h k| + |gn (πK k)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hh_bdd k) (hgn_bdd _)
        _ = 2 * M := by ring
    have hI2 :
        ∫ k, |h k - cAvg k| ∂μK ≤ ∫ k, ∫ q : KP, |h k - c (k * q.1)| ∂μKP ∂μK :=
      integral_mono hcAvg_int hint_prod.integral_prod_left hpt_jensen
    have hI3 : ∫ k, ∫ q : KP, |h k - c (k * q.1)| ∂μKP ∂μK = ∫ k, |h k - c k| ∂μK := by
      rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
      have hinner : ∀ q : KP, ∫ k, |h k - c (k * q.1)| ∂μK = ∫ k, |h k - c k| ∂μK := fun q ↦ by
        have hcongr : ∫ k, |h k - c (k * q.1)| ∂μK = ∫ k, |h (k * q.1) - c (k * q.1)| ∂μK :=
          integral_congr_ae ((hh_inv q.1.1 q.2 q.1.2).mono fun k hk ↦
            congrArg (fun t ↦ |t - c (k * q.1)|) hk.symm)
        rw [hcongr]
        exact integral_mul_right_eq_self (fun k : K ↦ |h k - c k|) q.1
      simp_rw [hinner, integral_const, probReal_univ, one_smul]
    refine ⟨gn, hgn_cont, hgn_bdd, ?_⟩
    calc ∫ k, |h k - gn (πK k)| ∂μK
        ≤ ∫ k, |h k - cAvg k| ∂μK := hI1
      _ ≤ ∫ k, ∫ q : KP, |h k - c (k * q.1)| ∂μKP ∂μK := hI2
      _ = ∫ k, |h k - c k| ∂μK := hI3
      _ = ∫ k, ‖h k - c k‖ ∂μK :=
          congrArg (fun f ↦ ∫ k : K, f k ∂μK) (funext fun k ↦ (Real.norm_eq_abs _).symm)
      _ ≤ (4 : ℝ)⁻¹ ^ n := hc_err
  choose gSeq hgSeq_cont hgSeq_bdd hgSeq_err using hstep
  have hbad_sum :
      (∑' n : ℕ, μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}) ≠ ∞ := by
    have hmarkov : ∀ n : ℕ,
        μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|} ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
      have hint : Integrable (fun k : K ↦ |h k - gSeq n (πK k)|) μK := by
        refine Integrable.of_bound
          (continuous_abs.measurable.comp
            (hh_meas.sub ((hgSeq_cont n).measurable.comp hπK_cont.measurable))).aestronglyMeasurable
          (2 * M) (ae_of_all _ fun k ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans ((add_le_add (hh_bdd k) (hgSeq_bdd n _)).trans_eq (by ring))
      have hmeas_s : MeasurableSet {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            (hh_meas.sub ((hgSeq_cont n).measurable.comp hπK_cont.measurable)))
      have hle_int : (2 : ℝ)⁻¹ ^ n *
          (μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}).toReal ≤
          ∫ k, |h k - gSeq n (πK k)| ∂μK := by
        calc (2 : ℝ)⁻¹ ^ n * (μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}).toReal
            = ∫ _ in {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|},
                ((2 : ℝ)⁻¹ ^ n : ℝ) ∂μK := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ k in {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|},
                |h k - gSeq n (πK k)| ∂μK :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                hint.integrableOn hmeas_s (fun _ hk ↦ hk)
          _ ≤ ∫ k, |h k - gSeq n (πK k)| ∂μK :=
              setIntegral_le_integral hint (ae_of_all _ fun _ ↦ abs_nonneg _)
      have hle_real : (μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}).toReal ≤
          (2 : ℝ)⁻¹ ^ n := by
        have h4 : (4 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n := by rw [← mul_pow]; norm_num
        nlinarith [hgSeq_err n]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μK _)]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hgeom : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) ≠ ∞ := by
      have hconv : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (by norm_num) n) hconv]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hgeom (tsum_le_tsum hmarkov)
  have hae_ev : ∀ᵐ k ∂μK, ∀ᶠ n in atTop, |h k - gSeq n (πK k)| < (2 : ℝ)⁻¹ ^ n := by
    filter_upwards [ae_eventually_notMem hbad_sum] with k hk
    exact hk.mono fun n hn ↦ lt_of_not_ge hn
  let g : B₁ × B₂ → ℝ := fun b ↦
    (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal - M
  have hg_meas : Measurable g :=
    (ENNReal.measurable_toReal.comp (Measurable.liminf fun n ↦
      ENNReal.measurable_ofReal.comp ((hgSeq_cont n).measurable.add measurable_const))).sub
      measurable_const
  have hg_bdd : ∀ b, |g b| ≤ M := fun b ↦ by
    have hle : Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop ≤
        ENNReal.ofReal (2 * M) :=
      Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦
        ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hgSeq_bdd n b)).2]))
    have htoReal : (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal ≤
        2 * M :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by linarith))
    have hnn : 0 ≤ (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal :=
      ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨g, hg_meas, hg_bdd, ?_⟩
  filter_upwards [hae_ev] with k hk
  have htend_real : Tendsto (fun n ↦ gSeq n (πK k)) atTop (𝓝 (h k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)) ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hk
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlt2 := hN₁ n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) n)] at hlt2
    exact (hN₂ n (le_of_max_le_right hn)).trans hlt2
  have htend_enn : Tendsto (fun n ↦ ENNReal.ofReal (gSeq n (πK k) + M)) atTop
      (𝓝 (ENNReal.ofReal (h k + M))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (htend_real.add tendsto_const_nhds)
  dsimp only [g]
  rw [htend_enn.liminf_eq, ENNReal.toReal_ofReal (by linarith [(abs_le.mp (hh_bdd k)).1])]
  ring

private lemma exists_stateMap_of_dense_coords
    {B Z : Type*} [MeasurableSpace B]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    {D₀ : Submodule ℚ C(Z, ℝ)} [Countable D₀]
    (hD₀_dense : Dense (D₀ : Set C(Z, ℝ))) (h1_mem_D₀ : (1 : C(Z, ℝ)) ∈ D₀)
    {gD : D₀ → B → ℝ} (hgD_meas : ∀ d : D₀, Measurable (gD d)) :
    ∃ ψ : B → StateSpace Z, Measurable ψ ∧
      ∀ b : B,
        (∀ d₁ d₂ : D₀, gD (d₁ + d₂) b = gD d₁ b + gD d₂ b) →
        (∀ (q : ℚ) (d : D₀), gD (q • d) b = (q : ℝ) * gD d b) →
        gD ⟨1, h1_mem_D₀⟩ b = 1 →
        (∀ d : D₀, |gD d b| ≤ ‖d.1‖) →
        ∀ d : D₀, (ψ b).1 d.1 = gD d b := by
  classical
  let ΩB : Set B :=
    (⋂ (d₁ : D₀) (d₂ : D₀), {b | gD (d₁ + d₂) b = gD d₁ b + gD d₂ b}) ∩
    (⋂ (q : ℚ) (d : D₀), {b | gD (q • d) b = (q : ℝ) * gD d b}) ∩
    {b | gD ⟨1, h1_mem_D₀⟩ b = 1} ∩
    (⋂ d : D₀, {b | |gD d b| ≤ ‖d.1‖})
  have hΩB_meas : MeasurableSet ΩB :=
    (((MeasurableSet.iInter fun d₁ ↦ MeasurableSet.iInter fun d₂ ↦
        measurableSet_eq_fun (hgD_meas (d₁ + d₂)) ((hgD_meas d₁).add (hgD_meas d₂))).inter
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun d ↦
        measurableSet_eq_fun (hgD_meas (q • d)) (measurable_const.mul (hgD_meas d)))).inter
      (measurableSet_eq_fun (hgD_meas ⟨1, h1_mem_D₀⟩) measurable_const)).inter
      (MeasurableSet.iInter fun d ↦
        measurableSet_le (continuous_abs.measurable.comp (hgD_meas d)) measurable_const)
  have hlip : ∀ (b : B), b ∈ ΩB → LipschitzWith 1 (fun d : D₀ ↦ gD d b) := fun b hb ↦
    LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hadd : ∀ a c : D₀, gD (a + c) b = gD a b + gD c b := fun a c ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hb.1.1.1 a) c
      have h1 := hadd (d₁ - d₂) d₂
      rw [sub_add_cancel] at h1
      rw [show gD d₁ b - gD d₂ b = gD (d₁ - d₂) b from by linarith]
      exact Set.mem_iInter.mp hb.2 (d₁ - d₂)
  let mkState : (b : B) → b ∈ ΩB → StateSpace Z := fun b hb ↦
    have hadd : ∀ d₁ d₂ : D₀, gD (d₁ + d₂) b = gD d₁ b + gD d₂ b := fun d₁ d₂ ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hb.1.1.1 d₁) d₂
    have hsmul : ∀ (q : ℚ) (d : D₀), gD (q • d) b = (q : ℝ) * gD d b := fun q d ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hb.1.1.2 q) d
    have hone : gD ⟨1, h1_mem_D₀⟩ b = 1 := hb.1.2
    have hbdd : ∀ d : D₀, |gD d b| ≤ ‖d.1‖ := fun d ↦ Set.mem_iInter.mp hb.2 d
    let Lfun : C(Z, ℝ) → ℝ := hD₀_dense.extend (fun d : D₀ ↦ gD d b)
    have hLfun_cont : Continuous Lfun :=
      (hD₀_dense.uniformContinuous_extend (hlip b hb).uniformContinuous).continuous
    have hLfun_eq : ∀ d : D₀, Lfun d.1 = gD d b := fun d ↦
      hD₀_dense.extend_of_ind (hlip b hb).uniformContinuous d
    have hLfun_add : ∀ f₁ f₂ : C(Z, ℝ), Lfun (f₁ + f₂) = Lfun f₁ + Lfun f₂ := fun f₁ f₂ ↦ by
      have h_eq : Set.EqOn (fun p : C(Z, ℝ) × C(Z, ℝ) ↦ Lfun (p.1 + p.2))
          (fun p ↦ Lfun p.1 + Lfun p.2) ((D₀ : Set C(Z, ℝ)) ×ˢ (D₀ : Set C(Z, ℝ))) := by
        rintro ⟨d₁, d₂⟩ ⟨hd₁, hd₂⟩
        change Lfun ((⟨d₁, hd₁⟩ + ⟨d₂, hd₂⟩ : D₀).1) = Lfun d₁ + Lfun d₂
        rw [hLfun_eq, hLfun_eq ⟨d₁, hd₁⟩, hLfun_eq ⟨d₂, hd₂⟩, hadd]
      exact congrFun ((hLfun_cont.comp continuous_add).ext_on (hD₀_dense.prod hD₀_dense)
        ((hLfun_cont.comp continuous_fst).add (hLfun_cont.comp continuous_snd)) h_eq) (f₁, f₂)
    have hLfun_smul : ∀ (r : ℝ) (f : C(Z, ℝ)), Lfun (r • f) = r * Lfun f := fun r f ↦ by
      have hrat : ∀ (q : ℚ), Lfun ((q : ℝ) • f) = (q : ℝ) * Lfun f := fun q ↦ by
        have h_eq : Set.EqOn (fun g : C(Z, ℝ) ↦ Lfun ((q : ℝ) • g))
            (fun g ↦ (q : ℝ) * Lfun g) (D₀ : Set C(Z, ℝ)) := fun d hd ↦ by
          change Lfun (q • (⟨d, hd⟩ : D₀)).1 = (q : ℝ) * Lfun d
          rw [hLfun_eq, hLfun_eq ⟨d, hd⟩, hsmul]
        exact congrFun ((hLfun_cont.comp (continuous_const_smul (q : ℝ))).ext_on hD₀_dense
          (continuous_const.mul hLfun_cont) h_eq) f
      have h_eq : Set.EqOn (fun t : ℝ ↦ Lfun (t • f)) (fun t : ℝ ↦ t * Lfun f)
          (Set.range ((↑) : ℚ → ℝ)) := by rintro _ ⟨q, rfl⟩; exact hrat q
      exact congrFun ((hLfun_cont.comp (continuous_id.smul continuous_const)).ext_on
        Rat.denseRange_cast (continuous_id.mul continuous_const) h_eq) r
    have hL_bdd : ∀ f : C(Z, ℝ), |Lfun f| ≤ ‖f‖ := fun f ↦ by
      have hsub : (D₀ : Set C(Z, ℝ)) ⊆ {g : C(Z, ℝ) | |Lfun g| ≤ ‖g‖} := fun g hg ↦ by
        change |Lfun (⟨g, hg⟩ : D₀).1| ≤ ‖g‖; rw [hLfun_eq]; exact hbdd ⟨g, hg⟩
      exact (hD₀_dense.closure_eq ▸ closure_minimal hsub
        (isClosed_le hLfun_cont.abs continuous_norm)) (Set.mem_univ f)
    let Lclm : StrongDual ℝ C(Z, ℝ) :=
      LinearMap.mkContinuous { toFun := Lfun, map_add' := hLfun_add, map_smul' := hLfun_smul }
        1 fun f ↦ by rw [one_mul, Real.norm_eq_abs]; exact hL_bdd f
    have hL_one : Lclm 1 = 1 := (hLfun_eq ⟨1, h1_mem_D₀⟩).trans hone
    ⟨WeakDual.toStrongDual.symm Lclm, mem_stateSpace_iff.mpr
      ⟨fun f hf ↦ pos_of_norm_le_one_of_apply_one
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) hL_one hf, hL_one⟩⟩
  have hmkState_eq : ∀ (b : B) (hb : b ∈ ΩB) (d : D₀), (mkState b hb).1 d.1 = gD d b :=
    fun b hb d ↦ hD₀_dense.extend_of_ind (hlip b hb).uniformContinuous d
  let z₀ : Z := Classical.arbitrary Z
  let ψ : B → StateSpace Z := fun b ↦ if hb : b ∈ ΩB then mkState b hb else evalState z₀
  have hψ_meas : Measurable ψ := by
    have hme := (isClosedEmbedding_stateEvalOn (Z := Z) hD₀_dense).measurableEmbedding
    rw [← hme.measurable_comp_iff, measurable_pi_iff]
    intro d
    have hcomp : (fun b : B ↦ stateEvalOn (Z := Z) (D₀ : Set C(Z, ℝ)) (ψ b) d) =
        fun b : B ↦ (ψ b).1 d.1 := funext fun b ↦ stateEvalOn_apply _ _ _
    have heq : (fun b : B ↦ (ψ b).1 d.1) = Set.piecewise ΩB (gD d) (fun _ ↦ d.1 z₀) := by
      funext b
      by_cases hb : b ∈ ΩB
      · simp only [ψ, hb, ↓reduceDIte, Set.piecewise_eq_of_mem _ _ _ hb, hmkState_eq b hb d]
      · simp only [ψ, hb, ↓reduceDIte, Set.piecewise_eq_of_notMem _ _ _ hb, evalState_apply]
    change Measurable (fun b : B ↦ stateEvalOn (Z := Z) (D₀ : Set C(Z, ℝ)) (ψ b) d)
    rw [hcomp, heq]
    exact Measurable.piecewise hΩB_meas (hgD_meas d) measurable_const
  refine ⟨ψ, hψ_meas, fun b h1 h2 h3 h4 d ↦ ?_⟩
  have hb : b ∈ ΩB := ⟨⟨⟨Set.mem_iInter.mpr fun d₁ ↦ Set.mem_iInter.mpr fun d₂ ↦ h1 d₁ d₂,
    Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun d ↦ h2 q d⟩, h3⟩,
    Set.mem_iInter.mpr fun d ↦ h4 d⟩
  simp only [ψ, hb, ↓reduceDIte, hmkState_eq b hb d]

private lemma exists_countable_dense_ratSubmodule
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] :
    ∃ D₀ : Submodule ℚ C(Z, ℝ),
      Dense (D₀ : Set C(Z, ℝ)) ∧ (1 : C(Z, ℝ)) ∈ D₀ ∧ Countable D₀ := by
  obtain ⟨S₀, hS₀_count, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense C(Z, ℝ)
  let S₁ : Set C(Z, ℝ) := insert (1 : C(Z, ℝ)) S₀
  have _ : Countable S₁ := (hS₀_count.insert 1).to_subtype
  let D₀ : Submodule ℚ C(Z, ℝ) := Submodule.span ℚ S₁
  have hD₀_count : Countable D₀ := by
    let lin : (S₁ →₀ ℚ) → D₀ := fun c ↦
      ⟨Finsupp.linearCombination ℚ (Subtype.val : S₁ → C(Z, ℝ)) c, by
        rw [Finsupp.linearCombination_apply]
        exact Submodule.sum_mem D₀ fun s _ ↦ Submodule.smul_mem D₀ _ (Submodule.subset_span s.2)⟩
    refine Function.Surjective.countable (f := lin) fun ⟨f, hf⟩ ↦ ?_
    obtain ⟨n, q, g, hsum⟩ := Submodule.mem_span_set'.mp hf
    refine ⟨∑ i : Fin n, Finsupp.single (g i) (q i), Subtype.ext ?_⟩
    simp [lin, map_sum, Finsupp.linearCombination_single, hsum]
  exact ⟨D₀, hS₀_dense.mono (fun _ hf ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hf)),
    Submodule.subset_span (Set.mem_insert 1 S₀), hD₀_count⟩

private lemma map_comap_treeProdK_piB
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) (x₀ : X) (y₀ : Y) :
    ((treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)).map
      (fun k : ↥(treeProdK X Y) ↦
        (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)) =
    (TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y) := by
  let K := ↥(treeProdK X Y)
  let μK : Measure K := (treeProdHaar X Y).comap (Subtype.val : K → AltTreeGroup X × AltTreeGroup Y)
  let π_B : AltTreeGroup X × AltTreeGroup Y → TreeBoundary X × TreeBoundary Y := fun g ↦
    (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀)
  have hπB_cont : Continuous π_B :=
    (continuous_smul.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_snd.prodMk continuous_const))
  have h1 : μK.map (Subtype.val : K → AltTreeGroup X × AltTreeGroup Y) =
      (treeProdHaar X Y).restrict (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) := by
    ext s hs
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      comap_treeProdK_apply _ (hs.preimage continuous_subtype_val.measurable),
      Measure.restrict_apply hs, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have h2 : μK.map (fun k : K ↦ π_B k.1) =
      ((treeProdHaar X Y).restrict
        (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y))).map π_B := by
    rw [← h1, Measure.map_map hπB_cont.measurable continuous_subtype_val.measurable]; rfl
  rw [h2, restrict_treeProdHaar_treeProdK_eq_prod_kHaar]
  have _ := TreeBoundary.isProbabilityMeasure_kHaar (X := X)
  have _ := TreeBoundary.isProbabilityMeasure_kHaar (X := Y)
  have hm1 : Measurable (fun g : AltTreeGroup X ↦ g • TreeBoundary.posEnd x₀) :=
    (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
  have hm2 : Measurable (fun g : AltTreeGroup Y ↦ g • TreeBoundary.posEnd y₀) :=
    (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
  rw [show π_B = Prod.map (fun g : AltTreeGroup X ↦ g • TreeBoundary.posEnd x₀)
      (fun g : AltTreeGroup Y ↦ g • TreeBoundary.posEnd y₀) from rfl,
    ← Measure.map_prod_map _ _ hm1 hm2,
    map_kHaar_smul_posEnd hX x₀, map_kHaar_smul_posEnd hY y₀]

private lemma extend_ae_eq_of_treeProdK_right_inv
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) (x₀ : X) (y₀ : Y) {α : Type*}
    {ψ₀ : AltTreeGroup X × AltTreeGroup Y → α} {ψ : TreeBoundary X × TreeBoundary Y → α}
    (hψ₀_right : ∀ h ∈ treeProdEndStab x₀ y₀, ∀ᵐ g ∂treeProdHaar X Y, ψ₀ (g * h) = ψ₀ g)
    (hae_K : treeProdHaar X Y
      {g : AltTreeGroup X × AltTreeGroup Y | g ∈ treeProdK X Y ∧
        ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) ≠ ψ₀ g} = 0) :
    ∀ᵐ g ∂treeProdHaar X Y,
      ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) = ψ₀ g := by
  have _ := isMulRightInvariant_treeProdHaar hX hY
  let π_B : AltTreeGroup X × AltTreeGroup Y → TreeBoundary X × TreeBoundary Y := fun g ↦
    (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀)
  let cov : ↥(treeProdEndStab x₀ y₀) → Set (AltTreeGroup X × AltTreeGroup Y) := fun p ↦
    (· * p.1) '' (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y))
  have hcov_open : ∀ p : ↥(treeProdEndStab x₀ y₀), IsOpen (cov p) := fun p ↦
    (Homeomorph.mulRight p.1).isOpenMap _ (isOpen_treeProdK X Y)
  have hcov_univ : (⋃ p : ↥(treeProdEndStab x₀ y₀), cov p) = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk, p, hp, rfl⟩ := exists_treeProdK_mul_endStab hX hY x₀ y₀ g
    exact ⟨⟨p, hp⟩, k, hk, rfl⟩
  obtain ⟨P₀, hP₀_count, hP₀_eq⟩ := TopologicalSpace.isOpen_iUnion_countable cov hcov_open
  have _ : Countable P₀ := hP₀_count.to_subtype
  have hP₀_univ : (⋃ p : P₀, cov p.1) = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hg : g ∈ ⋃ i ∈ P₀, cov i := by rw [hP₀_eq, hcov_univ]; trivial
    obtain ⟨i, hi, hg'⟩ := Set.mem_iUnion₂.mp hg
    exact ⟨⟨i, hi⟩, hg'⟩
  rw [ae_iff]
  have hsub : {g : AltTreeGroup X × AltTreeGroup Y | ¬ ψ (π_B g) = ψ₀ g} ⊆
      ⋃ p : P₀, {g : AltTreeGroup X × AltTreeGroup Y | g ∈ cov p.1 ∧ ψ (π_B g) ≠ ψ₀ g} :=
    fun g hg ↦ by
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hP₀_univ.symm ▸ Set.mem_univ g)
      exact Set.mem_iUnion.mpr ⟨p, hp, hg⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  have hright_p := hψ₀_right p.1.1 p.1.2
  rw [ae_iff] at hright_p
  have hπ_inv : ∀ k : AltTreeGroup X × AltTreeGroup Y, π_B (k * p.1.1) = π_B k := fun k ↦
    Prod.ext
      (by change (k.1 * p.1.1.1) • TreeBoundary.posEnd x₀ = k.1 • TreeBoundary.posEnd x₀
          rw [mul_smul]; exact congrArg (k.1 • ·) (mem_treeProdEndStab_iff.mp p.1.2).1)
      (by change (k.2 * p.1.1.2) • TreeBoundary.posEnd y₀ = k.2 • TreeBoundary.posEnd y₀
          rw [mul_smul]; exact congrArg (k.2 • ·) (mem_treeProdEndStab_iff.mp p.1.2).2)
  have hpre_sub : {g : AltTreeGroup X × AltTreeGroup Y | g ∈ cov p.1 ∧ ψ (π_B g) ≠ ψ₀ g} ⊆
      (· * p.1.1⁻¹) ⁻¹'
        ({k : AltTreeGroup X × AltTreeGroup Y | k ∈ treeProdK X Y ∧ ψ (π_B k) ≠ ψ₀ k} ∪
          {k : AltTreeGroup X × AltTreeGroup Y | ¬ ψ₀ (k * p.1.1) = ψ₀ k}) := by
    rintro g ⟨⟨k, hk, rfl⟩, hne⟩
    simp only [Set.mem_preimage, mul_inv_cancel_right, Set.mem_union, Set.mem_ofPred]
    by_cases h1 : ψ₀ (k * p.1.1) = ψ₀ k
    · left; exact ⟨hk, by rwa [← hπ_inv k, ← h1]⟩
    · right; exact h1
  refine measure_mono_null hpre_sub ?_
  rw [measure_preimage_mul_right]
  exact measure_union_null hae_K hright_p

private lemma exists_coord_descent_treeProdK
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) (x₀ : X) (y₀ : Y)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {ψ₀ : AltTreeGroup X × AltTreeGroup Y → StateSpace Z} (hψ₀_meas : Measurable ψ₀)
    (hψ₀_right : ∀ h ∈ treeProdEndStab x₀ y₀, ∀ᵐ g ∂treeProdHaar X Y, ψ₀ (g * h) = ψ₀ g)
    (f : C(Z, ℝ)) :
    ∃ gd : TreeBoundary X × TreeBoundary Y → ℝ, Measurable gd ∧
      ∀ᵐ k ∂((treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)),
        gd (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = (ψ₀ k.1).1 f := by
  have hcont_ev : Continuous (fun μ : StateSpace Z ↦ μ.1 f) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) f).comp continuous_subtype_val
  have hh_meas : Measurable (fun k : ↥(treeProdK X Y) ↦ (ψ₀ k.1).1 f) :=
    hcont_ev.measurable.comp (hψ₀_meas.comp continuous_subtype_val.measurable)
  have hh_inv : ∀ p ∈ treeProdEndStab x₀ y₀, ∀ hp : p ∈ treeProdK X Y,
      ∀ᵐ k ∂((treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)),
        (ψ₀ (k * ⟨p, hp⟩).1).1 f = (ψ₀ k.1).1 f := fun p hp hpK ↦ by
    have hae_G : treeProdHaar X Y {g : AltTreeGroup X × AltTreeGroup Y | ¬ ψ₀ (g * p) = ψ₀ g} = 0 :=
      ae_iff.mp (hψ₀_right p hp)
    have hmul_eq : (fun k : ↥(treeProdK X Y) ↦ (ψ₀ (k * ⟨p, hpK⟩).1).1 f) =
        fun k : ↥(treeProdK X Y) ↦ (ψ₀ (k.1 * p)).1 f := rfl
    have hh_shift : Measurable (fun k : ↥(treeProdK X Y) ↦ (ψ₀ (k * ⟨p, hpK⟩).1).1 f) := by
      rw [hmul_eq]
      exact (hcont_ev.measurable.comp
        (hψ₀_meas.comp (continuous_mul_const p).measurable)).comp
          continuous_subtype_val.measurable
    have hs_m : MeasurableSet
        {k : ↥(treeProdK X Y) | ¬ (ψ₀ (k * ⟨p, hpK⟩).1).1 f = (ψ₀ k.1).1 f} :=
      (measurableSet_eq_fun hh_shift hh_meas).compl
    rw [ae_iff, comap_treeProdK_apply _ hs_m]
    refine measure_mono_null ?_ hae_G
    rintro _ ⟨k, hk, rfl⟩ heq
    exact hk (congrArg (fun μ : StateSpace Z ↦ μ.1 f) heq)
  obtain ⟨gd, hgd_meas, -, hgd_ae⟩ :=
    exists_borel_descent_of_right_inv hX hY x₀ y₀ hh_meas (norm_nonneg f)
      (fun k ↦ abs_stateSpace_apply_le (ψ₀ k.1) f) hh_inv
  exact ⟨gd, hgd_meas, hgd_ae⟩

private lemma exists_treeProd_boundaryMap_of_right_inv_lift
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) (x₀ : X) (y₀ : Y)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z]
    {ψ₀ : AltTreeGroup X × AltTreeGroup Y → StateSpace Z} (hψ₀_meas : Measurable ψ₀)
    (hψ₀_right : ∀ h ∈ treeProdEndStab x₀ y₀, ∀ᵐ g ∂treeProdHaar X Y, ψ₀ (g * h) = ψ₀ g) :
    ∃ ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z, Measurable ψ ∧
      ∀ᵐ g ∂treeProdHaar X Y,
        ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) = ψ₀ g := by
  classical
  obtain ⟨D₀, hD₀_dense, h1_mem_D₀, hD₀_count⟩ := exists_countable_dense_ratSubmodule (Z := Z)
  have hcoord : ∀ d : D₀, ∃ gd : TreeBoundary X × TreeBoundary Y → ℝ, Measurable gd ∧
      ∀ᵐ k ∂((treeProdHaar X Y).comap
        (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)),
        gd (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = (ψ₀ k.1).1 d.1 :=
    fun d ↦ exists_coord_descent_treeProdK hX hY x₀ y₀ hψ₀_meas hψ₀_right d.1
  choose gD hgD_meas hgD_ae using hcoord
  obtain ⟨ψ, hψ_meas, hψ_spec⟩ :=
    exists_stateMap_of_dense_coords (B := TreeBoundary X × TreeBoundary Y) (Z := Z)
      hD₀_dense h1_mem_D₀ hgD_meas
  have hae_K : ∀ᵐ k ∂((treeProdHaar X Y).comap
      (Subtype.val : ↥(treeProdK X Y) → AltTreeGroup X × AltTreeGroup Y)),
      ψ (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = ψ₀ k.1 := by
    filter_upwards [ae_all_iff.mpr hgD_ae] with k hk
    refine injective_stateEvalOn hD₀_dense (funext fun d ↦ ?_)
    rw [stateEvalOn_apply, stateEvalOn_apply, hψ_spec _
      (fun d₁ d₂ ↦ by rw [hk (d₁ + d₂), hk d₁, hk d₂]; exact map_add (ψ₀ k.1).1 d₁.1 d₂.1)
      (fun q d ↦ by
        rw [hk (q • d), hk d]
        change (ψ₀ k.1).1 ((q : ℝ) • d.1) = (q : ℝ) * (ψ₀ k.1).1 d.1
        rw [map_smul, smul_eq_mul])
      (by rw [hk ⟨1, h1_mem_D₀⟩]; exact stateSpace_apply_one (ψ₀ k.1))
      (fun d ↦ by rw [hk d]; exact abs_stateSpace_apply_le (ψ₀ k.1) d.1) d, hk d]
  have hπK_cont : Continuous (fun k : ↥(treeProdK X Y) ↦
      (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)) :=
    ((continuous_smul.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_snd.prodMk continuous_const))).comp
        continuous_subtype_val
  have hae_K_null : treeProdHaar X Y
      {g : AltTreeGroup X × AltTreeGroup Y | g ∈ treeProdK X Y ∧
        ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) ≠ ψ₀ g} = 0 := by
    have hset_m : MeasurableSet
        {k : ↥(treeProdK X Y) |
          ¬ ψ (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = ψ₀ k.1} :=
      (measurableSet_eq_fun (hψ_meas.comp hπK_cont.measurable)
        (hψ₀_meas.comp continuous_subtype_val.measurable)).compl
    rw [ae_iff, comap_treeProdK_apply _ hset_m] at hae_K
    refine measure_mono_null ?_ hae_K
    rintro g ⟨hgK, hne⟩
    exact ⟨⟨g, hgK⟩, hne, rfl⟩
  exact ⟨ψ, hψ_meas, extend_ae_eq_of_treeProdK_right_inv hX hY x₀ y₀ hψ₀_right hae_K_null⟩

private lemma ae_equivariant_of_ae_lift
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (N : Subgroup Λ) [N.Normal] (x₀ : X) (y₀ : Y)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ₀ : AltTreeGroup X × AltTreeGroup Y → StateSpace Z}
    (hψ₀_left : ∀ γ : Λ, ∀ g : AltTreeGroup X × AltTreeGroup Y,
      ψ₀ (γ.1 * g) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ₀ g)
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hae_G : ∀ᵐ g ∂treeProdHaar X Y,
      ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) = ψ₀ g)
    (γ : Λ) :
    ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
      ψ (γ.1.1 • b.1, γ.1.2 • b.2) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b := by
  have _ := isMulLeftInvariant_treeProdHaar X Y
  let h : AltTreeGroup X × AltTreeGroup Y := γ.1
  have hshift_G : ∀ᵐ g ∂treeProdHaar X Y,
      ψ ((h * g).1 • TreeBoundary.posEnd x₀, (h * g).2 • TreeBoundary.posEnd y₀) =
        ψ₀ (h * g) :=
    (measurePreserving_mul_left (treeProdHaar X Y) h).quasiMeasurePreserving.ae_eq_comp hae_G
  have hcomb_G : ∀ᵐ g ∂treeProdHaar X Y,
      ψ (h.1 • (g.1 • TreeBoundary.posEnd x₀), h.2 • (g.2 • TreeBoundary.posEnd y₀)) =
        (QuotientGroup.mk γ : Λ ⧸ N) •
          ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) := by
    filter_upwards [hae_G, hshift_G] with g hg1 hg2
    have hπh : (h.1 • (g.1 • TreeBoundary.posEnd x₀), h.2 • (g.2 • TreeBoundary.posEnd y₀)) =
        ((h * g).1 • TreeBoundary.posEnd x₀, (h * g).2 • TreeBoundary.posEnd y₀) :=
      Prod.ext (mul_smul h.1 g.1 _).symm (mul_smul h.2 g.2 _).symm
    rw [hπh, hg2, hψ₀_left γ g, hg1]
  have hbad_meas : MeasurableSet
      {b : TreeBoundary X × TreeBoundary Y |
        ψ (h.1 • b.1, h.2 • b.2) ≠ (QuotientGroup.mk γ : Λ ⧸ N) • ψ b} :=
    (measurableSet_eq_fun
      (hψ_meas.comp
        (((continuous_const_smul h.1).measurable.comp measurable_fst).prodMk
          ((continuous_const_smul h.2).measurable.comp measurable_snd)))
      ((continuous_const_smul (QuotientGroup.mk γ : Λ ⧸ N)).measurable.comp hψ_meas)).compl
  have hπK_cont : Continuous (fun k : ↥(treeProdK X Y) ↦
      (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)) :=
    ((continuous_smul.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_snd.prodMk continuous_const))).comp
        continuous_subtype_val
  rw [ae_iff, ← map_comap_treeProdK_piB hX hY x₀ y₀,
    Measure.map_apply hπK_cont.measurable hbad_meas,
    comap_treeProdK_apply _ (hbad_meas.preimage hπK_cont.measurable)]
  rw [ae_iff] at hcomb_G
  refine measure_mono_null ?_ hcomb_G
  rintro _ ⟨k, hk, rfl⟩
  exact hk

/-- Existence of a Borel `Λ`-equivariant boundary map
`ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z`. -/
theorem exists_treeProd_boundaryMap_of_pEquivariant
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] (x₀ : X) (y₀ : Y)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z] :
    ∃ ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z, Measurable ψ ∧
      ∀ γ : Λ, ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.1.1 • b.1, γ.1.2 • b.2) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b := by
  obtain ⟨μ', _, -, hmarg', hP_inv'⟩ :=
    exists_treeProd_pInvariant_measure hX hY Ω N x₀ y₀ (Z := Z)
  obtain ⟨φ, hφ_meas, hφ_dis⟩ := exists_state_disintegration Ω.quotMeasure μ' hmarg'
  have _ : Countable Λ := Ω.countable_lattice
  have _ : Countable (Λ ⧸ N) := Function.Surjective.countable QuotientGroup.mk_surjective
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥
  have _ : DiscreteTopology (Λ ⧸ N) := ⟨rfl⟩
  have _ := Ω.smulInvariantMeasure_quotMeasure hX hY
  have hfib : ∀ h : AltTreeGroup X × AltTreeGroup Y, ∀ q : Λ ⧸ N,
      MeasurableSet {x : Ω.Dom | Ω.quotCocycle N h x = q} := fun h q ↦
    (((Ω.isLocallyConstant_quotCocycle N).continuous.comp
      (continuous_const.prodMk continuous_id)).isOpen_preimage {q}
        (isOpen_discrete _)).measurableSet
  have hφ_eq : ∀ p ∈ treeProdEndStab x₀ y₀, ∀ᵐ x ∂Ω.quotMeasure,
      φ (p • x) = (QuotientGroup.mk (Ω.cocycle p x) : Λ ⧸ N) • φ x := fun p hp ↦
    state_disintegration_equivariant Ω.quotMeasure (Ω.quotCocycle N)
      (Ω.quotCocycle_one N) (Ω.quotCocycle_mul N) hφ_meas hφ_dis
      (MeasureTheory.measurePreserving_smul p Ω.quotMeasure)
      (continuous_const_smul p⁻¹).measurable (hfib p) (hfib p⁻¹) (hP_inv' p hp)
  obtain ⟨ψ₀, hψ₀_meas, hψ₀_left, hψ₀_right⟩ :=
    exists_treeProd_lift_of_equivariant hX hY Ω N hφ_meas hφ_eq
  obtain ⟨ψ, hψ_meas, hae_G⟩ :=
    exists_treeProd_boundaryMap_of_right_inv_lift hX hY x₀ y₀ hψ₀_meas hψ₀_right
  exact ⟨ψ, hψ_meas, fun γ ↦ ae_equivariant_of_ae_lift hX hY N x₀ y₀ hψ₀_left hψ_meas hae_G γ⟩

end BoundaryDescent

end PaperLib.GroupTheory.Geometric
