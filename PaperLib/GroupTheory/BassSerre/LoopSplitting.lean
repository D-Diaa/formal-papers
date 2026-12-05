module

public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
public import PaperLib.GroupTheory.Geometric.CylinderTree.Acylindricity
public import PaperLib.GroupTheory.Geometric.CylinderTree.Basic
public import PaperLib.GroupTheory.Geometric.CylinderTree.Tree
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge

import PaperLib.GroupTheory.GraphOfGroups.FundamentalGroupoid

/-!
# Loop Actions on Trees and Higman–Neumann–Neumann Extensions

A `G`-tree `T` with nonempty dart set is a *loop action* when `G` acts transitively both on
`T.GeomEdge` and on `T.V`, so `G \ T` is the one-petal rose. This module establishes both
directions of the Bass–Serre dictionary between loop `G`-trees and HNN extensions (`HNNExtension`):

1. **Converse Structure Theorem (`TauCeti.GTree.hnnExtensionEquiv`)**: for any `G`-tree `T` with
   transitive `G`-actions on `T.GeomEdge` and `T.V`, dart `e₀ : T.E`, and `t : G` satisfying
   `t • T.tgt e₀ = T.src e₀`, conjugation `x ↦ t x t⁻¹` defines `T.loopConjSubgroupEquiv e₀ ht`
   between `T.loopSourceSubgroup e₀` and `T.loopTargetSubgroup e₀ ht` inside `G_{src e₀}`, and
   `T.hnnExtensionEquiv e₀ ht` identifies the resulting HNN extension with `G` (`b ↦ b`, `t ↦ t`).
2. **Bass–Serre Loop Tree (`HNNExtension.bassSerreGTree`)**: for `φ : H₁ ≃* H₂` (`H₁, H₂ ≤ B`),
   transporting the Bass–Serre tree of the one-petal loop graph of groups equips
   `HNNExtension B H₁ H₂ φ` with a geometric-edge- and vertex-transitive `G`-tree whose base vertex
   and dart stabilizers are `of.range` and `(of.comp H₁.subtype).range`, and on which the stable
   letter `t` is hyperbolic of translation length `1` (so `⊤` fixes no vertex).

## Main declarations

* `TauCeti.GTree.loopSourceSubgroup`, `TauCeti.GTree.loopConjSubgroupHom`,
  `TauCeti.GTree.loopTargetSubgroup`, `TauCeti.GTree.loopConjSubgroupEquiv`:
  associated source and target subgroups inside `MulAction.stabilizer G (T.src e₀)` and their
  explicit conjugation isomorphism `c ↦ t c t⁻¹`.
* `TauCeti.GTree.hnnExtensionEquiv`, `TauCeti.GTree.exists_hnnExtensionEquiv`:
  explicit and existential converse Bass–Serre HNN isomorphisms for geometric-edge- and
  vertex-transitive `G`-trees.
* `HNNExtension.loopGraphOfGroups`, `HNNExtension.equivLoopπ₁`, `HNNExtension.bassSerreGTree`,
  `HNNExtension.bassSerreBaseVertex`,
  `HNNExtension.bassSerreBaseDart`, `HNNExtension.bassSerreGTree_src_baseDart`,
  `HNNExtension.bassSerreGTree_tgt_baseDart`, `HNNExtension.stabilizer_bassSerreBaseVertex`,
  `HNNExtension.stabilizer_bassSerreBaseDart`:
  the Bass–Serre `G`-tree of `HNNExtension B H₁ H₂ φ`, its base vertex and base dart, and their
  stabilizer formulas.
* `HNNExtension.instNonemptyBassSerreGTreeE`,
  `HNNExtension.instIsPretransitiveBassSerreGTreeGeomEdge`,
  `HNNExtension.instIsPretransitiveBassSerreGTreeV`,
  `HNNExtension.forall_stabilizer_dart_eq_bot_iff`:
  loop-action transitivity instances and trivial-dart-stabilizer criterion.
* `HNNExtension.stableLetterExponentHom`, `HNNExtension.instInfinite`,
  `HNNExtension.isHyperbolic_t`, `HNNExtension.translationLength_t`,
  `HNNExtension.not_isEllipticSubgroup_top_bassSerreGTree`:
  surjective stable-letter exponent homomorphism, infinitude of HNN extensions, hyperbolicity and
  translation length `1` of `HNNExtension.t`, and absence of global fixed vertices.
* `HNNExtension.bassSerreGTree_zmod_two_top`, `HNNExtension.bassSerreGTree_zmod_two_bot`:
  concrete `[Nontrivial]` separation and non-vacuity witnesses on `Multiplicative (ZMod 2)` with
  nontrivial versus trivial dart stabilizers.
-/

public section

open scoped Pointwise
universe u v w

namespace TauCeti.GTree

/-! ### Associated source and target subgroups and conjugation isomorphism -/

section LoopSubgroups
variable {G : Type w} [Group G]

/-- Source associated subgroup `H₁ ≤ G_{src e₀}` of elements of `G_{src e₀}` fixing `e₀`. -/
def loopSourceSubgroup (T : GTree.{u, v} G) (e₀ : T.E) :
    Subgroup ↥(MulAction.stabilizer G (T.src e₀)) :=
  (MulAction.stabilizer G e₀).comap (MulAction.stabilizer G (T.src e₀)).subtype

/-- Definitional unfolding of `TauCeti.GTree.loopSourceSubgroup`. -/
theorem loopSourceSubgroup_def (T : GTree.{u, v} G) (e₀ : T.E) : T.loopSourceSubgroup e₀ =
    (MulAction.stabilizer G e₀).comap (MulAction.stabilizer G (T.src e₀)).subtype := (rfl)

/-- Membership in `T.loopSourceSubgroup e₀` holds iff the ambient element fixes `e₀`. -/
@[simp, grind =] theorem mem_loopSourceSubgroup_iff {T : GTree.{u, v} G} (e₀ : T.E)
    (x : ↥(MulAction.stabilizer G (T.src e₀))) :
    x ∈ T.loopSourceSubgroup e₀ ↔ (x : G) ∈ MulAction.stabilizer G e₀ := Iff.rfl

/-- Conjugation homomorphism `G_{e₀} →* G_{src e₀}` sending `c ↦ t * c * t⁻¹` when
`t • T.tgt e₀ = T.src e₀`. -/
def loopConjSubgroupHom (T : GTree.{u, v} G) (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    ↥(MulAction.stabilizer G e₀) →* ↥(MulAction.stabilizer G (T.src e₀)) :=
  ((MulAut.conj t).toMonoidHom.comp (MulAction.stabilizer G e₀).subtype).codRestrict
    (MulAction.stabilizer G (T.src e₀)) fun c ↦ by
      have hc : (c : G) • T.tgt e₀ = T.tgt e₀ := T.stabilizer_dart_le_tgt e₀ c.2
      have ht_inv : t⁻¹ • T.src e₀ = T.tgt e₀ := by rw [← ht, inv_smul_smul]
      change (t * (c : G) * t⁻¹) • T.src e₀ = T.src e₀
      rw [mul_smul, mul_smul, ht_inv, hc, ht]

/-- Composing `T.loopConjSubgroupHom e₀ ht` with the subtype inclusion yields conjugation by `t` on
`MulAction.stabilizer G e₀`. -/
theorem loopConjSubgroupHom_def (T : GTree.{u, v} G) (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) :
    (MulAction.stabilizer G (T.src e₀)).subtype.comp (T.loopConjSubgroupHom e₀ ht) =
      (MulAut.conj t).toMonoidHom.comp (MulAction.stabilizer G e₀).subtype := (rfl)

/-- Ambient coercion formula for `T.loopConjSubgroupHom e₀ ht`. -/
@[simp, grind =] theorem coe_loopConjSubgroupHom_apply {T : GTree.{u, v} G} (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) (c : ↥(MulAction.stabilizer G e₀)) :
    (T.loopConjSubgroupHom e₀ ht c : G) = t * (c : G) * t⁻¹ := (rfl)

/-- `TauCeti.GTree.loopConjSubgroupHom` is injective because conjugation by `t` is invertible. -/
theorem loopConjSubgroupHom_injective {T : GTree.{u, v} G} (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) : Function.Injective (T.loopConjSubgroupHom e₀ ht) :=
  fun a b hab ↦ Subtype.ext <| by
    have hval : t * (a : G) * t⁻¹ = t * (b : G) * t⁻¹ := congrArg Subtype.val hab
    calc (a : G) = t⁻¹ * (t * (a : G) * t⁻¹) * t := by group
      _ = (b : G) := by rw [hval]; group

/-- Target associated subgroup `H₂ = t G_{e₀} t⁻¹ ≤ G_{src e₀}` when `t • T.tgt e₀ = T.src e₀`. -/
def loopTargetSubgroup (T : GTree.{u, v} G) (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    Subgroup ↥(MulAction.stabilizer G (T.src e₀)) :=
  (T.loopConjSubgroupHom e₀ ht).range

/-- Definitional unfolding of `TauCeti.GTree.loopTargetSubgroup`. -/
theorem loopTargetSubgroup_def (T : GTree.{u, v} G) (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) :
    T.loopTargetSubgroup e₀ ht = (T.loopConjSubgroupHom e₀ ht).range := (rfl)

/-- Membership in `T.loopTargetSubgroup e₀ ht` holds iff `t⁻¹ * x * t` stabilizes `e₀`. -/
@[simp, grind =] theorem mem_loopTargetSubgroup_iff {T : GTree.{u, v} G} (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) (x : ↥(MulAction.stabilizer G (T.src e₀))) :
    x ∈ T.loopTargetSubgroup e₀ ht ↔ t⁻¹ * (x : G) * t ∈ MulAction.stabilizer G e₀ := by
  rw [loopTargetSubgroup_def, MonoidHom.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hx ↦ ⟨⟨t⁻¹ * (x : G) * t, hx⟩, Subtype.ext ?_⟩⟩
  · have hval : t * (c : G) * t⁻¹ = (x : G) := congrArg Subtype.val hc
    exact (show t⁻¹ * (x : G) * t = (c : G) by rw [← hval]; group) ▸ c.2
  · change t * (t⁻¹ * (x : G) * t) * t⁻¹ = (x : G); group

/-- Explicit conjugation isomorphism `φ : T.loopSourceSubgroup e₀ ≃* T.loopTargetSubgroup e₀ ht`
sending `c ↦ t c t⁻¹` inside `G_{src e₀}` with inverse `d ↦ t⁻¹ d t`. -/
def loopConjSubgroupEquiv (T : GTree.{u, v} G) (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    T.loopSourceSubgroup e₀ ≃* T.loopTargetSubgroup e₀ ht where
  toFun x :=
    let hx : x.1.1 ∈ MulAction.stabilizer G e₀ := (T.mem_loopSourceSubgroup_iff e₀ x.1).mp x.2
    ⟨T.loopConjSubgroupHom e₀ ht ⟨x.1.1, hx⟩, ⟨⟨x.1.1, hx⟩, rfl⟩⟩
  invFun y :=
    let hy : t⁻¹ * y.1.1 * t ∈ MulAction.stabilizer G e₀ :=
      (T.mem_loopTargetSubgroup_iff e₀ ht y.1).mp y.2
    ⟨⟨t⁻¹ * y.1.1 * t, T.stabilizer_dart_le_src e₀ hy⟩,
      (T.mem_loopSourceSubgroup_iff e₀ _).mpr hy⟩
  left_inv x := Subtype.ext <| Subtype.ext <| by change t⁻¹ * (t * x.1.1 * t⁻¹) * t = x.1.1; group
  right_inv y := Subtype.ext <| Subtype.ext <| by change t * (t⁻¹ * y.1.1 * t) * t⁻¹ = y.1.1; group
  map_mul' a b := Subtype.ext <| Subtype.ext <| by
    change t * (a.1.1 * b.1.1) * t⁻¹ = t * a.1.1 * t⁻¹ * (t * b.1.1 * t⁻¹); group

/-- Coercing `T.loopConjSubgroupEquiv e₀ ht x` to `MulAction.stabilizer G (T.src e₀)` agrees with
`T.loopConjSubgroupHom e₀ ht`. -/
theorem loopConjSubgroupEquiv_def (T : GTree.{u, v} G) (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) (x : T.loopSourceSubgroup e₀) :
    (T.loopConjSubgroupEquiv e₀ ht x : ↥(MulAction.stabilizer G (T.src e₀))) =
      T.loopConjSubgroupHom e₀ ht ⟨x.1.1, (T.mem_loopSourceSubgroup_iff e₀ x.1).mp x.2⟩ := (rfl)

/-- Ambient coercion formula for the forward map of `T.loopConjSubgroupEquiv e₀ ht`. -/
@[simp, grind =] theorem coe_loopConjSubgroupEquiv_apply {T : GTree.{u, v} G} (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) (x : T.loopSourceSubgroup e₀) :
    ((T.loopConjSubgroupEquiv e₀ ht x : ↥(MulAction.stabilizer G (T.src e₀))) : G) =
      t * x.1.1 * t⁻¹ := (rfl)

/-- Ambient coercion formula for the inverse map of `T.loopConjSubgroupEquiv e₀ ht`. -/
@[simp, grind =] theorem coe_loopConjSubgroupEquiv_symm_apply {T : GTree.{u, v} G} (e₀ : T.E)
    {t : G} (ht : t • T.tgt e₀ = T.src e₀) (y : T.loopTargetSubgroup e₀ ht) :
    (((T.loopConjSubgroupEquiv e₀ ht).symm y : ↥(MulAction.stabilizer G (T.src e₀))) : G) =
      t⁻¹ * y.1.1 * t := (rfl)

end LoopSubgroups

/-! ### Converse structure theorem for loop `G`-trees -/

section LoopConverse
variable {G : Type w} [Group G] {T : GTree.{u, v} G}

private theorem exists_smul_dart_or_rev [MulAction.IsPretransitive G T.GeomEdge] (e₀ e : T.E) :
    (∃ g : G, g • e₀ = e) ∨ ∃ g : G, g • T.rev e₀ = e := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (T.toGeomEdge e₀) (T.toGeomEdge e)
  rw [smul_toGeomEdge_def, T.toGeomEdge_eq_toGeomEdge_iff] at hg
  exact hg.elim (fun h ↦ .inl ⟨g, h.symm⟩) fun h ↦ .inr ⟨g, by rw [← T.rev_smul, ← h]⟩

private noncomputable def loopQuotientDartEquivBool [MulAction.IsPretransitive G T.GeomEdge]
    (e₀ : T.E) : (T.toSerreGraph.quotientGraph G).E ≃ Bool :=
  (Equiv.ofBijective (fun b : Bool ↦ (T.toSerreGraph.quotientHom G).mapE (cond b (T.rev e₀) e₀))
    ⟨by
      rintro (_ | _) (_ | _) h <;> try rfl
      · obtain ⟨g, hg⟩ := (T.toSerreGraph.quotientHom_mapE_eq_iff G).mp h
        exact (T.smul_ne_rev g e₀ hg).elim
      · obtain ⟨g, hg⟩ := (T.toSerreGraph.quotientHom_mapE_eq_iff G).mp h.symm
        exact (T.smul_ne_rev g e₀ hg).elim,
     fun d ↦ by
      obtain ⟨e, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective G d
      rcases exists_smul_dart_or_rev e₀ e with ⟨g, rfl⟩ | ⟨g, rfl⟩
      · exact ⟨false, (T.toSerreGraph.quotientHom_mapE_smul G g e₀).symm⟩
      · exact ⟨true, (T.toSerreGraph.quotientHom_mapE_smul G g (T.rev e₀)).symm⟩⟩).symm

private theorem loopQuotientDartEquivBool_rev [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E)
    (d : (T.toSerreGraph.quotientGraph G).E) :
    loopQuotientDartEquivBool e₀ ((T.toSerreGraph.quotientGraph G).rev d) =
      !(loopQuotientDartEquivBool e₀ d) := by
  obtain ⟨_ | _, rfl⟩ := (loopQuotientDartEquivBool e₀).symm.surjective d <;>
    rw [(loopQuotientDartEquivBool e₀).apply_symm_apply]
  · change loopQuotientDartEquivBool e₀
        ((T.toSerreGraph.quotientGraph G).rev ((T.toSerreGraph.quotientHom G).mapE e₀)) = true
    rw [← SerreGraph.Hom.map_rev]; exact (loopQuotientDartEquivBool e₀).apply_symm_apply true
  · change loopQuotientDartEquivBool e₀ ((T.toSerreGraph.quotientGraph G).rev
        ((T.toSerreGraph.quotientHom G).mapE (T.rev e₀))) = false
    rw [← SerreGraph.Hom.map_rev, T.rev_rev]
    exact (loopQuotientDartEquivBool e₀).apply_symm_apply false

private theorem quotientVertex_eq [MulAction.IsPretransitive G T.V]
    (q₁ q₂ : (T.toSerreGraph.quotientGraph G).V) : q₁ = q₂ := by
  obtain ⟨x, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G q₁
  obtain ⟨y, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G q₂
  exact (T.toSerreGraph.quotientHom_mapV_eq_iff G).mpr (MulAction.exists_smul_eq G x y)

private noncomputable def emptySpanningTree [MulAction.IsPretransitive G T.V] (e₀ : T.E) :
    (T.toSerreGraph.quotientGraph G).SpanningTree where
  darts := ∅
  rev_mem _ h := h.elim
  isTree := by
    refine ((T.toSerreGraph.quotientGraph G).restrict ∅ _).isTree_iff.mpr ⟨?_,
      (T.toSerreGraph.quotientGraph G).isAcyclic_restrict_empty⟩
    refine ((T.toSerreGraph.quotientGraph G).restrict ∅ _).connected_iff.mpr
      ⟨⟨(T.toSerreGraph.quotientHom G).mapV (T.src e₀)⟩,
        ((T.toSerreGraph.quotientGraph G).preconnected_restrict_iff _ _).mpr fun a b ↦ ?_⟩
    rw [quotientVertex_eq a b]; exact ⟨.nil, by simp⟩

section LoopLiftHelpers
variable [MulAction.IsPretransitive G T.GeomEdge] [MulAction.IsPretransitive G T.V]

private noncomputable def loopQuotientLift (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    SerreGraph.QuotientLift T.toSerreGraph G (emptySpanningTree e₀) where
  liftV _ := T.src e₀
  liftDart d := cond (loopQuotientDartEquivBool e₀ d) (T.rev e₀) e₀
  γ d := cond (loopQuotientDartEquivBool e₀ d) 1 t⁻¹
  mapV_liftV q := quotientVertex_eq _ q
  mapE_liftDart d := (loopQuotientDartEquivBool e₀).symm_apply_apply d
  liftDart_rev d := by
    rw [loopQuotientDartEquivBool_rev]; cases loopQuotientDartEquivBool e₀ d <;> simp
  tgt_liftDart d := by
    cases loopQuotientDartEquivBool e₀ d
    · change T.tgt e₀ = t⁻¹ • T.src e₀; rw [← ht, inv_smul_smul]
    · simp
  γ_eq_one_of_mem _ h := h.elim

private def srcStabEquivVertex (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀)
    (v : (T.toSerreGraph.quotientGraph G).V) : ↥(MulAction.stabilizer G (T.src e₀)) ≃*
    (loopQuotientLift e₀ ht).quotientGraphOfGroups.vertexGroup v := MulEquiv.refl _

private theorem hnnToQuotient_rel (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀)
    (a : T.loopSourceSubgroup e₀) :
    (GraphOfGroups.π₁Tree.edge (𝔸 := (loopQuotientLift e₀ ht).quotientGraphOfGroups)
        (emptySpanningTree e₀).darts ((loopQuotientDartEquivBool e₀).symm false))⁻¹ *
      (GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts
        ((T.toSerreGraph.quotientHom G).mapV (T.src e₀))).comp
          (srcStabEquivVertex e₀ ht _).toMonoidHom a.1 =
    (GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts
        ((T.toSerreGraph.quotientHom G).mapV (T.src e₀))).comp
          (srcStabEquivVertex e₀ ht _).toMonoidHom (T.loopConjSubgroupEquiv e₀ ht a).1 *
      (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts
        ((loopQuotientDartEquivBool e₀).symm false))⁻¹ := by
  let q₀ : (T.toSerreGraph.quotientGraph G).V := (T.toSerreGraph.quotientHom G).mapV (T.src e₀)
  let dFalse : (T.toSerreGraph.quotientGraph G).E := (loopQuotientDartEquivBool e₀).symm false
  have hlift : (loopQuotientLift e₀ ht).liftDart dFalse = e₀ := by
    dsimp only [loopQuotientLift, dFalse]; rw [(loopQuotientDartEquivBool e₀).apply_symm_apply]; rfl
  let c' : (loopQuotientLift e₀ ht).quotientGraphOfGroups.edgeGroup
      ((T.toSerreGraph.quotientGraph G).toGeomEdge dFalse) :=
    ⟨a.1.1, by
      rw [SerreGraph.QuotientLift.edgeStabilizer_toGeomEdge, hlift]
      exact (T.mem_loopSourceSubgroup_iff e₀ a.1).mp a.2⟩
  have hcast : ∀ {v₁ v₂ : (T.toSerreGraph.quotientGraph G).V}
      (x : (loopQuotientLift e₀ ht).quotientGraphOfGroups.vertexGroup v₁)
      (y : (loopQuotientLift e₀ ht).quotientGraphOfGroups.vertexGroup v₂), x.1 = y.1 →
        GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts v₁ x =
          GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts v₂ y := by
    intro v₁ v₂ x y hxy; obtain rfl := quotientVertex_eq v₁ v₂; exact congrArg _ (Subtype.ext hxy)
  have hγ_false : (loopQuotientLift e₀ ht).γ dFalse = t⁻¹ := by
    dsimp only [loopQuotientLift, dFalse]; rw [(loopQuotientDartEquivBool e₀).apply_symm_apply]; rfl
  have hγ_true : (loopQuotientLift e₀ ht).γ ((T.toSerreGraph.quotientGraph G).rev dFalse) = 1 := by
    dsimp only [loopQuotientLift, dFalse]
    rw [loopQuotientDartEquivBool_rev, (loopQuotientDartEquivBool e₀).apply_symm_apply]; rfl
  have hω := hcast ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω dFalse c')
    (srcStabEquivVertex e₀ ht q₀ (T.loopConjSubgroupEquiv e₀ ht a).1)
    (by rw [SerreGraph.QuotientLift.quotientGraphOfGroups_ω_coe, hγ_false, inv_inv]; rfl)
  have hα := hcast ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α dFalse c')
    (srcStabEquivVertex e₀ ht q₀ a.1)
    (by rw [SerreGraph.QuotientLift.quotientGraphOfGroups_α_coe, hγ_true, inv_one, one_mul, mul_one]
        rfl)
  have hrel := GraphOfGroups.π₁Tree.edge_mul_of_ω
    (𝔸 := (loopQuotientLift e₀ ht).quotientGraphOfGroups)
    (T := (emptySpanningTree e₀).darts) dFalse c'
  rw [hω, hα] at hrel; dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  calc
    (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts dFalse)⁻¹ *
        GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts q₀ (srcStabEquivVertex e₀ ht q₀ a.1) =
      (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts dFalse)⁻¹ *
        (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts dFalse *
          GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts q₀
            (srcStabEquivVertex e₀ ht q₀ (T.loopConjSubgroupEquiv e₀ ht a).1)) *
        (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts dFalse)⁻¹ := by rw [hrel]; group
    _ = GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts q₀
          (srcStabEquivVertex e₀ ht q₀ (T.loopConjSubgroupEquiv e₀ ht a).1) *
        (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts dFalse)⁻¹ := by group

private noncomputable def hnnToQuotientHom (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    HNNExtension ↥(MulAction.stabilizer G (T.src e₀)) (T.loopSourceSubgroup e₀)
      (T.loopTargetSubgroup e₀ ht) (T.loopConjSubgroupEquiv e₀ ht) →*
      GraphOfGroups.π₁Tree (loopQuotientLift e₀ ht).quotientGraphOfGroups
        (emptySpanningTree e₀).darts :=
  HNNExtension.lift ((GraphOfGroups.π₁Tree.of (emptySpanningTree e₀).darts
    ((T.toSerreGraph.quotientHom G).mapV (T.src e₀))).comp (srcStabEquivVertex e₀ ht _).toMonoidHom)
    (GraphOfGroups.π₁Tree.edge (emptySpanningTree e₀).darts
      ((loopQuotientDartEquivBool e₀).symm false))⁻¹ (hnnToQuotient_rel e₀ ht)

private theorem quotientToHNN_rel (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀)
    (d : (T.toSerreGraph.quotientGraph G).E)
    (c : (loopQuotientLift e₀ ht).quotientGraphOfGroups.edgeGroup
      ((T.toSerreGraph.quotientGraph G).toGeomEdge d)) :
    (cond (loopQuotientDartEquivBool e₀ d)
        (HNNExtension.t : HNNExtension ↥(MulAction.stabilizer G (T.src e₀))
          (T.loopSourceSubgroup e₀) (T.loopTargetSubgroup e₀ ht) (T.loopConjSubgroupEquiv e₀ ht))
        HNNExtension.t⁻¹) *
      (HNNExtension.of (φ := T.loopConjSubgroupEquiv e₀ ht)).comp
        (srcStabEquivVertex e₀ ht _).symm.toMonoidHom
          ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c) *
      (cond (loopQuotientDartEquivBool e₀ d) HNNExtension.t HNNExtension.t⁻¹)⁻¹ =
    (HNNExtension.of (φ := T.loopConjSubgroupEquiv e₀ ht)).comp
      (srcStabEquivVertex e₀ ht _).symm.toMonoidHom
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c) := by
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  let cg : G := c.1
  have hcg_eq : c.1 = cg := rfl
  have hcg : cg ∈ (loopQuotientLift e₀ ht).edgeStabilizer
      ((T.toSerreGraph.quotientGraph G).toGeomEdge d) := c.2
  rw [SerreGraph.QuotientLift.edgeStabilizer_toGeomEdge] at hcg
  cases hd : loopQuotientDartEquivBool e₀ d
  · have hlift : (loopQuotientLift e₀ ht).liftDart d = e₀ := by simp [loopQuotientLift, hd]
    have hγ_d : (loopQuotientLift e₀ ht).γ d = t⁻¹ := by simp [loopQuotientLift, hd]
    have hγ_rev : (loopQuotientLift e₀ ht).γ ((T.toSerreGraph.quotientGraph G).rev d) = 1 := by
      simp [loopQuotientLift, loopQuotientDartEquivBool_rev, hd]
    let c₀ : ↥(MulAction.stabilizer G e₀) := ⟨cg, hlift ▸ hcg⟩
    let y₀ : T.loopTargetSubgroup e₀ ht := ⟨T.loopConjSubgroupHom e₀ ht c₀, ⟨c₀, rfl⟩⟩
    have hω_eq : (srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c) = y₀.1 := Subtype.ext <| by
      change ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c).1 = t * cg * t⁻¹
      rw [SerreGraph.QuotientLift.quotientGraphOfGroups_ω_coe, hγ_d, inv_inv, hcg_eq]
    have hα_eq : (srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c) =
        ((T.loopConjSubgroupEquiv e₀ ht).symm y₀).1 := Subtype.ext <| by
      change ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c).1 = t⁻¹ * (t * cg * t⁻¹) * t
      rw [SerreGraph.QuotientLift.quotientGraphOfGroups_α_coe, hγ_rev, hcg_eq]; group
    change HNNExtension.t⁻¹ * HNNExtension.of ((srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c)) * (HNNExtension.t⁻¹)⁻¹ =
      HNNExtension.of ((srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c))
    rw [inv_inv, hω_eq, hα_eq]
    exact (HNNExtension.equiv_symm_eq_conj (φ := T.loopConjSubgroupEquiv e₀ ht) y₀).symm
  · have hlift : (loopQuotientLift e₀ ht).liftDart d = T.rev e₀ := by simp [loopQuotientLift, hd]
    have hγ_d : (loopQuotientLift e₀ ht).γ d = 1 := by simp [loopQuotientLift, hd]
    have hγ_rev : (loopQuotientLift e₀ ht).γ ((T.toSerreGraph.quotientGraph G).rev d) = t⁻¹ := by
      simp [loopQuotientLift, loopQuotientDartEquivBool_rev, hd]
    have hcg_e₀ : cg ∈ MulAction.stabilizer G e₀ := by
      rwa [hlift, SerreGraph.IsGraphAction.stabilizer_rev] at hcg
    let x₀ : T.loopSourceSubgroup e₀ :=
      ⟨⟨cg, T.stabilizer_dart_le_src e₀ hcg_e₀⟩,
        (T.mem_loopSourceSubgroup_iff e₀ _).mpr hcg_e₀⟩
    have hω_eq : (srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c) = x₀.1 := Subtype.ext <| by
      change ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c).1 = cg
      rw [SerreGraph.QuotientLift.quotientGraphOfGroups_ω_coe, hγ_d, inv_one, one_mul, mul_one,
        hcg_eq]
    have hα_eq : (srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c) =
        (T.loopConjSubgroupEquiv e₀ ht x₀).1 := Subtype.ext <| by
      change ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c).1 = t * cg * t⁻¹
      rw [SerreGraph.QuotientLift.quotientGraphOfGroups_α_coe, hγ_rev, inv_inv, hcg_eq]
    change HNNExtension.t * HNNExtension.of ((srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.ω d c)) * HNNExtension.t⁻¹ =
      HNNExtension.of ((srcStabEquivVertex e₀ ht _).symm
        ((loopQuotientLift e₀ ht).quotientGraphOfGroups.α d c))
    rw [hω_eq, hα_eq]
    exact (HNNExtension.equiv_eq_conj (φ := T.loopConjSubgroupEquiv e₀ ht) x₀).symm

private noncomputable def quotientToHNNHom (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    GraphOfGroups.π₁Tree (loopQuotientLift e₀ ht).quotientGraphOfGroups
        (emptySpanningTree e₀).darts →*
      HNNExtension ↥(MulAction.stabilizer G (T.src e₀)) (T.loopSourceSubgroup e₀)
        (T.loopTargetSubgroup e₀ ht) (T.loopConjSubgroupEquiv e₀ ht) :=
  GraphOfGroups.π₁Tree.lift (fun v ↦ (HNNExtension.of (φ := T.loopConjSubgroupEquiv e₀ ht)).comp
      (srcStabEquivVertex e₀ ht v).symm.toMonoidHom)
    (fun d ↦ cond (loopQuotientDartEquivBool e₀ d) HNNExtension.t HNNExtension.t⁻¹)
    (fun _ h ↦ h.elim)
    (fun d ↦ by rw [loopQuotientDartEquivBool_rev]; cases loopQuotientDartEquivBool e₀ d <;> simp)
    (quotientToHNN_rel e₀ ht)

variable (T) in
/-- **Converse Structure Theorem for Loop `G`-Trees**: for any `G`-tree `T` on which `G` acts
transitively on `T.GeomEdge` and on `T.V`, any dart `e₀ : T.E`, and any `t : G` satisfying
`t • T.tgt e₀ = T.src e₀`, the HNN extension of `G_{src e₀}` along `T.loopConjSubgroupEquiv e₀ ht`
(`c ↦ t c t⁻¹`) is explicitly isomorphic to `G`. -/
noncomputable def hnnExtensionEquiv (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    HNNExtension ↥(MulAction.stabilizer G (T.src e₀)) (T.loopSourceSubgroup e₀)
      (T.loopTargetSubgroup e₀ ht) (T.loopConjSubgroupEquiv e₀ ht) ≃* G :=
  (MonoidHom.toMulEquiv (hnnToQuotientHom e₀ ht) (quotientToHNNHom e₀ ht)
    (HNNExtension.hom_ext
      (MonoidHom.ext fun b ↦ by simp [hnnToQuotientHom, quotientToHNNHom])
      (by simp [hnnToQuotientHom, quotientToHNNHom]))
    (GraphOfGroups.π₁Tree.hom_ext
      (fun v ↦ MonoidHom.ext fun a ↦ by
        obtain rfl : v = (T.toSerreGraph.quotientHom G).mapV (T.src e₀) := quotientVertex_eq _ _
        simp [quotientToHNNHom, hnnToQuotientHom])
      fun d ↦ by
        obtain ⟨_ | _, rfl⟩ := (loopQuotientDartEquivBool e₀).symm.surjective d
        · simp [quotientToHNNHom, hnnToQuotientHom]
        · have hrev : (T.toSerreGraph.quotientGraph G).rev
              ((loopQuotientDartEquivBool e₀).symm false) =
              (loopQuotientDartEquivBool e₀).symm true :=
            (loopQuotientDartEquivBool e₀).injective (by simp [loopQuotientDartEquivBool_rev])
          rw [← hrev, GraphOfGroups.π₁Tree.edge_rev, map_inv]
          simp [quotientToHNNHom, hnnToQuotientHom])).trans
    ((loopQuotientLift e₀ ht).π₁TreeEquiv T.isTree)

/-- On `HNNExtension.of b`, `T.hnnExtensionEquiv e₀ ht` evaluates to `(b : G)`. -/
@[simp, grind =] theorem hnnExtensionEquiv_of (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀)
    (b : ↥(MulAction.stabilizer G (T.src e₀))) :
    T.hnnExtensionEquiv e₀ ht (HNNExtension.of b) = (b : G) := by
  change (loopQuotientLift e₀ ht).π₁TreeEquiv T.isTree
      (hnnToQuotientHom e₀ ht (HNNExtension.of b)) = (b : G)
  rw [SerreGraph.QuotientLift.π₁TreeEquiv_apply, hnnToQuotientHom, HNNExtension.lift_of,
    MonoidHom.comp_apply, SerreGraph.QuotientLift.toGroup_of]
  rfl

/-- On the stable letter `HNNExtension.t`, `T.hnnExtensionEquiv e₀ ht` evaluates to `t`. -/
@[simp, grind =] theorem hnnExtensionEquiv_t (e₀ : T.E) {t : G} (ht : t • T.tgt e₀ = T.src e₀) :
    T.hnnExtensionEquiv e₀ ht HNNExtension.t = t := by
  change (loopQuotientLift e₀ ht).π₁TreeEquiv T.isTree
      (hnnToQuotientHom e₀ ht HNNExtension.t) = t
  rw [SerreGraph.QuotientLift.π₁TreeEquiv_apply, hnnToQuotientHom, HNNExtension.lift_t, map_inv,
    SerreGraph.QuotientLift.toGroup_edge]
  have hγ1 : (loopQuotientLift e₀ ht).γ ((loopQuotientDartEquivBool e₀).symm false) = t⁻¹ := by
    dsimp only [loopQuotientLift]; rw [(loopQuotientDartEquivBool e₀).apply_symm_apply]; rfl
  have hγ2 : (loopQuotientLift e₀ ht).γ
      ((T.toSerreGraph.quotientGraph G).rev ((loopQuotientDartEquivBool e₀).symm false)) = 1 := by
    dsimp only [loopQuotientLift]
    rw [loopQuotientDartEquivBool_rev, (loopQuotientDartEquivBool e₀).apply_symm_apply]; rfl
  rw [hγ1, hγ2]; group

/-- The inverse of `T.hnnExtensionEquiv e₀ ht` maps a vertex-stabilizer element `b` to
`HNNExtension.of b`. -/
@[simp, grind =] theorem hnnExtensionEquiv_symm_coe (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) (b : ↥(MulAction.stabilizer G (T.src e₀))) :
    (T.hnnExtensionEquiv e₀ ht).symm (b : G) = HNNExtension.of b :=
  (T.hnnExtensionEquiv e₀ ht).symm_apply_eq.mpr (T.hnnExtensionEquiv_of e₀ ht b).symm

/-- The inverse of `T.hnnExtensionEquiv e₀ ht` maps `t` to `HNNExtension.t`. -/
@[simp, grind =] theorem hnnExtensionEquiv_symm_t (e₀ : T.E) {t : G}
    (ht : t • T.tgt e₀ = T.src e₀) :
    (T.hnnExtensionEquiv e₀ ht).symm t = HNNExtension.t :=
  (T.hnnExtensionEquiv e₀ ht).symm_apply_eq.mpr (T.hnnExtensionEquiv_t e₀ ht).symm

end LoopLiftHelpers

variable (T) in
/-- Existential form of the converse Bass–Serre loop splitting theorem: on any `G`-tree `T` with
transitive `G`-actions on `T.GeomEdge` and `T.V`, every dart `e₀ : T.E` yields `t : G` with
`t • T.tgt e₀ = T.src e₀` and an isomorphism between `G` and the resulting HNN extension. -/
theorem exists_hnnExtensionEquiv [MulAction.IsPretransitive G T.GeomEdge]
    [MulAction.IsPretransitive G T.V] (e₀ : T.E) :
    ∃ (t : G) (ht : t • T.tgt e₀ = T.src e₀),
      Nonempty (HNNExtension ↥(MulAction.stabilizer G (T.src e₀)) (T.loopSourceSubgroup e₀)
        (T.loopTargetSubgroup e₀ ht) (T.loopConjSubgroupEquiv e₀ ht) ≃* G) :=
  let ⟨t, ht⟩ := MulAction.exists_smul_eq G (T.tgt e₀) (T.src e₀)
  ⟨t, ht, ⟨T.hnnExtensionEquiv e₀ ht⟩⟩

end LoopConverse
end TauCeti.GTree

/-! ### HNN extensions `HNNExtension` and their Bass–Serre loop trees -/

namespace HNNExtension
section BassSerre
open TauCeti

variable {B : Type w} [Group B] {H₁ H₂ : Subgroup B}

@[reducible] private def ofBSGraphV {Γ : SerreGraph} (𝔸 : GraphOfGroups Γ) (a : Γ.V)
    (z : (𝔸.bassSerreGraph a).V) : (𝔸.bassSerreGTree a).V := z

private theorem gtree_mk_smul_vertexMk {Γ : SerreGraph} (𝔸 : GraphOfGroups Γ) (a : Γ.V)
    (r : 𝔸.Path ⟨a⟩ ⟨a⟩) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    GraphOfGroups.π₁.mk r • ofBSGraphV 𝔸 a (𝔸.bassSerreVertexMk a p) =
      ofBSGraphV 𝔸 a (𝔸.bassSerreVertexMk a (r.comp p)) :=
  (𝔸.bassSerreToAut_smul_vertex a (GraphOfGroups.π₁.mk r) (𝔸.bassSerreVertexMk a p)).trans
    (𝔸.mk_smul_bassSerreVertexMk a r p)

private abbrev targetHom_injective (φ : H₁ ≃* H₂) :
    Function.Injective (H₂.subtype.comp φ.toMonoidHom) := H₂.subtype_injective.comp φ.injective

/-- Base vertex of `SerreGraph.rose Unit`. -/
abbrev roseBaseVertex : (SerreGraph.rose Unit).V := PUnit.unit

/-- One-petal loop graph of groups over `SerreGraph.rose Unit` associated to `φ : H₁ ≃* H₂`. -/
abbrev loopGraphOfGroups (φ : H₁ ≃* H₂) : GraphOfGroups.{0, 0, w, w} (SerreGraph.rose Unit) :=
  GraphOfGroups.loop H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
    H₁.subtype_injective (H₂.subtype_injective.comp φ.injective)

private noncomputable def toLoopHNNHom (φ : H₁ ≃* H₂) :
    HNNExtension B H₁ H₂ φ →*
      HNNExtension B H₁.subtype.range (H₂.subtype.comp φ.toMonoidHom).range
        (GraphOfGroups.loopEquiv H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
          H₁.subtype_injective (targetHom_injective φ)) :=
  HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
    have h := HNNExtension.t_mul_of
      (φ := GraphOfGroups.loopEquiv H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
        H₁.subtype_injective (targetHom_injective φ))
      (MonoidHom.ofInjective H₁.subtype_injective a)
    rwa [GraphOfGroups.loopEquiv_ofInjective] at h

private noncomputable def ofLoopHNNHom (φ : H₁ ≃* H₂) :
    HNNExtension B H₁.subtype.range (H₂.subtype.comp φ.toMonoidHom).range
        (GraphOfGroups.loopEquiv H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
          H₁.subtype_injective (targetHom_injective φ)) →*
      HNNExtension B H₁ H₂ φ :=
  HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
    obtain ⟨c, rfl⟩ := (MonoidHom.ofInjective H₁.subtype_injective).surjective a
    rw [GraphOfGroups.loopEquiv_ofInjective]; exact HNNExtension.t_mul_of (φ := φ) c

private theorem toLoopHNNHom_of (φ : H₁ ≃* H₂) (b : B) :
    toLoopHNNHom φ (HNNExtension.of b) = HNNExtension.of b := HNNExtension.lift_of ..

private theorem toLoopHNNHom_t (φ : H₁ ≃* H₂) :
    toLoopHNNHom φ HNNExtension.t = HNNExtension.t := HNNExtension.lift_t ..

private theorem ofLoopHNNHom_of (φ : H₁ ≃* H₂) (b : B) :
    ofLoopHNNHom φ (HNNExtension.of b) = HNNExtension.of b := HNNExtension.lift_of ..

private theorem ofLoopHNNHom_t (φ : H₁ ≃* H₂) :
    ofLoopHNNHom φ HNNExtension.t = HNNExtension.t := HNNExtension.lift_t ..

private noncomputable def hnnEquivLoopHNN (φ : H₁ ≃* H₂) :
    HNNExtension B H₁ H₂ φ ≃*
      HNNExtension B H₁.subtype.range (H₂.subtype.comp φ.toMonoidHom).range
        (GraphOfGroups.loopEquiv H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
          H₁.subtype_injective (targetHom_injective φ)) :=
  MonoidHom.toMulEquiv (toLoopHNNHom φ) (ofLoopHNNHom φ)
    (HNNExtension.hom_ext
      (MonoidHom.ext fun b ↦ (congrArg _ (toLoopHNNHom_of φ b)).trans (ofLoopHNNHom_of φ b))
      ((congrArg _ (toLoopHNNHom_t φ)).trans (ofLoopHNNHom_t φ)))
    (HNNExtension.hom_ext
      (MonoidHom.ext fun b ↦ (congrArg _ (ofLoopHNNHom_of φ b)).trans (toLoopHNNHom_of φ b))
      ((congrArg _ (ofLoopHNNHom_t φ)).trans (toLoopHNNHom_t φ)))

private noncomputable def loopTreeEquivEmpty (φ : H₁ ≃* H₂) :
    GraphOfGroups.π₁Tree (loopGraphOfGroups φ) ∅ ≃*
      GraphOfGroups.π₁Tree (loopGraphOfGroups φ) (SerreGraph.roseTree Unit).darts :=
  MonoidHom.toMulEquiv
    (GraphOfGroups.π₁Tree.mapSubset (loopGraphOfGroups φ) (Set.empty_subset _))
    (GraphOfGroups.π₁Tree.mapSubset (loopGraphOfGroups φ) (by simp))
    (GraphOfGroups.π₁Tree.hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ by simp) (fun _ ↦ by simp))
    (GraphOfGroups.π₁Tree.hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Canonical group isomorphism identifying `HNNExtension B H₁ H₂ φ` with `π₁` of its loop graph. -/
noncomputable def equivLoopπ₁ (φ : H₁ ≃* H₂) :
    HNNExtension B H₁ H₂ φ ≃* GraphOfGroups.π₁ (loopGraphOfGroups φ) roseBaseVertex :=
  ((hnnEquivLoopHNN φ).trans
    (GraphOfGroups.π₁Tree.equivHNNExtension H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
      H₁.subtype_injective (targetHom_injective φ)).symm).trans
    ((loopTreeEquivEmpty φ).trans
      ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree roseBaseVertex (loopGraphOfGroups φ)).symm)

private theorem equivLoopπ₁_of (φ : H₁ ≃* H₂) (b : B) :
    equivLoopπ₁ φ (HNNExtension.of b) =
      GraphOfGroups.π₁.vertexHom
        (.nil : (loopGraphOfGroups φ).Path ⟨roseBaseVertex⟩ ⟨roseBaseVertex⟩) b := by
  let v₀ := roseBaseVertex
  have heq : equivLoopπ₁ φ (HNNExtension.of b) =
      ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree v₀ (loopGraphOfGroups φ)).symm
        (GraphOfGroups.π₁Tree.mapSubset (loopGraphOfGroups φ) (Set.empty_subset _)
          ((GraphOfGroups.π₁Tree.equivHNNExtension H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
            H₁.subtype_injective (targetHom_injective φ)).symm
            (toLoopHNNHom φ (HNNExtension.of b)))) := rfl
  rw [heq, toLoopHNNHom_of, GraphOfGroups.π₁Tree.equivHNNExtension_symm_of]
  exact (congrArg
      ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree v₀ (loopGraphOfGroups φ)).symm
    (GraphOfGroups.π₁Tree.mapSubset_of (loopGraphOfGroups φ) (Set.empty_subset _) v₀
      (b : (loopGraphOfGroups φ).vertexGroup v₀))).trans
    (SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_of_base (SerreGraph.roseTree Unit) v₀
      (loopGraphOfGroups φ) (b : (loopGraphOfGroups φ).vertexGroup v₀))

private theorem equivLoopπ₁_t (φ : H₁ ≃* H₂) :
    equivLoopπ₁ φ HNNExtension.t =
      GraphOfGroups.π₁.mk (𝔸 := loopGraphOfGroups φ) (a := roseBaseVertex)
        (Quiver.Path.nil.cons
          (GraphOfGroups.Letter.dart (𝔸 := loopGraphOfGroups φ)
            ((SerreGraph.rose Unit).dart (((), false) : (SerreGraph.rose Unit).E)))) := by
  let v₀ := roseBaseVertex
  let dFalse : (SerreGraph.rose Unit).E := ((), false)
  have heq : equivLoopπ₁ φ HNNExtension.t =
      ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree v₀ (loopGraphOfGroups φ)).symm
        (GraphOfGroups.π₁Tree.mapSubset (loopGraphOfGroups φ) (Set.empty_subset _)
          ((GraphOfGroups.π₁Tree.equivHNNExtension H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
            H₁.subtype_injective (targetHom_injective φ)).symm
            (toLoopHNNHom φ HNNExtension.t))) := rfl
  rw [heq, toLoopHNNHom_t, GraphOfGroups.π₁Tree.equivHNNExtension_symm_t,
    GraphOfGroups.π₁Tree.mapSubset_edge (loopGraphOfGroups φ)
      (T₁ := ∅) (T₂ := (SerreGraph.roseTree Unit).darts) (Set.empty_subset _) dFalse,
    SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_edge]
  have hsrc : (SerreGraph.rose Unit).src dFalse = v₀ := rfl
  have htgt : (SerreGraph.rose Unit).tgt dFalse = v₀ := rfl
  rw [hsrc, htgt, (SerreGraph.roseTree Unit).path_self v₀,
    GraphOfGroups.Path.ofGraphPath_nil, Quiver.Path.comp_nil]

/-- **The Bass–Serre Loop Tree of an HNN Extension `HNNExtension B H₁ H₂ φ`**: transports the
Bass–Serre tree of `loopGraphOfGroups φ` along `(equivLoopπ₁ φ).symm`. -/
@[expose] noncomputable def bassSerreGTree (φ : H₁ ≃* H₂) : GTree (HNNExtension B H₁ H₂ φ) :=
  ((loopGraphOfGroups φ).bassSerreGTree roseBaseVertex).congrGroup (equivLoopπ₁ φ).symm

/-- Definitional unfolding of `HNNExtension.bassSerreGTree`. -/
theorem bassSerreGTree_def (φ : H₁ ≃* H₂) : bassSerreGTree φ =
    ((loopGraphOfGroups φ).bassSerreGTree roseBaseVertex).congrGroup (equivLoopπ₁ φ).symm := (rfl)

/-- Base vertex of `HNNExtension.bassSerreGTree φ` corresponding to the trivial path coset. -/
@[expose] noncomputable def bassSerreBaseVertex (φ : H₁ ≃* H₂) : (bassSerreGTree φ).V :=
  (loopGraphOfGroups φ).bassSerreVertexMk roseBaseVertex .nil

/-- Definitional unfolding of `HNNExtension.bassSerreBaseVertex`. -/
theorem bassSerreBaseVertex_def (φ : H₁ ≃* H₂) : bassSerreBaseVertex φ =
    ((loopGraphOfGroups φ).bassSerreVertexMk roseBaseVertex .nil :
      (bassSerreGTree φ).V) := (rfl)

/-- Base dart of `HNNExtension.bassSerreGTree φ` lifting `((), true)` along the trivial path. -/
@[expose] noncomputable def bassSerreBaseDart (φ : H₁ ≃* H₂) : (bassSerreGTree φ).E :=
  (loopGraphOfGroups φ).bassSerreDartMk roseBaseVertex
    (((), true) : (SerreGraph.rose Unit).E) .nil

/-- Definitional unfolding of `HNNExtension.bassSerreBaseDart`. -/
theorem bassSerreBaseDart_def (φ : H₁ ≃* H₂) : bassSerreBaseDart φ =
    ((loopGraphOfGroups φ).bassSerreDartMk roseBaseVertex
      (((), true) : (SerreGraph.rose Unit).E) .nil : (bassSerreGTree φ).E) := (rfl)

/-- The source vertex of `bassSerreBaseDart φ` is `bassSerreBaseVertex φ`. -/
@[simp, grind =] theorem bassSerreGTree_src_baseDart (φ : H₁ ≃* H₂) :
    (bassSerreGTree φ).src (bassSerreBaseDart φ) = bassSerreBaseVertex φ :=
  (loopGraphOfGroups φ).bassSerreGraph_src_mk roseBaseVertex
    (((), true) : (SerreGraph.rose Unit).E) .nil

/-- The target vertex of `bassSerreBaseDart φ` is `t⁻¹ • bassSerreBaseVertex φ`. -/
@[simp, grind =] theorem bassSerreGTree_tgt_baseDart (φ : H₁ ≃* H₂) :
    (bassSerreGTree φ).tgt (bassSerreBaseDart φ) =
      (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹ • bassSerreBaseVertex φ := by
  let v₀ := roseBaseVertex
  let dFalse : (SerreGraph.rose Unit).E := ((), false)
  let dTrue : (SerreGraph.rose Unit).E := ((), true)
  let fFalse : v₀ ⟶ v₀ := (SerreGraph.rose Unit).dart dFalse
  let fTrue : v₀ ⟶ v₀ := (SerreGraph.rose Unit).dart dTrue
  have hf_rev : Quiver.reverse fFalse = fTrue :=
    Subtype.ext (by rw [(SerreGraph.rose Unit).reverse_val, (SerreGraph.rose Unit).dart_val,
      (SerreGraph.rose Unit).dart_val]; rfl)
  let pTrue : (loopGraphOfGroups φ).Path ⟨v₀⟩ ⟨v₀⟩ :=
    Quiver.Path.nil.cons (GraphOfGroups.Letter.dart (𝔸 := loopGraphOfGroups φ) fTrue)
  have ht_inv : equivLoopπ₁ φ (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹ =
      GraphOfGroups.π₁.mk (𝔸 := loopGraphOfGroups φ) (a := v₀) pTrue := by
    rw [map_inv, equivLoopπ₁_t, ← GraphOfGroups.π₁.mk_reverse]
    refine congrArg (GraphOfGroups.π₁.mk (𝔸 := loopGraphOfGroups φ) (a := v₀)) ?_
    have hrev_letter : Quiver.reverse (V := (loopGraphOfGroups φ).LetterVertex)
        (GraphOfGroups.Letter.dart (𝔸 := loopGraphOfGroups φ) fFalse) =
        GraphOfGroups.Letter.dart (𝔸 := loopGraphOfGroups φ) fTrue :=
      (GraphOfGroups.Letter.reverse_dart (𝔸 := loopGraphOfGroups φ) fFalse).trans
        (congrArg (GraphOfGroups.Letter.dart (𝔸 := loopGraphOfGroups φ)) hf_rev)
    exact (congrArg (fun l : (loopGraphOfGroups φ).Letter ⟨v₀⟩ ⟨v₀⟩ ↦
      (Quiver.Hom.toPath l).comp (Quiver.Path.nil : (loopGraphOfGroups φ).Path ⟨v₀⟩ ⟨v₀⟩))
      hrev_letter).trans (Quiver.Path.comp_nil _)
  change ((loopGraphOfGroups φ).bassSerreGraph v₀).tgt
      ((loopGraphOfGroups φ).bassSerreDartMk v₀ dTrue .nil) =
    ofBSGraphV (loopGraphOfGroups φ) v₀
      (equivLoopπ₁ φ (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹ •
        ofBSGraphV (loopGraphOfGroups φ) v₀ ((loopGraphOfGroups φ).bassSerreVertexMk v₀ .nil))
  rw [ht_inv, gtree_mk_smul_vertexMk, Quiver.Path.comp_nil]
  exact (loopGraphOfGroups φ).bassSerreGraph_tgt_mk v₀ dTrue .nil

/-- The base vertex of `HNNExtension.bassSerreGTree φ` has stabilizer `HNNExtension.of.range`. -/
@[simp, grind =] theorem stabilizer_bassSerreBaseVertex (φ : H₁ ≃* H₂) :
    MulAction.stabilizer (HNNExtension B H₁ H₂ φ) (bassSerreBaseVertex φ) =
      (HNNExtension.of (φ := φ)).range := by
  let v₀ := roseBaseVertex
  let x₀ : ((loopGraphOfGroups φ).bassSerreGTree v₀).V :=
    (loopGraphOfGroups φ).bassSerreVertexMk v₀ .nil
  refine (GTree.stabilizer_congrGroup_vertex
    ((loopGraphOfGroups φ).bassSerreGTree v₀) (equivLoopπ₁ φ).symm x₀).trans ?_
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range,
    (loopGraphOfGroups φ).mem_stabilizer_bassSerreGTree_vertex_iff v₀]
  have hstab := (loopGraphOfGroups φ).stabilizer_bassSerreVertexMk v₀
    (.nil : (loopGraphOfGroups φ).Path ⟨v₀⟩ ⟨v₀⟩)
  refine ⟨?_, fun ⟨b, hx⟩ ↦ ⟨equivLoopπ₁ φ (HNNExtension.of b),
    hstab.symm ▸ ⟨b, (equivLoopπ₁_of φ b).symm⟩, ((equivLoopπ₁ φ).symm_apply_apply _).trans hx⟩⟩
  rintro ⟨γ, hγ, hγx⟩
  obtain ⟨b, rfl⟩ : γ ∈ (GraphOfGroups.π₁.vertexHom .nil).range := hstab ▸ hγ
  exact ⟨b, ((equivLoopπ₁ φ).symm_apply_eq.mpr (equivLoopπ₁_of φ b).symm).symm.trans hγx⟩

/-- The base dart of `HNNExtension.bassSerreGTree φ` has stabilizer
`(HNNExtension.of.comp H₁.subtype).range`. -/
@[simp, grind =] theorem stabilizer_bassSerreBaseDart (φ : H₁ ≃* H₂) :
    MulAction.stabilizer (HNNExtension B H₁ H₂ φ) (bassSerreBaseDart φ) =
      ((HNNExtension.of (φ := φ)).comp H₁.subtype).range := by
  let v₀ := roseBaseVertex
  let dTrue : (SerreGraph.rose Unit).E := ((), true)
  let d₀ : ((loopGraphOfGroups φ).bassSerreGTree v₀).E :=
    (loopGraphOfGroups φ).bassSerreDartMk v₀ dTrue .nil
  refine (GTree.stabilizer_congrGroup_dart
    ((loopGraphOfGroups φ).bassSerreGTree v₀) (equivLoopπ₁ φ).symm d₀).trans ?_
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range, MonoidHom.comp_apply,
    (loopGraphOfGroups φ).mem_stabilizer_bassSerreGTree_dart_iff v₀]
  let p₀ : (loopGraphOfGroups φ).Path ⟨v₀⟩ ⟨(SerreGraph.rose Unit).src dTrue⟩ := .nil
  have hstab := (loopGraphOfGroups φ).stabilizer_bassSerreDartMk v₀ dTrue p₀
  have hα : ∀ c : (loopGraphOfGroups φ).edgeGroup ((SerreGraph.rose Unit).toGeomEdge dTrue),
      (loopGraphOfGroups φ).α dTrue c = H₁.subtype c := fun c ↦
    congrArg (· c) (GraphOfGroups.loop_α_true H₁.subtype (H₂.subtype.comp φ.toMonoidHom)
      H₁.subtype_injective (targetHom_injective φ))
  have hedge : ∀ c : (loopGraphOfGroups φ).edgeGroup ((SerreGraph.rose Unit).toGeomEdge dTrue),
      GraphOfGroups.π₁.edgeHom (𝔸 := loopGraphOfGroups φ) dTrue p₀ c =
        equivLoopπ₁ φ (HNNExtension.of (H₁.subtype c)) := fun c ↦
    (GraphOfGroups.π₁.edgeHom_apply (𝔸 := loopGraphOfGroups φ) dTrue p₀ c).trans
      ((congrArg (GraphOfGroups.π₁.vertexHom p₀) (hα c)).trans
        (equivLoopπ₁_of φ (H₁.subtype c)).symm)
  refine ⟨?_, fun ⟨c, hx⟩ ↦
    let c' : (loopGraphOfGroups φ).edgeGroup ((SerreGraph.rose Unit).toGeomEdge dTrue) := c
    ⟨equivLoopπ₁ φ (HNNExtension.of (H₁.subtype c)),
      hstab.symm ▸ ⟨c', hedge c'⟩, ((equivLoopπ₁ φ).symm_apply_apply _).trans hx⟩⟩
  rintro ⟨γ, hγ, hγx⟩
  obtain ⟨c, hc⟩ : γ ∈ (GraphOfGroups.π₁.edgeHom dTrue p₀).range := hstab ▸ hγ
  refine ⟨c, ?_⟩
  rw [hc.symm.trans (hedge c), (equivLoopπ₁ φ).symm_apply_apply] at hγx
  exact hγx

/-- The dart set of `HNNExtension.bassSerreGTree φ` is nonempty. -/
instance instNonemptyBassSerreGTreeE (φ : H₁ ≃* H₂) : Nonempty (bassSerreGTree φ).E :=
  ⟨bassSerreBaseDart φ⟩

/-- `HNNExtension B H₁ H₂ φ` acts transitively on the geometric edges of `bassSerreGTree φ`. -/
instance instIsPretransitiveBassSerreGTreeGeomEdge (φ : H₁ ≃* H₂) :
    MulAction.IsPretransitive (HNNExtension B H₁ H₂ φ) (bassSerreGTree φ).GeomEdge where
  exists_smul_eq x y := by
    let v₀ := roseBaseVertex
    obtain ⟨d₁, rfl⟩ := (bassSerreGTree φ).toGeomEdge_surjective x
    obtain ⟨d₂, rfl⟩ := (bassSerreGTree φ).toGeomEdge_surjective y
    let g₁ : ((loopGraphOfGroups φ).bassSerreGTree v₀).E := d₁
    let g₂ : ((loopGraphOfGroups φ).bassSerreGTree v₀).E := d₂
    let e₁ := ((loopGraphOfGroups φ).bassSerreProj v₀).mapE g₁
    let e₂ := ((loopGraphOfGroups φ).bassSerreProj v₀).mapE g₂
    have he : e₁ = e₂ ∨ e₁ = (SerreGraph.rose Unit).rev e₂ := by
      obtain ⟨⟨⟩, b₁⟩ := e₁; obtain ⟨⟨⟩, b₂⟩ := e₂
      cases b₁ <;> cases b₂ <;> first | exact .inl rfl | exact .inr rfl
    rcases he with hsame | hrev
    · obtain ⟨γ, hγ⟩ :=
        ((loopGraphOfGroups φ).orbit_bassSerreGTree_dart_eq_iff v₀ g₁ g₂).mpr hsame
      refine ⟨(equivLoopπ₁ φ).symm γ, ?_⟩
      rw [GTree.smul_toGeomEdge_def]; refine congrArg (bassSerreGTree φ).toGeomEdge ?_
      change equivLoopπ₁ φ ((equivLoopπ₁ φ).symm γ) • g₁ = g₂; rw [MulEquiv.apply_symm_apply, hγ]
    · have hproj : ((loopGraphOfGroups φ).bassSerreProj v₀).mapE g₁ =
          ((loopGraphOfGroups φ).bassSerreProj v₀).mapE
            (((loopGraphOfGroups φ).bassSerreGTree v₀).rev g₂) :=
        hrev.trans (((loopGraphOfGroups φ).bassSerreProj v₀).map_rev g₂).symm
      obtain ⟨γ, hγ⟩ := ((loopGraphOfGroups φ).orbit_bassSerreGTree_dart_eq_iff v₀ g₁
        (((loopGraphOfGroups φ).bassSerreGTree v₀).rev g₂)).mpr hproj
      refine ⟨(equivLoopπ₁ φ).symm γ, ?_⟩
      rw [GTree.smul_toGeomEdge_def, (bassSerreGTree φ).toGeomEdge_eq_toGeomEdge_iff]
      have hd : (equivLoopπ₁ φ).symm γ • d₁ = (bassSerreGTree φ).rev d₂ := by
        change equivLoopπ₁ φ ((equivLoopπ₁ φ).symm γ) • g₁ = _
        rw [MulEquiv.apply_symm_apply, hγ]; rfl
      exact .inr (by rw [hd, (bassSerreGTree φ).rev_rev])

/-- `HNNExtension B H₁ H₂ φ` acts transitively on the vertices of `bassSerreGTree φ`. -/
instance instIsPretransitiveBassSerreGTreeV (φ : H₁ ≃* H₂) :
    MulAction.IsPretransitive (HNNExtension B H₁ H₂ φ) (bassSerreGTree φ).V where
  exists_smul_eq x y := by
    let v₀ := roseBaseVertex
    let gx : ((loopGraphOfGroups φ).bassSerreGTree v₀).V := x
    let gy : ((loopGraphOfGroups φ).bassSerreGTree v₀).V := y
    have hproj : ((loopGraphOfGroups φ).bassSerreProj v₀).mapV gx =
        ((loopGraphOfGroups φ).bassSerreProj v₀).mapV gy :=
      Subsingleton.elim _ _
    obtain ⟨γ, hγ⟩ :=
      ((loopGraphOfGroups φ).orbit_bassSerreGTree_vertex_eq_iff v₀ gx gy).mpr hproj
    refine ⟨(equivLoopπ₁ φ).symm γ, ?_⟩
    change equivLoopπ₁ φ ((equivLoopπ₁ φ).symm γ) • gx = gy
    rw [MulEquiv.apply_symm_apply, hγ]

private theorem exists_conj_stabilizer_dart (φ : H₁ ≃* H₂) (d : (bassSerreGTree φ).E) :
    ∃ g : HNNExtension B H₁ H₂ φ,
      MulAction.stabilizer (HNNExtension B H₁ H₂ φ) d =
        MulAut.conj g • ((HNNExtension.of (φ := φ)).comp H₁.subtype).range := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (HNNExtension B H₁ H₂ φ)
    ((bassSerreGTree φ).toGeomEdge (bassSerreBaseDart φ)) ((bassSerreGTree φ).toGeomEdge d)
  rw [GTree.smul_toGeomEdge_def, (bassSerreGTree φ).toGeomEdge_eq_toGeomEdge_iff] at hg
  rcases hg with rfl | rfl
  · exact ⟨g, by rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      stabilizer_bassSerreBaseDart, Subgroup.pointwise_smul_def]; rfl⟩
  · exact ⟨g, by rw [SerreGraph.IsGraphAction.stabilizer_rev,
      MulAction.stabilizer_smul_eq_stabilizer_map_conj, stabilizer_bassSerreBaseDart,
      Subgroup.pointwise_smul_def]; rfl⟩

/-- Every dart stabilizer of `HNNExtension.bassSerreGTree φ` is trivial if and only if `H₁ = ⊥`. -/
theorem forall_stabilizer_dart_eq_bot_iff (φ : H₁ ≃* H₂) :
    (∀ d : (bassSerreGTree φ).E, MulAction.stabilizer (HNNExtension B H₁ H₂ φ) d = ⊥) ↔
      H₁ = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun b hb ↦ Subgroup.mem_bot.mpr ?_, fun hH d ↦ ?_⟩
  · have hmem : HNNExtension.of (φ := φ) b ∈
        MulAction.stabilizer (HNNExtension B H₁ H₂ φ) (bassSerreBaseDart φ) := by
      rw [stabilizer_bassSerreBaseDart]; exact ⟨⟨b, hb⟩, rfl⟩
    rw [h (bassSerreBaseDart φ), Subgroup.mem_bot] at hmem
    exact HNNExtension.of_injective (φ := φ) (hmem.trans (map_one (HNNExtension.of (φ := φ))).symm)
  · obtain ⟨g, hg⟩ := exists_conj_stabilizer_dart φ d
    rw [hg, eq_bot_iff]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hc : (c : B) = 1 := Subgroup.mem_bot.mp (hH ▸ c.2)
    simp [hc]

/-- Canonical stable-letter exponent homomorphism `HNNExtension B H₁ H₂ φ →* Multiplicative ℤ`
killing `B` and sending `HNNExtension.t` to `Multiplicative.ofAdd 1`. -/
def stableLetterExponentHom (φ : H₁ ≃* H₂) : HNNExtension B H₁ H₂ φ →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ by simp)

/-- Definitional unfolding of `HNNExtension.stableLetterExponentHom`. -/
theorem stableLetterExponentHom_def (φ : H₁ ≃* H₂) :
    stableLetterExponentHom φ =
      HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ by simp) := (rfl)

/-- `HNNExtension.stableLetterExponentHom φ` sends every base-group element `HNNExtension.of b` to
`1`. -/
@[simp, grind =] theorem stableLetterExponentHom_of (φ : H₁ ≃* H₂) (b : B) :
    stableLetterExponentHom φ (HNNExtension.of b) = 1 := HNNExtension.lift_of ..

/-- `HNNExtension.stableLetterExponentHom φ` sends the stable letter `HNNExtension.t` to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem stableLetterExponentHom_t (φ : H₁ ≃* H₂) :
    stableLetterExponentHom φ HNNExtension.t = Multiplicative.ofAdd (1 : ℤ) :=
  HNNExtension.lift_t ..

/-- `HNNExtension.stableLetterExponentHom φ` is surjective onto `Multiplicative ℤ`. -/
theorem stableLetterExponentHom_surjective (φ : H₁ ≃* H₂) :
    Function.Surjective (stableLetterExponentHom φ) := fun m ↦
  ⟨HNNExtension.t ^ Multiplicative.toAdd m, by
    rw [map_zpow, stableLetterExponentHom_t, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- Every HNN extension `HNNExtension B H₁ H₂ φ` is infinite because it surjects onto
`Multiplicative ℤ` via `stableLetterExponentHom φ`. -/
instance instInfinite (φ : H₁ ≃* H₂) : Infinite (HNNExtension B H₁ H₂ φ) :=
  Infinite.of_surjective (stableLetterExponentHom φ) (stableLetterExponentHom_surjective φ)

/-- The stable letter `HNNExtension.t` acts hyperbolically on `HNNExtension.bassSerreGTree φ`. -/
theorem isHyperbolic_t (φ : H₁ ≃* H₂) : (bassSerreGTree φ).IsHyperbolic HNNExtension.t := by
  rw [GTree.isHyperbolic_iff]; intro v hv
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (HNNExtension B H₁ H₂ φ) (bassSerreBaseVertex φ) v
  have ht_mem : HNNExtension.t ∈
      MulAction.stabilizer (HNNExtension B H₁ H₂ φ) (g • bassSerreBaseVertex φ) := hv
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, stabilizer_bassSerreBaseVertex] at ht_mem
  obtain ⟨_, ⟨b, rfl⟩, hconj⟩ := Subgroup.mem_map.mp ht_mem
  have hexp := congrArg (stableLetterExponentHom φ) hconj
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv,
    stableLetterExponentHom_of, mul_one, mul_inv_cancel, stableLetterExponentHom_t] at hexp
  exact one_ne_zero (Multiplicative.toAdd.congr_arg hexp.symm : (1 : ℤ) = 0)

/-- The stable letter `HNNExtension.t` has translation length `1` on
`HNNExtension.bassSerreGTree φ`. -/
@[simp, grind =] theorem translationLength_t (φ : H₁ ≃* H₂) :
    (bassSerreGTree φ).translationLength HNNExtension.t = 1 := by
  refine le_antisymm ?_
    (Nat.succ_le_of_lt ((GTree.translationLength_pos_iff (T := bassSerreGTree φ)).mpr
      (isHyperbolic_t φ)))
  let v₀ := roseBaseVertex
  let dRev : (SerreGraph.rose Unit).E := ((), false)
  let dFalse : (bassSerreGTree φ).E := (loopGraphOfGroups φ).bassSerreDartMk v₀ dRev .nil
  have hsrc : (bassSerreGTree φ).src dFalse = bassSerreBaseVertex φ :=
    (loopGraphOfGroups φ).bassSerreGraph_src_mk v₀ dRev .nil
  have htgt : (bassSerreGTree φ).tgt dFalse =
      (HNNExtension.t : HNNExtension B H₁ H₂ φ) • bassSerreBaseVertex φ := by
    change ((loopGraphOfGroups φ).bassSerreGraph v₀).tgt
        ((loopGraphOfGroups φ).bassSerreDartMk v₀ dRev .nil) =
      ofBSGraphV (loopGraphOfGroups φ) v₀
        (equivLoopπ₁ φ (HNNExtension.t : HNNExtension B H₁ H₂ φ) •
          ofBSGraphV (loopGraphOfGroups φ) v₀ ((loopGraphOfGroups φ).bassSerreVertexMk v₀ .nil))
    rw [equivLoopπ₁_t, gtree_mk_smul_vertexMk, Quiver.Path.comp_nil]
    exact (loopGraphOfGroups φ).bassSerreGraph_tgt_mk v₀ dRev .nil
  refine (GTree.translationLength_le _ (bassSerreBaseVertex φ)).trans ?_
  rw [← htgt, ← hsrc]; exact SerreGraph.dist_src_tgt_le_one dFalse

/-- No HNN extension `HNNExtension B H₁ H₂ φ` fixes a vertex of its Bass–Serre tree. -/
theorem not_isEllipticSubgroup_top_bassSerreGTree (φ : H₁ ≃* H₂) :
    ¬ (bassSerreGTree φ).IsEllipticSubgroup ⊤ := fun h ↦
  GTree.not_isHyperbolic_iff.mpr (h.isElliptic (Subgroup.mem_top _)) (isHyperbolic_t φ)

end BassSerre

/-! ### `[Nontrivial]` separation and non-vacuity witnesses for HNN loop actions -/

section Witnesses
open TauCeti

/-- `[Nontrivial]` loop-action witness on `Multiplicative (ZMod 2)` with `φ = MulEquiv.refl ⊤`:
both the base group and the HNN extension are nontrivial, `HNNExtension.t` has translation length
`1`, no vertex is globally fixed, the base dart stabilizer is nontrivial (`≠ ⊥`), and the converse
isomorphism `TauCeti.GTree.hnnExtensionEquiv` applies with nontrivial associated subgroups. -/
theorem bassSerreGTree_zmod_two_top :
    let B := Multiplicative (ZMod 2)
    let φ : (⊤ : Subgroup B) ≃* (⊤ : Subgroup B) := MulEquiv.refl (⊤ : Subgroup B)
    let T := bassSerreGTree φ
    let e₀ := bassSerreBaseDart φ
    have ht : HNNExtension.t • T.tgt e₀ = T.src e₀ := by
      rw [bassSerreGTree_tgt_baseDart, bassSerreGTree_src_baseDart, smul_inv_smul]
    Nontrivial B ∧ Nontrivial (HNNExtension B ⊤ ⊤ φ) ∧
      T.translationLength HNNExtension.t = 1 ∧ ¬ T.IsEllipticSubgroup ⊤ ∧
      Nontrivial ↥(MulAction.stabilizer (HNNExtension B ⊤ ⊤ φ) e₀) ∧
      MulAction.stabilizer (HNNExtension B ⊤ ⊤ φ) e₀ ≠ ⊥ ∧
      Nontrivial ↥(T.loopSourceSubgroup e₀) ∧
      T.hnnExtensionEquiv e₀ ht HNNExtension.t = HNNExtension.t := by
  intro B φ T e₀ ht
  let g₀ : B := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₀ : g₀ ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.toAdd.congr_arg h : (1 : ZMod 2) = 0)
  have hv_mem : HNNExtension.of (φ := φ) g₀ ∈
      MulAction.stabilizer (HNNExtension B ⊤ ⊤ φ) (T.src e₀) := by
    rw [bassSerreGTree_src_baseDart, stabilizer_bassSerreBaseVertex]; exact ⟨g₀, rfl⟩
  have hd_mem : HNNExtension.of (φ := φ) g₀ ∈
      MulAction.stabilizer (HNNExtension B ⊤ ⊤ φ) e₀ := by
    rw [stabilizer_bassSerreBaseDart]; exact ⟨⟨g₀, Subgroup.mem_top g₀⟩, rfl⟩
  have hd_ne : (⟨HNNExtension.of (φ := φ) g₀, hd_mem⟩ :
      ↥(MulAction.stabilizer (HNNExtension B ⊤ ⊤ φ) e₀)) ≠ 1 := fun h ↦
    hg₀ (HNNExtension.of_injective (φ := φ)
      ((congrArg Subtype.val h).trans (map_one (HNNExtension.of (φ := φ))).symm))
  let sElem : ↥(T.loopSourceSubgroup e₀) :=
    ⟨⟨HNNExtension.of (φ := φ) g₀, hv_mem⟩, (T.mem_loopSourceSubgroup_iff e₀ _).mpr hd_mem⟩
  have hs_ne : sElem ≠ 1 := fun h ↦ hg₀ (HNNExtension.of_injective (φ := φ)
    ((congrArg Subtype.val (congrArg Subtype.val h)).trans (map_one _).symm))
  refine ⟨⟨⟨g₀, 1, hg₀⟩⟩, inferInstance, translationLength_t φ,
    not_isEllipticSubgroup_top_bassSerreGTree φ, ⟨⟨_, 1, hd_ne⟩⟩,
    fun hbot ↦ hd_ne (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hd_mem))),
    ⟨⟨sElem, 1, hs_ne⟩⟩, T.hnnExtensionEquiv_t e₀ ht⟩

/-- `[Nontrivial]` loop-action separation witness on `Multiplicative (ZMod 2)` with
`φ = MulEquiv.refl ⊥`: both the base group and the HNN extension are nontrivial, `HNNExtension.t`
has translation length `1`, no vertex is globally fixed, the base vertex stabilizer is nontrivial
(`≠ ⊥`), and every dart stabilizer is trivial (`= ⊥`). -/
theorem bassSerreGTree_zmod_two_bot :
    let B := Multiplicative (ZMod 2)
    let φ : (⊥ : Subgroup B) ≃* (⊥ : Subgroup B) := MulEquiv.refl (⊥ : Subgroup B)
    Nontrivial B ∧ Nontrivial (HNNExtension B ⊥ ⊥ φ) ∧
      (bassSerreGTree φ).translationLength HNNExtension.t = 1 ∧
      ¬ (bassSerreGTree φ).IsEllipticSubgroup ⊤ ∧
      MulAction.stabilizer (HNNExtension B ⊥ ⊥ φ) (bassSerreBaseVertex φ) ≠ ⊥ ∧
      ∀ d : (bassSerreGTree φ).E, MulAction.stabilizer (HNNExtension B ⊥ ⊥ φ) d = ⊥ := by
  intro B φ
  let g₀ : B := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₀ : g₀ ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.toAdd.congr_arg h : (1 : ZMod 2) = 0)
  have hV : MulAction.stabilizer (HNNExtension B ⊥ ⊥ φ) (bassSerreBaseVertex φ) ≠ ⊥ := fun hbot ↦ by
    have hmem : HNNExtension.of (φ := φ) g₀ ∈
        MulAction.stabilizer (HNNExtension B ⊥ ⊥ φ) (bassSerreBaseVertex φ) := by
      rw [stabilizer_bassSerreBaseVertex]; exact ⟨g₀, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hg₀ (HNNExtension.of_injective (φ := φ)
      (hmem.trans (map_one (HNNExtension.of (φ := φ))).symm))
  exact ⟨⟨⟨g₀, 1, hg₀⟩⟩, inferInstance, translationLength_t φ,
    not_isEllipticSubgroup_top_bassSerreGTree φ, hV,
    (forall_stabilizer_dart_eq_bot_iff φ).mpr rfl⟩

end Witnesses
end HNNExtension

end
