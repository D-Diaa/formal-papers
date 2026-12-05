module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import Mathlib.Order.Sum.Order
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Dominated Vertices, Simplicial Joins, and Ordinal-Sum Order Complexes

Combinatorial and geometric homotopy theory of dominated vertices and simplicial joins on
`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`:

1. **Dominated vertices and strong collapse steps**: an active vertex `v` is dominated by a
   distinct active vertex `w` (`PaperLib.PreAbstractSimplicialComplex.IsDominatedVertexBy`) when
   every face containing `v` is contained in a face containing `w` (equivalently, adjoining `w` to
   any face containing `v` stays in the complex, and on finite complexes every maximal face
   containing `v` also contains `w`). Deleting a dominated vertex preserves strong homotopy type and
   strong collapsibility.
2. **Simplicial joins, contiguity, and strong collapsibility**: functorial join maps
   (`SimplicialMap.joinMap`, `SimplicialMap.joinSwap`), contiguity and strong homotopy invariance
   of joins, preservation of dominated vertices under joins, cone structure of joins with a
   single-vertex complex, and strong collapsibility of joins when either factor is strongly
   collapsible.
3. **Contractibility of realized finite joins**: if either factor of `K.join L` on finite vertex
   types has contractible weak realization, then `Realization (K.join L)` is contractible.
4. **Order complexes of lexicographic / ordinal sums**: for preorders `P` and `Q`, the order
   complex of `P ⊕ₗ Q` corresponds under `ofLex` to `(orderComplex P).join (orderComplex Q)`,
   giving strong homotopy equivalence and a canonical realization homeomorphism.

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.IsDominatedVertexBy`,
  `isDominatedVertexBy_iff_insert_mem`, `isDominatedVertexBy_iff_forall_maximal`,
  `SimplicialMap.dominatorRetraction`,
  `IsDominatedVertexBy.isStrongHomotopyEquiv_inclusion_deletion`,
  `IsDominatedVertexBy.sameStrongHomotopyType_deletion`,
  `IsDominatedVertexBy.isStronglyCollapsible_iff_deletion`.
- `PaperLib.PreAbstractSimplicialComplex.SimplicialMap.joinMap`, `SimplicialMap.joinSwap`,
  `AreContiguous.joinMap`, `SameContiguityClass.joinMap`, `IsStrongHomotopyEquiv.joinMap`,
  `SameStrongHomotopyType.join`, `IsDominatedVertexBy.join_left`,
  `IsDominatedVertexBy.join_right`, `isCone_join_ofVertex_left`, `isCone_join_ofVertex_right`,
  `IsStronglyCollapsible.join_left`, `IsStronglyCollapsible.join_right`.
- `PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_join_left`,
  `contractibleSpace_realization_join_right`, `joinSwapSimplicialMap`,
  `joinSwapRealizationHomeomorph`.
- `PaperLib.AbstractSimplicialComplex.orderComplexLexToJoin`, `orderComplexJoinToLex`,
  `sameStrongHomotopyType_orderComplex_lex`, `orderComplexLexRealizationHomeomorph`.
-/

public section
open Finset Function Sum

namespace PaperLib

/-! ### 1. Dominated vertices and strong collapse steps -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section DominatedVertex
variable {α : Type*} {K : PreAbstractSimplicialComplex α} {v w : α}

/-- An active vertex `v` of `K` is **dominated** by a distinct active vertex `w` when every face of
`K` containing `v` is contained in a face of `K` that also contains `w`. -/
def IsDominatedVertexBy (K : PreAbstractSimplicialComplex α) (v w : α) : Prop :=
  v ∈ K.vertices ∧ w ∈ K.vertices ∧ v ≠ w ∧
    ∀ ⦃σ : Finset α⦄, σ ∈ K → v ∈ σ → ∃ τ ∈ K, σ ⊆ τ ∧ w ∈ τ

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.IsDominatedVertexBy`. -/
theorem isDominatedVertexBy_def (K : PreAbstractSimplicialComplex α) (v w : α) :
    IsDominatedVertexBy K v w ↔ v ∈ K.vertices ∧ w ∈ K.vertices ∧ v ≠ w ∧
      ∀ ⦃σ : Finset α⦄, σ ∈ K → v ∈ σ → ∃ τ ∈ K, σ ⊆ τ ∧ w ∈ τ := Iff.rfl

/-- If `v` is dominated by `w` in `K`, then `v` is an active vertex of `K`. -/
theorem IsDominatedVertexBy.left_mem_vertices (h : IsDominatedVertexBy K v w) :
    v ∈ K.vertices := h.1

/-- If `v` is dominated by `w` in `K`, then `w` is an active vertex of `K`. -/
theorem IsDominatedVertexBy.right_mem_vertices (h : IsDominatedVertexBy K v w) :
    w ∈ K.vertices := h.2.1

/-- A dominated vertex is distinct from its dominator. -/
theorem IsDominatedVertexBy.ne (h : IsDominatedVertexBy K v w) : v ≠ w := h.2.2.1

/-- No vertex dominates itself. -/
@[simp] theorem not_isDominatedVertexBy_self (K : PreAbstractSimplicialComplex α) (v : α) :
    ¬ IsDominatedVertexBy K v v := fun h ↦ h.ne rfl

/-- Characterization of `IsDominatedVertexBy` via adjoining `w` to every face containing `v`. -/
@[simp, grind =] theorem isDominatedVertexBy_iff_insert_mem [DecidableEq α] :
    IsDominatedVertexBy K v w ↔ v ∈ K.vertices ∧ w ∈ K.vertices ∧ v ≠ w ∧
      ∀ ⦃σ : Finset α⦄, σ ∈ K → v ∈ σ → insert w σ ∈ K := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h σ hσ hvσ ↦ ?_, fun h σ hσ hvσ ↦
      ⟨insert w σ, h hσ hvσ, Finset.subset_insert w σ, Finset.mem_insert_self w σ⟩⟩
  obtain ⟨τ, hτ, hστ, hwτ⟩ := h hσ hvσ
  exact (K.isRelLowerSet_faces hτ).2 (Finset.insert_subset hwτ hστ) (Finset.insert_nonempty w σ)

/-- Adjoining a dominator `w` to any face containing `v` yields a face of `K`. -/
theorem IsDominatedVertexBy.insert_mem [DecidableEq α] (h : IsDominatedVertexBy K v w)
    {σ : Finset α} (hσ : σ ∈ K) (hvσ : v ∈ σ) : insert w σ ∈ K :=
  (isDominatedVertexBy_iff_insert_mem.mp h).2.2.2 hσ hvσ

/-- On a finite complex `K`, `v` is dominated by `w` if and only if `v` and `w` are distinct active
vertices and every maximal face of `K` containing `v` also contains `w`. -/
theorem isDominatedVertexBy_iff_forall_maximal (hfin : K.IsFinite) :
    IsDominatedVertexBy K v w ↔ v ∈ K.vertices ∧ w ∈ K.vertices ∧ v ≠ w ∧
      ∀ ⦃μ : Finset α⦄, Maximal (· ∈ K) μ → v ∈ μ → w ∈ μ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h μ hμ hvμ ↦ ?_, fun h σ hσ hvσ ↦ ?_⟩
  · obtain ⟨τ, hτ, hμτ, hwτ⟩ := h hμ.prop hvμ
    exact hμ.eq_of_ge hτ hμτ ▸ hwτ
  · obtain ⟨μ, hσμ, hμ⟩ := (isFinite_iff_faces_finite.mp hfin).exists_le_maximal hσ
    exact ⟨μ, hμ.prop, hσμ, h hμ (hσμ hvσ)⟩

section DeletionEquiv
variable [DecidableEq α]

/-- The dominator retraction `K → deletion K {v}` sending `v` to its dominator `w` and fixing all
other vertices. -/
@[expose] def SimplicialMap.dominatorRetraction (h : IsDominatedVertexBy K v w) :
    _root_.PreAbstractSimplicialComplex.SimplicialMap K (deletion K {v}) where
  toFun x := if x = v then w else x
  map_face' σ hσ := by
    refine mem_deletion.mpr ⟨?_, ?_⟩
    · by_cases hvσ : v ∈ σ
      · refine (K.isRelLowerSet_faces (h.insert_mem hσ hvσ)).2 (fun y hy ↦ ?_)
          ((K.isRelLowerSet_faces hσ).1.image _)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxv : x = v <;> simp [hxv, Finset.mem_insert_of_mem hx]
      · have him : (σ.image fun x ↦ if x = v then w else x) = σ :=
          (Finset.image_congr fun x hx ↦ by
            have hxv : x ≠ v := fun hxv ↦ hvσ (hxv ▸ hx); simp [hxv]).trans Finset.image_id'
        rwa [him]
    · rw [Finset.singleton_subset_iff]; intro hv_im
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv_im
      by_cases hxv : x = v <;> simp [hxv, h.ne.symm] at hx

/-- Definitional unfolding of `SimplicialMap.dominatorRetraction` on vertices. -/
theorem SimplicialMap.dominatorRetraction_def (h : IsDominatedVertexBy K v w) (x : α) :
    SimplicialMap.dominatorRetraction h x = if x = v then w else x := rfl

@[simp, grind =] theorem SimplicialMap.dominatorRetraction_apply_self
    (h : IsDominatedVertexBy K v w) :
    SimplicialMap.dominatorRetraction h v = w := by simp [dominatorRetraction_def]

@[simp, grind =] theorem SimplicialMap.dominatorRetraction_apply_of_ne
    (h : IsDominatedVertexBy K v w) {x : α} (hx : x ≠ v) :
    SimplicialMap.dominatorRetraction h x = x := by
  simp [dominatorRetraction_def, hx]

/-- Retracting onto `deletion K {v}` after including `deletion K {v} ≤ K` agrees with the identity
on active vertices of `deletion K {v}`, hence is contiguous to `SimplicialMap.id`. -/
theorem IsDominatedVertexBy.areContiguous_dominatorRetraction_comp_inclusion
    (h : IsDominatedVertexBy K v w) :
    AreContiguous
      ((SimplicialMap.dominatorRetraction h).comp
        (_root_.PreAbstractSimplicialComplex.SimplicialMap.inclusion deletion_le))
      (_root_.PreAbstractSimplicialComplex.SimplicialMap.id (deletion K {v})) :=
  AreContiguous.of_eqOn fun x hx ↦ by
    have hxv : x ≠ v := fun hEq ↦
      (mem_deletion.mp (mem_vertices.mp (hEq ▸ hx))).2 Finset.Subset.rfl
    simp [hxv]

/-- Including `deletion K {v} ≤ K` after retracting `v` to `w` is contiguous to
`SimplicialMap.id K`. -/
theorem IsDominatedVertexBy.areContiguous_inclusion_comp_dominatorRetraction
    (h : IsDominatedVertexBy K v w) :
    AreContiguous
      ((_root_.PreAbstractSimplicialComplex.SimplicialMap.inclusion deletion_le).comp
        (SimplicialMap.dominatorRetraction h))
      (_root_.PreAbstractSimplicialComplex.SimplicialMap.id K) := by
  intro σ hσ; by_cases hvσ : v ∈ σ
  · refine (K.isRelLowerSet_faces (h.insert_mem hσ hvσ)).2 (Finset.union_subset ?_ (by simp))
      (((K.isRelLowerSet_faces hσ).1.image _).mono Finset.subset_union_left)
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxv : x = v <;> simp [hxv, Finset.mem_insert_of_mem hx]
  · have him :
        σ.image ((_root_.PreAbstractSimplicialComplex.SimplicialMap.inclusion deletion_le).comp
          (SimplicialMap.dominatorRetraction h)) = σ :=
      (Finset.image_congr fun x hx ↦ by
        have hxv : x ≠ v := fun hxv ↦ hvσ (hxv ▸ hx); simp [hxv]).trans Finset.image_id'
    rw [him]; simpa using hσ

/-- `SimplicialMap.inclusion deletion_le` is a strong homotopy equivalence when `v` is dominated by
`w` in `K`. -/
theorem IsDominatedVertexBy.isStrongHomotopyEquiv_inclusion_deletion
    (h : IsDominatedVertexBy K v w) :
    IsStrongHomotopyEquiv
      (_root_.PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (K := deletion K {v}) deletion_le) :=
  ⟨SimplicialMap.dominatorRetraction h,
    .of_areContiguous h.areContiguous_dominatorRetraction_comp_inclusion,
    .of_areContiguous h.areContiguous_inclusion_comp_dominatorRetraction⟩

/-- Deleting a dominated vertex preserves strong homotopy type. -/
theorem IsDominatedVertexBy.sameStrongHomotopyType_deletion (h : IsDominatedVertexBy K v w) :
    SameStrongHomotopyType K (deletion K {v}) :=
  SameStrongHomotopyType.symm ⟨_, h.isStrongHomotopyEquiv_inclusion_deletion⟩

/-- Deleting a dominated vertex preserves and reflects strong collapsibility. -/
theorem IsDominatedVertexBy.isStronglyCollapsible_iff_deletion (h : IsDominatedVertexBy K v w) :
    K.IsStronglyCollapsible ↔ (deletion K {v}).IsStronglyCollapsible :=
  ⟨fun hK ↦ hK.of_sameStrongHomotopyType h.sameStrongHomotopyType_deletion,
   fun hD ↦ hD.of_sameStrongHomotopyType h.sameStrongHomotopyType_deletion.symm⟩

end DeletionEquiv
end DominatedVertex

/-! ### 2. Simplicial joins, contiguity, and strong collapsibility -/

section SimplicialJoin
variable {α β γ δ α' β' : Type*}
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {P : PreAbstractSimplicialComplex γ} {Q : PreAbstractSimplicialComplex δ}

/-- A left-summand vertex `Sum.inl a` is an active vertex of `K.join L` iff `a` is an active
vertex of `K`. -/
theorem inl_mem_vertices_join_iff {a : α} :
    Sum.inl a ∈ (K.join L).vertices ↔ a ∈ K.vertices := by
  rw [mem_vertices, mem_vertices, show ({Sum.inl a} : Finset (α ⊕ β)) =
    ({a} : Finset α).disjSum (∅ : Finset β) by ext (x | x) <;> simp, disjSum_mem_join_iff]
  simp [Finset.singleton_ne_empty]

/-- A right-summand vertex `Sum.inr b` is an active vertex of `K.join L` iff `b` is an active
vertex of `L`. -/
theorem inr_mem_vertices_join_iff {b : β} :
    Sum.inr b ∈ (K.join L).vertices ↔ b ∈ L.vertices := by
  rw [mem_vertices, mem_vertices, show ({Sum.inr b} : Finset (α ⊕ β)) =
    (∅ : Finset α).disjSum ({b} : Finset β) by ext (x | x) <;> simp, disjSum_mem_join_iff]
  simp [Finset.singleton_ne_empty]

namespace SimplicialMap

open _root_.PreAbstractSimplicialComplex.SimplicialMap (map_le_iff)

/-- Functorial simplicial map on joins induced by `f : SimplicialMap K P` and
`g : SimplicialMap L Q`, acting on vertices via `Sum.map f g`. -/
@[expose] def joinMap [DecidableEq γ] [DecidableEq δ]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P)
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q) :
    _root_.PreAbstractSimplicialComplex.SimplicialMap (K.join L) (P.join Q) where
  toFun := Sum.map f g
  map_face' := (map_le_iff (Sum.map f g)).mp (by rw [map_join]; exact join_mono f.map_le g.map_le)

/-- Definitional unfolding of `SimplicialMap.joinMap` on vertices. -/
theorem joinMap_def [DecidableEq γ] [DecidableEq δ]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P)
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q) (x : α ⊕ β) :
    joinMap f g x = Sum.map f g x := rfl

@[simp, grind =] theorem coe_joinMap [DecidableEq γ] [DecidableEq δ]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P)
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q) :
    ⇑(joinMap f g) = Sum.map f g := rfl

@[simp, grind =] theorem joinMap_apply_inl [DecidableEq γ] [DecidableEq δ]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P)
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q) (a : α) :
    joinMap f g (.inl a) = .inl (f a) := rfl

@[simp, grind =] theorem joinMap_apply_inr [DecidableEq γ] [DecidableEq δ]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P)
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q) (b : β) :
    joinMap f g (.inr b) = .inr (g b) := rfl

@[simp, grind =] theorem joinMap_id [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    joinMap (_root_.PreAbstractSimplicialComplex.SimplicialMap.id K)
      (_root_.PreAbstractSimplicialComplex.SimplicialMap.id L) =
      _root_.PreAbstractSimplicialComplex.SimplicialMap.id (K.join L) :=
  DFunLike.ext _ _ fun x ↦ by cases x <;> simp

@[simp, grind =] theorem joinMap_comp [DecidableEq γ] [DecidableEq δ]
    [DecidableEq α'] [DecidableEq β']
    {P' : PreAbstractSimplicialComplex α'} {Q' : PreAbstractSimplicialComplex β'}
    (f₂ : _root_.PreAbstractSimplicialComplex.SimplicialMap P P')
    (g₂ : _root_.PreAbstractSimplicialComplex.SimplicialMap Q Q')
    (f₁ : _root_.PreAbstractSimplicialComplex.SimplicialMap K P)
    (g₁ : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q) :
    (joinMap f₂ g₂).comp (joinMap f₁ g₁) = joinMap (f₂.comp f₁) (g₂.comp g₁) :=
  DFunLike.ext _ _ fun x ↦ by cases x <;> simp

/-- The symmetry simplicial map `K.join L → L.join K` exchanging the two summands via `Sum.swap`. -/
@[expose] def joinSwap [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    _root_.PreAbstractSimplicialComplex.SimplicialMap (K.join L) (L.join K) where
  toFun := Sum.swap
  map_face' := (map_le_iff Sum.swap).mp (by rw [map_join_swap])

/-- Definitional unfolding of `SimplicialMap.joinSwap` on vertices. -/
theorem joinSwap_def [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (x : α ⊕ β) :
    joinSwap K L x = x.swap := rfl

@[simp, grind =] theorem coe_joinSwap [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    ⇑(joinSwap K L) = Sum.swap := rfl

@[simp, grind =] theorem joinSwap_apply_inl [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (a : α) :
    joinSwap K L (.inl a) = .inr a := rfl

@[simp, grind =] theorem joinSwap_apply_inr [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (b : β) :
    joinSwap K L (.inr b) = .inl b := rfl

@[simp, grind =] theorem joinSwap_comp_joinSwap [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    (joinSwap L K).comp (joinSwap K L) =
      _root_.PreAbstractSimplicialComplex.SimplicialMap.id (K.join L) :=
  DFunLike.ext _ _ fun x ↦ by cases x <;> simp

end SimplicialMap

/-- `SimplicialMap.joinMap` preserves contiguity in both arguments. -/
theorem AreContiguous.joinMap [DecidableEq γ] [DecidableEq δ]
    {f₁ f₂ : _root_.PreAbstractSimplicialComplex.SimplicialMap K P}
    {g₁ g₂ : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q}
    (hf : AreContiguous f₁ f₂) (hg : AreContiguous g₁ g₂) :
    AreContiguous (SimplicialMap.joinMap f₁ g₁) (SimplicialMap.joinMap f₂ g₂) := by
  intro σ hσ; obtain ⟨hne, hK, hL⟩ := mem_join_iff.mp hσ
  refine mem_join_iff.mpr ⟨(hne.image _).mono Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.toLeft_union, SimplicialMap.coe_joinMap, SimplicialMap.coe_joinMap,
      Finset.toLeft_image_sumMap, Finset.toLeft_image_sumMap]
    exact hK.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (hf h))
  · rw [Finset.toRight_union, SimplicialMap.coe_joinMap, SimplicialMap.coe_joinMap,
      Finset.toRight_image_sumMap, Finset.toRight_image_sumMap]
    exact hL.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (hg h))

/-- `SimplicialMap.joinMap` preserves contiguity classes in both arguments. -/
theorem SameContiguityClass.joinMap [DecidableEq γ] [DecidableEq δ]
    {f₁ f₂ : _root_.PreAbstractSimplicialComplex.SimplicialMap K P}
    {g₁ g₂ : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q}
    (hf : SameContiguityClass f₁ f₂) (hg : SameContiguityClass g₁ g₂) :
    SameContiguityClass (SimplicialMap.joinMap f₁ g₁) (SimplicialMap.joinMap f₂ g₂) :=
  (Relation.ReflTransGen.lift
    (fun f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P ↦ SimplicialMap.joinMap f g₁)
    (fun _ _ hab ↦ AreContiguous.joinMap hab (.refl g₁)) _ _ hf).trans
    (Relation.ReflTransGen.lift
      (fun g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q ↦ SimplicialMap.joinMap f₂ g)
      (fun _ _ hab ↦ AreContiguous.joinMap (AreContiguous.refl f₂) hab) _ _ hg)

/-- `SimplicialMap.joinMap` preserves strong homotopy equivalences. -/
theorem IsStrongHomotopyEquiv.joinMap [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ]
    {f : _root_.PreAbstractSimplicialComplex.SimplicialMap K P}
    {g : _root_.PreAbstractSimplicialComplex.SimplicialMap L Q}
    (hf : IsStrongHomotopyEquiv f) (hg : IsStrongHomotopyEquiv g) :
    IsStrongHomotopyEquiv (SimplicialMap.joinMap f g) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf; obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨SimplicialMap.joinMap f' g', ?_, ?_⟩ <;>
    rw [SimplicialMap.joinMap_comp, ← SimplicialMap.joinMap_id]
  · exact SameContiguityClass.joinMap hf₁ hg₁
  · exact SameContiguityClass.joinMap hf₂ hg₂

/-- `SimplicialMap.joinSwap` is a strong homotopy equivalence. -/
theorem isStrongHomotopyEquiv_joinSwap [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    IsStrongHomotopyEquiv (SimplicialMap.joinSwap K L) :=
  ⟨SimplicialMap.joinSwap L K, by simp [SameContiguityClass.refl],
    by simp [SameContiguityClass.refl]⟩

/-- Simplicial join preserves strong homotopy type in both arguments. -/
theorem SameStrongHomotopyType.join [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ]
    (hK : SameStrongHomotopyType K P) (hL : SameStrongHomotopyType L Q) :
    SameStrongHomotopyType (K.join L) (P.join Q) := by
  obtain ⟨f, hf⟩ := hK; obtain ⟨g, hg⟩ := hL
  exact ⟨SimplicialMap.joinMap f g, IsStrongHomotopyEquiv.joinMap hf hg⟩

/-- Simplicial join is commutative up to strong homotopy equivalence. -/
theorem sameStrongHomotopyType_join_comm [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    SameStrongHomotopyType (K.join L) (L.join K) :=
  ⟨SimplicialMap.joinSwap K L, isStrongHomotopyEquiv_joinSwap K L⟩

/-- Dominated vertices in the left factor remain dominated in the join, for any right factor `L`
(including `L = ⊥`). -/
theorem IsDominatedVertexBy.join_left (L : PreAbstractSimplicialComplex β) {v w : α}
    (h : IsDominatedVertexBy K v w) : IsDominatedVertexBy (K.join L) (.inl v) (.inl w) := by
  refine ⟨inl_mem_vertices_join_iff.mpr h.1, inl_mem_vertices_join_iff.mpr h.2.1,
    Sum.inl_injective.ne h.ne, fun σ hσ hvσ ↦ ?_⟩
  obtain ⟨_, hK, hL⟩ := mem_join_iff.mp hσ
  have hv_left : v ∈ σ.toLeft := Finset.mem_toLeft.mpr hvσ
  obtain ⟨τ₀, hτ₀, hsub₀, hwτ₀⟩ :=
    h.2.2.2 (hK.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v, hv_left⟩)) hv_left
  exact ⟨τ₀.disjSum σ.toRight, disjSum_mem_join_iff.mpr ⟨Or.inl ⟨w, hwτ₀⟩, Or.inr hτ₀, hL⟩,
    Finset.subset_disjSum.mpr ⟨hsub₀, Subset.rfl⟩, Finset.inl_mem_disjSum.mpr hwτ₀⟩

/-- Dominated vertices in the right factor remain dominated in the join, for any left factor `K`
(including `K = ⊥`). -/
theorem IsDominatedVertexBy.join_right (K : PreAbstractSimplicialComplex α) {v w : β}
    (h : IsDominatedVertexBy L v w) : IsDominatedVertexBy (K.join L) (.inr v) (.inr w) := by
  refine ⟨inr_mem_vertices_join_iff.mpr h.1, inr_mem_vertices_join_iff.mpr h.2.1,
    Sum.inr_injective.ne h.ne, fun σ hσ hvσ ↦ ?_⟩
  obtain ⟨_, hK, hL⟩ := mem_join_iff.mp hσ
  have hv_right : v ∈ σ.toRight := Finset.mem_toRight.mpr hvσ
  obtain ⟨τ₀, hτ₀, hsub₀, hwτ₀⟩ :=
    h.2.2.2 (hL.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v, hv_right⟩)) hv_right
  exact ⟨σ.toLeft.disjSum τ₀, disjSum_mem_join_iff.mpr ⟨Or.inr ⟨w, hwτ₀⟩, hK, Or.inr hτ₀⟩,
    Finset.subset_disjSum.mpr ⟨Subset.rfl, hsub₀⟩, Finset.inr_mem_disjSum.mpr hwτ₀⟩

/-- Joining a single-vertex complex `ofVertex v` on the left with any `L` yields a cone with apex
`Sum.inl v`. -/
theorem isCone_join_ofVertex_left [DecidableEq α] [DecidableEq β] (v : α)
    (L : PreAbstractSimplicialComplex β) : ((ofVertex v).join L).IsCone (.inl v) where
  apex_mem := by
    simpa [mem_vertices] using
      (inl_mem_vertices_join_iff (K := ofVertex v) (L := L) (a := v)).mpr (by simp)
  insert_mem σ hσ := by
    obtain ⟨_, hK, hL⟩ := mem_join_iff.mp hσ
    refine mem_join_iff.mpr ⟨Finset.insert_nonempty _ _, Or.inr ?_, ?_⟩
    · rw [Finset.toLeft_insert_inl, mem_ofVertex_iff]; rcases hK with h0 | hmem <;> simp_all
    · rwa [Finset.toRight_insert_inl]

/-- Joining any `K` with a single-vertex complex `ofVertex w` on the right yields a cone with apex
`Sum.inr w`. -/
theorem isCone_join_ofVertex_right [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (w : β) : (K.join (ofVertex w)).IsCone (.inr w) where
  apex_mem := by
    simpa [mem_vertices] using
      (inr_mem_vertices_join_iff (K := K) (L := ofVertex w) (b := w)).mpr (by simp)
  insert_mem σ hσ := by
    obtain ⟨_, hK, hL⟩ := mem_join_iff.mp hσ
    refine mem_join_iff.mpr ⟨Finset.insert_nonempty _ _, ?_, Or.inr ?_⟩
    · rwa [Finset.toLeft_insert_inr]
    · rw [Finset.toRight_insert_inr, mem_ofVertex_iff]; rcases hL with h0 | hmem <;> simp_all

/-- If `K` is strongly collapsible, then `K.join L` is strongly collapsible for every `L`
(including `L = ⊥` or `L` discrete). -/
theorem IsStronglyCollapsible.join_left {K : PreAbstractSimplicialComplex α}
    [DecidableEq α] [DecidableEq β] (hK : K.IsStronglyCollapsible)
    (L : PreAbstractSimplicialComplex β) : (K.join L).IsStronglyCollapsible :=
  (isCone_join_ofVertex_left () L).isStronglyCollapsible.of_sameStrongHomotopyType
    ((SameStrongHomotopyType.join
      (isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex.mp hK)
      (sameStrongHomotopyType_refl L)).symm)

/-- If `L` is strongly collapsible, then `K.join L` is strongly collapsible for every `K`
(including `K = ⊥` or `K` discrete). -/
theorem IsStronglyCollapsible.join_right (K : PreAbstractSimplicialComplex α)
    {L : PreAbstractSimplicialComplex β} [DecidableEq α] [DecidableEq β]
    (hL : L.IsStronglyCollapsible) : (K.join L).IsStronglyCollapsible :=
  (isCone_join_ofVertex_right K ()).isStronglyCollapsible.of_sameStrongHomotopyType
    ((SameStrongHomotopyType.join
      (sameStrongHomotopyType_refl K)
      (isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex.mp hL)).symm)

end SimplicialJoin
end PreAbstractSimplicialComplex

/-! ### 3. Contractibility of geometric realizations of finite joins -/

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section JoinRealizationContractible

open scoped Topology
open Filter

variable {α β : Type*}

private noncomputable def joinLeftWeight [Fintype α] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (z : Realization (K.join L)) : ℝ := ∑ a : α, z.1 (.inl a)

private theorem continuous_joinLeftWeight [Fintype α] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) : Continuous (joinLeftWeight K L) :=
  continuous_finsetSum _ fun a _ ↦
    ((continuous_apply (.inl a)).comp (continuous_realization_coe (K.join L))).congr fun _ ↦ rfl

private theorem joinLeftWeight_nonneg [Fintype α] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (z : Realization (K.join L)) : 0 ≤ joinLeftWeight K L z :=
  Finset.sum_nonneg fun a _ ↦ Realization.nonneg (K.join L) z (.inl a)

private theorem coord_inl_le_joinLeftWeight [Fintype α] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (z : Realization (K.join L)) (a : α) :
    z.1 (.inl a) ≤ joinLeftWeight K L z :=
  Finset.single_le_sum (fun a' _ ↦ Realization.nonneg (K.join L) z (.inl a')) (Finset.mem_univ a)

private theorem joinLeftWeight_add_sum_inr [Fintype α] [Fintype β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (z : Realization (K.join L)) : joinLeftWeight K L z + ∑ b : β, z.1 (.inr b) = 1 := by
  have hsum := Realization.sum_eq_one (K.join L) z
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type] at hsum

private theorem sum_realization_fintype [Fintype α] (K : AbstractSimplicialComplex α)
    (x : Realization K) : ∑ a : α, x.1 a = 1 := by
  have hs := Realization.sum_eq_one K x; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs

private theorem sumElim_mem_join_realization [Fintype α] [Fintype β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {u : α → ℝ} {v : β → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ b, 0 ≤ v b)
    (hsum : (∑ a, u a) + (∑ b, v b) = 1)
    (hu_supp : (Finsupp.equivFunOnFinite.symm u).support = ∅ ∨
      (Finsupp.equivFunOnFinite.symm u).support ∈ K)
    (hv_supp : (Finsupp.equivFunOnFinite.symm v).support = ∅ ∨
      (Finsupp.equivFunOnFinite.symm v).support ∈ L) :
    Finsupp.equivFunOnFinite.symm (Sum.elim u v) ∈ (standardGeometricComplex (K.join L)).space := by
  refine TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨by rintro (a | b) <;> [exact hu_nn a; exact hv_nn b],
     by rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type], ?_⟩
  have hleft : (Finsupp.equivFunOnFinite.symm (Sum.elim u v)).support.toLeft =
      (Finsupp.equivFunOnFinite.symm u).support := by ext a; simp
  have hright : (Finsupp.equivFunOnFinite.symm (Sum.elim u v)).support.toRight =
      (Finsupp.equivFunOnFinite.symm v).support := by ext b; simp
  refine mem_join_iff.mpr ⟨?_, hleft ▸ hu_supp, hright ▸ hv_supp⟩
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall : ∀ x : α ⊕ β, Sum.elim u v x = 0 := fun x ↦ by
    by_contra hx; exact Finset.notMem_empty x (hemp ▸ Finsupp.mem_support_iff.mpr hx)
  have hu0 : ∑ a, u a = 0 := Finset.sum_eq_zero fun a _ ↦ hall (.inl a)
  have hv0 : ∑ b, v b = 0 := Finset.sum_eq_zero fun b _ ↦ hall (.inr b)
  linarith

private theorem support_smul_realization [Finite α] {K : AbstractSimplicialComplex α}
    (c : ℝ) (hc : 0 ≤ c) (x : Realization K) :
    (Finsupp.equivFunOnFinite.symm fun a ↦ c * x.1 a).support = ∅ ∨
      (Finsupp.equivFunOnFinite.symm fun a ↦ c * x.1 a).support ∈ K := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · exact Or.inl (by ext a; simp)
  · rw [show (Finsupp.equivFunOnFinite.symm fun a ↦ c * x.1 a).support = x.1.support by
      ext a; simp [Finsupp.mem_support_iff, hpos.ne']]
    exact Or.inr (support_mem K x)

private theorem support_smul_inr_join [Finite β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (c : ℝ) (hc : 0 ≤ c) (z : Realization (K.join L)) :
    (Finsupp.equivFunOnFinite.symm fun b ↦ c * z.1 (.inr b)).support = ∅ ∨
      (Finsupp.equivFunOnFinite.symm fun b ↦ c * z.1 (.inr b)).support ∈ L := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · exact Or.inl (by ext b; simp)
  · rw [show (Finsupp.equivFunOnFinite.symm fun b ↦ c * z.1 (.inr b)).support =
        z.1.support.toRight by ext b; simp [Finsupp.mem_support_iff, hpos.ne']]
    exact (mem_join_iff.mp (support_mem (K.join L) z)).2.2

private noncomputable def normalizedLeftCoord [Fintype α] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {z : Realization (K.join L)}
    (hpos : 0 < joinLeftWeight K L z) : Realization K :=
  ⟨Finsupp.equivFunOnFinite.symm fun a ↦ (joinLeftWeight K L z)⁻¹ * z.1 (.inl a), by
    refine TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨fun a ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (Realization.nonneg (K.join L) z (.inl a)),
       by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hpos.ne', ?_⟩
    rw [show (Finsupp.equivFunOnFinite.symm
        fun a ↦ (joinLeftWeight K L z)⁻¹ * z.1 (.inl a)).support =
        z.1.support.toLeft by ext a; simp [Finsupp.mem_support_iff, hpos.ne']]
    refine (mem_join_iff.mp (support_mem (K.join L) z)).2.1.resolve_left fun hemp ↦ ?_
    have hzero : joinLeftWeight K L z = 0 := Finset.sum_eq_zero fun a _ ↦ by
      by_contra hne
      exact Finset.notMem_empty a (hemp ▸ Finset.mem_toLeft.mpr (Finsupp.mem_support_iff.mpr hne))
    linarith⟩

@[simp] private theorem normalizedLeftCoord_apply [Fintype α] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {z : Realization (K.join L)}
    (hpos : 0 < joinLeftWeight K L z) (a : α) :
    (normalizedLeftCoord hpos).1 a = (joinLeftWeight K L z)⁻¹ * z.1 (.inl a) := rfl

private noncomputable def stageOneLeftVal [Fintype α]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) {x₀ : Realization K}
    (H : (ContinuousMap.id (Realization K)).Homotopy (ContinuousMap.const (Realization K) x₀))
    (p : unitInterval × Realization (K.join L)) (a : α) : ℝ :=
  if h : 0 < joinLeftWeight K L p.2 then
    joinLeftWeight K L p.2 * (H (p.1, normalizedLeftCoord h)).1 a else 0

private theorem stageOneLeftVal_pos [Fintype α]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) {x₀ : Realization K}
    (H : (ContinuousMap.id (Realization K)).Homotopy (ContinuousMap.const (Realization K) x₀))
    {p : unitInterval × Realization (K.join L)} (h : 0 < joinLeftWeight K L p.2) (a : α) :
    stageOneLeftVal K L H p a = joinLeftWeight K L p.2 * (H (p.1, normalizedLeftCoord h)).1 a := by
  simp [stageOneLeftVal, h]

private theorem stageOneLeftVal_neg [Fintype α]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) {x₀ : Realization K}
    (H : (ContinuousMap.id (Realization K)).Homotopy (ContinuousMap.const (Realization K) x₀))
    {p : unitInterval × Realization (K.join L)} (h : ¬ 0 < joinLeftWeight K L p.2) (a : α) :
    stageOneLeftVal K L H p a = 0 := by simp [stageOneLeftVal, h]

private theorem continuous_stageOneLeftVal [Fintype α] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) {x₀ : Realization K}
    (H : (ContinuousMap.id (Realization K)).Homotopy (ContinuousMap.const (Realization K) x₀))
    (a : α) :
    Continuous fun p : unitInterval × Realization (K.join L) ↦ stageOneLeftVal K L H p a := by
  let U : Set (unitInterval × Realization (K.join L)) := {p | 0 < joinLeftWeight K L p.2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((continuous_joinLeftWeight K L).comp continuous_snd)
  have hlam : Continuous (fun p : U ↦ joinLeftWeight K L p.1.2) :=
    (continuous_joinLeftWeight K L).comp (continuous_snd.comp continuous_subtype_val)
  have hnorm_cont : Continuous (fun p : U ↦ normalizedLeftCoord p.2) := by
    rw [(K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).continuous_iff]
    refine continuous_pi fun a' ↦ ?_
    have hza : Continuous (fun p : U ↦ p.1.2.1 (.inl a')) :=
      ((continuous_apply (.inl a')).comp (continuous_realization_coe (K.join L))).comp
        (continuous_snd.comp continuous_subtype_val)
    exact ((hlam.inv₀ fun p ↦ p.2.ne').mul hza).congr fun p ↦
      (normalizedLeftCoord_apply p.2 a').symm
  have hpos_cont : Continuous fun p : U ↦ stageOneLeftVal K L H p.1 a := by
    have hHa : Continuous (fun p : U ↦ (H (p.1.1, normalizedLeftCoord p.2)).1 a) :=
      ((continuous_apply a).comp (continuous_realization_coe K)).comp
        (H.continuous_toFun.comp ((continuous_fst.comp continuous_subtype_val).prodMk hnorm_cont))
    exact (hlam.mul hHa).congr fun p ↦ (stageOneLeftVal_pos K L H p.2 a).symm
  rw [continuous_iff_continuousAt]; intro p
  by_cases hp : 0 < joinLeftWeight K L p.2
  · exact (continuousOn_iff_continuous_domRestrict.mpr hpos_cont).continuousAt
      (hU_open.mem_nhds hp)
  · have hzero : joinLeftWeight K L p.2 = 0 :=
      le_antisymm (not_lt.mp hp) (joinLeftWeight_nonneg K L p.2)
    rw [ContinuousAt, stageOneLeftVal_neg K L H hp a]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (a := (0 : ℝ))
      (h := fun q : unitInterval × Realization (K.join L) ↦ joinLeftWeight K L q.2)
      (by simpa only [Function.comp_def, hzero] using
        ((continuous_joinLeftWeight K L).comp continuous_snd).tendsto p) (fun q ↦ ?_) (fun q ↦ ?_)
    · by_cases hq : 0 < joinLeftWeight K L q.2
      · rw [stageOneLeftVal_pos K L H hq a]; exact mul_nonneg hq.le (Realization.nonneg K _ a)
      · rw [stageOneLeftVal_neg K L H hq a]
    · by_cases hq : 0 < joinLeftWeight K L q.2
      · rw [stageOneLeftVal_pos K L H hq a]
        exact mul_le_of_le_one_right hq.le (Realization.le_one K _ a)
      · rw [stageOneLeftVal_neg K L H hq a]; exact joinLeftWeight_nonneg K L q.2

private noncomputable def joinMidMap [Fintype α] [Fintype β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (x₀ : Realization K) :
    C(Realization (K.join L), Realization (K.join L)) where
  toFun z := ⟨Finsupp.equivFunOnFinite.symm
      (Sum.elim (fun a ↦ joinLeftWeight K L z * x₀.1 a) (fun b ↦ 1 * z.1 (.inr b))),
    sumElim_mem_join_realization
      (fun a ↦ mul_nonneg (joinLeftWeight_nonneg K L z) (Realization.nonneg K x₀ a))
      (fun b ↦ mul_nonneg zero_le_one (Realization.nonneg (K.join L) z (.inr b)))
      (by simp only [← Finset.mul_sum, sum_realization_fintype K x₀, mul_one, one_mul];
          exact joinLeftWeight_add_sum_inr K L z)
      (support_smul_realization _ (joinLeftWeight_nonneg K L z) x₀)
      (support_smul_inr_join 1 zero_le_one z)⟩
  continuous_toFun := by
    rw [((K.join L).isClosedEmbedding_realization_coe
      (Set.toFinite (K.join L).faces)).continuous_iff]
    refine continuous_pi ?_; rintro (a | b)
    · exact ((continuous_joinLeftWeight K L).mul (continuous_const (y := x₀.1 a))).congr
        fun _ ↦ rfl
    · exact ((continuous_const (y := (1 : ℝ))).mul
        ((continuous_apply (.inr b)).comp (continuous_realization_coe (K.join L)))).congr
        fun _ ↦ rfl

private noncomputable def joinStageOneHomotopy [Fintype α] [Fintype β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) {x₀ : Realization K}
    (H : (ContinuousMap.id (Realization K)).Homotopy (ContinuousMap.const (Realization K) x₀)) :
    (ContinuousMap.id (Realization (K.join L))).Homotopy (joinMidMap K L x₀) where
  toFun p := ⟨Finsupp.equivFunOnFinite.symm
      (Sum.elim (stageOneLeftVal K L H p) (fun b ↦ 1 * p.2.1 (.inr b))),
    sumElim_mem_join_realization
      (fun a ↦ by
        by_cases h : 0 < joinLeftWeight K L p.2
        · rw [stageOneLeftVal_pos K L H h a]; exact mul_nonneg h.le (Realization.nonneg K _ a)
        · rw [stageOneLeftVal_neg K L H h a])
      (fun b ↦ mul_nonneg zero_le_one (Realization.nonneg (K.join L) p.2 (.inr b)))
      (by
        simp only [one_mul]
        by_cases h : 0 < joinLeftWeight K L p.2
        · simp only [stageOneLeftVal_pos K L H h, ← Finset.mul_sum, sum_realization_fintype K,
            mul_one]; exact joinLeftWeight_add_sum_inr K L p.2
        · simp only [stageOneLeftVal_neg K L H h, Finset.sum_const_zero, zero_add]
          have hzero := le_antisymm (not_lt.mp h) (joinLeftWeight_nonneg K L p.2)
          linarith [joinLeftWeight_add_sum_inr K L p.2])
      (by
        by_cases h : 0 < joinLeftWeight K L p.2
        · rw [show stageOneLeftVal K L H p =
              fun a ↦ joinLeftWeight K L p.2 * (H (p.1, normalizedLeftCoord h)).1 a from
              funext (stageOneLeftVal_pos K L H h)]
          exact support_smul_realization _ h.le (H (p.1, normalizedLeftCoord h))
        · exact Or.inl (by ext a; simp [stageOneLeftVal_neg K L H h a]))
      (support_smul_inr_join 1 zero_le_one p.2)⟩
  continuous_toFun := by
    rw [((K.join L).isClosedEmbedding_realization_coe
      (Set.toFinite (K.join L).faces)).continuous_iff]
    refine continuous_pi ?_; rintro (a | b)
    · exact (continuous_stageOneLeftVal K L H a).congr fun _ ↦ rfl
    · exact ((continuous_const (y := (1 : ℝ))).mul
        (((continuous_apply (.inr b)).comp
          (continuous_realization_coe (K.join L))).comp continuous_snd)).congr fun _ ↦ rfl
  map_zero_left z := Subtype.ext <| by
    ext (a | b)
    · change stageOneLeftVal K L H (0, z) a = z.1 (.inl a)
      by_cases h : 0 < joinLeftWeight K L z
      · rw [stageOneLeftVal_pos K L H h a, H.apply_zero, ContinuousMap.id_apply,
          normalizedLeftCoord_apply, mul_inv_cancel_left₀ h.ne']
      · rw [stageOneLeftVal_neg K L H h a]
        have hzero := le_antisymm (not_lt.mp h) (joinLeftWeight_nonneg K L z)
        exact (le_antisymm (hzero ▸ coord_inl_le_joinLeftWeight K L z a)
          (Realization.nonneg (K.join L) z (.inl a))).symm
    · simp
  map_one_left z := Subtype.ext <| by
    ext (a | b)
    · change stageOneLeftVal K L H (1, z) a = joinLeftWeight K L z * x₀.1 a
      by_cases h : 0 < joinLeftWeight K L z
      · rw [stageOneLeftVal_pos K L H h a, H.apply_one, ContinuousMap.const_apply]
      · rw [stageOneLeftVal_neg K L H h a]
        simp [le_antisymm (not_lt.mp h) (joinLeftWeight_nonneg K L z)]
    · rfl

private noncomputable def joinLeftInlPoint [Fintype α] [Fintype β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (x₀ : Realization K) :
    Realization (K.join L) :=
  ⟨Finsupp.equivFunOnFinite.symm (Sum.elim (fun a ↦ 1 * x₀.1 a) (fun _ ↦ 0)),
    sumElim_mem_join_realization
      (fun a ↦ mul_nonneg zero_le_one (Realization.nonneg K x₀ a)) (fun _ ↦ le_rfl)
      (by simp [sum_realization_fintype K x₀])
      (support_smul_realization 1 zero_le_one x₀) (Or.inl (by ext b; simp))⟩

private noncomputable def joinStageTwoHomotopy [Fintype α] [Fintype β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (x₀ : Realization K) :
    (joinMidMap K L x₀).Homotopy
      (ContinuousMap.const (Realization (K.join L)) (joinLeftInlPoint K L x₀)) where
  toFun p := ⟨Finsupp.equivFunOnFinite.symm
      (Sum.elim
        (fun a ↦ ((1 - (p.1 : ℝ)) * joinLeftWeight K L p.2 + (p.1 : ℝ)) * x₀.1 a)
        (fun b ↦ (1 - (p.1 : ℝ)) * p.2.1 (.inr b))), by
    have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
    have hcoeff_nn : 0 ≤ (1 - (p.1 : ℝ)) * joinLeftWeight K L p.2 + (p.1 : ℝ) :=
      add_nonneg (mul_nonneg ht1 (joinLeftWeight_nonneg K L p.2)) p.1.2.1
    exact sumElim_mem_join_realization
      (fun a ↦ mul_nonneg hcoeff_nn (Realization.nonneg K x₀ a))
      (fun b ↦ mul_nonneg ht1 (Realization.nonneg (K.join L) p.2 (.inr b)))
      (by simp only [← Finset.mul_sum, sum_realization_fintype K x₀, mul_one];
          nlinarith [joinLeftWeight_add_sum_inr K L p.2])
      (support_smul_realization _ hcoeff_nn x₀) (support_smul_inr_join _ ht1 p.2)⟩
  continuous_toFun := by
    rw [((K.join L).isClosedEmbedding_realization_coe
      (Set.toFinite (K.join L).faces)).continuous_iff]
    have ht : Continuous (fun p : unitInterval × Realization (K.join L) ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    refine continuous_pi ?_; rintro (a | b)
    · have hlam : Continuous (fun p : unitInterval × Realization (K.join L) ↦
          joinLeftWeight K L p.2) := (continuous_joinLeftWeight K L).comp continuous_snd
      exact (((((continuous_const (y := (1 : ℝ))).sub ht).mul hlam).add ht).mul
        (continuous_const (y := x₀.1 a))).congr fun _ ↦ rfl
    · have hzb : Continuous (fun p : unitInterval × Realization (K.join L) ↦ p.2.1 (.inr b)) :=
        ((continuous_apply (.inr b)).comp (continuous_realization_coe (K.join L))).comp
          continuous_snd
      exact (((continuous_const (y := (1 : ℝ))).sub ht).mul hzb).congr fun _ ↦ rfl
  map_zero_left _ := Subtype.ext <| by ext (a | b) <;> simp [joinMidMap]
  map_one_left _ := Subtype.ext <| by ext (a | b) <;> simp [joinLeftInlPoint]

/-- If `K` has contractible weak realization on a finite vertex type and `β` is finite, then the
weak realization of `K.join L` is contractible (even if `L` is discrete or empty). -/
theorem contractibleSpace_realization_join_left [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    [ContractibleSpace (Realization K)] : ContractibleSpace (Realization (K.join L)) := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic (Realization K)
  exact (contractible_iff_id_nullhomotopic (Realization (K.join L))).mpr
    ⟨joinLeftInlPoint K L x₀, ⟨(joinStageOneHomotopy K L H).trans (joinStageTwoHomotopy K L x₀)⟩⟩

/-- Simplicial symmetry map `(K.join L) → (L.join K)` on abstract simplicial complexes. -/
@[expose] def joinSwapSimplicialMap [DecidableEq α] [DecidableEq β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    _root_.PreAbstractSimplicialComplex.SimplicialMap
      (K.join L).toPreAbstractSimplicialComplex
      (L.join K).toPreAbstractSimplicialComplex where
  toFun := Sum.swap
  map_face' σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, ← mem_toPreAbstractSimplicialComplex,
      join_toPreAbstractSimplicialComplex] at hσ ⊢
    exact (PreAbstractSimplicialComplex.SimplicialMap.joinSwap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex).map_face hσ

/-- Definitional unfolding of `joinSwapSimplicialMap` on vertices. -/
theorem joinSwapSimplicialMap_def [DecidableEq α] [DecidableEq β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (x : α ⊕ β) :
    joinSwapSimplicialMap K L x = x.swap := rfl

@[simp, grind =] theorem joinSwapSimplicialMap_apply [DecidableEq α] [DecidableEq β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (x : α ⊕ β) :
    joinSwapSimplicialMap K L x = x.swap := rfl

@[simp, grind =] theorem joinSwapSimplicialMap_comp_self [DecidableEq α] [DecidableEq β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    (joinSwapSimplicialMap L K).comp (joinSwapSimplicialMap K L) =
      _root_.PreAbstractSimplicialComplex.SimplicialMap.id
        (K.join L).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun x ↦ by cases x <;> simp

/-- Canonical homeomorphism `Realization (K.join L) ≃ₜ Realization (L.join K)` induced by
`Sum.swap`. -/
noncomputable def joinSwapRealizationHomeomorph (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) : Realization (K.join L) ≃ₜ Realization (L.join K) := by
  classical
  exact _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (joinSwapSimplicialMap K L) (joinSwapSimplicialMap L K)
    (joinSwapSimplicialMap_comp_self K L) (joinSwapSimplicialMap_comp_self L K)

/-- If `L` has contractible weak realization on a finite vertex type and `α` is finite, then the
weak realization of `K.join L` is contractible (even if `K` is discrete or empty). -/
theorem contractibleSpace_realization_join_right [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    [ContractibleSpace (Realization L)] : ContractibleSpace (Realization (K.join L)) := by
  have : ContractibleSpace (Realization (L.join K)) := contractibleSpace_realization_join_left L K
  exact (joinSwapRealizationHomeomorph K L).contractibleSpace

end JoinRealizationContractible
end AbstractSimplicialComplex

/-! ### 4. Order complexes of lexicographic / ordinal sums -/

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section OrderComplexLex

open TauCeti.AbstractSimplicialComplex

universe u v
variable (P : Type u) (Q : Type v) [Preorder P] [Preorder Q]

private theorem image_ofLex_mem_join_of_mem_orderComplex [DecidableEq (P ⊕ Q)]
    {σ : Finset (P ⊕ₗ Q)} (hσ : σ ∈ orderComplex (P ⊕ₗ Q)) :
    σ.image (ofLex : P ⊕ₗ Q → P ⊕ Q) ∈ (orderComplex P).join (orderComplex Q) := by
  obtain ⟨hne, hchain⟩ := (mem_orderComplex_iff' (P := P ⊕ₗ Q)).mp hσ
  refine mem_join_iff.mpr ⟨hne.image _, ?_, ?_⟩
  · by_cases hl : (σ.image (ofLex : P ⊕ₗ Q → P ⊕ Q)).toLeft = ∅
    · exact Or.inl hl
    · right; refine (mem_orderComplex_iff' (P := P)).mpr ⟨Finset.nonempty_iff_ne_empty.mpr hl, ?_⟩
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨x₁, hx₁, hxeq₁⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hp₁)
      obtain ⟨x₂, hx₂, hxeq₂⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hp₂)
      rw [← toLex_ofLex x₁, hxeq₁] at hx₁; rw [← toLex_ofLex x₂, hxeq₂] at hx₂
      simpa only [Sum.Lex.inl_le_inl_iff] using hchain _ hx₁ _ hx₂
  · by_cases hr : (σ.image (ofLex : P ⊕ₗ Q → P ⊕ Q)).toRight = ∅
    · exact Or.inl hr
    · right; refine (mem_orderComplex_iff' (P := Q)).mpr ⟨Finset.nonempty_iff_ne_empty.mpr hr, ?_⟩
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨x₁, hx₁, hxeq₁⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp hq₁)
      obtain ⟨x₂, hx₂, hxeq₂⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp hq₂)
      rw [← toLex_ofLex x₁, hxeq₁] at hx₁; rw [← toLex_ofLex x₂, hxeq₂] at hx₂
      simpa only [Sum.Lex.inr_le_inr_iff] using hchain _ hx₁ _ hx₂

private theorem image_toLex_mem_orderComplex_of_mem_join [DecidableEq (P ⊕ₗ Q)]
    {τ : Finset (P ⊕ Q)} (hτ : τ ∈ (orderComplex P).join (orderComplex Q)) :
    τ.image (toLex : P ⊕ Q → P ⊕ₗ Q) ∈ orderComplex (P ⊕ₗ Q) := by
  obtain ⟨hne, hP, hQ⟩ := mem_join_iff.mp hτ
  refine (mem_orderComplex_iff' (P := P ⊕ₗ Q)).mpr ⟨hne.image _, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hx₂
  rcases y₁ with p₁ | q₁ <;> rcases y₂ with p₂ | q₂
  · have hp₁ : p₁ ∈ τ.toLeft := Finset.mem_toLeft.mpr hy₁
    exact (le_or_le_of_mem_orderComplex
      (hP.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨p₁, hp₁⟩))
      hp₁ (Finset.mem_toLeft.mpr hy₂)).imp Sum.Lex.inl_le_inl_iff.mpr Sum.Lex.inl_le_inl_iff.mpr
  · exact Or.inl (Sum.Lex.inl_le_inr p₁ q₂)
  · exact Or.inr (Sum.Lex.inl_le_inr p₂ q₁)
  · have hq₁ : q₁ ∈ τ.toRight := Finset.mem_toRight.mpr hy₁
    exact (le_or_le_of_mem_orderComplex
      (hQ.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨q₁, hq₁⟩))
      hq₁ (Finset.mem_toRight.mpr hy₂)).imp Sum.Lex.inr_le_inr_iff.mpr Sum.Lex.inr_le_inr_iff.mpr

/-- Canonical simplicial isomorphism from the order complex of the ordinal sum `P ⊕ₗ Q` to the join
`(orderComplex P).join (orderComplex Q)`, acting on vertices as `ofLex`. -/
@[expose] def orderComplexLexToJoin [DecidableEq P] [DecidableEq Q] :
    _root_.PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex
      ((orderComplex P).join (orderComplex Q)).toPreAbstractSimplicialComplex where
  toFun := ofLex
  map_face' := by intro _ hσ; exact image_ofLex_mem_join_of_mem_orderComplex P Q hσ

/-- Definitional unfolding of `orderComplexLexToJoin` on vertices. -/
theorem orderComplexLexToJoin_def [DecidableEq P] [DecidableEq Q] (x : P ⊕ₗ Q) :
    orderComplexLexToJoin P Q x = ofLex x := rfl

@[simp, grind =] theorem coe_orderComplexLexToJoin [DecidableEq P] [DecidableEq Q] :
    ⇑(orderComplexLexToJoin P Q) = ofLex := rfl

@[simp, grind =] theorem orderComplexLexToJoin_apply [DecidableEq P] [DecidableEq Q]
    (x : P ⊕ₗ Q) : orderComplexLexToJoin P Q x = ofLex x := rfl

/-- Canonical inverse simplicial isomorphism from `(orderComplex P).join (orderComplex Q)` to the
order complex of `P ⊕ₗ Q`, acting on vertices as `toLex`. -/
@[expose] def orderComplexJoinToLex [DecidableEq P] [DecidableEq Q] :
    _root_.PreAbstractSimplicialComplex.SimplicialMap
      ((orderComplex P).join (orderComplex Q)).toPreAbstractSimplicialComplex
      (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex where
  toFun := toLex
  map_face' := by intro _ hτ; exact image_toLex_mem_orderComplex_of_mem_join P Q hτ

/-- Definitional unfolding of `orderComplexJoinToLex` on vertices. -/
theorem orderComplexJoinToLex_def [DecidableEq P] [DecidableEq Q] (y : P ⊕ Q) :
    orderComplexJoinToLex P Q y = toLex y := rfl

@[simp, grind =] theorem coe_orderComplexJoinToLex [DecidableEq P] [DecidableEq Q] :
    ⇑(orderComplexJoinToLex P Q) = toLex := rfl

@[simp, grind =] theorem orderComplexJoinToLex_apply [DecidableEq P] [DecidableEq Q]
    (y : P ⊕ Q) : orderComplexJoinToLex P Q y = toLex y := rfl

@[simp, grind =] theorem orderComplexJoinToLex_comp_orderComplexLexToJoin
    [DecidableEq P] [DecidableEq Q] :
    (orderComplexJoinToLex P Q).comp (orderComplexLexToJoin P Q) =
      _root_.PreAbstractSimplicialComplex.SimplicialMap.id
        (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp, grind =] theorem orderComplexLexToJoin_comp_orderComplexJoinToLex
    [DecidableEq P] [DecidableEq Q] :
    (orderComplexLexToJoin P Q).comp (orderComplexJoinToLex P Q) =
      _root_.PreAbstractSimplicialComplex.SimplicialMap.id
        ((orderComplex P).join (orderComplex Q)).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- The order complex of the lexicographic / ordinal sum `P ⊕ₗ Q` has the same strong homotopy type
as the join `(orderComplex P).join (orderComplex Q)`. -/
theorem sameStrongHomotopyType_orderComplex_lex [DecidableEq P] [DecidableEq Q] :
    _root_.PreAbstractSimplicialComplex.SameStrongHomotopyType
      (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex
      ((orderComplex P).join (orderComplex Q)).toPreAbstractSimplicialComplex :=
  ⟨orderComplexLexToJoin P Q, orderComplexJoinToLex P Q,
    by simp [_root_.PreAbstractSimplicialComplex.SameContiguityClass.refl],
    by simp [_root_.PreAbstractSimplicialComplex.SameContiguityClass.refl]⟩

/-- Canonical homeomorphism between the geometric realization of `orderComplex (P ⊕ₗ Q)` and the
geometric realization of `(orderComplex P).join (orderComplex Q)`. -/
noncomputable def orderComplexLexRealizationHomeomorph :
    Realization (orderComplex (P ⊕ₗ Q)) ≃ₜ
      Realization ((orderComplex P).join (orderComplex Q)) := by
  classical
  exact _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (orderComplexLexToJoin P Q) (orderComplexJoinToLex P Q)
    (orderComplexJoinToLex_comp_orderComplexLexToJoin P Q)
    (orderComplexLexToJoin_comp_orderComplexJoinToLex P Q)

@[simp] theorem orderComplexLexRealizationHomeomorph_vertex (x : P ⊕ₗ Q) :
    orderComplexLexRealizationHomeomorph P Q (vertex (orderComplex (P ⊕ₗ Q)) x) =
      vertex ((orderComplex P).join (orderComplex Q)) (ofLex x) := by
  classical simp [orderComplexLexRealizationHomeomorph]

@[simp] theorem orderComplexLexRealizationHomeomorph_symm_vertex (y : P ⊕ Q) :
    (orderComplexLexRealizationHomeomorph P Q).symm
      (vertex ((orderComplex P).join (orderComplex Q)) y) =
      vertex (orderComplex (P ⊕ₗ Q)) (toLex y) := by
  classical simp [orderComplexLexRealizationHomeomorph]

end OrderComplexLex
end AbstractSimplicialComplex

/-! ### 5. Nontrivial positive and negative witnesses -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section Witnesses

/-- In the standard `1`-simplex on the nontrivial carrier `Fin 2`, vertex `0` is dominated by
vertex `1`. -/
theorem isDominatedVertexBy_simplex_univ_fin_two :
    IsDominatedVertexBy (simplex (Finset.univ : Finset (Fin 2))) 0 1 :=
  isDominatedVertexBy_iff_insert_mem.mpr ⟨singleton_mem_simplex.mpr (Finset.mem_univ 0),
    singleton_mem_simplex.mpr (Finset.mem_univ 1), by decide,
    fun _ _ _ ↦ mem_simplex.mpr ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩⟩

/-- In the discrete two-point complex `simplexBoundary univ` on `Fin 2`, vertex `0` is NOT
dominated by vertex `1` because `{0, 1}` is not a face. -/
theorem not_isDominatedVertexBy_simplexBoundary_univ_fin_two :
    ¬ IsDominatedVertexBy (simplexBoundary (Finset.univ : Finset (Fin 2))) 0 1 := by
  rw [isDominatedVertexBy_iff_insert_mem]; rintro ⟨_, _, _, hdom⟩
  have hmem := hdom (singleton_mem_simplexBoundary_univ_fin_two 0) (Finset.mem_singleton_self 0)
  rw [show insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ by decide] at hmem
  exact self_notMem_simplexBoundary hmem

/-- Joining the strongly collapsible `1`-simplex on `Fin 2` with the disconnected two-point
complex on `Fin 2` produces a strongly collapsible complex on `Fin 2 ⊕ Fin 2`. -/
theorem isStronglyCollapsible_join_simplex_simplexBoundary_fin_two :
    ((simplex (Finset.univ : Finset (Fin 2))).join
      (simplexBoundary (Finset.univ : Finset (Fin 2)))).IsStronglyCollapsible :=
  IsStronglyCollapsible.join_left isStronglyCollapsible_simplex_univ_fin_two _

/-- Joining two copies of the disconnected two-point complex `simplexBoundary univ` on `Fin 2`
gives a `4`-cycle (`S¹` triangulation) in which no vertex is dominated by another. -/
theorem not_exists_isDominatedVertexBy_join_simplexBoundary_fin_two :
    ¬ ∃ v w : Fin 2 ⊕ Fin 2,
      IsDominatedVertexBy
        ((simplexBoundary (Finset.univ : Finset (Fin 2))).join
          (simplexBoundary (Finset.univ : Finset (Fin 2)))) v w := by
  rintro ⟨v, w, hdom⟩; obtain ⟨hv, _, hne, hins⟩ := isDominatedVertexBy_iff_insert_mem.mp hdom
  rcases v with i | i <;> rcases w with j | j
  · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
    have hleft := (mem_join_iff.mp
      (hins (mem_vertices.mp hv) (Finset.mem_singleton_self (Sum.inl i)))).2.1.resolve_left
      (by simp)
    rw [show (insert (Sum.inl j) ({Sum.inl i} : Finset (Fin 2 ⊕ Fin 2))).toLeft = Finset.univ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> decide] at hleft
    exact self_notMem_simplexBoundary hleft
  · have hedge := disjSum_mem_join (singleton_mem_simplexBoundary_univ_fin_two i)
      (singleton_mem_simplexBoundary_univ_fin_two (j + 1))
    have hright := (mem_join_iff.mp
      (hins hedge (Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self i)))).2.2.resolve_left
      (by simp)
    rw [Finset.toRight_insert_inr, Finset.toRight_disjSum,
      show insert j ({j + 1} : Finset (Fin 2)) = Finset.univ by fin_cases j <;> decide] at hright
    exact self_notMem_simplexBoundary hright
  · have hedge := disjSum_mem_join (singleton_mem_simplexBoundary_univ_fin_two (j + 1))
      (singleton_mem_simplexBoundary_univ_fin_two i)
    have hleft := (mem_join_iff.mp
      (hins hedge (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self i)))).2.1.resolve_left
      (by simp)
    rw [Finset.toLeft_insert_inl, Finset.toLeft_disjSum,
      show insert j ({j + 1} : Finset (Fin 2)) = Finset.univ by fin_cases j <;> decide] at hleft
    exact self_notMem_simplexBoundary hleft
  · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inr h)
    have hright := (mem_join_iff.mp
      (hins (mem_vertices.mp hv) (Finset.mem_singleton_self (Sum.inr i)))).2.2.resolve_left
      (by simp)
    rw [show (insert (Sum.inr j) ({Sum.inr i} : Finset (Fin 2 ⊕ Fin 2))).toRight = Finset.univ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> decide] at hright
    exact self_notMem_simplexBoundary hright

/-- The geometric realization of the join `(⊤ : AbstractSimplicialComplex (Fin 2)).join
(⊥ : AbstractSimplicialComplex (Fin 2))` is contractible, even though its right factor `S⁰` is
disconnected. -/
theorem contractibleSpace_realization_join_top_bot_fin_two :
    ContractibleSpace (_root_.AbstractSimplicialComplex.Realization
      ((⊤ : _root_.AbstractSimplicialComplex (Fin 2)).join
        (⊥ : _root_.AbstractSimplicialComplex (Fin 2)))) := by
  have hcone : _root_.PreAbstractSimplicialComplex.IsCone
      (⊤ : _root_.AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex 0 :=
    ⟨Finset.singleton_nonempty 0, fun _ _ ↦ Finset.insert_nonempty _ _⟩
  have := _root_.AbstractSimplicialComplex.contractibleSpace_realization_of_isCone hcone
  exact AbstractSimplicialComplex.contractibleSpace_realization_join_left _ _

/-- For the nontrivial total order `Fin 2`, the order complex of the lexicographic sum
`Fin 2 ⊕ₗ Fin 2` is strongly collapsible, whereas the order complex of the disjoint sum
`Fin 2 ⊕ Fin 2` is disconnected (and hence not strongly collapsible). -/
theorem isStronglyCollapsible_orderComplex_lex_fin_two_and_not_disjoint :
    let K_lex := TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2 ⊕ₗ Fin 2)
    let K_disj := TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2 ⊕ Fin 2)
    K_lex.toPreAbstractSimplicialComplex.IsStronglyCollapsible ∧
      ¬ K_disj.toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  refine ⟨?_, fun hsc ↦ ?_⟩
  · let C := TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2)
    have hcone : _root_.PreAbstractSimplicialComplex.IsCone C.toPreAbstractSimplicialComplex 0 := by
      rw [show C = ⊤ from TauCeti.AbstractSimplicialComplex.orderComplex_eq_top (Fin 2)]
      exact ⟨Finset.singleton_nonempty 0, fun _ _ ↦ Finset.insert_nonempty _ _⟩
    have hjoin : (C.join C).toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
      rw [_root_.AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
      exact IsStronglyCollapsible.join_left hcone.isStronglyCollapsible _
    exact hjoin.of_sameStrongHomotopyType
      (AbstractSimplicialComplex.sameStrongHomotopyType_orderComplex_lex
        (Fin 2) (Fin 2)).symm
  · let K_disj := TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2 ⊕ Fin 2)
    have hpath := hsc.isConnected.2 _ (K_disj.singleton_mem (.inl 0)) _
      (K_disj.singleton_mem (.inr 0))
    have hleft : ∀ z : Fin 2 ⊕ Fin 2,
        Relation.ReflTransGen K_disj.toPreAbstractSimplicialComplex.Adj (.inl 0) z → z.isLeft := by
      intro z hz; induction hz with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rw [adj_iff, _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff] at hbc
        rcases b with b | b <;> [rcases c with c | c <;> [rfl; simp at hbc]; simp at ih]
    exact Bool.noConfusion (hleft (.inr 0) hpath)

end Witnesses
end PreAbstractSimplicialComplex

end PaperLib
