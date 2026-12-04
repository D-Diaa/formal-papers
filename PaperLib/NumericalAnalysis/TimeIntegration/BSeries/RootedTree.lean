module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.W.Basic

/-!
# Butcher Rooted Trees, Arborescence Realizations, Symmetry, and the Forest Algebra

Unlabelled finite rooted trees, edge-preserving equivalences and automorphism groups of finite
directed out-arborescences, free multiset grafting, bounded-order finiteness, tree symmetry
factors, the commutative forest algebra, normalized Butcher characters, derivative maps, and unique
homomorphic extensions to the forest algebra.

## Main definitions and results

- `FiniteArborescence`, `FiniteArborescence.edge`, `ArborescenceEquiv`, `ArborescenceAut`,
  `FiniteArborescence.depth`, `FiniteArborescence.card_edges_add_one`,
  `ArborescenceEquiv.map_root`, `FiniteArborescence.graftFamily`: finite directed
  out-arborescences, depth grading, edge-count identity, root preservation, automorphisms, and
  indexed grafting.
- `RootedTree`, `graft`, `RootedTree.children`, `tau`, `RootedTree.induction_on`,
  `RootedTree.order`, `treesOfOrder`, `treesLeOrder`, `RootedTree.Vertex`,
  `RootedTree.toArborescence`, `FiniteArborescence.toRootedTree`,
  `nonempty_arborescenceEquiv_iff`: unlabelled rooted trees, grafting equivalence, induction,
  bounded-order finiteness, and the arborescence-tree bridge.
- `RootedTree.symmetryNat`, `RootedTree.symmetry`, `symmetryNat_graft`,
  `symmetryNat_graft_sum_smul`, `symmetry_graft`, `symmetry_graft_sum_smul`,
  `card_arborescenceAut_eq_symmetryNat`: integer/real symmetry factors and automorphism-group count.
- `Forest`, `forestOrder`, `ForestSpace`, `ofForest`, `ofTree`, `BSeriesMap`, `butcherSpace`,
  `derivMap`, `forestEval`, `existsUnique_forestSpace_algHom`: forests, the forest algebra, the
  Butcher hyperplane, derivative maps, and unique homomorphic extension.
-/

public section
noncomputable section
open scoped Finset

namespace PaperLib.NumericalAnalysis.BSeries

/-! ### Finite Directed Out-Arborescences, Equivalences, and Indexed Grafting -/

/-- A finite directed out-arborescence on a finite vertex type `V`, encoded by its distinguished
`root` and parent map `parent : V → Option V` such that `root` is the unique vertex with no parent
and every vertex is reachable from `root` by a finite directed path. -/
@[ext]
structure FiniteArborescence (V : Type*) [Fintype V] where
  /-- Distinguished root vertex of the arborescence. -/
  root : V
  /-- Parent map sending `root` to `none` and every non-root vertex `v` to `some u` for its unique
  parent `u`. -/
  parent : V → Option V
  /-- The root is the unique vertex with no parent. -/
  parent_eq_none_iff : ∀ v, parent v = none ↔ v = root
  /-- Every vertex is reachable from the root by a finite directed path along parent-to-child
  edges. -/
  reachable' : ∀ v, Relation.ReflTransGen (fun u w ↦ parent w = some u) root v

namespace FiniteArborescence
section Basic
variable {V : Type*} [Fintype V]

/-- Directed edge relation `u → v` oriented away from the root, holding iff `u` is the parent of
`v`. -/
def edge (T : FiniteArborescence V) (u v : V) : Prop := T.parent v = some u

/-- A directed edge `u → v` holds if and only if `u` is the parent of `v`. -/
theorem edge_iff_parent_eq_some (T : FiniteArborescence V) {u v : V} :
    T.edge u v ↔ T.parent v = some u := Iff.rfl

/-- The root has no parent. -/
@[simp, grind =] theorem parent_root (T : FiniteArborescence V) : T.parent T.root = none :=
  (T.parent_eq_none_iff T.root).mpr rfl

/-- Every vertex is reachable from the root by a finite directed path. -/
theorem reachable (T : FiniteArborescence V) (v : V) :
    Relation.ReflTransGen T.edge T.root v := T.reachable' v

/-- No directed edge enters the root. -/
theorem root_inDegree_zero (T : FiniteArborescence V) (u : V) : ¬ T.edge u T.root := by
  simp [edge_iff_parent_eq_some, parent_root]

/-- Every vertex distinct from the root has a unique incoming edge. -/
theorem unique_parent (T : FiniteArborescence V) (v : V) (hv : v ≠ T.root) :
    ∃! u, T.edge u v := by
  cases h : T.parent v with
  | none => exact (hv ((T.parent_eq_none_iff v).mp h)).elim
  | some u => exact ⟨u, h, fun _ hu' ↦ Option.some.inj (hu'.symm.trans h)⟩

/-- Every vertex has no self-loop. -/
theorem irrefl (T : FiniteArborescence V) (v : V) : ¬ T.edge v v := by
  have h : ∀ x, Relation.ReflTransGen T.edge T.root x → ¬ T.edge x x := fun x hx ↦ by
    induction hx with
    | refl => exact T.root_inDegree_zero T.root
    | @tail u x _ he ih =>
      intro hxx; obtain rfl : u = x := Option.some.inj (he.symm.trans hxx); exact ih he
  exact h v (T.reachable v)

/-- Every finite out-arborescence has a nonempty vertex type, witnessed by its root. -/
theorem nonempty (T : FiniteArborescence V) : Nonempty V := ⟨T.root⟩

/-- Every finite out-arborescence has strictly positive vertex cardinality. -/
theorem card_pos (T : FiniteArborescence V) : 0 < Fintype.card V :=
  Fintype.card_pos_iff.mpr T.nonempty

/-- The target of any directed edge in a finite out-arborescence is distinct from the root. -/
theorem ne_root_of_edge (T : FiniteArborescence V) {u v : V} (h : T.edge u v) : v ≠ T.root :=
  fun h' ↦ T.root_inDegree_zero u (h' ▸ h)

/-- A vertex equals the root if and only if it has no incoming directed edge. -/
theorem eq_root_iff_forall_not_edge (T : FiniteArborescence V) {v : V} :
    v = T.root ↔ ∀ u, ¬ T.edge u v := by
  refine ⟨fun hv u ↦ hv ▸ T.root_inDegree_zero u, fun h ↦ ?_⟩
  by_contra hv; obtain ⟨u, hu, -⟩ := T.unique_parent v hv; exact h u hu

/-- Incoming parents in a finite out-arborescence are unique whenever they exist. -/
theorem edge_left_unique (T : FiniteArborescence V) {u₁ u₂ v : V}
    (h₁ : T.edge u₁ v) (h₂ : T.edge u₂ v) : u₁ = u₂ :=
  (T.unique_parent v (T.ne_root_of_edge h₁)).unique h₁ h₂

/-- If `v` is reachable from `u` and `v ≠ u`, then the unique parent `w` of `v` is reachable from
`u`. -/
theorem reflTransGen_of_edge_of_ne (T : FiniteArborescence V) {u w v : V}
    (huv : Relation.ReflTransGen T.edge u v) (hwv : T.edge w v) (hvu : v ≠ u) :
    Relation.ReflTransGen T.edge u w := by
  cases huv with
  | refl => exact (hvu rfl).elim
  | tail huw' hw'v => exact T.edge_left_unique hwv hw'v ▸ huw'

/-- In any finite out-arborescence, the edge count plus `1` equals `Fintype.card V`. -/
theorem card_edges_add_one (T : FiniteArborescence V) [DecidableRel T.edge] :
    #(Finset.univ.filter fun p : V × V ↦ T.edge p.1 p.2) + 1 = Fintype.card V := by
  classical
  have herase : #(Finset.univ.erase T.root) + 1 = Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ T.root)
  rw [← herase]; congr 1
  refine Finset.card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ Finset.mem_erase.mpr ⟨T.ne_root_of_edge (Finset.mem_filter.mp hp).2,
      Finset.mem_univ _⟩)
    (fun p₁ hp₁ p₂ hp₂ hp ↦ Prod.ext (T.edge_left_unique (Finset.mem_filter.mp hp₁).2
      (hp ▸ (Finset.mem_filter.mp hp₂).2)) hp)
    fun v hv ↦ ?_
  obtain ⟨u, hu, -⟩ := T.unique_parent v (Finset.mem_erase.mp hv).1
  exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

end Basic
end FiniteArborescence

/-- An edge-preserving bijection between two finite out-arborescences. -/
structure ArborescenceEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : FiniteArborescence V₁) (T₂ : FiniteArborescence V₂) extends V₁ ≃ V₂ where
  /-- Bijection preserves and reflects directed edges. -/
  map_edge_iff' : ∀ {u v : V₁}, T₁.edge u v ↔ T₂.edge (toEquiv u) (toEquiv v)

namespace ArborescenceEquiv
section Basic
variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
  {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂} {T₃ : FiniteArborescence V₃}

/-- Coercion of an `ArborescenceEquiv` to a function on vertices. -/
instance instCoeFun : CoeFun (ArborescenceEquiv T₁ T₂) (fun _ ↦ V₁ → V₂) := ⟨fun e ↦ ⇑e.toEquiv⟩
@[ext] theorem ext {e₁ e₂ : ArborescenceEquiv T₁ T₂} (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; ext v; exact h v
@[simp, grind =] theorem map_edge_iff (e : ArborescenceEquiv T₁ T₂) {u v : V₁} :
    T₂.edge (e u) (e v) ↔ T₁.edge u v := e.map_edge_iff'.symm

/-- Every `ArborescenceEquiv` is injective on vertices. -/
theorem injective (e : ArborescenceEquiv T₁ T₂) : Function.Injective e := e.toEquiv.injective
/-- Every `ArborescenceEquiv` is surjective on vertices. -/
theorem surjective (e : ArborescenceEquiv T₁ T₂) : Function.Surjective e := e.toEquiv.surjective
/-- Every `ArborescenceEquiv` is bijective on vertices. -/
theorem bijective (e : ArborescenceEquiv T₁ T₂) : Function.Bijective e := e.toEquiv.bijective
/-- Vertex equality under an `ArborescenceEquiv` is equivalent to input equality. -/
@[grind =] theorem apply_eq_iff_eq (e : ArborescenceEquiv T₁ T₂) {u v : V₁} :
    e u = e v ↔ u = v := e.injective.eq_iff

/-- Identity edge-preserving equivalence on a finite out-arborescence. -/
def refl (T : FiniteArborescence V₁) : ArborescenceEquiv T T := ⟨Equiv.refl V₁, Iff.rfl⟩
@[grind =] theorem refl_apply (T : FiniteArborescence V₁) (v : V₁) : refl T v = v := by rfl
@[simp] theorem refl_toEquiv (T : FiniteArborescence V₁) :
    (refl T).toEquiv = Equiv.refl V₁ := by rfl

/-- Inverse of an edge-preserving equivalence of finite out-arborescences. -/
def symm (e : ArborescenceEquiv T₁ T₂) : ArborescenceEquiv T₂ T₁ where
  toEquiv := e.toEquiv.symm
  map_edge_iff' {u v} := by
    conv_lhs => rw [← e.toEquiv.apply_symm_apply u, ← e.toEquiv.apply_symm_apply v]
    exact e.map_edge_iff'.symm

@[simp] theorem symm_toEquiv (e : ArborescenceEquiv T₁ T₂) :
    e.symm.toEquiv = e.toEquiv.symm := by rfl
/-- Left inverse identity for `ArborescenceEquiv.symm`. -/
@[grind =] theorem symm_apply_apply (e : ArborescenceEquiv T₁ T₂) (v : V₁) :
    e.symm (e v) = v := e.toEquiv.symm_apply_apply v
/-- Right inverse identity for `ArborescenceEquiv.symm`. -/
@[grind =] theorem apply_symm_apply (e : ArborescenceEquiv T₁ T₂) (v : V₂) :
    e (e.symm v) = v := e.toEquiv.apply_symm_apply v
@[simp] theorem symm_symm (e : ArborescenceEquiv T₁ T₂) : e.symm.symm = e := by ext; rfl

/-- Composition of edge-preserving equivalences of finite out-arborescences. -/
def trans (e₁ : ArborescenceEquiv T₁ T₂) (e₂ : ArborescenceEquiv T₂ T₃) :
    ArborescenceEquiv T₁ T₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₁.map_edge_iff'.trans e₂.map_edge_iff'⟩
@[grind =] theorem trans_apply (e₁ : ArborescenceEquiv T₁ T₂)
    (e₂ : ArborescenceEquiv T₂ T₃) (v : V₁) : e₁.trans e₂ v = e₂ (e₁ v) := by rfl
@[simp] theorem trans_toEquiv (e₁ : ArborescenceEquiv T₁ T₂) (e₂ : ArborescenceEquiv T₂ T₃) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

/-- Every edge-preserving bijection between finite out-arborescences preserves roots. -/
@[simp, grind =] theorem map_root (e : ArborescenceEquiv T₁ T₂) : e T₁.root = T₂.root := by
  rw [T₂.eq_root_iff_forall_not_edge]; intro u₂ h
  rw [← e.apply_symm_apply u₂, e.map_edge_iff] at h; exact T₁.root_inDegree_zero _ h

/-- Edge-preserving equivalences preserve reachability along directed paths. -/
theorem map_reflTransGen_iff (e : ArborescenceEquiv T₁ T₂) {u v : V₁} :
    Relation.ReflTransGen T₂.edge (e u) (e v) ↔ Relation.ReflTransGen T₁.edge u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ∀ x y, Relation.ReflTransGen T₂.edge x y →
        Relation.ReflTransGen T₁.edge (e.symm x) (e.symm y) := fun x y hxy ↦ by
      induction hxy with
      | refl => exact .refl
      | tail _ hyz ih => exact ih.tail (e.symm.map_edge_iff'.mp hyz)
    simpa using h' (e u) (e v) h
  · induction h with
    | refl => exact .refl
    | tail _ huv ih => exact ih.tail (e.map_edge_iff'.mp huv)

/-- Finite-type instance on edge-preserving equivalences between finite out-arborescences. -/
instance instFintype : Fintype (ArborescenceEquiv T₁ T₂) :=
  have : Finite (ArborescenceEquiv T₁ T₂) :=
    Finite.of_injective (fun e : ArborescenceEquiv T₁ T₂ ↦ (e : V₁ → V₂))
      fun _ _ h ↦ ext (congrFun h)
  Fintype.ofFinite _

end Basic
end ArborescenceEquiv

/-- The automorphism group of a finite out-arborescence `T`. -/
abbrev ArborescenceAut {V : Type*} [Fintype V] (T : FiniteArborescence V) : Type _ :=
  ArborescenceEquiv T T

namespace ArborescenceAut
section GroupStructure
variable {V : Type*} [Fintype V] {T : FiniteArborescence V}

/-- Group structure on `ArborescenceAut T` under composition `(e₁ * e₂) v = e₁ (e₂ v)`. -/
instance instGroup : Group (ArborescenceAut T) where
  one := ArborescenceEquiv.refl T
  mul e₁ e₂ := e₂.trans e₁
  inv e := e.symm
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel e := by ext v; exact e.symm_apply_apply v

@[simp, grind =] theorem one_apply (v : V) : (1 : ArborescenceAut T) v = v := by rfl
@[simp, grind =] theorem mul_apply (e₁ e₂ : ArborescenceAut T) (v : V) :
    (e₁ * e₂) v = e₁ (e₂ v) := by rfl
@[simp, grind =] theorem inv_apply (e : ArborescenceAut T) (v : V) :
    (e⁻¹ : ArborescenceAut T) v = e.symm v := by rfl

end GroupStructure
end ArborescenceAut

namespace FiniteArborescence
section GraftFamily
variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]

/-- Indexed grafting of a finite family of finite out-arborescences `T i` beneath a fresh root
`Sum.inl ()`, adjoining edges `Sum.inl () → Sum.inr ⟨i, (T i).root⟩` and internal edges of `T i`. -/
def graftFamily (T : ∀ i, FiniteArborescence (V i)) :
    FiniteArborescence (Unit ⊕ Σ i : ι, V i) where
  root := Sum.inl ()
  parent
    | Sum.inl _ => none
    | Sum.inr ⟨i, v⟩ => ((T i).parent v).elim (some (Sum.inl ())) fun u ↦ some (Sum.inr ⟨i, u⟩)
  parent_eq_none_iff
    | Sum.inl () => by simp
    | Sum.inr ⟨i, v⟩ => by dsimp only; cases (T i).parent v <;> simp
  reachable'
    | Sum.inl () => .refl
    | Sum.inr ⟨i, v⟩ => by
      let p : (Unit ⊕ Σ j : ι, V j) → Option (Unit ⊕ Σ j : ι, V j)
        | Sum.inl _ => none
        | Sum.inr ⟨k, w⟩ => ((T k).parent w).elim (some (Sum.inl ())) fun u ↦ some (Sum.inr ⟨k, u⟩)
      have hlift : ∀ w : V i, Relation.ReflTransGen (T i).edge (T i).root w →
          Relation.ReflTransGen (fun a b ↦ p b = some a)
            (Sum.inr ⟨i, (T i).root⟩) (Sum.inr ⟨i, w⟩) := fun w hw ↦ by
        induction hw with
        | refl => exact .refl
        | tail _ he ih =>
          exact ih.tail (by simp only [p, show (T i).parent _ = some _ from he]; rfl)
      have hfirst : p (Sum.inr ⟨i, (T i).root⟩) = some (Sum.inl ()) := by
        simp [p, (T i).parent_root]
      exact (Relation.ReflTransGen.single (r := fun a b ↦ p b = some a)
        (a := Sum.inl ()) (b := Sum.inr ⟨i, (T i).root⟩) hfirst).trans (hlift v ((T i).reachable v))

@[simp, grind =] theorem graftFamily_root (T : ∀ i, FiniteArborescence (V i)) :
    (graftFamily T).root = Sum.inl () := by rfl
@[simp] theorem graftFamily_edge_inl_inl (T : ∀ i, FiniteArborescence (V i)) (u v : Unit) :
    ¬ (graftFamily T).edge (Sum.inl u) (Sum.inl v) := by simp [edge, graftFamily]
@[simp] theorem graftFamily_edge_inr_inl (T : ∀ i, FiniteArborescence (V i))
    (p : Σ i : ι, V i) (u : Unit) : ¬ (graftFamily T).edge (Sum.inr p) (Sum.inl u) := by
  simp [edge, graftFamily]
@[simp, grind =] theorem graftFamily_edge_inl_inr (T : ∀ i, FiniteArborescence (V i))
    (u : Unit) (i : ι) (v : V i) :
    (graftFamily T).edge (Sum.inl u) (Sum.inr ⟨i, v⟩) ↔ v = (T i).root := by
  cases u; simp only [edge, graftFamily]
  cases h : (T i).parent v with
  | none => simpa using ((T i).parent_eq_none_iff v).mp h
  | some w =>
    simp only [Option.elim_some, Option.some.injEq, reduceCtorEq, false_iff]
    intro hv; rw [hv, (T i).parent_root] at h; exact absurd h (by simp)
@[simp, grind =] theorem graftFamily_edge_inr_inr (T : ∀ i, FiniteArborescence (V i))
    {i j : ι} {u : V i} {v : V j} :
    (graftFamily T).edge (Sum.inr ⟨i, u⟩) (Sum.inr ⟨j, v⟩) ↔
      ∃ h : i = j, (T j).edge (h ▸ u) v := by
  simp only [edge, graftFamily]
  cases h : (T j).parent v with
  | none =>
    simp only [Option.elim_none, Option.some.injEq, reduceCtorEq, false_iff]
    rintro ⟨rfl, he⟩; exact he
  | some w =>
    simp only [Option.elim_some, Option.some.injEq, Sum.inr.injEq]
    refine ⟨fun hpair ↦ ?_, fun ⟨hij, he⟩ ↦ ?_⟩
    · obtain rfl : i = j := (congrArg Sigma.fst hpair).symm
      exact ⟨rfl, eq_of_heq (Sigma.mk.inj hpair).2⟩
    · subst hij; subst he; rfl
/-- Within a single grafted branch `i`, `graftFamily` edges coincide with edges of `T i`. -/
@[grind =] theorem graftFamily_edge_inr_same (T : ∀ i, FiniteArborescence (V i))
    (i : ι) (u v : V i) :
    (graftFamily T).edge (Sum.inr ⟨i, u⟩) (Sum.inr ⟨i, v⟩) ↔ (T i).edge u v := by
  rw [graftFamily_edge_inr_inr]
  exact ⟨fun ⟨h, he⟩ ↦ by cases Subsingleton.elim h rfl; exact he, fun he ↦ ⟨rfl, he⟩⟩

end GraftFamily
end FiniteArborescence

/-! ### Depth Grading, Unlabelled Rooted Trees, and Arborescence Classification -/

namespace FiniteArborescence
section WalksAndDepth
variable {V : Type*} [Fintype V]

private inductive Walk (T : FiniteArborescence V) (u : V) : V → Type _
  | nil : Walk T u u
  | snoc {w v : V} : Walk T u w → T.edge w v → Walk T u v
private def Walk.length {T : FiniteArborescence V} {u v : V} : Walk T u v → ℕ
  | .nil => 0 | .snoc p _ => p.length + 1
private def Walk.prependEdge {T : FiniteArborescence V} {u w v : V} (huw : T.edge u w) :
    Walk T w v → Walk T u v
  | .nil => .snoc .nil huw | .snoc p h => .snoc (p.prependEdge huw) h
private def Walk.firstAfter {T : FiniteArborescence V} {u v : V} : Walk T u v → Option V
  | .nil => none | .snoc .nil _ => some v | .snoc (.snoc p h₁) _ => (Walk.snoc p h₁).firstAfter
private lemma Walk.firstAfter_prependEdge {T : FiniteArborescence V} {u w v : V}
    (huw : T.edge u w) (p : Walk T w v) : (p.prependEdge huw).firstAfter = some w := by
  induction p with | nil => rfl | snoc q _ ih => cases q <;> [rfl; exact ih]
private lemma nonempty_walk_of_reflTransGen (T : FiniteArborescence V) {u v : V}
    (h : Relation.ReflTransGen T.edge u v) : Nonempty (Walk T u v) := by
  induction h with | refl => exact ⟨.nil⟩ | tail _ he ih => obtain ⟨p⟩ := ih; exact ⟨.snoc p he⟩
private lemma walk_root_subsingleton (T : FiniteArborescence V) {v : V}
    (p₁ p₂ : Walk T T.root v) : p₁ = p₂ := by
  induction p₁ with
  | nil => cases p₂ with | nil => rfl | snoc _ h => exact (T.root_inDegree_zero _ h).elim
  | @snoc w₁ _ q₁ h₁ ih =>
    cases p₂ with
    | nil => exact (T.root_inDegree_zero _ h₁).elim
    | @snoc w₂ _ q₂ h₂ => cases T.edge_left_unique h₁ h₂; rw [ih q₂]
private noncomputable def rootWalk (T : FiniteArborescence V) (v : V) : Walk T T.root v :=
  Classical.choice (nonempty_walk_of_reflTransGen T (T.reachable v))

/-- Depth of `v` in `T`, equal to the length of the unique directed walk from `T.root` to `v`. -/
def depth (T : FiniteArborescence V) (v : V) : ℕ := (rootWalk T v).length

@[simp, grind =] theorem depth_root (T : FiniteArborescence V) : T.depth T.root = 0 := by
  change (rootWalk T T.root).length = 0
  rw [walk_root_subsingleton T (rootWalk T T.root) .nil]; rfl

/-- Every directed edge increases vertex depth by `1`. -/
theorem depth_succ_of_edge (T : FiniteArborescence V) {u v : V} (h : T.edge u v) :
    T.depth v = T.depth u + 1 := by
  change (rootWalk T v).length = (rootWalk T u).length + 1
  rw [walk_root_subsingleton T (rootWalk T v) (.snoc (rootWalk T u) h)]; rfl

@[simp, grind =] theorem depth_eq_zero_iff (T : FiniteArborescence V) {v : V} :
    T.depth v = 0 ↔ v = T.root := by
  refine ⟨fun h ↦ ?_, fun hv ↦ hv ▸ T.depth_root⟩
  by_contra hv; obtain ⟨u, hu, -⟩ := T.unique_parent v hv
  have := T.depth_succ_of_edge hu; omega

/-- Any nonempty directed path strictly increases vertex depth. -/
theorem depth_lt_of_transGen (T : FiniteArborescence V) {u v : V}
    (h : Relation.TransGen T.edge u v) : T.depth u < T.depth v := by
  induction h with
  | single he => rw [T.depth_succ_of_edge he]; exact Nat.lt_succ_self _
  | tail _ he ih => rw [T.depth_succ_of_edge he]; exact Nat.lt_succ_of_lt ih

/-- Reachability along directed edges is monotone with respect to vertex depth. -/
theorem depth_le_of_reflTransGen (T : FiniteArborescence V) {u v : V}
    (h : Relation.ReflTransGen T.edge u v) : T.depth u ≤ T.depth v := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => rw [T.depth_succ_of_edge he]; exact Nat.le_succ_of_le ih

/-- A finite out-arborescence has no directed cycles. -/
theorem not_transGen_self (T : FiniteArborescence V) (v : V) :
    ¬ Relation.TransGen T.edge v v :=
  fun h ↦ lt_irrefl (T.depth v) (T.depth_lt_of_transGen h)

/-- If `u → v` is an edge of `T`, then `u` is not reachable from `v`. -/
theorem not_reflTransGen_of_edge (T : FiniteArborescence V) {u v : V} (h : T.edge u v) :
    ¬ Relation.ReflTransGen T.edge v u := by
  intro hvu; have := T.depth_le_of_reflTransGen hvu; have := T.depth_succ_of_edge h; omega

/-- Reachability in a finite out-arborescence is antisymmetric. -/
theorem reflTransGen_antisymm (T : FiniteArborescence V) {u v : V}
    (h₁ : Relation.ReflTransGen T.edge u v) (h₂ : Relation.ReflTransGen T.edge v u) : u = v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h₁ with rfl | h₁'
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h₂ with rfl | h₂'
    · rfl
    · exact (T.not_transGen_self u (h₁'.trans h₂')).elim

/-- Every non-root vertex `v` lies in the descendant subtree of a unique child `c` of `T.root`. -/
theorem existsUnique_root_child_of_ne_root (T : FiniteArborescence V) {v : V} (hv : v ≠ T.root) :
    ∃! c : V, T.edge T.root c ∧ Relation.ReflTransGen T.edge c v := by
  classical
  have hwalk : ∀ {x : V}, Walk T T.root x → x ≠ T.root →
      ∃ c : V, T.edge T.root c ∧ Relation.ReflTransGen T.edge c x := fun q ↦ by
    induction q with
    | nil => intro hx; exact (hx rfl).elim
    | @snoc w y _ he ih =>
      intro _; by_cases hw : w = T.root
      · exact ⟨y, hw ▸ he, .refl⟩
      · obtain ⟨c, hc₁, hc₂⟩ := ih hw; exact ⟨c, hc₁, hc₂.tail he⟩
  obtain ⟨c, hc⟩ := hwalk (rootWalk T v) hv
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  obtain ⟨q₁⟩ := nonempty_walk_of_reflTransGen T hc'.2
  obtain ⟨q₂⟩ := nonempty_walk_of_reflTransGen T hc.2
  have heq := congrArg Walk.firstAfter
    (walk_root_subsingleton T (q₁.prependEdge hc'.1) (q₂.prependEdge hc.1))
  rw [Walk.firstAfter_prependEdge, Walk.firstAfter_prependEdge] at heq
  exact Option.some.inj heq

end WalksAndDepth
end FiniteArborescence

private abbrev OrderedTree : Type := WType fun n : ℕ ↦ Fin n
private def orderedTreeSim : OrderedTree → OrderedTree → Prop
  | ⟨n₁, f₁⟩, ⟨n₂, f₂⟩ => ∃ e : Fin n₁ ≃ Fin n₂, ∀ i : Fin n₁, orderedTreeSim (f₁ i) (f₂ (e i))
private lemma orderedTreeSim_refl : ∀ t : OrderedTree, orderedTreeSim t t
  | ⟨n, f⟩ => ⟨Equiv.refl (Fin n), fun i ↦ orderedTreeSim_refl (f i)⟩
private lemma orderedTreeSim_symm : ∀ {t₁ t₂ : OrderedTree},
    orderedTreeSim t₁ t₂ → orderedTreeSim t₂ t₁
  | ⟨_, _⟩, ⟨_, _⟩, ⟨e, h⟩ =>
    ⟨e.symm, fun j ↦ by
      have hj := orderedTreeSim_symm (h (e.symm j)); rwa [e.apply_symm_apply] at hj⟩
private lemma orderedTreeSim_trans : ∀ {t₁ t₂ t₃ : OrderedTree},
    orderedTreeSim t₁ t₂ → orderedTreeSim t₂ t₃ → orderedTreeSim t₁ t₃
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨e₁₂, h₁₂⟩, ⟨e₂₃, h₂₃⟩ =>
    ⟨e₁₂.trans e₂₃, fun i ↦ orderedTreeSim_trans (h₁₂ i) (h₂₃ (e₁₂ i))⟩
private def orderedTreeSetoid : Setoid OrderedTree :=
  ⟨orderedTreeSim, ⟨orderedTreeSim_refl, orderedTreeSim_symm, orderedTreeSim_trans⟩⟩

/-- The type of unlabelled finite rooted trees (Butcher trees), realized as isomorphism classes of
finite rooted trees under child permutation. -/
def RootedTree : Type := Quotient orderedTreeSetoid

/-- Decidable equality on unlabelled rooted trees. -/
instance instDecidableEqRootedTree : DecidableEq RootedTree := Classical.decEq RootedTree

private def mkTree (w : OrderedTree) : RootedTree := Quotient.mk orderedTreeSetoid w
private noncomputable def treeOut (t : RootedTree) : OrderedTree :=
  @Quotient.out OrderedTree orderedTreeSetoid t
private lemma mkTree_treeOut (t : RootedTree) : mkTree (treeOut t) = t :=
  @Quotient.out_eq OrderedTree orderedTreeSetoid t
private lemma mkTree_eq_iff {w₁ w₂ : OrderedTree} :
    mkTree w₁ = mkTree w₂ ↔ orderedTreeSim w₁ w₂ :=
  @Quotient.eq OrderedTree orderedTreeSetoid w₁ w₂

private def orderedTreeChildren : OrderedTree → Multiset RootedTree
  | ⟨n, f⟩ => (Finset.univ : Finset (Fin n)).val.map fun i ↦ mkTree (f i)

private lemma orderedTreeChildren_sound {t₁ t₂ : OrderedTree} (h : orderedTreeSim t₁ t₂) :
    orderedTreeChildren t₁ = orderedTreeChildren t₂ := by
  rcases t₁ with ⟨n₁, f₁⟩; rcases t₂ with ⟨n₂, f₂⟩; rcases h with ⟨e, hsim⟩
  have hmap : (Finset.univ : Finset (Fin n₁)).val.map e = (Finset.univ : Finset (Fin n₂)).val := by
    simp
  simp only [orderedTreeChildren, ← hmap, Multiset.map_map]
  exact congrArg (Multiset.map · _) (funext fun i ↦ mkTree_eq_iff.mpr (hsim i))

private noncomputable def graftList (L : List RootedTree) : RootedTree :=
  mkTree ⟨L.length, fun i : Fin L.length ↦ treeOut (L.get i)⟩

private lemma perm_exists_finEquiv {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁.get i = L₂.get (e i) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨{ toFun := Fin.cases 0 fun j ↦ (e j).succ
             invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
             left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
             right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i },
      fun i ↦ Fin.cases rfl (fun j ↦ he j) i⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | n, hn⟩; · rfl
    · rfl
    · have hswap : (Equiv.swap (0 : Fin (l.length + 2)) 1) ⟨n + 2, hn⟩ = ⟨n + 2, hn⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff]
      rw [hswap]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private lemma graftList_perm {L₁ L₂ : List RootedTree} (hp : L₁.Perm L₂) :
    graftList L₁ = graftList L₂ := by
  obtain ⟨e, he⟩ := perm_exists_finEquiv hp
  rw [graftList, graftList, mkTree_eq_iff]
  exact ⟨e, fun i ↦ by dsimp only; rw [he i]; exact orderedTreeSim_refl _⟩

private lemma map_univ_fin_get {α : Type*} :
    ∀ L : List α, (Finset.univ : Finset (Fin L.length)).val.map L.get = Multiset.ofList L
  | [] => by simp
  | x :: xs => by
    have huniv : (Finset.univ : Finset (Fin (xs.length + 1))).val =
        (0 : Fin (xs.length + 1)) ::ₘ
          (Finset.univ : Finset (Fin xs.length)).val.map (Fin.succEmb xs.length) := by
      simpa using congrArg Finset.val (Fin.univ_succ xs.length)
    change (Finset.univ : Finset (Fin (xs.length + 1))).val.map (x :: xs).get =
      x ::ₘ Multiset.ofList xs
    rw [huniv, Multiset.map_cons, Multiset.map_map]; congr 1; exact map_univ_fin_get xs

/-- The free grafting equivalence sending a finite multiset of rooted trees to the rooted tree
obtained by attaching their roots beneath a common new root. -/
def graft : Multiset RootedTree ≃ RootedTree where
  toFun f := Quotient.liftOn f graftList fun _ _ hp ↦ graftList_perm hp
  invFun t :=
    @Quotient.lift OrderedTree (Multiset RootedTree) orderedTreeSetoid orderedTreeChildren
      (fun _ _ h ↦ orderedTreeChildren_sound h) t
  left_inv f := by
    induction f using Quotient.inductionOn with
    | h L =>
      change (Finset.univ : Finset (Fin L.length)).val.map
        (fun i ↦ mkTree (treeOut (L.get i))) = Multiset.ofList L
      simp only [mkTree_treeOut]; exact map_univ_fin_get L
  right_inv t := by
    induction t using (@Quotient.inductionOn OrderedTree orderedTreeSetoid _) with
    | h w =>
      rcases w with ⟨n, f⟩
      let g : Fin n → RootedTree := fun i ↦ mkTree (f i)
      let L : List RootedTree := List.ofFn g
      have hlen : L.length = n := List.length_ofFn
      have hchildren : orderedTreeChildren ⟨n, f⟩ = Multiset.ofList L := by
        rw [← map_univ_fin_get L, orderedTreeChildren]
        have heq := congrArg Finset.val (Finset.map_univ_equiv (finCongr hlen.symm))
        rw [Finset.map_val] at heq
        change _ = Multiset.map L.get (Finset.univ : Finset (Fin L.length)).val
        rw [← heq, Multiset.map_map]; congr 1; funext i; simp [L, g]
      change Quotient.liftOn (orderedTreeChildren ⟨n, f⟩) graftList _ = mkTree ⟨n, f⟩
      rw [hchildren]; change graftList L = mkTree ⟨n, f⟩; rw [graftList, mkTree_eq_iff]
      refine ⟨finCongr hlen, fun i ↦ ?_⟩; dsimp only
      have hget : L.get i = g (finCongr hlen i) := by simp [L]; rfl
      rw [hget]; exact mkTree_eq_iff.mp (mkTree_treeOut (g (finCongr hlen i)))

private lemma graft_symm_mkTree (n : ℕ) (f : Fin n → OrderedTree) :
    graft.symm (mkTree ⟨n, f⟩) = (Finset.univ : Finset (Fin n)).val.map fun i ↦ mkTree (f i) :=
  rfl
private def orderedTreeOrder : OrderedTree → ℕ :=
  WType.elim ℕ fun ⟨n, sz⟩ ↦ 1 + ∑ i : Fin n, sz i
private lemma orderedTreeOrder_mk (n : ℕ) (f : Fin n → OrderedTree) :
    orderedTreeOrder ⟨n, f⟩ = 1 + ∑ i : Fin n, orderedTreeOrder (f i) := rfl
private lemma orderedTreeOrder_sound : ∀ {t₁ t₂ : OrderedTree},
    orderedTreeSim t₁ t₂ → orderedTreeOrder t₁ = orderedTreeOrder t₂
  | ⟨_, f₁⟩, ⟨_, f₂⟩, ⟨e, h⟩ => by
    rw [orderedTreeOrder_mk, orderedTreeOrder_mk, ← e.sum_comp]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ orderedTreeOrder_sound (h i))

/-- The vertex order `|t|` of a rooted tree `t`, equal to `1` plus the sum of child orders. -/
def RootedTree.order (t : RootedTree) : ℕ :=
  @Quotient.lift OrderedTree ℕ orderedTreeSetoid orderedTreeOrder
    (fun _ _ h ↦ orderedTreeOrder_sound h) t

private lemma sum_fin_get_eq_sum_map {α : Type*} (g : α → ℕ) :
    ∀ L : List α, (∑ i : Fin L.length, g (L.get i)) = (L.map g).sum
  | [] => by simp
  | x :: xs => by
    change (∑ i : Fin (xs.length + 1), g ((x :: xs).get i)) = g x + (xs.map g).sum
    rw [Fin.sum_univ_succ, ← sum_fin_get_eq_sum_map g xs]; rfl

@[simp, grind =] theorem order_graft (f : Multiset RootedTree) :
    (graft f).order = 1 + (f.map RootedTree.order).sum := by
  induction f using Quotient.inductionOn with
  | h L =>
    change 1 + (∑ i : Fin L.length, orderedTreeOrder (treeOut (L.get i))) =
      1 + (L.map RootedTree.order).sum
    have hout : ∀ u : RootedTree, orderedTreeOrder (treeOut u) = u.order := fun u ↦ by
      have h : (mkTree (treeOut u)).order = orderedTreeOrder (treeOut u) := rfl
      rw [mkTree_treeOut] at h; exact h.symm
    simp only [hout]; rw [sum_fin_get_eq_sum_map RootedTree.order L]

/-- Canonical finite vertex type realizing an unlabelled rooted tree `t`. -/
def RootedTree.Vertex (t : RootedTree) : Type := Fin t.order
/-- Finite-type instance on the canonical vertex carrier `t.Vertex`. -/
instance RootedTree.instFintypeVertex (t : RootedTree) : Fintype t.Vertex :=
  inferInstanceAs (Fintype (Fin t.order))

private structure ArbBundle : Type 1 where
  V : Type
  [inst : Fintype V]
  arb : FiniteArborescence V
attribute [local instance] ArbBundle.inst
private def orderedTreeArb : OrderedTree → ArbBundle :=
  WType.elim ArbBundle fun ⟨n, sub⟩ ↦
    { V := Unit ⊕ Σ i : Fin n, (sub i).V
      arb := FiniteArborescence.graftFamily fun i : Fin n ↦ (sub i).arb }
private lemma card_orderedTreeArb :
    ∀ w : OrderedTree, Fintype.card (orderedTreeArb w).V = orderedTreeOrder w
  | ⟨n, f⟩ => by
    change Fintype.card (Unit ⊕ Σ i : Fin n, (orderedTreeArb (f i)).V) =
      1 + ∑ i : Fin n, orderedTreeOrder (f i)
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ card_orderedTreeArb (f i))
private def transportArborescence {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : FiniteArborescence V₁) (e : V₁ ≃ V₂) : FiniteArborescence V₂ where
  root := e T.root
  parent v := (T.parent (e.symm v)).map e
  parent_eq_none_iff v := by
    simp [Option.map_eq_none_iff, T.parent_eq_none_iff, Equiv.symm_apply_eq]
  reachable' v := by
    have hlift : ∀ x y : V₁, Relation.ReflTransGen T.edge x y →
        Relation.ReflTransGen (fun a b : V₂ ↦ (T.parent (e.symm b)).map e = some a) (e x) (e y) :=
      fun _ _ hxy ↦ by
        induction hxy with
        | refl => exact .refl
        | tail _ hyz ih => exact ih.tail (by simp [show T.parent _ = some _ from hyz])
    simpa using hlift T.root (e.symm v) (T.reachable (e.symm v))
private def transportArborescenceEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : FiniteArborescence V₁) (e : V₁ ≃ V₂) :
    ArborescenceEquiv T (transportArborescence T e) :=
  ⟨e, fun {u v} ↦ by
    simp only [FiniteArborescence.edge, transportArborescence, Equiv.symm_apply_apply]
    cases T.parent v <;> simp [e.injective.eq_iff]⟩
private lemma card_orderedTreeArb_treeOut (t : RootedTree) :
    Fintype.card (orderedTreeArb (treeOut t)).V = t.order := by
  rw [card_orderedTreeArb]
  have h : (mkTree (treeOut t)).order = orderedTreeOrder (treeOut t) := rfl
  rw [mkTree_treeOut] at h; exact h.symm
/-- Canonical finite directed out-arborescence realizing an unlabelled rooted tree `t`. -/
def RootedTree.toArborescence (t : RootedTree) : FiniteArborescence t.Vertex :=
  transportArborescence (orderedTreeArb (treeOut t)).arb
    (Fintype.equivFinOfCardEq (card_orderedTreeArb_treeOut t))

private structure RootChild {V : Type*} [Fintype V] (T : FiniteArborescence V) where
  val : V
  edge_root : T.edge T.root val
private lemma RootChild.ext {V : Type*} [Fintype V] {T : FiniteArborescence V}
    {c₁ c₂ : RootChild T} (h : c₁.val = c₂.val) : c₁ = c₂ := by cases c₁; cases c₂; congr
private noncomputable instance {V : Type*} [Fintype V] (T : FiniteArborescence V) :
    Fintype (RootChild T) :=
  have : Finite (RootChild T) := Finite.of_injective RootChild.val fun _ _ h ↦ RootChild.ext h
  Fintype.ofFinite _

private structure Descendant {V : Type*} [Fintype V] (T : FiniteArborescence V) (c : V) where
  val : V
  reach : Relation.ReflTransGen T.edge c val
private lemma Descendant.ext {V : Type*} [Fintype V] {T : FiniteArborescence V} {c : V}
    {d₁ d₂ : Descendant T c} (h : d₁.val = d₂.val) : d₁ = d₂ := by cases d₁; cases d₂; congr
private noncomputable instance {V : Type*} [Fintype V] (T : FiniteArborescence V) (c : V) :
    Fintype (Descendant T c) :=
  have : Finite (Descendant T c) := Finite.of_injective Descendant.val fun _ _ h ↦ Descendant.ext h
  Fintype.ofFinite _

private def descendantParent {V : Type*} [Fintype V] (T : FiniteArborescence V) (c : V)
    (v : Descendant T c) : Option (Descendant T c) := by
  classical
  exact if hv : v.val = c then none
    else match h : T.parent v.val with
      | none => none
      | some u => some ⟨u, T.reflTransGen_of_edge_of_ne v.reach h hv⟩
private lemma descendantParent_eq_some_iff {V : Type*} [Fintype V] (T : FiniteArborescence V)
    (c : V) (u v : Descendant T c) : descendantParent T c v = some u ↔ T.edge u.val v.val := by
  classical
  unfold descendantParent
  by_cases hv : v.val = c
  · rw [dite_eq_left hv]
    exact ⟨by simp, fun h ↦ by rw [hv] at h; exact (T.not_reflTransGen_of_edge h u.reach).elim⟩
  · rw [dite_eq_right hv]
    split
    · rename_i hnone; simp [FiniteArborescence.edge, hnone]
    · rename_i w hsome
      simp only [Option.some.injEq, FiniteArborescence.edge, hsome]
      exact ⟨fun h ↦ congrArg Descendant.val h, fun h ↦ Descendant.ext h⟩
private def descendantArb {V : Type*} [Fintype V] (T : FiniteArborescence V) (c : V) :
    FiniteArborescence (Descendant T c) where
  root := ⟨c, .refl⟩
  parent := descendantParent T c
  parent_eq_none_iff v := by
    classical
    unfold descendantParent
    by_cases hv : v.val = c
    · rw [dite_eq_left hv]; exact ⟨fun _ ↦ Descendant.ext hv, fun _ ↦ rfl⟩
    · rw [dite_eq_right hv]
      split
      · rename_i hnone
        exfalso; have hvr := (T.parent_eq_none_iff v.val).mp hnone
        cases hvr ▸ v.reach with
        | refl => exact hv hvr
        | tail _ he => exact T.root_inDegree_zero _ he
      · exact ⟨by simp, fun hEq ↦ (hv (congrArg Descendant.val hEq)).elim⟩
  reachable' v := by
    have hlift : ∀ (x : V) (hx : Relation.ReflTransGen T.edge c x),
        Relation.ReflTransGen (fun a b : Descendant T c ↦ descendantParent T c b = some a)
          ⟨c, .refl⟩ ⟨x, hx⟩ := fun x hx ↦ by
      induction hx with
      | refl => exact .refl
      | tail _ he ih => exact ih.tail ((descendantParent_eq_some_iff T c _ _).mpr he)
    exact hlift v.val v.reach
private lemma descendantArb_edge {V : Type*} [Fintype V] (T : FiniteArborescence V) (c : V)
    (u v : Descendant T c) : (descendantArb T c).edge u v ↔ T.edge u.val v.val :=
  descendantParent_eq_some_iff T c u v

private lemma card_descendant_lt {V : Type*} [Fintype V] (T : FiniteArborescence V)
    (c : RootChild T) : Fintype.card (Descendant T c.val) < Fintype.card V := by
  classical
  have hcard : #(Finset.univ.image (Descendant.val : Descendant T c.val → V)) =
      Fintype.card (Descendant T c.val) := by
    simpa using Finset.card_image_of_injective Finset.univ fun _ _ h ↦ Descendant.ext h
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩)
  obtain ⟨d, -, hd⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ T.root)
  exact T.not_reflTransGen_of_edge c.edge_root (hd ▸ d.reach)

private noncomputable def decompEquiv {V : Type*} [Fintype V] (T : FiniteArborescence V) :
    ArborescenceEquiv
      (FiniteArborescence.graftFamily fun c : RootChild T ↦ descendantArb T c.val) T := by
  let f : (Unit ⊕ Σ c : RootChild T, Descendant T c.val) → V
    | Sum.inl _ => T.root | Sum.inr ⟨_, d⟩ => d.val
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (⟨⟩ | ⟨c₁, d₁⟩) (⟨⟩ | ⟨c₂, d₂⟩) h
      · rfl
      · change T.root = d₂.val at h
        exact (T.not_reflTransGen_of_edge c₂.edge_root (h.symm ▸ d₂.reach)).elim
      · change d₁.val = T.root at h
        exact (T.not_reflTransGen_of_edge c₁.edge_root (h ▸ d₁.reach)).elim
      · change d₁.val = d₂.val at h
        have hv : d₁.val ≠ T.root :=
          fun hr ↦ T.not_reflTransGen_of_edge c₁.edge_root (hr ▸ d₁.reach)
        obtain ⟨_, _, huniq⟩ := T.existsUnique_root_child_of_ne_root hv
        have hc : c₁ = c₂ := RootChild.ext ((huniq c₁.val ⟨c₁.edge_root, d₁.reach⟩).trans
          (huniq c₂.val ⟨c₂.edge_root, h ▸ d₂.reach⟩).symm)
        subst hc
        exact congrArg (fun d : Descendant T c₁.val ↦
          (Sum.inr ⟨c₁, d⟩ : Unit ⊕ Σ c : RootChild T, Descendant T c.val)) (Descendant.ext h)
    · classical
      by_cases hv : v = T.root; · exact ⟨Sum.inl (), hv.symm⟩
      obtain ⟨c, ⟨hc, hcv⟩, -⟩ := T.existsUnique_root_child_of_ne_root hv
      exact ⟨Sum.inr ⟨⟨c, hc⟩, ⟨v, hcv⟩⟩, rfl⟩
  refine { toEquiv := Equiv.ofBijective f hf_bij, map_edge_iff' := ?_ }
  rintro (⟨⟩ | ⟨c₁, d₁⟩) (⟨⟩ | ⟨c₂, d₂⟩)
  · simp [f, T.irrefl]
  · simp only [FiniteArborescence.graftFamily_edge_inl_inr, Equiv.ofBijective_apply, f]
    refine ⟨fun hd ↦ congrArg Descendant.val hd ▸ c₂.edge_root, fun he ↦ Descendant.ext ?_⟩
    obtain ⟨_, _, huniq⟩ := T.existsUnique_root_child_of_ne_root (T.ne_root_of_edge he)
    exact (huniq d₂.val ⟨he, .refl⟩).trans (huniq c₂.val ⟨c₂.edge_root, d₂.reach⟩).symm
  · simp [f, T.root_inDegree_zero]
  · simp only [FiniteArborescence.graftFamily_edge_inr_inr, Equiv.ofBijective_apply, f]
    refine ⟨fun ⟨hc, he⟩ ↦ by subst hc; exact (descendantArb_edge T c₁.val d₁ d₂).mp he,
      fun he ↦ ?_⟩
    obtain ⟨_, _, huniq⟩ := T.existsUnique_root_child_of_ne_root (T.ne_root_of_edge he)
    have hc : c₁ = c₂ := RootChild.ext ((huniq c₁.val ⟨c₁.edge_root, d₁.reach.tail he⟩).trans
      (huniq c₂.val ⟨c₂.edge_root, d₂.reach⟩).symm)
    subst hc; exact ⟨rfl, (descendantArb_edge T c₁.val d₁ d₂).mpr he⟩

private noncomputable def toRootedTreeAux :
    ∀ (n : ℕ) {V : Type*} [Fintype V], FiniteArborescence V → Fintype.card V ≤ n → RootedTree
  | 0, _, _, T, h => (Nat.not_lt_zero _ (T.card_pos.trans_le h)).elim
  | n + 1, _, _, T, h =>
    graft ((Finset.univ : Finset (RootChild T)).val.map fun c ↦
      toRootedTreeAux n (descendantArb T c.val)
        (Nat.lt_succ_iff.mp ((card_descendant_lt T c).trans_le h)))

private lemma toRootedTreeAux_irrel :
    ∀ (n₁ n₂ : ℕ) {V : Type*} [Fintype V] (T : FiniteArborescence V)
      (h₁ : Fintype.card V ≤ n₁) (h₂ : Fintype.card V ≤ n₂),
      toRootedTreeAux n₁ T h₁ = toRootedTreeAux n₂ T h₂
  | 0, _, _, _, T, h₁, _ => (Nat.not_lt_zero _ (T.card_pos.trans_le h₁)).elim
  | _ + 1, 0, _, _, T, _, h₂ => (Nat.not_lt_zero _ (T.card_pos.trans_le h₂)).elim
  | n₁ + 1, n₂ + 1, _, _, T, _, _ => by
    simp only [toRootedTreeAux]; congr 2; funext c
    exact toRootedTreeAux_irrel n₁ n₂ (descendantArb T c.val) _ _

/-- The unlabelled rooted tree represented by a finite directed out-arborescence `T`. -/
def FiniteArborescence.toRootedTree {V : Type*} [Fintype V] (T : FiniteArborescence V) :
    RootedTree := toRootedTreeAux (Fintype.card V) T le_rfl

private lemma toRootedTree_eq_graft {V : Type*} [Fintype V] (T : FiniteArborescence V) :
    T.toRootedTree =
      graft ((Finset.univ : Finset (RootChild T)).val.map fun c ↦
        (descendantArb T c.val).toRootedTree) := by
  change toRootedTreeAux (Fintype.card V) T le_rfl = _
  rw [toRootedTreeAux_irrel (Fintype.card V) (Fintype.card V + 1) T le_rfl (Nat.le_succ _),
    toRootedTreeAux]
  congr 2; funext c; exact toRootedTreeAux_irrel _ _ (descendantArb T c.val) _ _
private def rootChildEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) : RootChild T₁ ≃ RootChild T₂ where
  toFun c := ⟨e c.val, by rw [← e.map_root, e.map_edge_iff]; exact c.edge_root⟩
  invFun c := ⟨e.symm c.val, by rw [← e.symm.map_root, e.symm.map_edge_iff]; exact c.edge_root⟩
  left_inv c := RootChild.ext (e.symm_apply_apply c.val)
  right_inv c := RootChild.ext (e.apply_symm_apply c.val)
private def descendantEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) (c : V₁) :
    ArborescenceEquiv (descendantArb T₁ c) (descendantArb T₂ (e c)) where
  toEquiv :=
    { toFun := fun d ↦ ⟨e d.val, e.map_reflTransGen_iff.mpr d.reach⟩
      invFun := fun d ↦ ⟨e.symm d.val, by
        have h := e.symm.map_reflTransGen_iff.mpr d.reach; rwa [e.symm_apply_apply] at h⟩
      left_inv := fun d ↦ Descendant.ext (e.symm_apply_apply d.val)
      right_inv := fun d ↦ Descendant.ext (e.apply_symm_apply d.val) }
  map_edge_iff' := by
    intro u v; simp only [descendantArb_edge]; exact e.map_edge_iff'
private lemma toRootedTree_eq_of_equiv_aux :
    ∀ (n : ℕ) {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (T₁ : FiniteArborescence V₁) (T₂ : FiniteArborescence V₂),
      Fintype.card V₁ ≤ n → ArborescenceEquiv T₁ T₂ → T₁.toRootedTree = T₂.toRootedTree
  | 0, _, _, _, _, T₁, _, h, _ => (Nat.not_lt_zero _ (T₁.card_pos.trans_le h)).elim
  | n + 1, _, _, _, _, T₁, T₂, h, e => by
    rw [toRootedTree_eq_graft T₁, toRootedTree_eq_graft T₂]; congr 1
    have hmap : (Finset.univ : Finset (RootChild T₁)).val.map (rootChildEquiv e) =
        (Finset.univ : Finset (RootChild T₂)).val := by simp
    rw [← hmap, Multiset.map_map]; congr 1; funext c
    exact toRootedTree_eq_of_equiv_aux n (descendantArb T₁ c.val) (descendantArb T₂ (e c.val))
      (Nat.lt_succ_iff.mp ((card_descendant_lt T₁ c).trans_le h)) (descendantEquiv e c.val)
private lemma toRootedTree_eq_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) : T₁.toRootedTree = T₂.toRootedTree :=
  toRootedTree_eq_of_equiv_aux (Fintype.card V₁) T₁ T₂ le_rfl e

private lemma graftFamily_reach_inr_iff {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (T : ∀ i, FiniteArborescence (V i)) (i : ι)
    (x : Unit ⊕ Σ j : ι, V j) :
    Relation.ReflTransGen (FiniteArborescence.graftFamily T).edge
      (Sum.inr ⟨i, (T i).root⟩) x ↔ ∃ v : V i, x = Sum.inr ⟨i, v⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hx⟩ ↦ ?_⟩
  · induction h with
    | refl => exact ⟨(T i).root, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨_, rfl⟩ := ih
      rcases z with ⟨⟩ | ⟨j, v⟩
      · exact ((FiniteArborescence.graftFamily_edge_inr_inl T _ _) hyz).elim
      · rcases (FiniteArborescence.graftFamily_edge_inr_inr T).mp hyz with ⟨hij, _⟩
        subst hij; exact ⟨v, rfl⟩
  · subst hx
    have hlift : ∀ w : V i, Relation.ReflTransGen (T i).edge (T i).root w →
        Relation.ReflTransGen (FiniteArborescence.graftFamily T).edge
          (Sum.inr ⟨i, (T i).root⟩) (Sum.inr ⟨i, w⟩) := fun w hw ↦ by
      induction hw with
      | refl => exact .refl
      | tail _ he ih =>
        exact ih.tail ((FiniteArborescence.graftFamily_edge_inr_same T i _ _).mpr he)
    exact hlift v ((T i).reachable v)

/-- The rooted tree class of `graftFamily T` equals the grafting of the component classes. -/
theorem toRootedTree_graftFamily {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (T : ∀ i, FiniteArborescence (V i)) :
    (FiniteArborescence.graftFamily T).toRootedTree =
      graft (Finset.univ.val.map fun i ↦ (T i).toRootedTree) := by
  let G := FiniteArborescence.graftFamily T
  rw [toRootedTree_eq_graft G]; congr 1
  have hchild_bij : Function.Bijective
      (fun i : ι ↦ (⟨Sum.inr ⟨i, (T i).root⟩,
        (FiniteArborescence.graftFamily_edge_inl_inr T () i _).mpr rfl⟩ : RootChild G)) := by
    refine ⟨fun i₁ i₂ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg RootChild.val h))).1,
      fun c ↦ ?_⟩
    rcases c with ⟨⟨⟩ | ⟨i, v⟩, hc⟩; · exact (G.irrefl G.root hc).elim
    have hc' := (FiniteArborescence.graftFamily_edge_inl_inr T () i v).mp hc
    subst hc'; exact ⟨i, rfl⟩
  let eChild : ι ≃ RootChild G := Equiv.ofBijective _ hchild_bij
  have hmap : (Finset.univ : Finset ι).val.map eChild =
      (Finset.univ : Finset (RootChild G)).val := by simp
  rw [← hmap, Multiset.map_map]; congr 1; funext i; symm; apply toRootedTree_eq_of_equiv
  have hdesc_bij : Function.Bijective
      (fun v : V i ↦ (⟨Sum.inr ⟨i, v⟩,
        (graftFamily_reach_inr_iff T i _).mpr ⟨v, rfl⟩⟩ : Descendant G (eChild i).val)) := by
    refine ⟨fun v₁ v₂ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp
      (Sum.inr.inj (congrArg Descendant.val h))).2, fun d ↦ ?_⟩
    obtain ⟨v, hv⟩ := (graftFamily_reach_inr_iff T i d.val).mp d.reach
    exact ⟨v, Descendant.ext hv.symm⟩
  exact { toEquiv := Equiv.ofBijective _ hdesc_bij
          map_edge_iff' := fun {u₁ u₂} ↦ by
            simp only [Equiv.ofBijective_apply, descendantArb_edge]
            exact (FiniteArborescence.graftFamily_edge_inr_same T i u₁ u₂).symm }

private lemma toRootedTree_orderedTreeArb :
    ∀ w : OrderedTree, (orderedTreeArb w).arb.toRootedTree = mkTree w
  | ⟨n, f⟩ => by
    change (FiniteArborescence.graftFamily
      fun i : Fin n ↦ (orderedTreeArb (f i)).arb).toRootedTree = mkTree ⟨n, f⟩
    rw [toRootedTree_graftFamily]
    have ih : ∀ i : Fin n, (orderedTreeArb (f i)).arb.toRootedTree = mkTree (f i) :=
      fun i ↦ toRootedTree_orderedTreeArb (f i)
    simp only [ih]; rw [← graft_symm_mkTree n f]; exact graft.apply_symm_apply (mkTree ⟨n, f⟩)

@[simp, grind =] theorem toRootedTree_toArborescence (t : RootedTree) :
    t.toArborescence.toRootedTree = t := by
  have heq := toRootedTree_eq_of_equiv (transportArborescenceEquiv
    (orderedTreeArb (treeOut t)).arb (Fintype.equivFinOfCardEq (card_orderedTreeArb_treeOut t)))
  exact heq.symm.trans ((toRootedTree_orderedTreeArb (treeOut t)).trans (mkTree_treeOut t))

private noncomputable def graftFamilyCongr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*} [∀ i, Fintype (V₁ i)] [∀ j, Fintype (V₂ j)]
    {T₁ : ∀ i, FiniteArborescence (V₁ i)} {T₂ : ∀ j, FiniteArborescence (V₂ j)}
    (eIdx : ι₁ ≃ ι₂) (eSub : ∀ i, ArborescenceEquiv (T₁ i) (T₂ (eIdx i))) :
    ArborescenceEquiv (FiniteArborescence.graftFamily T₁)
      (FiniteArborescence.graftFamily T₂) := by
  let g : (Unit ⊕ Σ i, V₁ i) → (Unit ⊕ Σ j, V₂ j)
    | Sum.inl () => Sum.inl () | Sum.inr ⟨i, v⟩ => Sum.inr ⟨eIdx i, eSub i v⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟩ | ⟨i₁, v₁⟩) (⟨⟩ | ⟨i₂, v₂⟩) h
      · rfl
      · cases h
      · cases h
      · have hs := Sigma.mk.inj_iff.mp (Sum.inr.inj h); cases eIdx.injective hs.1
        exact congrArg (fun v : V₁ i₁ ↦ (Sum.inr ⟨i₁, v⟩ : Unit ⊕ Σ i, V₁ i))
          ((eSub i₁).injective (eq_of_heq hs.2))
    · rintro (⟨⟩ | ⟨j, w⟩); · exact ⟨Sum.inl (), rfl⟩
      obtain ⟨i, rfl⟩ := eIdx.surjective j; exact ⟨Sum.inr ⟨i, (eSub i).symm w⟩, by simp [g]⟩
  refine { toEquiv := Equiv.ofBijective g hg, map_edge_iff' := ?_ }
  rintro (⟨⟩ | ⟨i₁, u⟩) (⟨⟩ | ⟨i₂, v⟩)
  · simp [g]
  · simp only [Equiv.ofBijective_apply, g, FiniteArborescence.graftFamily_edge_inl_inr]
    rw [← (eSub i₂).map_root, (eSub i₂).apply_eq_iff_eq]
  · simp [g]
  · simp only [Equiv.ofBijective_apply, g, FiniteArborescence.graftFamily_edge_inr_inr]
    refine ⟨fun ⟨h, he⟩ ↦ by subst h; exact ⟨rfl, (eSub i₁).map_edge_iff'.mp he⟩, fun ⟨h, he⟩ ↦ ?_⟩
    cases eIdx.injective h; cases Subsingleton.elim h rfl
    exact ⟨rfl, (eSub i₁).map_edge_iff'.mpr he⟩
private lemma exists_equiv_of_map_univ_eq {α β : Type*} [Fintype α] [Fintype β]
    {f : α → RootedTree} {g : β → RootedTree}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a : α, f a = g (e a) := by
  classical
  have hfiber : ∀ t : RootedTree, Nonempty ({a : α // f a = t} ≃ {b : β // g b = t}) := fun t ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩; rw [Fintype.card_subtype, Fintype.card_subtype]
    have hc := congrArg (Multiset.count t) h
    simp only [Multiset.count_map] at hc; simp_rw [eq_comm (b := t)]; exact hc
  let ef : ∀ t : RootedTree, {a : α // f a = t} ≃ {b : β // g b = t} :=
    fun t ↦ Classical.choice (hfiber t)
  exact ⟨Equiv.ofFiberEquiv ef, fun a ↦ (Equiv.ofFiberEquiv_map ef a).symm⟩
private lemma nonempty_arborescenceEquiv_of_eq_aux :
    ∀ (n : ℕ) {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (T₁ : FiniteArborescence V₁) (T₂ : FiniteArborescence V₂),
      Fintype.card V₁ ≤ n → T₁.toRootedTree = T₂.toRootedTree →
        Nonempty (ArborescenceEquiv T₁ T₂)
  | 0, _, _, _, _, T₁, _, hcard, _ => (Nat.not_lt_zero _ (T₁.card_pos.trans_le hcard)).elim
  | n + 1, _, _, _, _, T₁, T₂, hcard, heq => by
    rw [toRootedTree_eq_graft T₁, toRootedTree_eq_graft T₂] at heq
    obtain ⟨eIdx, heIdx⟩ := exists_equiv_of_map_univ_eq (graft.injective heq)
    let eSub : ∀ c : RootChild T₁,
        ArborescenceEquiv (descendantArb T₁ c.val) (descendantArb T₂ (eIdx c).val) := fun c ↦
      Classical.choice (nonempty_arborescenceEquiv_of_eq_aux n
        (descendantArb T₁ c.val) (descendantArb T₂ (eIdx c).val)
        (Nat.lt_succ_iff.mp ((card_descendant_lt T₁ c).trans_le hcard)) (heIdx c))
    exact ⟨(decompEquiv T₁).symm.trans ((graftFamilyCongr eIdx eSub).trans (decompEquiv T₂))⟩

/-- Two finite out-arborescences are isomorphic if and only if their rooted trees coincide. -/
theorem nonempty_arborescenceEquiv_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : FiniteArborescence V₁) (T₂ : FiniteArborescence V₂) :
    Nonempty (ArborescenceEquiv T₁ T₂) ↔ T₁.toRootedTree = T₂.toRootedTree :=
  ⟨fun ⟨e⟩ ↦ toRootedTree_eq_of_equiv e,
    nonempty_arborescenceEquiv_of_eq_aux (Fintype.card V₁) T₁ T₂ le_rfl⟩

/-- Every finite out-arborescence `T` is isomorphic to `T.toRootedTree.toArborescence`. -/
theorem nonempty_arborescenceEquiv_toArborescence {V : Type*} [Fintype V]
    (T : FiniteArborescence V) :
    Nonempty (ArborescenceEquiv T T.toRootedTree.toArborescence) := by
  rw [nonempty_arborescenceEquiv_iff, toRootedTree_toArborescence]

private lemma order_toRootedTree_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (T : FiniteArborescence V),
      Fintype.card V ≤ n → T.toRootedTree.order = Fintype.card V
  | 0, _, _, T, hcard => (Nat.not_lt_zero _ (T.card_pos.trans_le hcard)).elim
  | n + 1, _, _, T, hcard => by
    rw [toRootedTree_eq_graft T, order_graft, Multiset.map_map]
    have hsum : ((Finset.univ : Finset (RootChild T)).val.map
        (RootedTree.order ∘ fun c ↦ (descendantArb T c.val).toRootedTree)).sum =
        ∑ c : RootChild T, Fintype.card (Descendant T c.val) := by
      change (∑ c : RootChild T, (descendantArb T c.val).toRootedTree.order) = _
      exact Finset.sum_congr rfl fun c _ ↦ order_toRootedTree_aux n (descendantArb T c.val)
        (Nat.lt_succ_iff.mp ((card_descendant_lt T c).trans_le hcard))
    rw [hsum, ← Fintype.card_congr (decompEquiv T).toEquiv, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_sigma]

@[simp, grind =] theorem order_toRootedTree {V : Type*} [Fintype V] (T : FiniteArborescence V) :
    T.toRootedTree.order = Fintype.card V :=
  order_toRootedTree_aux (Fintype.card V) T le_rfl

private lemma graftFamily_aut_surj {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (T : ∀ i, FiniteArborescence (V i)) (φ : ArborescenceAut (FiniteArborescence.graftFamily T)) :
    ∃ (eIdx : Equiv.Perm ι) (eSub : ∀ i, ArborescenceEquiv (T i) (T (eIdx i))),
      φ = graftFamilyCongr eIdx eSub := by
  let G := FiniteArborescence.graftFamily T
  have hchild : ∀ (ψ : ArborescenceAut G) (p : ι),
      ∃ q : ι, ψ (Sum.inr ⟨p, (T p).root⟩) = Sum.inr ⟨q, (T q).root⟩ := fun ψ p ↦ by
    have hedge : G.edge (ψ G.root) (ψ (Sum.inr ⟨p, (T p).root⟩)) :=
      ψ.map_edge_iff.mpr ((FiniteArborescence.graftFamily_edge_inl_inr T () p _).mpr rfl)
    rw [ψ.map_root, FiniteArborescence.graftFamily_root] at hedge
    rcases hψ : ψ (Sum.inr ⟨p, (T p).root⟩) with ⟨⟩ | ⟨q, w⟩
    · rw [hψ] at hedge; exact (FiniteArborescence.graftFamily_edge_inl_inl T () () hedge).elim
    · rw [hψ, FiniteArborescence.graftFamily_edge_inl_inr] at hedge; exact ⟨q, by rw [hedge]⟩
  let idxMap : ArborescenceAut G → ι → ι := fun ψ p ↦ Classical.choose (hchild ψ p)
  have hidx_spec : ∀ (ψ : ArborescenceAut G) (p : ι),
      ψ (Sum.inr ⟨p, (T p).root⟩) = Sum.inr ⟨idxMap ψ p, (T (idxMap ψ p)).root⟩ :=
    fun ψ p ↦ Classical.choose_spec (hchild ψ p)
  have hblock : ∀ (ψ : ArborescenceAut G) (p : ι) (v : V p),
      ∃ w : V (idxMap ψ p), ψ (Sum.inr ⟨p, v⟩) = Sum.inr ⟨idxMap ψ p, w⟩ := fun ψ p v ↦ by
    have hreach' := ψ.map_reflTransGen_iff.mpr
      ((graftFamily_reach_inr_iff T p (Sum.inr ⟨p, v⟩)).mpr ⟨v, rfl⟩)
    rw [hidx_spec ψ p] at hreach'
    exact (graftFamily_reach_inr_iff T (idxMap ψ p) _).mp hreach'
  have hidx_inv : ∀ (ψ : ArborescenceAut G) (p : ι), idxMap ψ.symm (idxMap ψ p) = p := fun ψ p ↦ by
    obtain ⟨_, hw⟩ := hblock ψ.symm (idxMap ψ p) (T (idxMap ψ p)).root
    rw [← hidx_spec ψ p, ψ.symm_apply_apply] at hw
    exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hw)).1.symm
  let eIdx : Equiv.Perm ι := ⟨idxMap φ, idxMap φ.symm, hidx_inv φ, hidx_inv φ.symm⟩
  have hv_bij : ∀ i : ι, Function.Bijective (fun v : V i ↦ Classical.choose (hblock φ i v)) := by
    intro i; refine ⟨fun v₁ v₂ h ↦ ?_, fun w ↦ ?_⟩
    · dsimp only at h
      have hv₁ := Classical.choose_spec (hblock φ i v₁)
      have hv₂ := Classical.choose_spec (hblock φ i v₂)
      have heq : φ (Sum.inr ⟨i, v₁⟩) = φ (Sum.inr ⟨i, v₂⟩) := by rw [hv₁, hv₂, h]
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (φ.injective heq))).2
    · have hr : Relation.ReflTransGen G.edge (Sum.inr ⟨idxMap φ i, (T (idxMap φ i)).root⟩)
          (Sum.inr ⟨idxMap φ i, w⟩) :=
        (graftFamily_reach_inr_iff T (idxMap φ i) (Sum.inr ⟨idxMap φ i, w⟩)).mpr ⟨w, rfl⟩
      rw [← hidx_spec φ i, ← φ.apply_symm_apply (Sum.inr ⟨idxMap φ i, w⟩)] at hr
      obtain ⟨v, hv⟩ := (graftFamily_reach_inr_iff T i _).mp (φ.map_reflTransGen_iff.mp hr)
      refine ⟨v, ?_⟩; dsimp only
      have hφv := congrArg φ hv
      rw [φ.apply_symm_apply, Classical.choose_spec (hblock φ i v)] at hφv
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hφv)).2.symm
  let eSub : ∀ i : ι, ArborescenceEquiv (T i) (T (eIdx i)) := fun i ↦
    { toEquiv := Equiv.ofBijective _ (hv_bij i)
      map_edge_iff' := fun {u₁ u₂} ↦ by
        have hv₁ := Classical.choose_spec (hblock φ i u₁)
        have hv₂ := Classical.choose_spec (hblock φ i u₂)
        have h := φ.map_edge_iff' (u := Sum.inr ⟨i, u₁⟩) (v := Sum.inr ⟨i, u₂⟩)
        rw [hv₁, hv₂] at h
        exact (FiniteArborescence.graftFamily_edge_inr_same T i u₁ u₂).symm.trans
          (h.trans (FiniteArborescence.graftFamily_edge_inr_same T (eIdx i) _ _)) }
  refine ⟨eIdx, eSub, ?_⟩; ext x; rcases x with ⟨⟩ | ⟨i, v⟩
  · exact φ.map_root
  · exact Classical.choose_spec (hblock φ i v)

/-! ### Rooted Tree API, Bounded-Order Finiteness, and Symmetry Factor -/

/-- The multiset of immediate child subtrees of a rooted tree `t`. -/
def RootedTree.children (t : RootedTree) : Multiset RootedTree := graft.symm t
/-- Definitional unfolding of `RootedTree.children` as `graft.symm`. -/
theorem RootedTree.children_def (t : RootedTree) : t.children = graft.symm t := by rfl
@[simp, grind =] theorem children_graft (f : Multiset RootedTree) : (graft f).children = f :=
  graft.symm_apply_apply f
@[simp, grind =] theorem graft_children (t : RootedTree) : graft t.children = t :=
  graft.apply_symm_apply t
/-- Grafting of multisets into `RootedTree` is injective. -/
@[grind =] theorem graft_inj {f₁ f₂ : Multiset RootedTree} :
    graft f₁ = graft f₂ ↔ f₁ = f₂ := graft.injective.eq_iff

/-- The single-vertex rooted tree `τ = []` obtained by grafting the empty multiset. -/
def tau : RootedTree := graft 0
/-- Definitional unfolding of `tau`. -/
theorem tau_def : tau = graft 0 := by rfl
@[simp, grind =] theorem children_tau : tau.children = 0 := children_graft 0
@[simp] theorem graft_zero : graft 0 = tau := by rfl
@[simp, grind =] theorem children_eq_zero_iff {t : RootedTree} : t.children = 0 ↔ t = tau := by
  refine ⟨fun h ↦ ?_, fun ht ↦ ht ▸ children_tau⟩
  rw [← graft_children t, h, graft_zero]

/-- Decomposition of `t.order` in terms of `t.children`. -/
theorem RootedTree.order_eq_one_add_sum_children (t : RootedTree) :
    t.order = 1 + (t.children.map RootedTree.order).sum := by
  conv_lhs => rw [← graft_children t]
  exact order_graft t.children

@[simp, grind =] theorem order_tau : tau.order = 1 := by rw [tau_def, order_graft]; simp
/-- Every rooted tree has strictly positive vertex order `|t| ≥ 1`. -/
theorem order_pos (t : RootedTree) : 0 < t.order := by
  rw [t.order_eq_one_add_sum_children]; omega
/-- No rooted tree has vertex order `0`. -/
theorem order_ne_zero (t : RootedTree) : t.order ≠ 0 := (order_pos t).ne'

/-- Every immediate child subtree of `t` has strictly smaller vertex order than `t`. -/
theorem order_lt_of_mem_children {u t : RootedTree} (hu : u ∈ t.children) :
    u.order < t.order := by
  rw [t.order_eq_one_add_sum_children, ← Multiset.cons_erase hu,
    Multiset.map_cons, Multiset.sum_cons]; omega

@[simp, grind =] theorem order_eq_one_iff {t : RootedTree} : t.order = 1 ↔ t = tau := by
  refine ⟨fun h ↦ ?_, fun ht ↦ ht ▸ order_tau⟩
  rw [← children_eq_zero_iff]; by_contra hne
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne
  have := order_lt_of_mem_children hu; have := order_pos u; omega

@[simp] theorem card_vertex (t : RootedTree) : Fintype.card t.Vertex = t.order := by
  rw [← order_toRootedTree t.toArborescence, toRootedTree_toArborescence]

/-- Structural induction on unlabelled rooted trees. -/
theorem RootedTree.induction_on {motive : RootedTree → Prop} (t : RootedTree)
    (step : ∀ f : Multiset RootedTree, (∀ u ∈ f, motive u) → motive (graft f)) : motive t := by
  suffices ∀ n : ℕ, ∀ u : RootedTree, u.order ≤ n → motive u from this t.order t le_rfl
  intro n; induction n with
  | zero => intro u hu; exact (Nat.not_lt_zero _ ((order_pos u).trans_le hu)).elim
  | succ n ih =>
    intro u hu; rw [← graft_children u]
    exact step u.children fun v hv ↦ ih v (by have := order_lt_of_mem_children hv; omega)

/-- The finite set of all unlabelled rooted trees of vertex order at most `k`. -/
def treesLeOrder : ℕ → Finset RootedTree
  | 0 => ∅
  | k + 1 =>
    let step : Finset (Multiset RootedTree) → Finset (Multiset RootedTree) :=
      fun acc ↦ acc ∪ acc.biUnion fun f ↦ (treesLeOrder k).image fun u ↦ u ::ₘ f
    ((step^[k] {0}).image graft).filter fun t ↦ t.order ≤ k + 1

private lemma mem_iterate_multiset_step (S : Finset RootedTree) :
    ∀ (n : ℕ) (f : Multiset RootedTree),
      f ∈ ((fun acc : Finset (Multiset RootedTree) ↦
        acc ∪ acc.biUnion fun g ↦ S.image fun u ↦ u ::ₘ g)^[n] {0}) ↔
        Multiset.card f ≤ n ∧ ∀ u ∈ f, u ∈ S
  | 0, f => by
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Nat.le_zero,
      Multiset.card_eq_zero]
    exact ⟨fun hf ↦ ⟨hf, by simp [hf]⟩, fun ⟨hf, _⟩ ↦ hf⟩
  | n + 1, f => by
    rw [Function.iterate_succ_apply']
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      mem_iterate_multiset_step S n]
    refine ⟨?_, ?_⟩
    · rintro (⟨hcard, hmem⟩ | ⟨g, ⟨hcard, hmem⟩, u, huS, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hcard, hmem⟩
      · refine ⟨by simpa using Nat.succ_le_succ hcard, fun x hx ↦ ?_⟩
        rcases Multiset.mem_cons.mp hx with rfl | hxg <;> [exact huS; exact hmem x hxg]
    · rintro ⟨hcard, hmem⟩
      by_cases hf : f = 0; · subst hf; exact Or.inl ⟨Nat.zero_le _, by simp⟩
      obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hf
      refine Or.inr ⟨f.erase u, ⟨?_, fun x hx ↦ hmem x (Multiset.mem_of_mem_erase hx)⟩,
        u, hmem u hu, Multiset.cons_erase hu⟩
      have hcons := congrArg Multiset.card (Multiset.cons_erase hu)
      simp only [Multiset.card_cons] at hcons; omega
private lemma card_le_sum_map_order (f : Multiset RootedTree) :
    Multiset.card f ≤ (f.map RootedTree.order).sum := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons u _ ih =>
    have := order_pos u; simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega
@[simp, grind =] theorem mem_treesLeOrder {t : RootedTree} {k : ℕ} :
    t ∈ treesLeOrder k ↔ t.order ≤ k := by
  induction k generalizing t with
  | zero => simp [treesLeOrder, order_ne_zero]
  | succ k ih =>
    simp only [treesLeOrder, Finset.mem_filter, Finset.mem_image, mem_iterate_multiset_step]
    refine ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨⟨t.children, ⟨?_, ?_⟩, graft_children t⟩, hle⟩⟩
    · have ho := t.order_eq_one_add_sum_children
      exact (card_le_sum_map_order t.children).trans (by omega)
    · intro u hu; rw [ih]; have := order_lt_of_mem_children hu; omega
@[simp, grind =] theorem treesLeOrder_zero : treesLeOrder 0 = ∅ := by rfl
/-- The finite set of all unlabelled rooted trees of exact vertex order `k`. -/
def treesOfOrder (k : ℕ) : Finset RootedTree := (treesLeOrder k).filter fun t ↦ t.order = k
/-- Definitional unfolding of `treesOfOrder`. -/
theorem treesOfOrder_def (k : ℕ) :
    treesOfOrder k = (treesLeOrder k).filter fun t ↦ t.order = k := by rfl
@[simp, grind =] theorem mem_treesOfOrder {t : RootedTree} {k : ℕ} :
    t ∈ treesOfOrder k ↔ t.order = k := by
  simp only [treesOfOrder, Finset.mem_filter, mem_treesLeOrder]
  exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hk.le, hk⟩⟩
@[simp, grind =] theorem treesOfOrder_zero : treesOfOrder 0 = ∅ := by ext t; simp [order_ne_zero]
@[simp, grind =] theorem treesOfOrder_one : treesOfOrder 1 = {tau} := by ext t; simp

/-! ### Tree Symmetry Factor and Automorphism Group Cardinality -/

/-- Natural-number symmetry factor `σ_ℕ(t)` of an unlabelled rooted tree `t`. -/
def RootedTree.symmetryNat : RootedTree → ℕ :=
  WellFounded.fix (measure RootedTree.order).wf fun t rec ↦
    ∏ u ∈ t.children.toFinset.attach,
      (t.children.count u.1).factorial *
        rec u.1 (order_lt_of_mem_children (Multiset.mem_toFinset.mp u.2)) ^ (t.children.count u.1)
/-- Decomposition of `t.symmetryNat` over distinct immediate child subtrees of `t`. -/
theorem RootedTree.symmetryNat_children (t : RootedTree) :
    t.symmetryNat =
      ∏ u ∈ t.children.toFinset,
        (t.children.count u).factorial * u.symmetryNat ^ (t.children.count u) := by
  conv_lhs => rw [RootedTree.symmetryNat, WellFounded.fix_eq]
  exact Finset.prod_attach t.children.toFinset fun u ↦
    (t.children.count u).factorial * u.symmetryNat ^ (t.children.count u)
/-- Recursive formula for the integer symmetry factor of a grafted multiset `[f]`. -/
theorem symmetryNat_graft (f : Multiset RootedTree) :
    (graft f).symmetryNat =
      ∏ u ∈ f.toFinset, (f.count u).factorial * u.symmetryNat ^ (f.count u) := by
  rw [(graft f).symmetryNat_children, children_graft]
@[simp, grind =] theorem symmetryNat_tau : tau.symmetryNat = 1 := by
  rw [tau_def, symmetryNat_graft]; simp
@[simp, grind =] theorem symmetryNat_graft_singleton (t : RootedTree) :
    (graft {t}).symmetryNat = t.symmetryNat := by rw [symmetryNat_graft]; simp
/-- Product formula for `(graft (∑ i, k i • {t i})).symmetryNat` when `t` is injective. -/
theorem symmetryNat_graft_sum_smul {m : ℕ} (t : Fin m → RootedTree)
    (ht : Function.Injective t) (k : Fin m → ℕ) :
    (graft (∑ i, k i • ({t i} : Multiset RootedTree))).symmetryNat =
      ∏ i, (k i).factorial * (t i).symmetryNat ^ (k i) := by
  let f : Multiset RootedTree := ∑ i : Fin m, k i • ({t i} : Multiset RootedTree)
  have hsub : f.toFinset ⊆ Finset.univ.image t := fun u hu ↦ by
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp (Multiset.mem_toFinset.mp hu)
    simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2.symm⟩
  have hcount : ∀ i : Fin m, f.count (t i) = k i := fun i ↦ by
    simp only [f, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [ht.ne hji.symm])
      fun hi ↦ (hi (Finset.mem_univ i)).elim]; simp
  rw [symmetryNat_graft]
  change (∏ u ∈ f.toFinset, (f.count u).factorial * u.symmetryNat ^ (f.count u)) = _
  rw [Finset.prod_subset hsub]
  · rw [Finset.prod_image fun _ _ _ _ hij ↦ ht hij]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hcount i]
  · intro u _ hun; simp [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hun)]
/-- Every rooted tree has strictly positive integer symmetry factor `σ_ℕ(t) ≥ 1`. -/
theorem symmetryNat_pos (t : RootedTree) : 0 < t.symmetryNat := by
  induction t using RootedTree.induction_on with
  | step f ih =>
    rw [symmetryNat_graft]
    refine Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_)
    exact (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (ih u (Multiset.mem_toFinset.mp hu)) _)).ne'
/-- Real-valued symmetry factor `σ(t) ∈ ℝ` of an unlabelled rooted tree `t`. -/
def RootedTree.symmetry (t : RootedTree) : ℝ := (t.symmetryNat : ℝ)
/-- Definitional cast equation `t.symmetry = (t.symmetryNat : ℝ)`. -/
theorem symmetry_def (t : RootedTree) : t.symmetry = (t.symmetryNat : ℝ) := by rfl
@[simp, grind =] theorem symmetry_tau : tau.symmetry = 1 := by simp [symmetry_def]
@[simp, grind =] theorem symmetry_graft_singleton (t : RootedTree) :
    (graft {t}).symmetry = t.symmetry := by simp [symmetry_def]
/-- Recursive formula for the real symmetry factor of a grafted multiset `[f]`. -/
theorem symmetry_graft (f : Multiset RootedTree) :
    (graft f).symmetry =
      ∏ u ∈ f.toFinset, ((f.count u).factorial : ℝ) * u.symmetry ^ (f.count u) := by
  simp only [symmetry_def, symmetryNat_graft, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]
/-- Product formula for `(graft (∑ i, k i • {t i})).symmetry` when `t` is injective. -/
theorem symmetry_graft_sum_smul {m : ℕ} (t : Fin m → RootedTree)
    (ht : Function.Injective t) (k : Fin m → ℕ) :
    (graft (∑ i, k i • ({t i} : Multiset RootedTree))).symmetry =
      ∏ i, ((k i).factorial : ℝ) * (t i).symmetry ^ (k i) := by
  simp only [symmetry_def, symmetryNat_graft_sum_smul t ht k,
    Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]
/-- Every rooted tree has strictly positive real symmetry factor `0 < σ(t)`. -/
theorem symmetry_pos (t : RootedTree) : 0 < t.symmetry := Nat.cast_pos.mpr (symmetryNat_pos t)
/-- The real symmetry factor `σ(t)` of any rooted tree is nonzero. -/
theorem symmetry_ne_zero (t : RootedTree) : t.symmetry ≠ 0 := (symmetry_pos t).ne'
private def arborescenceAutCongr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) : ArborescenceAut T₁ ≃ ArborescenceAut T₂ where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
private lemma multiset_map_sigma_toFinset (f : Multiset RootedTree) :
    (Finset.univ : Finset (Σ u : ↥f.toFinset, Fin (f.count u.1))).val.map (fun p ↦ p.1.1) = f := by
  ext x; rw [Multiset.count_map]
  change #(Finset.univ.filter fun p : Σ u : ↥f.toFinset, Fin (f.count u.1) ↦ x = p.1.1) = f.count x
  by_cases hx : x ∈ f.toFinset
  · refine (Finset.card_bij (fun (p : Σ u : ↥f.toFinset, Fin (f.count u.1)) hp ↦
        Fin.cast (by rw [(Finset.mem_filter.mp hp).2]) p.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin _)
    · intro ⟨u₁, k₁⟩ hp₁ ⟨u₂, k₂⟩ hp₂ hk
      cases Subtype.ext ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      congr; simpa [Fin.ext_iff] using congrArg Fin.val hk
    · intro k _; exact ⟨⟨⟨x, hx⟩, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · rw [Finset.card_eq_zero.mpr, Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx)]
    rw [Finset.filter_eq_empty_iff]; rintro ⟨⟨_, hu⟩, _⟩ _ rfl; exact hx hu

private noncomputable def blockGraftAutEquiv (f : Multiset RootedTree) :
    ArborescenceAut
      (FiniteArborescence.graftFamily
        fun p : (Σ u : ↥f.toFinset, Fin (f.count u.1)) ↦ p.1.1.toArborescence) ≃
      ∀ u : ↥f.toFinset,
        Equiv.Perm (Fin (f.count u.1)) ×
          (Fin (f.count u.1) → ArborescenceAut u.1.toArborescence) := by
  let ι := Σ u : ↥f.toFinset, Fin (f.count u.1)
  let F : ∀ p : ι, FiniteArborescence p.1.1.Vertex := fun p ↦ p.1.1.toArborescence
  let mkAut : (∀ u : ↥f.toFinset, Equiv.Perm (Fin (f.count u.1)) ×
      (Fin (f.count u.1) → ArborescenceAut u.1.toArborescence)) →
      ArborescenceAut (FiniteArborescence.graftFamily F) := fun data ↦
    graftFamilyCongr (Equiv.sigmaCongrRight fun u ↦ (data u).1) fun ⟨u, k⟩ ↦ (data u).2 k
  refine (Equiv.ofBijective mkAut ⟨?_, ?_⟩).symm
  · intro d₁ d₂ hd; funext u; apply Prod.ext
    · ext k
      have heq := congrArg (fun φ : ArborescenceAut (FiniteArborescence.graftFamily F) ↦
        φ (Sum.inr ⟨⟨u, k⟩, u.1.toArborescence.root⟩)) hd
      exact congrArg Fin.val (eq_of_heq
        (Sigma.mk.inj_iff.mp (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1).2)
    · funext k; ext v
      have heq := congrArg (fun φ : ArborescenceAut (FiniteArborescence.graftFamily F) ↦
        φ (Sum.inr ⟨⟨u, k⟩, v⟩)) hd
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2
  · intro φ
    obtain ⟨eIdx, eSub, rfl⟩ := graftFamily_aut_surj F φ
    have hfst : ∀ p : ι, (eIdx p).1 = p.1 := fun p ↦ by
      have htree := (nonempty_arborescenceEquiv_iff _ _).mp ⟨eSub p⟩
      rw [toRootedTree_toArborescence, toRootedTree_toArborescence] at htree
      exact Subtype.ext htree.symm
    let pFun : ∀ u : ↥f.toFinset, Fin (f.count u.1) → Fin (f.count u.1) :=
      fun u k ↦ Fin.cast (by rw [hfst ⟨u, k⟩]) (eIdx ⟨u, k⟩).2
    have hσ_eq : ∀ u k, eIdx ⟨u, k⟩ = (⟨u, pFun u k⟩ : ι) := fun u k ↦ by
      rcases hsp : eIdx ⟨u, k⟩ with ⟨u', k'⟩
      have hu' : u' = u := by have := hfst ⟨u, k⟩; rwa [hsp] at this
      subst hu'; congr; apply Fin.ext; change (k' : ℕ) = ((eIdx ⟨u', k⟩).2 : ℕ); rw [hsp]
    let permU : ∀ u : ↥f.toFinset, Equiv.Perm (Fin (f.count u.1)) := fun u ↦
      Equiv.ofBijective (pFun u) (Finite.injective_iff_bijective.mp fun k₁ k₂ hk ↦ by
        have h : eIdx ⟨u, k₁⟩ = eIdx ⟨u, k₂⟩ := by rw [hσ_eq, hσ_eq, hk]
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eIdx.injective h)).2)
    let autU : ∀ (u : ↥f.toFinset) (k : Fin (f.count u.1)),
        ArborescenceAut u.1.toArborescence := fun u k ↦ cast (by rw [hσ_eq u k]) (eSub ⟨u, k⟩)
    refine ⟨fun u ↦ (permU u, autU u), ?_⟩; ext x; rcases x with ⟨⟩ | ⟨⟨u, k⟩, v⟩
    · rfl
    · have hcast : ∀ (q : ι) (hq : q = (⟨u, pFun u k⟩ : ι))
          (e' : ArborescenceEquiv u.1.toArborescence q.1.1.toArborescence),
          (Sum.inr ⟨⟨u, pFun u k⟩,
            (cast (by rw [hq]) e' : ArborescenceAut u.1.toArborescence) v⟩ :
              Unit ⊕ Σ p : ι, p.1.1.Vertex) = Sum.inr ⟨q, e' v⟩ := by rintro _ rfl _; rfl
      exact hcast (eIdx ⟨u, k⟩) (hσ_eq u k) (eSub ⟨u, k⟩)

/-- For every finite directed out-arborescence `T`, `Fintype.card (ArborescenceAut T)` equals
`T.toRootedTree.symmetryNat`. -/
theorem card_arborescenceAut_eq_symmetryNat {V : Type*} [Fintype V] (T : FiniteArborescence V) :
    Fintype.card (ArborescenceAut T) = T.toRootedTree.symmetryNat := by
  have hmain : ∀ t : RootedTree,
      Fintype.card (ArborescenceAut t.toArborescence) = t.symmetryNat := fun t ↦ by
    induction t using RootedTree.induction_on with
    | step f ih =>
      let ι := Σ u : ↥f.toFinset, Fin (f.count u.1)
      let G := FiniteArborescence.graftFamily fun p : ι ↦ p.1.1.toArborescence
      have hG : G.toRootedTree = (graft f).toArborescence.toRootedTree := by
        rw [toRootedTree_toArborescence, toRootedTree_graftFamily]
        simp only [toRootedTree_toArborescence]; rw [multiset_map_sigma_toFinset]
      obtain ⟨eG⟩ := (nonempty_arborescenceEquiv_iff (graft f).toArborescence G).mpr hG.symm
      rw [Fintype.card_congr (arborescenceAutCongr eG),
        Fintype.card_congr (blockGraftAutEquiv f), Fintype.card_pi, symmetryNat_graft]
      have hprod : (∏ u : ↥f.toFinset, Fintype.card (Equiv.Perm (Fin (f.count u.1)) ×
          (Fin (f.count u.1) → ArborescenceAut u.1.toArborescence))) =
          ∏ u ∈ f.toFinset.attach, (f.count u.1).factorial * u.1.symmetryNat ^ (f.count u.1) :=
        Finset.prod_congr rfl fun u _ ↦ by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
            ih u.1 (Multiset.mem_toFinset.mp u.2)]
      exact hprod.trans (Finset.prod_attach f.toFinset fun u ↦
        (f.count u).factorial * u.symmetryNat ^ (f.count u))
  obtain ⟨eT⟩ := nonempty_arborescenceEquiv_toArborescence T
  rw [Fintype.card_congr (arborescenceAutCongr eT), hmain]

/-! ### Forests, Forest Space, Butcher Space, Derivative Map, and Homomorphic Extension -/

/-- A Butcher forest: a finite multiset of unlabelled rooted trees. -/
abbrev Forest : Type := Multiset RootedTree
/-- Total vertex order `|f| = ∑_{t ∈ f} |t|` of a forest `f`. -/
def forestOrder (f : Forest) : ℕ := (f.map RootedTree.order).sum
/-- Definitional unfolding of `forestOrder`. -/
theorem forestOrder_def (f : Forest) : forestOrder f = (f.map RootedTree.order).sum := by rfl
@[simp, grind =] theorem forestOrder_zero : forestOrder 0 = 0 := by rfl
@[simp, grind =] theorem forestOrder_add (f₁ f₂ : Forest) :
    forestOrder (f₁ + f₂) = forestOrder f₁ + forestOrder f₂ := by simp [forestOrder_def]
@[simp, grind =] theorem forestOrder_singleton (t : RootedTree) :
    forestOrder {t} = t.order := by simp [forestOrder_def]
@[simp, grind =] theorem forestOrder_nsmul (n : ℕ) (f : Forest) :
    forestOrder (n • f) = n * forestOrder f := by
  induction n with
  | zero => simp | succ n ih => rw [succ_nsmul, forestOrder_add, ih, Nat.succ_mul, add_comm]
/-- The order of a grafted tree `[f]` equals `1 + forestOrder f`. -/
theorem order_graft_eq_forestOrder (f : Forest) : (graft f).order = 1 + forestOrder f :=
  order_graft f
@[simp, grind =] theorem forestOrder_eq_zero_iff {f : Forest} : forestOrder f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf ▸ forestOrder_zero⟩
  by_contra hne; obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne
  rw [forestOrder_def, ← Multiset.cons_erase hu, Multiset.map_cons, Multiset.sum_cons] at h
  have := order_pos u; omega

/-- The commutative unital forest `ℝ`-algebra `𝐅 = ℝ[Forest]`. -/
abbrev ForestSpace : Type := AddMonoidAlgebra ℝ Forest
/-- Basis embedding sending a forest `f` to its basis monomial `1 · f` in `ForestSpace`. -/
def ofForest (f : Forest) : ForestSpace := AddMonoidAlgebra.single f 1
/-- Definitional unfolding of `ofForest`. -/
theorem ofForest_def (f : Forest) : ofForest f = AddMonoidAlgebra.single f 1 := by rfl
/-- Generator embedding sending a rooted tree `t` to its singleton-forest basis element. -/
def ofTree (t : RootedTree) : ForestSpace := ofForest {t}
/-- Definitional unfolding of `ofTree`. -/
theorem ofTree_def (t : RootedTree) : ofTree t = ofForest {t} := by rfl
@[simp, grind =] theorem ofForest_zero : ofForest 0 = 1 := AddMonoidAlgebra.one_def.symm
@[simp, grind =] theorem ofForest_add (f₁ f₂ : Forest) :
    ofForest (f₁ + f₂) = ofForest f₁ * ofForest f₂ := by
  simp [ofForest_def, AddMonoidAlgebra.single_mul_single]
@[simp] theorem ofForest_singleton (t : RootedTree) : ofForest {t} = ofTree t := by rfl
@[simp, grind =] theorem ofForest_nsmul (n : ℕ) (f : Forest) :
    ofForest (n • f) = ofForest f ^ n := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, ofForest_add, ih, pow_succ]
@[simp] theorem ofForest_ne_zero (f : Forest) : ofForest f ≠ 0 := by simp [ofForest_def]
@[simp] theorem ofTree_ne_zero (t : RootedTree) : ofTree t ≠ 0 := ofForest_ne_zero {t}
@[simp, grind =] theorem ofForest_inj {f₁ f₂ : Forest} : ofForest f₁ = ofForest f₂ ↔ f₁ = f₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg ofForest h⟩
  have hc := congrArg (fun x : ForestSpace ↦ x.coeff f₁) h
  by_contra hne; simp [ofForest_def, hne, eq_comm] at hc
@[simp, grind =] theorem ofTree_inj {t₁ t₂ : RootedTree} : ofTree t₁ = ofTree t₂ ↔ t₁ = t₂ := by
  rw [ofTree_def, ofTree_def, ofForest_inj, Multiset.singleton_inj]

/-- The real vector space `mathsf{B}^*` of B-series coefficient maps `Option RootedTree → ℝ`. -/
abbrev BSeriesMap : Type := Option RootedTree → ℝ
/-- The affine hyperplane `mathsf{B} = {a ∈ mathsf{B}^* | a(∅) = 1}` of normalized B-series
characters inside `BSeriesMap`. -/
def butcherSpace : AffineSubspace ℝ BSeriesMap where
  carrier := {a : BSeriesMap | a none = 1}
  smul_vsub_vadd_mem' c {p₁ p₂ p₃} h₁ h₂ h₃ := by
    change (c • (p₁ - p₂) + p₃) none = 1; simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
    simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h₁, h₂, h₃]
@[simp, grind =] theorem mem_butcherSpace {a : BSeriesMap} : a ∈ butcherSpace ↔ a none = 1 :=
  Iff.rfl
/-- The normalized Butcher hyperplane `butcherSpace` is nonempty. -/
theorem butcherSpace_nonempty : (butcherSpace : Set BSeriesMap).Nonempty :=
  ⟨fun | none => 1 | some _ => 0, rfl⟩
/-- Nonempty subtype instance on `butcherSpace`. -/
instance instNonemptyButcherSpace : Nonempty butcherSpace := butcherSpace_nonempty.to_subtype

/-- The derivative-shifted B-series map `aD`, sending `none ↦ 0` and `some [t₁ ⋯ tₘ] ↦
∏_{i=1}^m a(some tᵢ)`. -/
def derivMap (a : BSeriesMap) : BSeriesMap
  | none => 0 | some t => (t.children.map fun u ↦ a (some u)).prod
/-- Definitional unfolding of `derivMap`. -/
theorem derivMap_def (a : BSeriesMap) :
    derivMap a = fun | none => 0 | some t => (t.children.map fun u ↦ a (some u)).prod := by rfl
@[simp, grind =] theorem derivMap_none (a : BSeriesMap) : derivMap a none = 0 := by rfl
@[simp, grind =] theorem derivMap_some_graft (a : BSeriesMap) (f : Forest) :
    derivMap a (some (graft f)) = (f.map fun u ↦ a (some u)).prod := by simp [derivMap]
@[simp, grind =] theorem derivMap_some_tau (a : BSeriesMap) : derivMap a (some tau) = 1 := by
  simp [derivMap]

/-- Multiplicative monoid homomorphism `Multiplicative Forest →* ℝ` induced by `a : BSeriesMap`. -/
def forestMonoidHom (a : BSeriesMap) : Multiplicative Forest →* ℝ where
  toFun m := (m.toAdd.map fun u ↦ a (some u)).prod
  map_one' := by simp
  map_mul' m₁ m₂ := by simp [toAdd_mul]
/-- Unital `ℝ`-algebra homomorphism `ForestSpace →ₐ[ℝ] ℝ` extending `ofTree t ↦ a (some t)`. -/
def forestEval (a : BSeriesMap) : ForestSpace →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ Forest (forestMonoidHom a)
/-- Definitional unfolding of `forestEval`. -/
theorem forestEval_def (a : BSeriesMap) :
    forestEval a = AddMonoidAlgebra.lift ℝ ℝ Forest (forestMonoidHom a) := by rfl
@[simp, grind =] theorem forestEval_ofForest (a : BSeriesMap) (f : Forest) :
    forestEval a (ofForest f) = (f.map fun u ↦ a (some u)).prod := by
  rw [forestEval_def, ofForest_def, AddMonoidAlgebra.lift_single, one_smul]; rfl
@[simp, grind =] theorem forestEval_ofTree (a : BSeriesMap) (t : RootedTree) :
    forestEval a (ofTree t) = a (some t) := by rw [ofTree_def, forestEval_ofForest]; simp
/-- On basis forests, `forestEval a (ofForest f)` agrees with `derivMap a (some (graft f))`. -/
theorem forestEval_ofForest_eq_derivMap (a : BSeriesMap) (f : Forest) :
    forestEval a (ofForest f) = derivMap a (some (graft f)) := by
  rw [forestEval_ofForest, derivMap_some_graft]
/-- For a normalized Butcher character `a ∈ butcherSpace`, `forestEval a 1 = a none`. -/
theorem forestEval_one_eq_apply_none {a : BSeriesMap} (ha : a ∈ butcherSpace) :
    forestEval a 1 = a none := by rw [map_one, mem_butcherSpace.mp ha]
/-- Any unital `ℝ`-algebra homomorphism `Φ : ForestSpace →ₐ[ℝ] ℝ` agreeing with `a` on all
generator trees `ofTree t` equals `forestEval a`. -/
theorem forestSpace_algHom_eq_forestEval {a : BSeriesMap} {Φ : ForestSpace →ₐ[ℝ] ℝ}
    (hΦ : ∀ t : RootedTree, Φ (ofTree t) = a (some t)) : Φ = forestEval a := by
  have hforest : ∀ f : Forest, Φ (ofForest f) = (f.map fun u ↦ a (some u)).prod := fun f ↦ by
    induction f using Multiset.induction_on with
    | empty => rw [ofForest_zero, map_one]; rfl
    | cons t g ih =>
      have hcons : ofForest (t ::ₘ g) = ofTree t * ofForest g := by
        rw [← Multiset.singleton_add, ofForest_add, ofForest_singleton]
      rw [hcons, map_mul, hΦ t, ih, Multiset.map_cons, Multiset.prod_cons]
  apply (AddMonoidAlgebra.lift ℝ ℝ Forest).symm.injective
  apply MonoidHom.ext; intro m
  change Φ (ofForest m.toAdd) = forestEval a (ofForest m.toAdd)
  rw [hforest, forestEval_ofForest]

/-- Unique homomorphic extension property of `ForestSpace`: for any `a : BSeriesMap`, there exists
a unique unital `ℝ`-algebra homomorphism `Φ : ForestSpace →ₐ[ℝ] ℝ` sending `ofTree t ↦ a (some t)`
for every `t : RootedTree`. -/
theorem existsUnique_forestSpace_algHom (a : BSeriesMap) :
    ∃! Φ : ForestSpace →ₐ[ℝ] ℝ, ∀ t : RootedTree, Φ (ofTree t) = a (some t) :=
  ⟨forestEval a, forestEval_ofTree a, fun _ hΦ ↦ forestSpace_algHom_eq_forestEval hΦ⟩

end PaperLib.NumericalAnalysis.BSeries
