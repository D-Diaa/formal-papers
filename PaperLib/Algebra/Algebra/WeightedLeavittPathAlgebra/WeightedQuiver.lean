module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic

import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Weighted Quivers, Coverings, Reduced Paths, Universal Covers, and Path Lengths

Weighted quivers, row-finiteness, vertex weights, immersions and coverings, associated unweighted
quivers, reduced paths in symmetric quivers with free-group uniqueness, universal covering weighted
quivers, the `ℕ+ →₀ ℤ`-valued path length map, and unweighted/rose models.

## Main declarations

* `PaperLib.Quiver.WeightedQuiver`, `PaperLib.Quiver.IsRowFiniteQuiver`,
  `PaperLib.Quiver.WeightedQuiver.vertexWeight`,
  `PaperLib.Quiver.WeightedQuiver.vertexWeight_eq_zero_iff`,
  `PaperLib.Quiver.WeightedQuiver.exists_arrow_weight_ge`.
* `PaperLib.Prefunctor.IsGraphCovering`, `PaperLib.Prefunctor.IsGraphCovering.edge_surjective`,
  `PaperLib.Quiver.WeightedPrefunctor`, `PaperLib.Quiver.WeightedPrefunctor.IsImmersion`,
  `PaperLib.Quiver.WeightedPrefunctor.IsWeightedCovering`,
  `PaperLib.Quiver.WeightedPrefunctor.IsWeightedCovering.vertexWeight_map`.
* `PaperLib.Quiver.AssociatedQuiver`, `PaperLib.Quiver.AssociatedQuiver.mk`,
  `PaperLib.Quiver.AssociatedQuiver.structEdge`, `PaperLib.Quiver.AssociatedQuiver.tag`,
  `PaperLib.Quiver.AssociatedQuiver.forget`,
  `PaperLib.Quiver.WeightedPrefunctor.mapAssociated`.
* `PaperLib.Quiver.Path.IsReduced`, `PaperLib.Quiver.Path.consReduced`,
  `PaperLib.Quiver.Path.reduce`, `PaperLib.Quiver.Path.reducedMul`,
  `PaperLib.Quiver.Path.toFreeGroup`, `PaperLib.Quiver.Path.eq_of_toFreeGroup_eq_of_isReduced`,
  `PaperLib.Quiver.Path.mapPath_isReduced`.
* `PaperLib.Quiver.UniversalCover`, `PaperLib.Quiver.universalCoverMap`,
  `PaperLib.Quiver.universalCoverMap_isCovering`,
  `PaperLib.Quiver.universalCoverMap_isWeightedCovering`,
  `PaperLib.Quiver.isTree_universalCover`, `PaperLib.Quiver.UniversalCover.isWeaklyConnected`.
* `PaperLib.Quiver.arrowLength`, `PaperLib.Quiver.pathLength`,
  `PaperLib.Quiver.pathLength_reducedMul`, `PaperLib.Quiver.pathLength_mapPath_symmetrify`,
  `PaperLib.Quiver.UnweightedQuiver`, `PaperLib.Quiver.WeightedRose`.
-/

public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Weighted quivers, row-finiteness, and vertex weights -/

namespace PaperLib.Quiver

open _root_.Quiver

/-- A weighted quiver is a quiver equipped with a positive natural-number weight on each arrow. -/
class WeightedQuiver (V : Type u) extends _root_.Quiver.{v} V where
  /-- Positive integer weight attached to each arrow. -/
  weight : ∀ {a b : V}, (a ⟶ b) → ℕ
  /-- Every arrow has strictly positive weight. -/
  weight_pos : ∀ {a b : V} (e : a ⟶ b), 0 < weight e

/-- A quiver is row-finite if every vertex has a finite outgoing star `Quiver.Star v`. -/
class IsRowFiniteQuiver (V : Type u) [_root_.Quiver.{v} V] : Prop where
  /-- Every vertex has a finite outgoing star. -/
  finite_star : ∀ v : V, Finite (Star v)
namespace IsRowFiniteQuiver
/-- In a row-finite quiver, the outgoing star at every vertex is finite. -/
instance instFiniteStar {V : Type u} [_root_.Quiver.{v} V] [IsRowFiniteQuiver V] (v : V) :
    Finite (Star v) := finite_star v

/-- Every quiver with finitely many vertices and finite hom-types is row-finite. -/
instance of_finite {V : Type u} [_root_.Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] :
    IsRowFiniteQuiver V where
  finite_star v := by
    have := Fintype.ofFinite V; have (b : V) := Fintype.ofFinite (v ⟶ b)
    exact Finite.of_fintype (Star v)
end IsRowFiniteQuiver
namespace WeightedQuiver
variable {V : Type u} [WeightedQuiver.{v} V] [IsRowFiniteQuiver V]
/-- Vertex weight `w(a)`: supremum of weights of arrows leaving `a` (`0` at sinks). -/
noncomputable def vertexWeight (a : V) : ℕ :=
  let _ := Fintype.ofFinite (Star a); Finset.univ.sup fun e : Star a ↦ weight e.2

/-- Definitional unfolding of `PaperLib.Quiver.WeightedQuiver.vertexWeight`. -/
theorem vertexWeight_def (a : V) : vertexWeight a =
    let _ := Fintype.ofFinite (Star a); Finset.univ.sup fun e : Star a ↦ weight e.2 := by rfl

/-- Every arrow emitted by `a` has weight at most `vertexWeight a`. -/
theorem weight_le_vertexWeight {a b : V} (e : a ⟶ b) : weight e ≤ vertexWeight a := by
  rw [vertexWeight_def]; let _ := Fintype.ofFinite (Star a)
  exact Finset.le_sup (f := fun x : Star a ↦ weight x.2) (Finset.mem_univ (_root_.Quiver.Star.mk e))

/-- The vertex weight at `a` is at most `n` iff every arrow leaving `a` has weight at most `n`. -/
theorem vertexWeight_le_iff {a : V} {n : ℕ} :
    vertexWeight a ≤ n ↔ ∀ {b : V} (e : a ⟶ b), weight e ≤ n := by
  rw [vertexWeight_def]; let _ := Fintype.ofFinite (Star a)
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h b e ↦ h (_root_.Quiver.Star.mk e), fun h x ↦ h x.2⟩

/-- A vertex in a row-finite weighted quiver has vertex weight `0` iff it is a sink. -/
@[simp, grind =] theorem vertexWeight_eq_zero_iff {a : V} :
    vertexWeight a = 0 ↔ TauCeti.Quiver.IsSink a := by
  rw [TauCeti.Quiver.isSink_iff]
  refine ⟨fun h b ↦ ⟨fun e ↦ ?_⟩, fun h ↦ ?_⟩
  · have hpos := weight_pos e; have hle : weight e ≤ 0 := h ▸ weight_le_vertexWeight e; omega
  · exact Nat.le_zero.mp (vertexWeight_le_iff.mpr fun {b} e ↦ (h b).elim e)

/-- A vertex in a row-finite weighted quiver has positive vertex weight iff it is not a sink. -/
@[simp, grind =] theorem vertexWeight_pos_iff {a : V} :
    0 < vertexWeight a ↔ ¬ TauCeti.Quiver.IsSink a :=
  Nat.pos_iff_ne_zero.trans (not_congr vertexWeight_eq_zero_iff)

/-- Every `i` with `1 ≤ i ≤ vertexWeight a` is bounded above by the weight of an outgoing arrow. -/
theorem exists_arrow_weight_ge {a : V} {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ vertexWeight a) :
    ∃ (b : V) (e : a ⟶ b), i ≤ weight e := by
  have hns : ¬ TauCeti.Quiver.IsSink a :=
    vertexWeight_pos_iff.mp (lt_of_lt_of_le (Nat.succ_pos 0) (le_trans hi₁ hi₂))
  rw [TauCeti.Quiver.isSink_iff] at hns; push Not at hns; obtain ⟨b₀, ⟨e₀⟩⟩ := hns
  let _ := Fintype.ofFinite (Star a)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨_root_.Quiver.Star.mk e₀, Finset.mem_univ _⟩ (fun y : Star a ↦ weight y.2)
  exact ⟨x.1, x.2, hx ▸ hi₂⟩
end WeightedQuiver
end PaperLib.Quiver

/-! ### 2. Graph coverings and weighted prefunctors -/

namespace PaperLib.Prefunctor

open _root_.Quiver _root_.Prefunctor

variable {F : Type u₁} [_root_.Quiver.{v₁} F] {G : Type u₂} [_root_.Quiver.{v₂} G]
  {H : Type u₃} [_root_.Quiver.{v₃} H]
/-- A graph covering: a vertex-surjective prefunctor bijective on every star and costar. -/
def IsGraphCovering (ψ : F ⥤q G) : Prop := Function.Surjective ψ.obj ∧ ψ.IsCovering

theorem isGraphCovering_def (ψ : F ⥤q G) :
    IsGraphCovering ψ = (Function.Surjective ψ.obj ∧ ψ.IsCovering) := by rfl

@[simp, grind =] theorem isGraphCovering_iff {ψ : F ⥤q G} :
    IsGraphCovering ψ ↔ Function.Surjective ψ.obj ∧ ψ.IsCovering := by rfl

/-- A graph covering is surjective on arrows (viewed as total triples `⟨a, b, e⟩`). -/
theorem IsGraphCovering.edge_surjective {ψ : F ⥤q G} (hψ : IsGraphCovering ψ) :
    Function.Surjective fun x : Σ a b : F, a ⟶ b ↦
      (⟨ψ.obj x.1, ψ.obj x.2.1, ψ.map x.2.2⟩ : Σ a b : G, a ⟶ b) := by
  rintro ⟨a, b, e⟩; obtain ⟨a', rfl⟩ := hψ.1 a
  obtain ⟨⟨b', e'⟩, h⟩ := (hψ.2.star_bijective a').2 (_root_.Quiver.Star.mk e)
  simp only [star_apply, Sigma.mk.inj_iff] at h; obtain ⟨rfl, he⟩ := h
  exact ⟨⟨a', b', e'⟩, Sigma.ext rfl (heq_of_eq (Sigma.ext rfl he))⟩

/-- The identity prefunctor is a graph covering. -/
theorem isGraphCovering_id (V : Type u) [_root_.Quiver.{v} V] : IsGraphCovering (𝟭q V) :=
  ⟨Function.surjective_id, ⟨fun _ ↦ Function.bijective_id, fun _ ↦ Function.bijective_id⟩⟩

/-- Graph coverings are closed under composition. -/
theorem IsGraphCovering.comp {φ : F ⥤q G} {ψ : G ⥤q H}
    (hφ : IsGraphCovering φ) (hψ : IsGraphCovering ψ) : IsGraphCovering (φ ⋙q ψ) :=
  ⟨hψ.1.comp hφ.1, _root_.Prefunctor.IsCovering.comp φ ψ hφ.2 hψ.2⟩

/-- Row-finiteness pulls back along any quiver covering `ψ : F ⥤q G`. -/
theorem IsCovering.isRowFiniteQuiver {ψ : F ⥤q G} (hψ : ψ.IsCovering)
    [PaperLib.Quiver.IsRowFiniteQuiver G] : PaperLib.Quiver.IsRowFiniteQuiver F where
  finite_star v := Finite.of_equiv (_root_.Quiver.Star (ψ.obj v))
    (Equiv.ofBijective (ψ.star v) (hψ.star_bijective v)).symm
end PaperLib.Prefunctor

namespace PaperLib.Quiver

open _root_.Quiver

/-- A morphism of weighted quivers is a prefunctor preserving arrow weights. -/
@[ext] structure WeightedPrefunctor (T : Type u₁) [WeightedQuiver.{v₁} T]
    (E : Type u₂) [WeightedQuiver.{v₂} E] extends T ⥤q E where
  /-- Arrow weights are preserved under `map`. -/
  map_weight : ∀ {a b : T} (e : a ⟶ b),
    WeightedQuiver.weight (toPrefunctor.map e) = WeightedQuiver.weight e

namespace WeightedPrefunctor
variable {T : Type u₁} [WeightedQuiver.{v₁} T] {E : Type u₂} [WeightedQuiver.{v₂} E]
  {G : Type u₃} [WeightedQuiver.{v₃} G]
@[simp, grind =] theorem weight_map (φ : WeightedPrefunctor T E) {a b : T} (e : a ⟶ b) :
    WeightedQuiver.weight (φ.map e) = WeightedQuiver.weight e := φ.map_weight e

/-- The identity weighted prefunctor on a weighted quiver `E`. -/
@[expose] def id (E : Type u) [WeightedQuiver.{v} E] : WeightedPrefunctor E E where
  toPrefunctor := 𝟭q E; map_weight _ := rfl

theorem id_def (E : Type u) [WeightedQuiver.{v} E] : (id E).toPrefunctor = 𝟭q E := rfl

@[simp, grind =] theorem id_obj (a : E) : (id E).obj a = a := rfl

@[simp, grind =] theorem id_map {a b : E} (e : a ⟶ b) : (id E).map e = e := rfl

/-- Composition of weighted prefunctors. -/
@[expose] def comp (φ : WeightedPrefunctor T E) (ψ : WeightedPrefunctor E G) :
    WeightedPrefunctor T G where
  toPrefunctor := φ.toPrefunctor ⋙q ψ.toPrefunctor
  map_weight e := (ψ.map_weight (φ.map e)).trans (φ.map_weight e)

theorem comp_def (φ : WeightedPrefunctor T E) (ψ : WeightedPrefunctor E G) :
    (φ.comp ψ).toPrefunctor = φ.toPrefunctor ⋙q ψ.toPrefunctor := rfl

@[simp, grind =] theorem comp_obj (φ : WeightedPrefunctor T E) (ψ : WeightedPrefunctor E G)
    (a : T) : (φ.comp ψ).obj a = ψ.obj (φ.obj a) := rfl

@[simp, grind =] theorem comp_map (φ : WeightedPrefunctor T E) (ψ : WeightedPrefunctor E G)
    {a b : T} (e : a ⟶ b) : (φ.comp ψ).map e = ψ.map (φ.map e) := rfl

@[simp, grind =] theorem comp_id (φ : WeightedPrefunctor T E) : φ.comp (id E) = φ :=
  WeightedPrefunctor.ext rfl HEq.rfl

@[simp, grind =] theorem id_comp (φ : WeightedPrefunctor T E) : (id T).comp φ = φ :=
  WeightedPrefunctor.ext rfl HEq.rfl

@[simp, grind =] theorem comp_assoc {H : Type*} [WeightedQuiver H] (φ : WeightedPrefunctor T E)
    (ψ : WeightedPrefunctor E G) (χ : WeightedPrefunctor G H) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := WeightedPrefunctor.ext rfl HEq.rfl

/-- A weighted prefunctor is an *immersion* if it is injective on every outgoing star. -/
def IsImmersion (φ : WeightedPrefunctor T E) : Prop :=
  ∀ a : T, Function.Injective (φ.toPrefunctor.star a)

theorem isImmersion_def (φ : WeightedPrefunctor T E) :
    φ.IsImmersion = ∀ a : T, Function.Injective (φ.toPrefunctor.star a) := by rfl

@[grind =] theorem isImmersion_iff {φ : WeightedPrefunctor T E} :
    φ.IsImmersion ↔ ∀ a : T, Function.Injective (φ.toPrefunctor.star a) := by rfl

/-- The identity weighted prefunctor is an immersion. -/
theorem isImmersion_id (E : Type u) [WeightedQuiver.{v} E] : (id E).IsImmersion :=
  fun _ ↦ Function.injective_id

/-- Immersions of weighted quivers are closed under composition. -/
theorem IsImmersion.comp {φ : WeightedPrefunctor T E} {ψ : WeightedPrefunctor E G}
    (hφ : φ.IsImmersion) (hψ : ψ.IsImmersion) : (φ.comp ψ).IsImmersion :=
  fun a ↦ (hψ (φ.obj a)).comp (hφ a)

/-- A weighted prefunctor is a *weighted covering* if its underlying prefunctor is a covering. -/
def IsWeightedCovering (φ : WeightedPrefunctor T E) : Prop :=
  PaperLib.Prefunctor.IsGraphCovering φ.toPrefunctor

theorem isWeightedCovering_def (φ : WeightedPrefunctor T E) :
    φ.IsWeightedCovering = PaperLib.Prefunctor.IsGraphCovering φ.toPrefunctor := by rfl

@[simp, grind =] theorem isWeightedCovering_iff {φ : WeightedPrefunctor T E} :
    φ.IsWeightedCovering ↔ PaperLib.Prefunctor.IsGraphCovering φ.toPrefunctor := by rfl

/-- Every weighted covering is an immersion. -/
theorem IsWeightedCovering.isImmersion {φ : WeightedPrefunctor T E} (hφ : φ.IsWeightedCovering) :
    φ.IsImmersion := fun a ↦ (hφ.2.star_bijective a).1

/-- The identity weighted prefunctor is a weighted covering. -/
theorem isWeightedCovering_id (E : Type u) [WeightedQuiver.{v} E] : (id E).IsWeightedCovering :=
  PaperLib.Prefunctor.isGraphCovering_id E

/-- Weighted coverings are closed under composition. -/
theorem IsWeightedCovering.comp {φ : WeightedPrefunctor T E} {ψ : WeightedPrefunctor E G}
    (hφ : φ.IsWeightedCovering) (hψ : ψ.IsWeightedCovering) : (φ.comp ψ).IsWeightedCovering :=
  PaperLib.Prefunctor.IsGraphCovering.comp hφ hψ

/-- A weighted covering preserves vertex weights: `w(φ(a)) = w(a)` for every vertex `a`. -/
theorem IsWeightedCovering.vertexWeight_map [IsRowFiniteQuiver T] [IsRowFiniteQuiver E]
    {φ : WeightedPrefunctor T E} (hφ : φ.IsWeightedCovering) (a : T) :
    WeightedQuiver.vertexWeight (φ.obj a) = WeightedQuiver.vertexWeight a := by
  refine le_antisymm ?_ ?_
  · rw [WeightedQuiver.vertexWeight_le_iff]; intro b e
    obtain ⟨⟨b', e'⟩, h⟩ := (hφ.2.star_bijective a).2 (_root_.Quiver.Star.mk e)
    simp only [_root_.Prefunctor.star_apply, Sigma.mk.inj_iff] at h; obtain ⟨rfl, he⟩ := h
    rw [← eq_of_heq he, φ.map_weight]; exact WeightedQuiver.weight_le_vertexWeight e'
  · rw [WeightedQuiver.vertexWeight_le_iff]; intro b e
    rw [← φ.map_weight e]; exact WeightedQuiver.weight_le_vertexWeight (φ.map e)
end WeightedPrefunctor

/-! ### 3. Associated unweighted quiver `AssociatedQuiver E` -/

/-- The unweighted directed graph `Ê` associated to `E`, replacing each `e` by `weight e` copies. -/
@[expose] def AssociatedQuiver (E : Type u) : Type u := E

namespace AssociatedQuiver
variable {E : Type u} [WeightedQuiver.{v} E]
/-- View a vertex of `E` as a vertex of `AssociatedQuiver E`. -/
@[expose] def ofObj (a : E) : AssociatedQuiver E := a

/-- View a vertex of `AssociatedQuiver E` as a vertex of `E`. -/
@[expose] def toObj (a : AssociatedQuiver E) : E := a

/-- Quiver structure on `AssociatedQuiver E`: pairs `⟨e, i⟩` with `i : Fin (weight e)`. -/
instance instQuiver : _root_.Quiver.{v} (AssociatedQuiver E) where
  Hom a b := Σ e : toObj a ⟶ toObj b, Fin (WeightedQuiver.weight e)

/-- Construct an arrow in `AssociatedQuiver E` from `e : a ⟶ b` and `i : Fin (weight e)`. -/
@[expose] def mk {a b : E} (e : a ⟶ b) (i : Fin (WeightedQuiver.weight e)) :
    ofObj a ⟶ ofObj b := ⟨e, i⟩

theorem mk_def {a b : E} (e : a ⟶ b) (i : Fin (WeightedQuiver.weight e)) : mk e i = ⟨e, i⟩ := rfl

/-- The underlying structure arrow in `E` of an arrow in `AssociatedQuiver E`. -/
@[expose] def structEdge {a b : AssociatedQuiver E} (x : a ⟶ b) : toObj a ⟶ toObj b := x.1

theorem structEdge_def {a b : AssociatedQuiver E} (x : a ⟶ b) : structEdge x = x.1 := rfl

/-- The `1`-based tag `tag(x) ∈ {1, …, weight (structEdge x)}` of an arrow. -/
def tag {a b : AssociatedQuiver E} (x : a ⟶ b) : ℕ := x.2.1 + 1

theorem tag_def {a b : AssociatedQuiver E} (x : a ⟶ b) : tag x = x.2.1 + 1 := by rfl

@[simp, grind =] theorem structEdge_mk {a b : E} (e : a ⟶ b) (i : Fin (WeightedQuiver.weight e)) :
    structEdge (mk e i) = e := rfl

@[simp, grind =] theorem tag_mk {a b : E} (e : a ⟶ b) (i : Fin (WeightedQuiver.weight e)) :
    tag (mk e i) = i.1 + 1 := by rfl

/-- Every arrow in `AssociatedQuiver E` has strictly positive tag. -/
theorem tag_pos {a b : AssociatedQuiver E} (x : a ⟶ b) : 0 < tag x := Nat.succ_pos _

/-- The tag of an arrow in `AssociatedQuiver E` is at most the weight of its structure arrow. -/
theorem tag_le_weight {a b : AssociatedQuiver E} (x : a ⟶ b) :
    tag x ≤ WeightedQuiver.weight (structEdge x) := x.2.2

/-- Extensionality for arrows in `AssociatedQuiver E`. -/
@[ext] theorem hom_ext {a b : AssociatedQuiver E} {x y : a ⟶ b}
    (he : structEdge x = structEdge y) (ht : tag x = tag y) : x = y := by
  rcases x with ⟨ex, ix⟩; rcases y with ⟨ey, iy⟩
  change ex = ey at he; subst he; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj ht)))

/-- The forgetful prefunctor `AssociatedQuiver E ⥤q E` dropping tags. -/
@[expose] def forget (E : Type u) [WeightedQuiver.{v} E] : AssociatedQuiver E ⥤q E where
  obj a := toObj a; map x := structEdge x

theorem forget_def (E : Type u) [WeightedQuiver.{v} E] :
    forget E = ⟨fun a ↦ toObj a, fun x ↦ structEdge x⟩ := rfl

@[simp, grind =] theorem forget_obj (a : AssociatedQuiver E) : (forget E).obj a = toObj a := rfl

@[simp, grind =] theorem forget_map {a b : AssociatedQuiver E} (x : a ⟶ b) :
    (forget E).map x = structEdge x := rfl

/-- Row-finiteness transfers from `E` to `AssociatedQuiver E`. -/
instance instIsRowFiniteQuiver [IsRowFiniteQuiver E] : IsRowFiniteQuiver (AssociatedQuiver E) where
  finite_star a := by
    let e : Star a ≃ Σ p : Star (toObj a), Fin (WeightedQuiver.weight p.2) :=
      (Equiv.sigmaAssoc fun (b : E) (f : toObj a ⟶ b) ↦ Fin (WeightedQuiver.weight f)).symm
    have := Fintype.ofFinite (Star (toObj a))
    have : Finite (Σ p : Star (toObj a), Fin (WeightedQuiver.weight p.2)) := Finite.of_fintype _
    exact Finite.of_equiv _ e.symm
end AssociatedQuiver

namespace WeightedPrefunctor
variable {T : Type u₁} [WeightedQuiver.{v₁} T] {E : Type u₂} [WeightedQuiver.{v₂} E]
  {G : Type u₃} [WeightedQuiver.{v₃} G]
/-- The prefunctor `AssociatedQuiver T ⥤q AssociatedQuiver E` induced by `φ`, preserving tags. -/
@[expose] def mapAssociated (φ : WeightedPrefunctor T E) :
    AssociatedQuiver T ⥤q AssociatedQuiver E where
  obj a := AssociatedQuiver.ofObj (φ.obj (AssociatedQuiver.toObj a))
  map x := AssociatedQuiver.mk (φ.map (AssociatedQuiver.structEdge x))
    (x.2.cast (φ.map_weight (AssociatedQuiver.structEdge x)).symm)

@[simp, grind =] theorem mapAssociated_obj (φ : WeightedPrefunctor T E) (a : AssociatedQuiver T) :
    φ.mapAssociated.obj a = AssociatedQuiver.ofObj (φ.obj (AssociatedQuiver.toObj a)) := rfl

@[simp, grind =] theorem mapAssociated_mk (φ : WeightedPrefunctor T E) {a b : T}
    (e : a ⟶ b) (i : Fin (WeightedQuiver.weight e)) :
    φ.mapAssociated.map (AssociatedQuiver.mk e i) =
      AssociatedQuiver.mk (φ.map e) (i.cast (φ.map_weight e).symm) := rfl

@[simp, grind =] theorem structEdge_mapAssociated (φ : WeightedPrefunctor T E)
    {a b : AssociatedQuiver T} (x : a ⟶ b) :
    AssociatedQuiver.structEdge (φ.mapAssociated.map x) = φ.map (AssociatedQuiver.structEdge x) :=
  rfl

@[simp, grind =] theorem tag_mapAssociated (φ : WeightedPrefunctor T E)
    {a b : AssociatedQuiver T} (x : a ⟶ b) :
    AssociatedQuiver.tag (φ.mapAssociated.map x) = AssociatedQuiver.tag x := by rfl

@[simp, grind =] theorem mapAssociated_id (E : Type u) [WeightedQuiver.{v} E] :
    (id E).mapAssociated = 𝟭q (AssociatedQuiver E) :=
  _root_.Prefunctor.ext (fun _ ↦ rfl) fun _ _ _ ↦ AssociatedQuiver.hom_ext rfl rfl

@[simp, grind =] theorem mapAssociated_comp (φ : WeightedPrefunctor T E)
    (ψ : WeightedPrefunctor E G) :
    (φ.comp ψ).mapAssociated = φ.mapAssociated ⋙q ψ.mapAssociated :=
  _root_.Prefunctor.ext (fun _ ↦ rfl) fun _ _ _ ↦ AssociatedQuiver.hom_ext rfl rfl

private theorem mapAssociated_hom_eq {φ : WeightedPrefunctor T E}
    {a₁ a₂ b₁ b₂ : AssociatedQuiver T} {x₁ : a₁ ⟶ b₁} {x₂ : a₂ ⟶ b₂}
    (ha : φ.mapAssociated.obj a₁ = φ.mapAssociated.obj a₂)
    (hb : φ.mapAssociated.obj b₁ = φ.mapAssociated.obj b₂)
    (hx : HEq (φ.mapAssociated.map x₁) (φ.mapAssociated.map x₂)) :
    HEq (φ.map (AssociatedQuiver.structEdge x₁)) (φ.map (AssociatedQuiver.structEdge x₂)) ∧
      AssociatedQuiver.tag x₁ = AssociatedQuiver.tag x₂ := by
  have h1 : ∀ {u₁ u₂ v₁ v₂ : AssociatedQuiver E} {y₁ : u₁ ⟶ v₁} {y₂ : u₂ ⟶ v₂},
      u₁ = u₂ → v₁ = v₂ → HEq y₁ y₂ →
      HEq (AssociatedQuiver.structEdge y₁) (AssociatedQuiver.structEdge y₂) ∧
        AssociatedQuiver.tag y₁ = AssociatedQuiver.tag y₂ := by
    rintro _ _ _ _ _ _ rfl rfl hy; obtain rfl := eq_of_heq hy; exact ⟨HEq.rfl, rfl⟩
  obtain ⟨hs, ht⟩ := h1 ha hb hx
  exact ⟨hs, (tag_mapAssociated φ x₁).symm.trans (ht.trans (tag_mapAssociated φ x₂))⟩

/-- If `φ` is an immersion of weighted quivers, `φ.mapAssociated` is injective on every star. -/
theorem IsImmersion.mapAssociated {φ : WeightedPrefunctor T E} (hφ : φ.IsImmersion)
    (a : AssociatedQuiver T) : Function.Injective (φ.mapAssociated.star a) := by
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
  have hobj : φ.mapAssociated.obj b₁ = φ.mapAssociated.obj b₂ := congrArg Sigma.fst h
  obtain ⟨hse_heq, htag⟩ := mapAssociated_hom_eq rfl hobj (Sigma.mk.inj_iff.mp h).2
  have hse := hφ (AssociatedQuiver.toObj a)
    (Sigma.ext (congrArg AssociatedQuiver.toObj hobj) hse_heq :
      φ.toPrefunctor.star _ (_root_.Quiver.Star.mk (AssociatedQuiver.structEdge x₁)) =
      φ.toPrefunctor.star _ (_root_.Quiver.Star.mk (AssociatedQuiver.structEdge x₂)))
  have hb : b₁ = b₂ := congrArg Sigma.fst hse; subst hb
  exact congrArg _root_.Quiver.Star.mk
    (AssociatedQuiver.hom_ext (eq_of_heq (Sigma.mk.inj_iff.mp hse).2) htag)

private theorem mapAssociated_mk_lift {φ : WeightedPrefunctor T E} {a' b' : T}
    {y : AssociatedQuiver.ofObj (φ.obj a') ⟶ AssociatedQuiver.ofObj (φ.obj b')}
    {e' : a' ⟶ b'} (he : φ.map e' = AssociatedQuiver.structEdge y) :
    ∃ x : AssociatedQuiver.ofObj a' ⟶ AssociatedQuiver.ofObj b', φ.mapAssociated.map x = y :=
  ⟨AssociatedQuiver.mk e' (y.2.cast ((congrArg WeightedQuiver.weight he).symm.trans
    (φ.map_weight e'))), AssociatedQuiver.hom_ext he (tag_mapAssociated φ _)⟩

/-- If `φ` is a weighted covering, `φ.mapAssociated` is a graph covering of associated quivers. -/
theorem IsWeightedCovering.mapAssociated {φ : WeightedPrefunctor T E} (hφ : φ.IsWeightedCovering) :
    PaperLib.Prefunctor.IsGraphCovering φ.mapAssociated := by
  refine ⟨hφ.1, ⟨fun a ↦ ⟨hφ.isImmersion.mapAssociated a, ?_⟩, fun b ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨b, y⟩
    obtain ⟨⟨b', e'⟩, h⟩ := (hφ.2.star_bijective (AssociatedQuiver.toObj a)).2
      (_root_.Quiver.Star.mk (AssociatedQuiver.structEdge y))
    have hb' : AssociatedQuiver.ofObj (φ.obj b') = b := congrArg Sigma.fst h; subst hb'
    obtain ⟨x, hx⟩ := mapAssociated_mk_lift (a' := AssociatedQuiver.toObj a) (y := y)
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact ⟨_root_.Quiver.Star.mk x, Sigma.ext rfl (heq_of_eq hx)⟩
  · rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
    have hobj : φ.mapAssociated.obj a₁ = φ.mapAssociated.obj a₂ := congrArg Sigma.fst h
    obtain ⟨hse_heq, htag⟩ := mapAssociated_hom_eq hobj rfl (Sigma.mk.inj_iff.mp h).2
    have hse := (hφ.2.costar_bijective (AssociatedQuiver.toObj b)).1
      (Sigma.ext (congrArg AssociatedQuiver.toObj hobj) hse_heq :
        φ.toPrefunctor.costar _ (Costar.mk (AssociatedQuiver.structEdge x₁)) =
        φ.toPrefunctor.costar _ (Costar.mk (AssociatedQuiver.structEdge x₂)))
    have ha : a₁ = a₂ := congrArg Sigma.fst hse; subst ha
    exact congrArg Costar.mk (AssociatedQuiver.hom_ext (eq_of_heq (Sigma.mk.inj_iff.mp hse).2) htag)
  · rintro ⟨a, y⟩
    obtain ⟨⟨a', e'⟩, h⟩ := (hφ.2.costar_bijective (AssociatedQuiver.toObj b)).2
      (Costar.mk (AssociatedQuiver.structEdge y))
    have ha' : AssociatedQuiver.ofObj (φ.obj a') = a := congrArg Sigma.fst h; subst ha'
    obtain ⟨x, hx⟩ := mapAssociated_mk_lift (b' := AssociatedQuiver.toObj b) (y := y)
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact ⟨Costar.mk x, Sigma.ext rfl (heq_of_eq hx)⟩
end WeightedPrefunctor

/-! ### 4. Reduced paths in symmetric quivers -/

namespace Path
section InvolutiveReverse
variable {W : Type u} [_root_.Quiver.{v} W] [HasInvolutiveReverse W]
/-- A path in a quiver with involutive reversal is *reduced* (non-backtracking) if it contains no
consecutive pair `e₁` followed by `Quiver.reverse e₁`. -/
def IsReduced : ∀ {a b : W}, _root_.Quiver.Path a b → Prop
  | _, _, .nil => True
  | _, _, .cons .nil _ => True
  | _, _, .cons (.cons p e₁) e₂ =>
      IsReduced (p.cons e₁) ∧
        _root_.Quiver.Star.mk e₂ ≠ _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁)

@[simp] theorem isReduced_nil {a : W} :
    IsReduced (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) := by
  rw [IsReduced]; trivial

@[simp] theorem isReduced_toPath {a b : W} (e : a ⟶ b) : IsReduced e.toPath := by
  change IsReduced (_root_.Quiver.Path.nil.cons e); rw [IsReduced]; trivial

@[simp] theorem isReduced_cons_nil {a b : W} (e : a ⟶ b) :
    IsReduced (_root_.Quiver.Path.nil.cons e) := by
  rw [IsReduced]; trivial

@[simp, grind =] theorem isReduced_cons_cons {a b c d : W} (p : _root_.Quiver.Path a b)
    (e₁ : b ⟶ c) (e₂ : c ⟶ d) : IsReduced ((p.cons e₁).cons e₂) ↔
      IsReduced (p.cons e₁) ∧
        _root_.Quiver.Star.mk e₂ ≠ _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁) := by
  rw [IsReduced]

@[simp, grind =] theorem isReduced_cast {a b a' b' : W} (p : _root_.Quiver.Path a b)
    (ha : a = a') (hb : b = b') : IsReduced (p.cast ha hb) ↔ IsReduced p := by subst ha hb; rfl

/-- Dropping the last arrow of a reduced path yields a reduced path. -/
theorem isReduced_of_cons {a b c : W} {p : _root_.Quiver.Path a b} {e : b ⟶ c}
    (h : IsReduced (p.cons e)) : IsReduced p := by
  cases p with
  | nil => exact isReduced_nil
  | cons _ _ => exact ((isReduced_cons_cons _ _ _).mp h).1

/-- Every prefix and suffix of a reduced concatenation is reduced. -/
theorem isReduced_of_prefix {a b : W} {p : _root_.Quiver.Path a b} :
    ∀ {c : W} {q : _root_.Quiver.Path b c}, IsReduced (p.comp q) → IsReduced p ∧ IsReduced q
  | _, .nil, h => ⟨h, isReduced_nil⟩
  | _, .cons .nil e, h => ⟨isReduced_of_cons h, isReduced_cons_nil e⟩
  | _, .cons (.cons q'' e₁) e, h => by
    have h' := (isReduced_cons_cons (p.comp q'') e₁ e).mp h
    obtain ⟨hp, hq'⟩ := isReduced_of_prefix (q := q''.cons e₁) h'.1
    exact ⟨hp, (isReduced_cons_cons q'' e₁ e).mpr ⟨hq', h'.2⟩⟩

private theorem isReduced_prepend {a b c d : W} (e : a ⟶ b) (f : b ⟶ c) :
    ∀ (q : _root_.Quiver.Path c d),
      _root_.Quiver.Star.mk f ≠ _root_.Quiver.Star.mk (_root_.Quiver.reverse e) →
      IsReduced (f.toPath.comp q) → IsReduced (e.toPath.comp (f.toPath.comp q))
  | .nil, hef, _ => (isReduced_cons_cons _root_.Quiver.Path.nil e f).mpr ⟨isReduced_toPath e, hef⟩
  | .cons .nil g, hef, hfq => (isReduced_cons_cons _ f g).mpr
      ⟨isReduced_prepend e f _root_.Quiver.Path.nil hef (isReduced_of_cons hfq),
        ((isReduced_cons_cons _root_.Quiver.Path.nil f g).mp hfq).2⟩
  | .cons (.cons q'' h) g, hef, hfq =>
      have h' := (isReduced_cons_cons (f.toPath.comp q'') h g).mp hfq
      (isReduced_cons_cons _ h g).mpr ⟨isReduced_prepend e f (q''.cons h) hef h'.1, h'.2⟩

/-- The reverse of a reduced path is reduced. -/
theorem isReduced_reverse {a b : W} :
    ∀ {p : _root_.Quiver.Path a b}, IsReduced p → IsReduced p.reverse
  | .nil, _ => isReduced_nil
  | .cons .nil e, _ => isReduced_toPath (_root_.Quiver.reverse e)
  | .cons (.cons p'' e₁) e, hp => by
    have h' := (isReduced_cons_cons p'' e₁ e).mp hp
    have hne : _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁) ≠
        _root_.Quiver.Star.mk (_root_.Quiver.reverse (_root_.Quiver.reverse e)) := by
      rw [_root_.Quiver.reverse_reverse]; exact Ne.symm h'.2
    exact isReduced_prepend (_root_.Quiver.reverse e) (_root_.Quiver.reverse e₁) p''.reverse hne
      (isReduced_reverse h'.1)

@[simp, grind =] theorem isReduced_reverse_iff {a b : W} {p : _root_.Quiver.Path a b} :
    IsReduced p.reverse ↔ IsReduced p :=
  ⟨fun h ↦ by simpa only [_root_.Quiver.Path.reverse_reverse] using isReduced_reverse h,
    isReduced_reverse⟩

/-- Append `e` to `p`, cancelling immediately if `e` reverses the last arrow of `p`. -/
noncomputable def consReduced :
    ∀ {a b c : W}, _root_.Quiver.Path a b → (b ⟶ c) → _root_.Quiver.Path a c
  | _, _, _, .nil, e => e.toPath
  | _, _, _, .cons p e₁, e₂ => by
      classical
      exact if h : _root_.Quiver.Star.mk e₂ = _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁) then
        p.cast rfl (congrArg Sigma.fst h).symm else (p.cons e₁).cons e₂

@[simp, grind =] theorem consReduced_nil {a b : W} (e : a ⟶ b) :
    consReduced (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) e = e.toPath := by
  rw [consReduced]

/-- When `e₂` reverses `e₁` in `Quiver.Star`, `consReduced` cancels `e₁`. -/
theorem consReduced_cons_of_eq {a b c d : W} (p : _root_.Quiver.Path a b) (e₁ : b ⟶ c)
    (e₂ : c ⟶ d) (h : _root_.Quiver.Star.mk e₂ = _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁)) :
    consReduced (p.cons e₁) e₂ = p.cast rfl (congrArg Sigma.fst h).symm := by
  classical
  rw [consReduced]; exact dite_eq_left h

@[simp, grind =] theorem consReduced_cons_reverse {a b c : W} (p : _root_.Quiver.Path a b)
    (e : b ⟶ c) : consReduced (p.cons e) (_root_.Quiver.reverse e) = p := by
  rw [consReduced_cons_of_eq p e (_root_.Quiver.reverse e) rfl, _root_.Quiver.Path.cast_rfl_rfl]

/-- When `e₂` does not reverse `e₁`, `consReduced` coincides with `Quiver.Path.cons`. -/
theorem consReduced_cons_of_ne {a b c d : W} (p : _root_.Quiver.Path a b) (e₁ : b ⟶ c)
    (e₂ : c ⟶ d) (h : _root_.Quiver.Star.mk e₂ ≠ _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁)) :
    consReduced (p.cons e₁) e₂ = (p.cons e₁).cons e₂ := by
  classical
  rw [consReduced]; exact dite_eq_right h

/-- Appending an arrow to a reduced path via `consReduced` yields a reduced path. -/
theorem isReduced_consReduced {a b c : W} :
    ∀ {p : _root_.Quiver.Path a b}, IsReduced p → ∀ (e : b ⟶ c), IsReduced (consReduced p e)
  | .nil, _, e => by rw [consReduced_nil]; exact isReduced_toPath e
  | .cons p' e₁, hp, e => by
    by_cases h : _root_.Quiver.Star.mk e = _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁)
    · rw [consReduced_cons_of_eq p' e₁ e h, isReduced_cast]; exact isReduced_of_cons hp
    · rw [consReduced_cons_of_ne p' e₁ e h]; exact (isReduced_cons_cons p' e₁ e).mpr ⟨hp, h⟩

/-- Iteratively eliminate all backtracking pairs from a path. -/
noncomputable def reduce : ∀ {a b : W}, _root_.Quiver.Path a b → _root_.Quiver.Path a b
  | _, _, .nil => _root_.Quiver.Path.nil
  | _, _, .cons p e => consReduced (reduce p) e

@[simp, grind =] theorem reduce_nil {a : W} :
    reduce (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = _root_.Quiver.Path.nil := by
  rw [reduce]

@[simp, grind =] theorem reduce_cons {a b c : W} (p : _root_.Quiver.Path a b) (e : b ⟶ c) :
    reduce (p.cons e) = consReduced (reduce p) e := by rw [reduce]

@[simp, grind =] theorem reduce_toPath {a b : W} (e : a ⟶ b) : reduce e.toPath = e.toPath := by
  change reduce (_root_.Quiver.Path.nil.cons e) = e.toPath
  rw [reduce_cons, reduce_nil, consReduced_nil]

/-- Reduction always produces a reduced path. -/
theorem isReduced_reduce {a b : W} : ∀ (p : _root_.Quiver.Path a b), IsReduced (reduce p)
  | .nil => by rw [reduce_nil]; exact isReduced_nil
  | .cons p' e => by rw [reduce_cons]; exact isReduced_consReduced (isReduced_reduce p') e

/-- A reduced path is fixed by `reduce`. -/
theorem reduce_eq_self_of_isReduced {a b : W} :
    ∀ {p : _root_.Quiver.Path a b}, IsReduced p → reduce p = p
  | .nil, _ => reduce_nil
  | .cons .nil e, _ => reduce_toPath e
  | .cons (.cons p'' e₁) e, hp => by
    have h' := (isReduced_cons_cons p'' e₁ e).mp hp
    rw [reduce_cons, reduce_eq_self_of_isReduced h'.1, consReduced_cons_of_ne p'' e₁ e h'.2]

/-- A path is reduced if and only if it equals its own reduction. -/
theorem isReduced_iff_reduce_eq {a b : W} {p : _root_.Quiver.Path a b} :
    IsReduced p ↔ reduce p = p :=
  ⟨reduce_eq_self_of_isReduced, fun h ↦ h ▸ isReduced_reduce p⟩

@[simp, grind =] theorem reduce_reduce {a b : W} (p : _root_.Quiver.Path a b) :
    reduce (reduce p) = reduce p :=
  reduce_eq_self_of_isReduced (isReduced_reduce p)

/-- Reduced concatenation of two paths: concatenate and reduce. -/
noncomputable def reducedMul {a b c : W} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) : _root_.Quiver.Path a c :=
  reduce (p.comp q)

theorem reducedMul_def {a b c : W} (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    reducedMul p q = reduce (p.comp q) := by rfl

/-- The reduced product of two paths is always reduced. -/
theorem isReduced_reducedMul {a b c : W} (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    IsReduced (reducedMul p q) := isReduced_reduce (p.comp q)

@[simp, grind =] theorem reducedMul_nil {a b : W} (p : _root_.Quiver.Path a b) :
    reducedMul p _root_.Quiver.Path.nil = reduce p := by rfl

@[simp, grind =] theorem nil_reducedMul {a b : W} (p : _root_.Quiver.Path a b) :
    reducedMul _root_.Quiver.Path.nil p = reduce p := by
  rw [reducedMul_def, _root_.Quiver.Path.nil_comp]

/-- A reverse-preserving prefunctor injective on every outgoing star preserves reduced paths. -/
theorem mapPath_isReduced {U : Type u₁} [_root_.Quiver.{v₁} U] [HasInvolutiveReverse U]
    (φ : U ⥤q W) [φ.MapReverse] (hφ : ∀ x : U, Function.Injective (φ.star x)) {a b : U} :
    ∀ {p : _root_.Quiver.Path a b}, IsReduced p → IsReduced (φ.mapPath p)
  | .nil, _ => isReduced_nil
  | .cons .nil e, _ => isReduced_cons_nil (φ.map e)
  | .cons (.cons p'' e₁) e, hp => by
    have h' := (isReduced_cons_cons p'' e₁ e).mp hp
    refine (isReduced_cons_cons _ _ _).mpr ⟨mapPath_isReduced φ hφ h'.1, fun heq ↦ h'.2 ?_⟩
    apply hφ; simpa only [_root_.Prefunctor.star_apply, _root_.Prefunctor.map_reverse] using heq
end InvolutiveReverse

section FreeGroupBridge
variable {V : Type u} [_root_.Quiver.{v} V]
private def symLetter {a b : Symmetrify V} : (a ⟶ b) → (Σ x y : V, x ⟶ y) × Bool
  | .inl e => (⟨a, b, e⟩, true)
  | .inr e => (⟨b, a, e⟩, false)

private def toRawWord :
    ∀ {a b : Symmetrify V}, _root_.Quiver.Path a b → List ((Σ x y : V, x ⟶ y) × Bool)
  | _, _, .nil => []
  | _, _, .cons p e => toRawWord p ++ [symLetter e]

/-- Image of a single arrow of `Symmetrify V` in `FreeGroup (Σ x y : V, x ⟶ y)`. -/
def symToFreeGroup {a b : Symmetrify V} : (a ⟶ b) → FreeGroup (Σ x y : V, x ⟶ y)
  | .inl e => FreeGroup.of ⟨a, b, e⟩
  | .inr e => (FreeGroup.of ⟨b, a, e⟩)⁻¹

@[simp, grind =] theorem symToFreeGroup_inl {a b : V} (e : a ⟶ b) :
    symToFreeGroup (Sum.inl e : Symmetrify.of.obj a ⟶ Symmetrify.of.obj b) =
      FreeGroup.of ⟨a, b, e⟩ := by rfl

@[simp, grind =] theorem symToFreeGroup_swap {a b : Symmetrify V} :
    ∀ (e : a ⟶ b), symToFreeGroup (e.swap : b ⟶ a) = (symToFreeGroup e)⁻¹
  | .inl _ => by rw [Sum.swap_inl, symToFreeGroup, symToFreeGroup]
  | .inr _ => by rw [Sum.swap_inr, symToFreeGroup, symToFreeGroup, inv_inv]

/-- Evaluation of paths in `Symmetrify V` into `FreeGroup (Σ x y : V, x ⟶ y)`. -/
def toFreeGroup : ∀ {a b : Symmetrify V}, _root_.Quiver.Path a b → FreeGroup (Σ x y : V, x ⟶ y)
  | _, _, .nil => 1
  | _, _, .cons p e => toFreeGroup p * symToFreeGroup e

@[simp, grind =] theorem toFreeGroup_nil {a : Symmetrify V} :
    toFreeGroup (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = 1 := by rw [toFreeGroup]

@[simp, grind =] theorem toFreeGroup_cons {a b c : Symmetrify V} (p : _root_.Quiver.Path a b)
    (e : b ⟶ c) : toFreeGroup (p.cons e) = toFreeGroup p * symToFreeGroup e := by rw [toFreeGroup]

@[simp, grind =] theorem toFreeGroup_toPath {a b : Symmetrify V} (e : a ⟶ b) :
    toFreeGroup e.toPath = symToFreeGroup e := by
  change toFreeGroup (_root_.Quiver.Path.nil.cons e) = _
  rw [toFreeGroup_cons, toFreeGroup_nil, one_mul]

@[simp, grind =] theorem toFreeGroup_cast {a b a' b' : Symmetrify V} (p : _root_.Quiver.Path a b)
    (ha : a = a') (hb : b = b') : toFreeGroup (p.cast ha hb) = toFreeGroup p := by subst ha hb; rfl

@[simp, grind =] theorem toFreeGroup_comp {a b c : Symmetrify V} (p : _root_.Quiver.Path a b) :
    ∀ (q : _root_.Quiver.Path b c), toFreeGroup (p.comp q) = toFreeGroup p * toFreeGroup q
  | .nil => by simp only [_root_.Quiver.Path.comp_nil, toFreeGroup_nil, mul_one]
  | .cons q' _ => by
      simp only [_root_.Quiver.Path.comp_cons, toFreeGroup_cons, toFreeGroup_comp p q', mul_assoc]

@[simp, grind =] theorem toFreeGroup_reverse {a b : Symmetrify V} :
    ∀ (p : _root_.Quiver.Path a b), toFreeGroup p.reverse = (toFreeGroup p)⁻¹
  | .nil => by simp only [_root_.Quiver.Path.reverse, toFreeGroup_nil, inv_one]
  | .cons p' _ => by simp only [_root_.Quiver.Path.reverse, toFreeGroup_comp, toFreeGroup_toPath,
      symmetrify_reverse, symToFreeGroup_swap, toFreeGroup_reverse p', toFreeGroup_cons,
      mul_inv_rev]

@[simp, grind =] theorem toFreeGroup_consReduced {a b c : Symmetrify V} :
    ∀ (p : _root_.Quiver.Path a b) (e : b ⟶ c),
      toFreeGroup (consReduced p e) = toFreeGroup p * symToFreeGroup e
  | .nil, _ => by simp only [consReduced_nil, toFreeGroup_toPath, toFreeGroup_nil, one_mul]
  | .cons p' e₁, e => by
    by_cases h : _root_.Quiver.Star.mk e = _root_.Quiver.Star.mk (_root_.Quiver.reverse e₁)
    · rw [consReduced_cons_of_eq p' e₁ e h, toFreeGroup_cast]
      have hc := congrArg Sigma.fst h; subst hc
      rw [eq_of_heq (Sigma.mk.inj_iff.mp h).2, toFreeGroup_cons, symmetrify_reverse,
        symToFreeGroup_swap, mul_inv_cancel_right]
    · rw [consReduced_cons_of_ne p' e₁ e h, toFreeGroup_cons]

@[simp, grind =] theorem toFreeGroup_reduce {a b : Symmetrify V} :
    ∀ (p : _root_.Quiver.Path a b), toFreeGroup (reduce p) = toFreeGroup p
  | .nil => by rw [reduce_nil]
  | .cons p' _ => by
    simp only [reduce_cons, toFreeGroup_consReduced, toFreeGroup_reduce p', toFreeGroup_cons]

@[simp, grind =] theorem toFreeGroup_reducedMul {a b c : Symmetrify V} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) :
    toFreeGroup (reducedMul p q) = toFreeGroup p * toFreeGroup q := by
  rw [reducedMul_def, toFreeGroup_reduce, toFreeGroup_comp]

private theorem freeGroup_mk_toRawWord {a b : Symmetrify V} :
    ∀ (p : _root_.Quiver.Path a b), FreeGroup.mk (toRawWord p) = toFreeGroup p
  | .nil => by rw [toRawWord, toFreeGroup_nil]; rfl
  | .cons p' (.inl _) => by
    rw [toRawWord, ← FreeGroup.mul_mk, freeGroup_mk_toRawWord p', toFreeGroup_cons, symToFreeGroup]
    rfl
  | .cons p' (.inr _) => by
    rw [toRawWord, ← FreeGroup.mul_mk, freeGroup_mk_toRawWord p', toFreeGroup_cons, symToFreeGroup]
    rfl

private theorem symLetter_inj_star {a b₁ b₂ : Symmetrify V} :
    ∀ {e₁ : a ⟶ b₁} {e₂ : a ⟶ b₂},
      symLetter e₁ = symLetter e₂ → _root_.Quiver.Star.mk e₁ = _root_.Quiver.Star.mk e₂
  | .inl _, .inr _, h => by simp [symLetter] at h
  | .inr _, .inl _, h => by simp [symLetter] at h
  | .inl f₁, .inl f₂, h => by
    have h1 : (⟨a, b₁, f₁⟩ : Σ x y : V, x ⟶ y) = ⟨a, b₂, f₂⟩ := congrArg Prod.fst h
    have hb : b₁ = b₂ := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp h1).2); subst hb
    obtain rfl : f₁ = f₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)).2; rfl
  | .inr f₁, .inr f₂, h => by
    have h1 : (⟨b₁, a, f₁⟩ : Σ x y : V, x ⟶ y) = ⟨b₂, a, f₂⟩ := congrArg Prod.fst h
    have hb : b₁ = b₂ := congrArg Sigma.fst h1; subst hb
    obtain rfl : f₁ = f₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)).2; rfl

private theorem reduce_eq_self_of_isChain {α : Type*} [DecidableEq α] :
    ∀ {L : List (α × Bool)}, L.IsChain (fun x y ↦ ¬ (x.1 = y.1 ∧ x.2 = !y.2)) →
      FreeGroup.reduce L = L
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: t, hL => by
    rw [FreeGroup.reduce.cons, reduce_eq_self_of_isChain (L := b :: t) (List.IsChain.tail hL)]
    exact ite_eq_right (fun h ↦ absurd h (List.IsChain.rel hL))

private theorem isChain_append_singleton {α : Type*} {R : α → α → Prop} {x y : α} :
    ∀ {L : List α}, (L ++ [x]).IsChain R → R x y → ((L ++ [x]) ++ [y]).IsChain R
  | [], _, hxy => List.IsChain.cons_cons hxy (.singleton y)
  | [_], hL, hxy =>
    List.IsChain.cons_cons (List.IsChain.rel hL) (List.IsChain.cons_cons hxy (.singleton y))
  | _ :: _ :: _, hL, hxy =>
    List.IsChain.cons_cons (List.IsChain.rel hL) (isChain_append_singleton (List.IsChain.tail hL)
      hxy)

private theorem isChain_toRawWord_of_isReduced {a b : Symmetrify V} :
    ∀ {p : _root_.Quiver.Path a b}, IsReduced p →
      (toRawWord p).IsChain (fun x y ↦ ¬ (x.1 = y.1 ∧ x.2 = !y.2))
  | .nil, _ => by rw [toRawWord]; exact .nil
  | .cons .nil _, _ => by rw [toRawWord, toRawWord, List.nil_append]; exact .singleton _
  | .cons (.cons p'' e₁) e, hp => by
    have h' := (isReduced_cons_cons p'' e₁ e).mp hp
    have hprev := isChain_toRawWord_of_isReduced h'.1
    rw [toRawWord] at hprev; rw [toRawWord, toRawWord]
    refine isChain_append_singleton hprev fun ⟨h1, h2⟩ ↦ h'.2 (symLetter_inj_star ?_)
    cases e₁ <;> exact Prod.ext h1.symm (by simpa [symLetter] using h2.symm)

private theorem eq_of_toRawWord_eq {a b₁ b₂ : Symmetrify V} :
    ∀ {p : _root_.Quiver.Path a b₁} {q : _root_.Quiver.Path a b₂},
      toRawWord p = toRawWord q → b₁ = b₂ ∧ HEq p q
  | .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | .nil, .cons _ _, h => by rw [toRawWord, toRawWord] at h; simp at h
  | .cons _ _, .nil, h => by rw [toRawWord, toRawWord] at h; simp at h
  | .cons p' e₁, .cons q' e₂, h => by
    rw [toRawWord, toRawWord] at h
    obtain ⟨hpq, he⟩ := List.append_inj h (by
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hlen; omega)
    obtain ⟨hmid, hp'⟩ := eq_of_toRawWord_eq hpq; clear h hpq; subst hmid
    have hp'' : p' = q' := eq_of_heq hp'; have hst := symLetter_inj_star (List.cons.inj he).1
    have hb : b₁ = b₂ := congrArg Sigma.fst hst; subst hb
    obtain rfl : e₁ = e₂ := eq_of_heq (Sigma.mk.inj_iff.mp hst).2; rw [hp'']; exact ⟨rfl, HEq.rfl⟩

/-- **Uniqueness of reduced paths**: two reduced paths in `Symmetrify V` with the same start
vertex and the same image in the free group have equal endpoints and are heterogeneously equal. -/
theorem eq_of_toFreeGroup_eq_of_isReduced {a b₁ b₂ : Symmetrify V} {p : _root_.Quiver.Path a b₁}
    {q : _root_.Quiver.Path a b₂} (hp : IsReduced p) (hq : IsReduced q)
    (hfg : toFreeGroup p = toFreeGroup q) : b₁ = b₂ ∧ HEq p q := by
  classical
  have hword := congrArg FreeGroup.toWord hfg
  rw [← freeGroup_mk_toRawWord p, ← freeGroup_mk_toRawWord q, FreeGroup.toWord_mk,
    FreeGroup.toWord_mk, reduce_eq_self_of_isChain (isChain_toRawWord_of_isReduced hp),
    reduce_eq_self_of_isChain (isChain_toRawWord_of_isReduced hq)] at hword
  exact eq_of_toRawWord_eq hword

/-- Same-endpoint specialization of `eq_of_toFreeGroup_eq_of_isReduced`. -/
theorem eq_of_toFreeGroup_eq_of_isReduced' {a b : Symmetrify V} {p q : _root_.Quiver.Path a b}
    (hp : IsReduced p) (hq : IsReduced q) (hfg : toFreeGroup p = toFreeGroup q) : p = q :=
  eq_of_heq (eq_of_toFreeGroup_eq_of_isReduced hp hq hfg).2

/-- Associativity of reduced path multiplication in `Symmetrify V`. -/
theorem reducedMul_assoc {a b c d : Symmetrify V} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) (r : _root_.Quiver.Path c d) :
    reducedMul (reducedMul p q) r = reducedMul p (reducedMul q r) :=
  eq_of_toFreeGroup_eq_of_isReduced' (isReduced_reducedMul _ _) (isReduced_reducedMul _ _)
    (by simp only [toFreeGroup_reducedMul, mul_assoc])

@[simp, grind =] theorem reducedMul_reverse {a b : Symmetrify V} (p : _root_.Quiver.Path a b) :
    reducedMul p p.reverse = _root_.Quiver.Path.nil :=
  eq_of_toFreeGroup_eq_of_isReduced' (isReduced_reducedMul _ _) isReduced_nil
    (by simp only [toFreeGroup_reducedMul, toFreeGroup_reverse, mul_inv_cancel, toFreeGroup_nil])

@[simp, grind =] theorem reverse_reducedMul {a b : Symmetrify V} (p : _root_.Quiver.Path a b) :
    reducedMul p.reverse p = _root_.Quiver.Path.nil :=
  eq_of_toFreeGroup_eq_of_isReduced' (isReduced_reducedMul _ _) isReduced_nil
    (by simp only [toFreeGroup_reducedMul, toFreeGroup_reverse, inv_mul_cancel, toFreeGroup_nil])

@[simp, grind =] theorem reduce_comp_left {a b c : Symmetrify V} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) : reduce ((reduce p).comp q) = reduce (p.comp q) :=
  eq_of_toFreeGroup_eq_of_isReduced' (isReduced_reduce _) (isReduced_reduce _)
    (by simp only [toFreeGroup_reduce, toFreeGroup_comp])

@[simp, grind =] theorem reduce_comp_right {a b c : Symmetrify V} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) : reduce (p.comp (reduce q)) = reduce (p.comp q) :=
  eq_of_toFreeGroup_eq_of_isReduced' (isReduced_reduce _) (isReduced_reduce _)
    (by simp only [toFreeGroup_reduce, toFreeGroup_comp])

/-- Reduction commutes with path reversal in `Symmetrify V`. -/
theorem reduce_reverse {a b : Symmetrify V} (p : _root_.Quiver.Path a b) :
    reduce p.reverse = (reduce p).reverse :=
  eq_of_toFreeGroup_eq_of_isReduced' (isReduced_reduce _) (isReduced_reverse (isReduced_reduce p))
    (by simp only [toFreeGroup_reduce, toFreeGroup_reverse])
end FreeGroupBridge
end Path

/-! ### 5. Universal covering weighted quiver `UniversalCover E v₀` -/

/-- Vertices of the universal covering weighted quiver `T(E, v₀)`: reduced paths in `Symmetrify E`
starting at the base vertex `v₀`. -/
structure UniversalCover (E : Type u) [WeightedQuiver.{v} E] (v₀ : E) : Type (max u v) where
  /-- Endpoint of the reduced path in `E`. -/
  target : E
  /-- Reduced path in `Symmetrify E` from `v₀` to `target`. -/
  path : _root_.Quiver.Path (Symmetrify.of.obj v₀) (Symmetrify.of.obj target)
  /-- Proof that `path` is reduced (non-backtracking). -/
  isReduced : Path.IsReduced path

namespace UniversalCover
variable {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
/-- Extensionality for vertices of `UniversalCover E v₀`. -/
@[ext] theorem ext {a b : UniversalCover E v₀} (ht : a.target = b.target)
    (hp : HEq a.path b.path) : a = b := by
  rcases a with ⟨ta, pa, hpa⟩; rcases b with ⟨tb, pb, hpb⟩
  dsimp only at ht hp; subst ht; obtain rfl := eq_of_heq hp; rfl

/-- Base vertex of `UniversalCover E v₀`, represented by the empty path at `v₀`. -/
@[expose] def base (E : Type u) [WeightedQuiver.{v} E] (v₀ : E) : UniversalCover E v₀ :=
  ⟨v₀, _root_.Quiver.Path.nil, Path.isReduced_nil⟩

@[simp, grind =] theorem base_target : (base E v₀).target = v₀ := rfl

@[simp, grind =] theorem base_path : (base E v₀).path = _root_.Quiver.Path.nil := rfl

/-- Weighted quiver structure on `UniversalCover E v₀`: arrows `a ⟶ b` are arrows
`e : a.target ⟶ b.target` with `Path.reducedMul a.path (Symmetrify.of.map e).toPath = b.path`. -/
instance instWeightedQuiver : WeightedQuiver.{v} (UniversalCover E v₀) where
  Hom a b :=
    {e : a.target ⟶ b.target // Path.reducedMul a.path (Symmetrify.of.map e).toPath = b.path}
  weight e := WeightedQuiver.weight e.1
  weight_pos e := WeightedQuiver.weight_pos e.1

/-- Extensionality for arrows in `UniversalCover E v₀`. -/
@[ext] theorem hom_ext {a b : UniversalCover E v₀} {e₁ e₂ : a ⟶ b} (h : e₁.1 = e₂.1) : e₁ = e₂ :=
  Subtype.ext h

@[simp, grind =] theorem weight_eq {a b : UniversalCover E v₀} (e : a ⟶ b) :
    WeightedQuiver.weight e = WeightedQuiver.weight e.1 := rfl
end UniversalCover

/-- The canonical weighted covering prefunctor `UniversalCover E v₀ → E`. -/
@[expose] def universalCoverMap (E : Type u) [WeightedQuiver.{v} E] (v₀ : E) :
    WeightedPrefunctor (UniversalCover E v₀) E where
  obj a := a.target; map e := e.1; map_weight _ := rfl

@[simp, grind =] theorem universalCoverMap_obj {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
    (a : UniversalCover E v₀) : (universalCoverMap E v₀).obj a = a.target := rfl

@[simp, grind =] theorem universalCoverMap_map {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
    {a b : UniversalCover E v₀} (e : a ⟶ b) : (universalCoverMap E v₀).map e = e.1 := rfl

/-- The universal covering projection is bijective on every star and costar. -/
theorem universalCoverMap_isCovering (E : Type u) [WeightedQuiver.{v} E] (v₀ : E) :
    (universalCoverMap E v₀).toPrefunctor.IsCovering := by
  refine ⟨fun a ↦ ⟨?_, ?_⟩, fun b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t₁, p₁, hp₁⟩, e₁⟩ ⟨⟨t₂, p₂, hp₂⟩, e₂⟩ h
    have ht : t₁ = t₂ := congrArg Sigma.fst h; subst ht
    have he' : e₁.1 = e₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hp : p₁ = p₂ := e₁.2.symm.trans ((congrArg (fun f ↦
      Path.reducedMul a.path (Symmetrify.of.map f).toPath) he').trans e₂.2)
    subst hp; exact congrArg _root_.Quiver.Star.mk (UniversalCover.hom_ext he')
  · rintro ⟨t, e⟩
    exact ⟨_root_.Quiver.Star.mk
      (⟨e, rfl⟩ : a ⟶ ⟨t, Path.reducedMul a.path (Symmetrify.of.map e).toPath,
        Path.isReduced_reducedMul _ _⟩), rfl⟩
  · rintro ⟨⟨u₁, p₁, hp₁⟩, e₁⟩ ⟨⟨u₂, p₂, hp₂⟩, e₂⟩ h
    have hu : u₁ = u₂ := congrArg Sigma.fst h; subst hu
    have he' : e₁.1 = e₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hfg : Path.toFreeGroup p₁ = Path.toFreeGroup p₂ := by
      apply mul_right_cancel (b := Path.toFreeGroup (Symmetrify.of.map e₁.1).toPath)
      rw [← Path.toFreeGroup_reducedMul, ← Path.toFreeGroup_reducedMul, e₁.2, he', e₂.2]
    obtain rfl := Path.eq_of_toFreeGroup_eq_of_isReduced' hp₁ hp₂ hfg
    exact congrArg Costar.mk (UniversalCover.hom_ext he')
  · rintro ⟨u, (e : u ⟶ b.target)⟩
    let a : UniversalCover E v₀ :=
      ⟨u, Path.reducedMul b.path (_root_.Quiver.reverse (Symmetrify.of.map e)).toPath,
        Path.isReduced_reducedMul _ _⟩
    have hmul : Path.reducedMul a.path (Symmetrify.of.map e).toPath = b.path := by
      dsimp only [a]
      rw [Path.reducedMul_assoc, ← _root_.Quiver.Path.reverse_toPath, Path.reverse_reducedMul,
        Path.reducedMul_nil, Path.reduce_eq_self_of_isReduced b.isReduced]
    exact ⟨Costar.mk (⟨e, hmul⟩ : a ⟶ b), rfl⟩

/-- When every vertex of `E` is weakly reachable from `v₀`, `universalCoverMap E v₀` is a
weighted covering. -/
theorem universalCoverMap_isWeightedCovering {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
    (hconn : ∀ w : E, Nonempty (_root_.Quiver.Path (Symmetrify.of.obj v₀) (Symmetrify.of.obj w))) :
    (universalCoverMap E v₀).IsWeightedCovering := by
  refine ⟨fun w ↦ ?_, universalCoverMap_isCovering E v₀⟩
  obtain ⟨p⟩ := hconn w; exact ⟨⟨w, Path.reduce p, Path.isReduced_reduce p⟩, rfl⟩

private def ucPath {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
    (a : Symmetrify (UniversalCover E v₀)) :
    _root_.Quiver.Path (Symmetrify.of.obj v₀)
      ((universalCoverMap E v₀).toPrefunctor.symmetrify.obj a) :=
  (show UniversalCover E v₀ from a).path

private theorem universalCover_path_reducedMul {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
    {a : Symmetrify (UniversalCover E v₀)} :
    ∀ {b : Symmetrify (UniversalCover E v₀)} (p : _root_.Quiver.Path a b),
      Path.reducedMul (ucPath a) ((universalCoverMap E v₀).toPrefunctor.symmetrify.mapPath p) =
        ucPath b
  | _, .nil => by
    rw [_root_.Prefunctor.mapPath_nil, Path.reducedMul_nil]
    exact Path.reduce_eq_self_of_isReduced (show UniversalCover E v₀ from a).isReduced
  | _, @_root_.Quiver.Path.cons _ _ _ c d q x => by
    rw [_root_.Prefunctor.mapPath_cons, ← _root_.Quiver.Path.comp_toPath_eq_cons,
      Path.reducedMul_def, ← _root_.Quiver.Path.comp_assoc, ← Path.reduce_comp_left,
      ← Path.reducedMul_def, ← Path.reducedMul_def, universalCover_path_reducedMul q]
    cases x with
    | inl e => exact e.2
    | inr e =>
      have he : ucPath c = Path.reducedMul (ucPath d)
          ((universalCoverMap E v₀).toPrefunctor.symmetrify.map (Sum.inl e)).toPath := e.2.symm
      have hmap : (universalCoverMap E v₀).toPrefunctor.symmetrify.map (Sum.inr e) =
          _root_.Quiver.reverse
            ((universalCoverMap E v₀).toPrefunctor.symmetrify.map (Sum.inl e)) := rfl
      rw [he, hmap, Path.reducedMul_assoc, ← _root_.Quiver.Path.reverse_toPath,
        Path.reducedMul_reverse, Path.reducedMul_nil]
      exact Path.reduce_eq_self_of_isReduced (show UniversalCover E v₀ from d).isReduced

/-- **Tree property of the universal cover**: every reduced closed path in
`Symmetrify (UniversalCover E v₀)` is trivial. -/
theorem isTree_universalCover {E : Type u} [WeightedQuiver.{v} E] {v₀ : E}
    {a : Symmetrify (UniversalCover E v₀)} (p : _root_.Quiver.Path a a) (hp : Path.IsReduced p) :
    p = _root_.Quiver.Path.nil := by
  let φ := (universalCoverMap E v₀).toPrefunctor.symmetrify
  have hcov : φ.IsCovering := (universalCoverMap_isCovering E v₀).symmetrify
  have hred : Path.IsReduced (φ.mapPath p) :=
    Path.mapPath_isReduced φ (fun x ↦ (hcov.star_bijective x).1) hp
  have hfg : Path.toFreeGroup (φ.mapPath p) =
      Path.toFreeGroup (_root_.Quiver.Path.nil : _root_.Quiver.Path (φ.obj a) (φ.obj a)) := by
    apply mul_left_cancel (a := Path.toFreeGroup (ucPath a))
    rw [← Path.toFreeGroup_reducedMul, universalCover_path_reducedMul p, Path.toFreeGroup_nil,
      mul_one]
  have hmap : φ.mapPath p = φ.mapPath (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) :=
    Path.eq_of_toFreeGroup_eq_of_isReduced' hred Path.isReduced_nil hfg
  have hinj := (hcov.pathStar_bijective a).1
    (by simp only [_root_.Prefunctor.pathStar_apply, hmap] :
      φ.pathStar a (PathStar.mk p) = φ.pathStar a (PathStar.mk _root_.Quiver.Path.nil))
  exact eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
namespace UniversalCover
/-- The universal covering quiver of a row-finite weighted quiver is row-finite. -/
instance instIsRowFiniteQuiver {E : Type u} [WeightedQuiver.{v} E] [IsRowFiniteQuiver E]
    (v₀ : E) : IsRowFiniteQuiver (UniversalCover E v₀) :=
  PaperLib.Prefunctor.IsCovering.isRowFiniteQuiver (universalCoverMap_isCovering E v₀)

/-- Every pair of vertices in `UniversalCover E v₀` is joined by a path in
`Symmetrify (UniversalCover E v₀)`. -/
theorem isWeaklyConnected {E : Type u} [WeightedQuiver.{v} E] (v₀ : E)
    (a b : UniversalCover E v₀) :
    Nonempty (_root_.Quiver.Path (Symmetrify.of.obj a) (Symmetrify.of.obj b)) := by
  let φ := (universalCoverMap E v₀).toPrefunctor.symmetrify
  have hcov : φ.IsCovering := (universalCoverMap_isCovering E v₀).symmetrify
  have hreach : ∀ x : UniversalCover E v₀,
      Nonempty (_root_.Quiver.Path (Symmetrify.of.obj (base E v₀)) (Symmetrify.of.obj x)) :=
    fun ⟨xt, xp, hxr⟩ ↦ by
    obtain ⟨⟨y, q⟩, hq⟩ :=
      (hcov.pathStar_bijective (Symmetrify.of.obj (base E v₀))).2 (PathStar.mk xp)
    have ht : (show UniversalCover E v₀ from y).target = xt := congrArg Sigma.fst hq
    have hp : HEq (φ.mapPath q) xp := (Sigma.mk.inj_iff.mp hq).2
    have hredq : Path.IsReduced (φ.mapPath q) := by cases ht; rw [eq_of_heq hp]; exact hxr
    have hypeq : ucPath y = φ.mapPath q := (universalCover_path_reducedMul q).symm.trans
      ((Path.nil_reducedMul _).trans (Path.reduce_eq_self_of_isReduced hredq))
    exact (UniversalCover.ext ht ((heq_of_eq hypeq).trans hp) :
      (show UniversalCover E v₀ from y) = ⟨xt, xp, hxr⟩) ▸ ⟨q⟩
  obtain ⟨qa⟩ := hreach a; obtain ⟨qb⟩ := hreach b; exact ⟨qa.reverse.comp qb⟩
end UniversalCover

/-! ### 6. Path length map into `ℕ+ →₀ ℤ` -/

section PathLength
variable {E : Type u} [WeightedQuiver.{v} E]

/-- Length vector in `ℕ+ →₀ ℤ` of a single arrow in `Symmetrify (AssociatedQuiver E)`: `+1` at
`tag e` for a forward arrow and `-1` at `tag e` for a reversed arrow. -/
noncomputable def arrowLength {a b : Symmetrify (AssociatedQuiver E)} : (a ⟶ b) → (ℕ+ →₀ ℤ)
  | .inl e => Finsupp.single ⟨AssociatedQuiver.tag e, AssociatedQuiver.tag_pos e⟩ 1
  | .inr e => Finsupp.single ⟨AssociatedQuiver.tag e, AssociatedQuiver.tag_pos e⟩ (-1)

@[simp, grind =] theorem arrowLength_inl {a b : AssociatedQuiver E} (e : a ⟶ b) :
    arrowLength (Sum.inl e : Symmetrify.of.obj a ⟶ Symmetrify.of.obj b) =
      Finsupp.single ⟨AssociatedQuiver.tag e, AssociatedQuiver.tag_pos e⟩ 1 := by rfl

@[simp, grind =] theorem arrowLength_swap {a b : Symmetrify (AssociatedQuiver E)} :
    ∀ (e : a ⟶ b), arrowLength (e.swap : b ⟶ a) = - arrowLength e
  | .inl f => by
    change Finsupp.single (⟨AssociatedQuiver.tag f, AssociatedQuiver.tag_pos f⟩ : ℕ+) (-1 : ℤ) = _
    exact map_neg (Finsupp.singleAddHom _) (1 : ℤ)
  | .inr f => by
    change Finsupp.single (⟨AssociatedQuiver.tag f, AssociatedQuiver.tag_pos f⟩ : ℕ+) (1 : ℤ) = _
    rw [show arrowLength (Sum.inr f : a ⟶ b) =
      - Finsupp.single ⟨AssociatedQuiver.tag f, AssociatedQuiver.tag_pos f⟩ 1 from
        map_neg (Finsupp.singleAddHom _) (1 : ℤ), neg_neg]
    rfl

/-- Reversing a doubled arrow negates its length vector. -/
theorem arrowLength_reverse {a b : Symmetrify (AssociatedQuiver E)} (e : a ⟶ b) :
    arrowLength (reverse e) = - arrowLength e := arrowLength_swap e

/-- The path length map `|·| : Path u v → (ℕ+ →₀ ℤ)` on `Symmetrify (AssociatedQuiver E)`. -/
noncomputable def pathLength :
    ∀ {a b : Symmetrify (AssociatedQuiver E)}, _root_.Quiver.Path a b → (ℕ+ →₀ ℤ)
  | _, _, .nil => 0
  | _, _, .cons p e => pathLength p + arrowLength e

@[simp, grind =] theorem pathLength_nil {a : Symmetrify (AssociatedQuiver E)} :
    pathLength (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = 0 := by rw [pathLength]

@[simp, grind =] theorem pathLength_cons {a b c : Symmetrify (AssociatedQuiver E)}
    (p : _root_.Quiver.Path a b) (e : b ⟶ c) :
    pathLength (p.cons e) = pathLength p + arrowLength e := by
  rw [pathLength]

@[simp, grind =] theorem pathLength_toPath {a b : Symmetrify (AssociatedQuiver E)} (e : a ⟶ b) :
    pathLength e.toPath = arrowLength e := by
  change pathLength (_root_.Quiver.Path.nil.cons e) = _
  rw [pathLength_cons, pathLength_nil, zero_add]

@[simp, grind =] theorem pathLength_cast {a b a' b' : Symmetrify (AssociatedQuiver E)}
    (p : _root_.Quiver.Path a b) (ha : a = a') (hb : b = b') :
    pathLength (p.cast ha hb) = pathLength p := by subst ha hb; rfl

@[simp, grind =] theorem pathLength_comp {a b c : Symmetrify (AssociatedQuiver E)}
    (p : _root_.Quiver.Path a b) :
    ∀ (q : _root_.Quiver.Path b c), pathLength (p.comp q) = pathLength p + pathLength q
  | .nil => by simp only [_root_.Quiver.Path.comp_nil, pathLength_nil, add_zero]
  | .cons q' _ => by
      simp only [_root_.Quiver.Path.comp_cons, pathLength_cons, pathLength_comp p q', add_assoc]

@[simp, grind =] theorem pathLength_reverse {a b : Symmetrify (AssociatedQuiver E)} :
    ∀ (p : _root_.Quiver.Path a b), pathLength p.reverse = - pathLength p
  | .nil => by simp only [_root_.Quiver.Path.reverse, pathLength_nil, neg_zero]
  | .cons p' _ => by
    simp only [_root_.Quiver.Path.reverse, pathLength_comp, pathLength_toPath, symmetrify_reverse,
      arrowLength_swap, pathLength_reverse p', pathLength_cons, neg_add, add_comm]

@[simp, grind =] theorem pathLength_consReduced {a b c : Symmetrify (AssociatedQuiver E)} :
    ∀ (p : _root_.Quiver.Path a b) (e : b ⟶ c),
      pathLength (Path.consReduced p e) = pathLength p + arrowLength e
  | .nil, _ => by simp only [Path.consReduced_nil, pathLength_toPath, pathLength_nil, zero_add]
  | .cons p' e₁, e => by
    by_cases h : _root_.Quiver.Star.mk e = _root_.Quiver.Star.mk (reverse e₁)
    · rw [Path.consReduced_cons_of_eq p' e₁ e h, pathLength_cast]
      have hc := congrArg Sigma.fst h; subst hc
      rw [eq_of_heq (Sigma.mk.inj_iff.mp h).2, pathLength_cons, arrowLength_reverse,
        add_neg_cancel_right]
    · rw [Path.consReduced_cons_of_ne p' e₁ e h, pathLength_cons]

@[simp, grind =] theorem pathLength_reduce {a b : Symmetrify (AssociatedQuiver E)} :
    ∀ (p : _root_.Quiver.Path a b), pathLength (Path.reduce p) = pathLength p
  | .nil => by rw [Path.reduce_nil]
  | .cons p' _ => by
    simp only [Path.reduce_cons, pathLength_consReduced, pathLength_reduce p', pathLength_cons]

@[simp, grind =] theorem pathLength_reducedMul {a b c : Symmetrify (AssociatedQuiver E)}
    (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    pathLength (Path.reducedMul p q) = pathLength p + pathLength q := by
  rw [Path.reducedMul_def, pathLength_reduce, pathLength_comp]

/-- The path length map is invariant under `mapAssociated.symmetrify`. -/
@[simp, grind =] theorem pathLength_mapPath_symmetrify {T : Type u₁} [WeightedQuiver.{v₁} T]
    (φ : WeightedPrefunctor T E) {a b : Symmetrify (AssociatedQuiver T)} :
    ∀ (p : _root_.Quiver.Path a b), pathLength (φ.mapAssociated.symmetrify.mapPath p) = pathLength p
  | .nil => by simp only [_root_.Prefunctor.mapPath_nil, pathLength_nil]
  | .cons p' e => by
    rw [_root_.Prefunctor.mapPath_cons, pathLength_cons, pathLength_mapPath_symmetrify φ p',
      pathLength_cons]; congr 1
    cases e with
    | inl x =>
      exact congrArg (Finsupp.single · (1 : ℤ))
        (Subtype.ext (WeightedPrefunctor.tag_mapAssociated φ x) :
          (⟨AssociatedQuiver.tag (φ.mapAssociated.map x), AssociatedQuiver.tag_pos _⟩ : ℕ+) = _)
    | inr x =>
      exact congrArg (Finsupp.single · (-1 : ℤ))
        (Subtype.ext (WeightedPrefunctor.tag_mapAssociated φ x) :
          (⟨AssociatedQuiver.tag (φ.mapAssociated.map x), AssociatedQuiver.tag_pos _⟩ : ℕ+) = _)
end PathLength

/-! ### 7. Concrete unweighted and weighted rose models -/

/-- Type synonym equipping any quiver `V` with the constant unit weight `1` on every arrow. -/
@[expose] def UnweightedQuiver (V : Type u) : Type u := V
namespace UnweightedQuiver
/-- Weighted quiver instance on `UnweightedQuiver V` assigning constant weight `1`. -/
instance instWeightedQuiver {V : Type u} [_root_.Quiver.{v} V] :
    WeightedQuiver.{v} (UnweightedQuiver V) where
  Hom a b := (show V from a) ⟶ (show V from b); weight _ := 1; weight_pos _ := Nat.one_pos

/-- Row-finiteness transfers from `V` to `UnweightedQuiver V`. -/
instance instIsRowFiniteQuiver {V : Type u} [_root_.Quiver.{v} V] [IsRowFiniteQuiver V] :
    IsRowFiniteQuiver (UnweightedQuiver V) where
  finite_star a := IsRowFiniteQuiver.finite_star (V := V) a

@[simp, grind =] theorem weight_eq {V : Type u} [_root_.Quiver.{v} V] {a b : UnweightedQuiver V}
    (e : a ⟶ b) : WeightedQuiver.weight e = 1 := rfl

/-- Every non-sink vertex of `UnweightedQuiver V` has vertex weight `1`. -/
theorem vertexWeight_unweightedQuiver {V : Type u} [_root_.Quiver.{v} V] [IsRowFiniteQuiver V]
    {a : UnweightedQuiver V} (ha : ¬ TauCeti.Quiver.IsSink a) :
    WeightedQuiver.vertexWeight a = 1 := by
  refine le_antisymm ?_ (WeightedQuiver.vertexWeight_pos_iff.mpr ha)
  rw [WeightedQuiver.vertexWeight_le_iff]; intro _ _; exact le_rfl
end UnweightedQuiver

/-- The single-vertex weighted rose quiver `R(m, n)` with `m` loops each of positive weight `n`. -/
@[expose] def WeightedRose (_m : ℕ) (_n : ℕ+) : Type := PUnit
namespace WeightedRose
/-- Weighted quiver instance on `WeightedRose m n`: `m` loops at the unique vertex of weight `n`. -/
instance instWeightedQuiver (m : ℕ) (n : ℕ+) : WeightedQuiver.{0} (WeightedRose m n) where
  Hom _ _ := Fin m; weight _ := n.1; weight_pos _ := n.2

/-- Every weighted rose quiver has finitely many vertices. -/
instance instFinite (m : ℕ) (n : ℕ+) : Finite (WeightedRose m n) := inferInstanceAs (Finite PUnit)

/-- Every weighted rose quiver is row-finite. -/
instance instIsRowFiniteQuiver (m : ℕ) (n : ℕ+) : IsRowFiniteQuiver (WeightedRose m n) := by
  have : ∀ a b : WeightedRose m n, Finite (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Finite (Fin m))
  exact IsRowFiniteQuiver.of_finite

@[simp, grind =] theorem weight_eq (m : ℕ) (n : ℕ+) {a b : WeightedRose m n} (e : a ⟶ b) :
    WeightedQuiver.weight e = n.1 := rfl

/-- The vertex weight of `WeightedRose m n` is `0` when `m = 0` and `n` when `m ≠ 0`. -/
theorem vertexWeight_weightedRose (m : ℕ) (n : ℕ+) (a : WeightedRose m n) :
    WeightedQuiver.vertexWeight a = if m = 0 then 0 else n.1 := by
  split_ifs with hm
  · subst hm; rw [WeightedQuiver.vertexWeight_eq_zero_iff, TauCeti.Quiver.isSink_iff]
    intro _; exact inferInstanceAs (IsEmpty (Fin 0))
  · refine le_antisymm ?_
      (WeightedQuiver.weight_le_vertexWeight (show a ⟶ a from ⟨0, Nat.pos_of_ne_zero hm⟩))
    rw [WeightedQuiver.vertexWeight_le_iff]; intro _ _; exact le_rfl
end WeightedRose
end PaperLib.Quiver
