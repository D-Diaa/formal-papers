module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Antimagic Directed Graphs and Antimagic Orientations of Simple Graphs

Canonical definitions and basic theory of antimagic arc labelings on directed graphs and
antimagic orientations of finite simple graphs, following Hefetz, Mütze, and Schwartz (2010).

## Main declarations

- **Arc labelings and antimagic digraphs**: `Digraph.ArcLabeling`,
  `Digraph.IsBijectiveArcLabeling`, `Digraph.orientedVertexSum`,
  `Digraph.IsAntimagicLabeling`, `Digraph.IsAntimagic`, `Digraph.Iso.isAntimagic_iff`,
  `Digraph.AntimagicDigraphQuestion`, `Digraph.antimagicDigraphQuestion_iff_finite`.
- **Antimagic orientations of simple graphs**: `SimpleGraph.orientedVertexSum`,
  `SimpleGraph.IsAntimagicOrientation`, `SimpleGraph.HasAntimagicOrientation`,
  `SimpleGraph.hasAntimagicOrientation_iff_exists_isAntimagic`,
  `SimpleGraph.Iso.hasAntimagicOrientation_iff`,
  `SimpleGraph.not_hasAntimagicOrientation_of_two_isolated`,
  `SimpleGraph.AntimagicOrientationConjecture`,
  `SimpleGraph.antimagicOrientationConjecture_iff_finite`.
- **Small witnesses and obstructions**: `SimpleGraph.hasAntimagicOrientation_of_subsingleton`,
  `SimpleGraph.hasAntimagicOrientation_completeGraph_fin_two`,
  `SimpleGraph.hasAntimagicOrientation_cycleGraph_three`,
  `Digraph.directedCycleFinThree`, `Digraph.not_isAntimagic_directedCycleFinThree`.
-/

@[expose] public section

open Finset Function

/-! ### 1. Arc Labelings and Antimagic Directed Graphs -/

namespace Digraph

section ArcLabeling

variable {V W M : Type*}

/-- An arc labeling of a digraph `D` with values in `M` assigns a label to each arc of `D`. -/
abbrev ArcLabeling (D : Digraph V) (M : Type*) := D.arcSet → M

/-- A bijection from the arc set of `D` to `{1, 2, ..., |A(D)|}`. -/
def IsBijectiveArcLabeling (D : Digraph V) (f : D.ArcLabeling ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 D.arcSet.ncard)

/-- Definitional unfolding of `Digraph.IsBijectiveArcLabeling`. -/
lemma isBijectiveArcLabeling_def (D : Digraph V) (f : D.ArcLabeling ℕ) :
    D.IsBijectiveArcLabeling f = Set.BijOn f Set.univ (Set.Icc 1 D.arcSet.ncard) := rfl

/-- Characterization of bijective arc labelings. -/
@[simp, grind =] lemma isBijectiveArcLabeling_iff {D : Digraph V} {f : D.ArcLabeling ℕ} :
    D.IsBijectiveArcLabeling f ↔ Set.BijOn f Set.univ (Set.Icc 1 D.arcSet.ncard) := .rfl

/-- Every arc label in a bijective arc labeling is at least `1`. -/
lemma IsBijectiveArcLabeling.one_le {D : Digraph V} {f : D.ArcLabeling ℕ}
    (hf : D.IsBijectiveArcLabeling f) (a : D.arcSet) : 1 ≤ f a :=
  (hf.mapsTo (Set.mem_univ a)).1

/-- Every arc label in a bijective arc labeling is positive. -/
lemma IsBijectiveArcLabeling.pos {D : Digraph V} {f : D.ArcLabeling ℕ}
    (hf : D.IsBijectiveArcLabeling f) (a : D.arcSet) : 0 < f a :=
  Nat.pos_of_ne_zero (by have := hf.one_le a; omega)

/-- Every arc label in a bijective arc labeling is at most `|A(D)|`. -/
lemma IsBijectiveArcLabeling.le_ncard_arcSet {D : Digraph V}
    {f : D.ArcLabeling ℕ} (hf : D.IsBijectiveArcLabeling f) (a : D.arcSet) :
    f a ≤ D.arcSet.ncard :=
  (hf.mapsTo (Set.mem_univ a)).2

/-- A bijective arc labeling is injective. -/
lemma IsBijectiveArcLabeling.injective {D : Digraph V} {f : D.ArcLabeling ℕ}
    (hf : D.IsBijectiveArcLabeling f) : Injective f :=
  Set.injOn_univ.mp hf.injOn

/-- The oriented vertex sum of `v` in `D` under an arc labeling `f`: the sum of labels on arcs
entering `v` minus the sum of labels on arcs leaving `v`. -/
noncomputable def orientedVertexSum [AddCommGroup M] (D : Digraph V) [Finite D.arcSet]
    (f : D.ArcLabeling M) (v : V) : M :=
  (∑ a ∈ (Set.toFinite {a : D.arcSet | a.1.2 = v}).toFinset, f a) -
  (∑ a ∈ (Set.toFinite {a : D.arcSet | a.1.1 = v}).toFinset, f a)

/-- Definitional unfolding of `Digraph.orientedVertexSum`. -/
lemma orientedVertexSum_def [AddCommGroup M] (D : Digraph V) [Finite D.arcSet]
    (f : D.ArcLabeling M) (v : V) :
    D.orientedVertexSum f v =
      (∑ a ∈ (Set.toFinite {a : D.arcSet | a.1.2 = v}).toFinset, f a) -
      (∑ a ∈ (Set.toFinite {a : D.arcSet | a.1.1 = v}).toFinset, f a) := rfl

/-- The oriented vertex sum of the identically zero arc labeling is zero. -/
@[simp] lemma orientedVertexSum_zero [AddCommGroup M] (D : Digraph V) [Finite D.arcSet] (v : V) :
    D.orientedVertexSum (fun _ ↦ (0 : M)) v = 0 := by
  simp [orientedVertexSum]

/-- An isolated vertex (no incident in-arcs or out-arcs) has oriented vertex sum zero. -/
lemma orientedVertexSum_eq_zero_of_isolated [AddCommGroup M] (D : Digraph V) [Finite D.arcSet]
    (f : D.ArcLabeling M) {v : V} (hin : ∀ u, ¬ D.Adj u v) (hout : ∀ w, ¬ D.Adj v w) :
    D.orientedVertexSum f v = 0 := by
  unfold orientedVertexSum
  have h1 : (Set.toFinite {a : D.arcSet | a.1.2 = v}).toFinset = ∅ := by
    ext ⟨⟨u, w⟩, h⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, notMem_empty, iff_false]
    rintro rfl
    exact hin u h
  have h2 : (Set.toFinite {a : D.arcSet | a.1.1 = v}).toFinset = ∅ := by
    ext ⟨⟨u, w⟩, h⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, notMem_empty, iff_false]
    rintro rfl
    exact hout w h
  simp [h1, h2]

/-- On a finite vertex type, the sum of oriented vertex sums over all vertices vanishes. -/
theorem sum_orientedVertexSum_eq_zero [Fintype V] [AddCommGroup M] (D : Digraph V)
    [Finite D.arcSet] (f : D.ArcLabeling M) :
    ∑ v : V, D.orientedVertexSum f v = 0 := by
  classical
  have : Fintype D.arcSet := Fintype.ofFinite D.arcSet
  simp only [orientedVertexSum, sum_sub_distrib]
  have h_in :
      ∑ v : V, ∑ a ∈ (Set.toFinite {a : D.arcSet | a.1.2 = v}).toFinset, f a =
        ∑ a : D.arcSet, f a := by
    have hEq :
        ∀ v : V,
          (Set.toFinite {a : D.arcSet | a.1.2 = v}).toFinset =
            Finset.univ.filter (fun a : D.arcSet ↦ a.1.2 = v) := fun v ↦ by
      ext a; simp
    simp_rw [hEq]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f
  have h_out :
      ∑ v : V, ∑ a ∈ (Set.toFinite {a : D.arcSet | a.1.1 = v}).toFinset, f a =
        ∑ a : D.arcSet, f a := by
    have hEq :
        ∀ v : V,
          (Set.toFinite {a : D.arcSet | a.1.1 = v}).toFinset =
            Finset.univ.filter (fun a : D.arcSet ↦ a.1.1 = v) := fun v ↦ by
      ext a; simp
    simp_rw [hEq]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f
  rw [h_in, h_out, sub_self]

/-- Pulling back an arc labeling along a digraph isomorphism. -/
def Iso.pullbackArcLabeling {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (f : E.ArcLabeling M) : D.ArcLabeling M :=
  fun a ↦ f ⟨(φ a.1.1, φ a.1.2), φ.map_rel_iff.mpr a.2⟩

/-- Evaluation of `Iso.pullbackArcLabeling`. -/
@[simp] lemma Iso.pullbackArcLabeling_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (f : E.ArcLabeling M) (a : D.arcSet) :
    Iso.pullbackArcLabeling φ f a = f ⟨(φ a.1.1, φ a.1.2), φ.map_rel_iff.mpr a.2⟩ := rfl

/-- The bijection on arc sets induced by a digraph isomorphism. -/
def Iso.arcSetEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.arcSet ≃ E.arcSet where
  toFun a := ⟨(φ a.1.1, φ a.1.2), φ.map_rel_iff.mpr a.2⟩
  invFun b := ⟨(φ.symm b.1.1, φ.symm b.1.2), φ.symm.map_rel_iff.mpr b.2⟩
  left_inv a := by ext <;> simp
  right_inv b := by ext <;> simp

/-- Digraph isomorphisms preserve `IsBijectiveArcLabeling` under pullback. -/
theorem Iso.isBijectiveArcLabeling_pullback_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (f : E.ArcLabeling ℕ) :
    D.IsBijectiveArcLabeling (Iso.pullbackArcLabeling φ f) ↔ E.IsBijectiveArcLabeling f := by
  have hcard : D.arcSet.ncard = E.arcSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Iso.arcSetEquiv φ)
  rw [isBijectiveArcLabeling_iff, isBijectiveArcLabeling_iff, hcard]
  have hcomp : Iso.pullbackArcLabeling φ f = f ∘ Iso.arcSetEquiv φ := rfl
  rw [hcomp]
  constructor
  · intro h
    have hbij : Set.BijOn (Iso.arcSetEquiv φ).symm Set.univ Set.univ := by
      refine ⟨fun _ _ ↦ trivial, fun _ _ _ _ heq ↦ (Iso.arcSetEquiv φ).symm.injective heq,
        fun a _ ↦ ⟨Iso.arcSetEquiv φ a, trivial, (Iso.arcSetEquiv φ).symm_apply_apply a⟩⟩
    simpa [Function.comp_def] using h.comp hbij
  · intro h
    have hbij : Set.BijOn (Iso.arcSetEquiv φ) Set.univ Set.univ := by
      refine ⟨fun _ _ ↦ trivial, fun _ _ _ _ heq ↦ (Iso.arcSetEquiv φ).injective heq,
        fun b _ ↦ ⟨(Iso.arcSetEquiv φ).symm b, trivial, (Iso.arcSetEquiv φ).apply_symm_apply b⟩⟩
    exact h.comp hbij

/-- Digraph isomorphisms preserve oriented vertex sums under pullback. -/
theorem Iso.orientedVertexSum_pullback [AddCommGroup M] {D : Digraph V} {E : Digraph W}
    [Finite D.arcSet] [Finite E.arcSet] (φ : D.Iso E) (f : E.ArcLabeling M) (v : V) :
    D.orientedVertexSum (Iso.pullbackArcLabeling φ f) v = E.orientedVertexSum f (φ v) := by
  unfold orientedVertexSum
  congr 1
  · refine Finset.sum_nbij (fun a ↦ Iso.arcSetEquiv φ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
      exact congrArg φ ha
    · intro a₁ _ a₂ _ h
      exact (Iso.arcSetEquiv φ).injective h
    · intro b hb
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb
      refine ⟨(Iso.arcSetEquiv φ).symm b, ?_, (Iso.arcSetEquiv φ).apply_symm_apply b⟩
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact φ.injective (by simpa [Iso.arcSetEquiv] using hb)
    · intro _ _; rfl
  · refine Finset.sum_nbij (fun a ↦ Iso.arcSetEquiv φ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
      exact congrArg φ ha
    · intro a₁ _ a₂ _ h
      exact (Iso.arcSetEquiv φ).injective h
    · intro b hb
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb
      refine ⟨(Iso.arcSetEquiv φ).symm b, ?_, (Iso.arcSetEquiv φ).apply_symm_apply b⟩
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact φ.injective (by simpa [Iso.arcSetEquiv] using hb)
    · intro _ _; rfl

/-- An arc labeling `f` of `D` is antimagic if it is a bijection onto `{1, ..., |A(D)|}` whose
oriented vertex sums are pairwise distinct. -/
def IsAntimagicLabeling (D : Digraph V) [Finite D.arcSet] (f : D.ArcLabeling ℕ) : Prop :=
  D.IsBijectiveArcLabeling f ∧ Function.Injective (D.orientedVertexSum (fun a ↦ (f a : ℤ)))

/-- Definitional unfolding of `Digraph.IsAntimagicLabeling`. -/
lemma isAntimagicLabeling_def (D : Digraph V) [Finite D.arcSet] (f : D.ArcLabeling ℕ) :
    D.IsAntimagicLabeling f =
      (D.IsBijectiveArcLabeling f ∧
        Function.Injective (D.orientedVertexSum (fun a ↦ (f a : ℤ)))) := rfl

/-- Characterization of antimagic arc labelings. -/
@[simp, grind =] lemma isAntimagicLabeling_iff {D : Digraph V} [Finite D.arcSet]
    {f : D.ArcLabeling ℕ} :
    D.IsAntimagicLabeling f ↔
      D.IsBijectiveArcLabeling f ∧
        Function.Injective (D.orientedVertexSum (fun a ↦ (f a : ℤ))) := .rfl

/-- A digraph is antimagic if it admits an antimagic arc labeling. -/
def IsAntimagic (D : Digraph V) [Finite D.arcSet] : Prop :=
  ∃ f : D.ArcLabeling ℕ, D.IsAntimagicLabeling f

/-- Definitional unfolding of `Digraph.IsAntimagic`. -/
lemma isAntimagic_def (D : Digraph V) [Finite D.arcSet] :
    D.IsAntimagic = ∃ f : D.ArcLabeling ℕ, D.IsAntimagicLabeling f := rfl

/-- Characterization of antimagic digraphs. -/
@[simp, grind =] lemma isAntimagic_iff {D : Digraph V} [Finite D.arcSet] :
    D.IsAntimagic ↔ ∃ f : D.ArcLabeling ℕ, D.IsAntimagicLabeling f := .rfl

/-- Digraph isomorphisms preserve `IsAntimagicLabeling` under pullback. -/
theorem Iso.isAntimagicLabeling_pullback_iff {D : Digraph V} {E : Digraph W}
    [Finite D.arcSet] [Finite E.arcSet] (φ : D.Iso E) (f : E.ArcLabeling ℕ) :
    D.IsAntimagicLabeling (Iso.pullbackArcLabeling φ f) ↔ E.IsAntimagicLabeling f := by
  rw [isAntimagicLabeling_iff, isAntimagicLabeling_iff,
    Iso.isBijectiveArcLabeling_pullback_iff φ f]
  refine and_congr_right fun _ ↦ ?_
  have hsum :
      D.orientedVertexSum (fun a ↦ ((Iso.pullbackArcLabeling φ f a : ℕ) : ℤ)) =
        (E.orientedVertexSum (fun b ↦ (f b : ℤ))) ∘ φ := by
    funext v
    exact Iso.orientedVertexSum_pullback φ (fun b ↦ (f b : ℤ)) v
  rw [hsum]
  constructor
  · intro hinj x y hxy
    have := hinj (show (E.orientedVertexSum (fun b ↦ (f b : ℤ)) ∘ φ) (φ.symm x) =
        (E.orientedVertexSum (fun b ↦ (f b : ℤ)) ∘ φ) (φ.symm y) by simp [hxy])
    exact φ.symm.injective this
  · intro hinj x y hxy
    exact φ.injective (hinj hxy)

/-- Digraph isomorphisms preserve antimagicness. -/
theorem Iso.isAntimagic_iff {D : Digraph V} {E : Digraph W}
    [Finite D.arcSet] [Finite E.arcSet] (φ : D.Iso E) :
    D.IsAntimagic ↔ E.IsAntimagic := by
  constructor
  · rintro ⟨f, hf⟩
    let ψ : E.Iso D := φ.symm
    exact ⟨Iso.pullbackArcLabeling ψ f, (Iso.isAntimagicLabeling_pullback_iff ψ f).mpr hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨Iso.pullbackArcLabeling φ f, (Iso.isAntimagicLabeling_pullback_iff φ f).mpr hf⟩

/-- The **Hefetz--Mütze--Schwartz (2010) antimagic directed graph question** (D. Hefetz, T. Mütze,
and J. Schwartz, *On antimagic directed graphs*, J. Graph Theory 64 (2010), 219--232): is every
finite weakly connected loopless directed graph on at least `4` vertices antimagic? -/
def AntimagicDigraphQuestion : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
    D.IsLoopless → D.toSimpleGraphInclusive.Connected → 4 ≤ Nat.card V → D.IsAntimagic

/-- Definitional unfolding of `Digraph.AntimagicDigraphQuestion`. -/
lemma antimagicDigraphQuestion_def :
    AntimagicDigraphQuestion =
      (∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
        D.IsLoopless → D.toSimpleGraphInclusive.Connected → 4 ≤ Nat.card V → D.IsAntimagic) := rfl

/-- Universe-polymorphic characterization of `AntimagicDigraphQuestion` over arbitrary `[Finite V]`
vertex types in any universe `u`. -/
theorem antimagicDigraphQuestion_iff_finite.{u} :
    AntimagicDigraphQuestion ↔
      ∀ ⦃V : Type u⦄ [Finite V] (D : Digraph V),
        D.IsLoopless → D.toSimpleGraphInclusive.Connected → 4 ≤ Nat.card V → D.IsAntimagic := by
  constructor
  · intro h V _ D hloop hconn hcard
    let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let E : Digraph (Fin (Nat.card V)) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
    let φ : D.Iso E :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [E] }
    have hloopE : E.IsLoopless := φ.isLoopless_iff.mp hloop
    let ψ : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change E.toSimpleGraphInclusive.Adj (e a) (e b) ↔ D.toSimpleGraphInclusive.Adj a b
          simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, E] }
    have hconnE : E.toSimpleGraphInclusive.Connected := ψ.connected_iff.mp hconn
    have hcardE : 4 ≤ Nat.card (Fin (Nat.card V)) := by
      rw [Nat.card_fin]; exact hcard
    exact (Iso.isAntimagic_iff φ).mpr (h E hloopE hconnE hcardE)
  · intro h V _ D hloop hconn hcard
    let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let E : Digraph (ULift.{u} V) := ⟨fun x y ↦ D.Adj (e.symm x) (e.symm y)⟩
    let φ : D.Iso E :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [E] }
    have hloopE : E.IsLoopless := φ.isLoopless_iff.mp hloop
    let ψ : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change E.toSimpleGraphInclusive.Adj (e a) (e b) ↔ D.toSimpleGraphInclusive.Adj a b
          simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, E] }
    have hconnE : E.toSimpleGraphInclusive.Connected := ψ.connected_iff.mp hconn
    have hcardE : 4 ≤ Nat.card (ULift.{u} V) := by
      rw [← Nat.card_congr e]; exact hcard
    exact (Iso.isAntimagic_iff φ).mpr (h E hloopE hconnE hcardE)

/-- The directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def directedCycleFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

/-- The directed 3-cycle is not antimagic (Hefetz--Mütze--Schwartz 2010). -/
theorem not_isAntimagic_directedCycleFinThree : ¬ directedCycleFinThree.IsAntimagic := by
  classical
  rintro ⟨f, hbij, hinj⟩
  let a01 : directedCycleFinThree.arcSet :=
    ⟨(0, 1), by simp [directedCycleFinThree, mem_arcSet_iff]⟩
  let a12 : directedCycleFinThree.arcSet :=
    ⟨(1, 2), by simp [directedCycleFinThree, mem_arcSet_iff]⟩
  let a20 : directedCycleFinThree.arcSet :=
    ⟨(2, 0), by simp [directedCycleFinThree, mem_arcSet_iff]⟩
  have harc : ∀ a : directedCycleFinThree.arcSet, a = a01 ∨ a = a12 ∨ a = a20 := by
    rintro ⟨⟨u, v⟩, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact .inl (Subtype.ext (Prod.ext hu hv))
    · exact .inr (.inl (Subtype.ext (Prod.ext hu hv)))
    · exact .inr (.inr (Subtype.ext (Prod.ext hu hv)))
  have hncard : directedCycleFinThree.arcSet.ncard = 3 := by
    have hset :
        directedCycleFinThree.arcSet =
          (({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
      ext ⟨u, v⟩
      simp only [mem_arcSet_iff, directedCycleFinThree, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rw [hset, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have h01_ne : a01 ≠ a12 := by intro h; have := congrArg (fun a ↦ a.1.1) h; simp [a01, a12] at this
  have h02_ne : a01 ≠ a20 := by intro h; have := congrArg (fun a ↦ a.1.1) h; simp [a01, a20] at this
  have h12_ne : a12 ≠ a20 := by intro h; have := congrArg (fun a ↦ a.1.1) h; simp [a12, a20] at this
  have h0 : directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 0 =
      (f a20 : ℤ) - (f a01 : ℤ) := by
    unfold orientedVertexSum
    have hin : (Set.toFinite {a : directedCycleFinThree.arcSet | a.1.2 = 0}).toFinset = {a20} := by
      ext a
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      rcases harc a with rfl | rfl | rfl
      · exact ⟨by simp [a01], fun h ↦ absurd h h02_ne⟩
      · exact ⟨by simp [a12], fun h ↦ absurd h h12_ne⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hout : (Set.toFinite {a : directedCycleFinThree.arcSet | a.1.1 = 0}).toFinset = {a01} := by
      ext a
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      rcases harc a with rfl | rfl | rfl
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨by simp [a12], fun h ↦ absurd h.symm h01_ne⟩
      · exact ⟨by simp [a20], fun h ↦ absurd h.symm h02_ne⟩
    rw [hin, hout]
    simp
  have h1 : directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 1 =
      (f a01 : ℤ) - (f a12 : ℤ) := by
    unfold orientedVertexSum
    have hin : (Set.toFinite {a : directedCycleFinThree.arcSet | a.1.2 = 1}).toFinset = {a01} := by
      ext a
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      rcases harc a with rfl | rfl | rfl
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨by simp [a12], fun h ↦ absurd h.symm h01_ne⟩
      · exact ⟨by simp [a20], fun h ↦ absurd h.symm h02_ne⟩
    have hout : (Set.toFinite {a : directedCycleFinThree.arcSet | a.1.1 = 1}).toFinset = {a12} := by
      ext a
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      rcases harc a with rfl | rfl | rfl
      · exact ⟨by simp [a01], fun h ↦ absurd h h01_ne⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨by simp [a20], fun h ↦ absurd h.symm h12_ne⟩
    rw [hin, hout]
    simp
  have h2 : directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 2 =
      (f a12 : ℤ) - (f a20 : ℤ) := by
    unfold orientedVertexSum
    have hin : (Set.toFinite {a : directedCycleFinThree.arcSet | a.1.2 = 2}).toFinset = {a12} := by
      ext a
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      rcases harc a with rfl | rfl | rfl
      · exact ⟨by simp [a01], fun h ↦ absurd h h01_ne⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨by simp [a20], fun h ↦ absurd h.symm h12_ne⟩
    have hout : (Set.toFinite {a : directedCycleFinThree.arcSet | a.1.1 = 2}).toFinset = {a20} := by
      ext a
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      rcases harc a with rfl | rfl | rfl
      · exact ⟨by simp [a01], fun h ↦ absurd h h02_ne⟩
      · exact ⟨by simp [a12], fun h ↦ absurd h h12_ne⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hin, hout]
    simp
  have hf01 : 1 ≤ f a01 ∧ f a01 ≤ 3 := by
    have := hbij.mapsTo (Set.mem_univ a01); rwa [hncard] at this
  have hf12 : 1 ≤ f a12 ∧ f a12 ≤ 3 := by
    have := hbij.mapsTo (Set.mem_univ a12); rwa [hncard] at this
  have hf20 : 1 ≤ f a20 ∧ f a20 ≤ 3 := by
    have := hbij.mapsTo (Set.mem_univ a20); rwa [hncard] at this
  have hne01 : f a01 ≠ f a12 := hbij.injective.ne h01_ne
  have hne02 : f a01 ≠ f a20 := hbij.injective.ne h02_ne
  have hne12 : f a12 ≠ f a20 := hbij.injective.ne h12_ne
  have hs01 : directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 0 ≠
      directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 1 :=
    hinj.ne (by decide)
  have hs02 : directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 0 ≠
      directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 2 :=
    hinj.ne (by decide)
  have hs12 : directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 1 ≠
      directedCycleFinThree.orientedVertexSum (fun a ↦ (f a : ℤ)) 2 :=
    hinj.ne (by decide)
  rw [h0, h1] at hs01
  rw [h0, h2] at hs02
  rw [h1, h2] at hs12
  omega

end ArcLabeling

end Digraph

/-! ### 2. Antimagic Orientations of Simple Graphs -/

namespace SimpleGraph

section AntimagicOrientation

variable {V W M : Type*}

/-- The oriented vertex sum of `v` in a simple graph `G` equipped with an orientation `D` and an
edge labeling `τ`: the sum of labels on edges entering `v` in `D` minus the sum of labels on edges
leaving `v` in `D`. -/
noncomputable def orientedVertexSum [AddCommGroup M] (G : SimpleGraph V) [Finite G.edgeSet]
    (D : Digraph V) (τ : G.EdgeLabeling M) (v : V) : M :=
  (∑ e ∈ (Set.toFinite {e : G.edgeSet | ∃ u, D.Adj u v ∧ e.1 = s(u, v)}).toFinset, τ e) -
  (∑ e ∈ (Set.toFinite {e : G.edgeSet | ∃ w, D.Adj v w ∧ e.1 = s(v, w)}).toFinset, τ e)

/-- Definitional unfolding of `SimpleGraph.orientedVertexSum`. -/
lemma orientedVertexSum_def [AddCommGroup M] (G : SimpleGraph V) [Finite G.edgeSet]
    (D : Digraph V) (τ : G.EdgeLabeling M) (v : V) :
    G.orientedVertexSum D τ v =
      (∑ e ∈ (Set.toFinite {e : G.edgeSet | ∃ u, D.Adj u v ∧ e.1 = s(u, v)}).toFinset, τ e) -
      (∑ e ∈ (Set.toFinite {e : G.edgeSet | ∃ w, D.Adj v w ∧ e.1 = s(v, w)}).toFinset, τ e) := rfl

/-- The oriented vertex sum of the identically zero edge labeling is zero. -/
@[simp] lemma orientedVertexSum_zero [AddCommGroup M] (G : SimpleGraph V) [Finite G.edgeSet]
    (D : Digraph V) (v : V) :
    G.orientedVertexSum D ((fun _ ↦ (0 : M)) : G.EdgeLabeling M) v = 0 := by
  simp [orientedVertexSum]

/-- An isolated vertex of `G` has oriented vertex sum zero under any orientation `D` of `G`. -/
theorem orientedVertexSum_eq_zero_of_isolated [AddCommGroup M] {G : SimpleGraph V}
    [Finite G.edgeSet] {D : Digraph V} (hD : D.IsOrientationOf G) (τ : G.EdgeLabeling M)
    {v : V} (hv : ∀ w, ¬ G.Adj v w) :
    G.orientedVertexSum D τ v = 0 := by
  unfold orientedVertexSum
  have h1 : (Set.toFinite {e : G.edgeSet | ∃ u, D.Adj u v ∧ e.1 = s(u, v)}).toFinset = ∅ := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, notMem_empty, iff_false, not_exists,
      not_and]
    intro u huv _
    exact hv u (hD.adj_of_adj huv).symm
  have h2 : (Set.toFinite {e : G.edgeSet | ∃ w, D.Adj v w ∧ e.1 = s(v, w)}).toFinset = ∅ := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, notMem_empty, iff_false, not_exists,
      not_and]
    intro w hvw _
    exact hv w (hD.adj_of_adj hvw)
  simp [h1, h2]

/-- On a finite vertex type, `SimpleGraph.orientedVertexSum` expands as the sum over in-neighbors
minus the sum over out-neighbors. -/
theorem orientedVertexSum_eq_sum_filter [Fintype V] [AddCommGroup M] {G : SimpleGraph V}
    [Finite G.edgeSet] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    (τ : G.EdgeLabeling M) (v : V) :
    G.orientedVertexSum D τ v =
      (∑ u ∈ (Finset.univ.filter (fun u ↦ D.Adj u v)).attach,
        τ ⟨s(u.1, v), G.mem_edgeSet.mpr (hD.adj_of_adj (Finset.mem_filter.mp u.2).2)⟩) -
      (∑ w ∈ (Finset.univ.filter (fun w ↦ D.Adj v w)).attach,
        τ ⟨s(v, w.1), G.mem_edgeSet.mpr (hD.adj_of_adj (Finset.mem_filter.mp w.2).2)⟩) := by
  unfold orientedVertexSum
  congr 1
  · symm
    refine Finset.sum_nbij
      (fun u ↦ ⟨s(u.1, v), G.mem_edgeSet.mpr (hD.adj_of_adj (Finset.mem_filter.mp u.2).2)⟩)
      ?_ ?_ ?_ ?_
    · intro u _
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨u.1, (Finset.mem_filter.mp u.2).2, rfl⟩
    · intro u₁ _ u₂ _ heq
      have hsym : s(u₁.1, v) = s(u₂.1, v) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact Subtype.ext h
      · have hadj : D.Adj u₁.1 v := (Finset.mem_filter.mp u₁.2).2
        rw [h] at hadj
        exact absurd hadj (hD.isLoopless v)
    · intro e he
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      rcases he with ⟨u, huv, heq⟩
      refine ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩⟩,
        Finset.mem_coe.mpr (Finset.mem_attach _ _), ?_⟩
      exact Subtype.ext heq.symm
    · intro _ _; rfl
  · symm
    refine Finset.sum_nbij
      (fun w ↦ ⟨s(v, w.1), G.mem_edgeSet.mpr (hD.adj_of_adj (Finset.mem_filter.mp w.2).2)⟩)
      ?_ ?_ ?_ ?_
    · intro w _
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨w.1, (Finset.mem_filter.mp w.2).2, rfl⟩
    · intro w₁ _ w₂ _ heq
      have hsym : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact Subtype.ext h
      · have hadj : D.Adj v w₂.1 := (Finset.mem_filter.mp w₂.2).2
        rw [← h] at hadj
        exact absurd hadj (hD.isLoopless v)
    · intro e he
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      rcases he with ⟨w, hvw, heq⟩
      refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩⟩,
        Finset.mem_coe.mpr (Finset.mem_attach _ _), ?_⟩
      exact Subtype.ext heq.symm
    · intro _ _; rfl

/-- The canonical bijection between the arc set of an orientation `D` of `G` and `G.edgeSet`. -/
noncomputable def arcSetEquivEdgeSet {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) : D.arcSet ≃ G.edgeSet :=
  Equiv.ofBijective
    (fun a ↦ ⟨s(a.1.1, a.1.2), G.mem_edgeSet.mpr (hD.adj_of_adj a.2)⟩)
    ⟨by
      rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ heq
      have hsym : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hD.isOriented h₁ h₂).elim,
    by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases hD.adj_or_adj_of_adj (G.mem_edgeSet.mp he) with huv | hvu
        · exact ⟨⟨(u, v), huv⟩, rfl⟩
        · exact ⟨⟨(v, u), hvu⟩, Subtype.ext (Sym2.eq_swap)⟩⟩

/-- Agreement between `SimpleGraph.orientedVertexSum` and `Digraph.orientedVertexSum` for any
orientation `D` of `G`. -/
theorem orientedVertexSum_eq_digraph [AddCommGroup M] {G : SimpleGraph V} [Finite G.edgeSet]
    {D : Digraph V} [Finite D.arcSet] (hD : D.IsOrientationOf G) (τ : G.EdgeLabeling M) (v : V) :
    G.orientedVertexSum D τ v =
      D.orientedVertexSum (fun a ↦ τ (arcSetEquivEdgeSet hD a)) v := by
  unfold orientedVertexSum Digraph.orientedVertexSum
  congr 1
  · symm
    refine Finset.sum_nbij (fun a ↦ arcSetEquivEdgeSet hD a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
      refine ⟨a.1.1, ha ▸ a.2, ?_⟩
      change s(a.1.1, a.1.2) = s(a.1.1, v)
      rw [ha]
    · intro a₁ _ a₂ _ h
      exact (arcSetEquivEdgeSet hD).injective h
    · intro e he
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      rcases he with ⟨u, huv, heq⟩
      refine ⟨⟨(u, v), huv⟩, ?_, Subtype.ext heq.symm⟩
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    · intro _ _; rfl
  · symm
    refine Finset.sum_nbij (fun a ↦ arcSetEquivEdgeSet hD a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
      refine ⟨a.1.2, ha ▸ a.2, ?_⟩
      change s(a.1.1, a.1.2) = s(v, a.1.2)
      rw [ha]
    · intro a₁ _ a₂ _ h
      exact (arcSetEquivEdgeSet hD).injective h
    · intro e he
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      rcases he with ⟨w, hvw, heq⟩
      refine ⟨⟨(v, w), hvw⟩, ?_, Subtype.ext heq.symm⟩
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    · intro _ _; rfl

/-- A pair `(D, τ)` is an antimagic orientation of `G` if `D` is an orientation of `G`, `τ` is a
bijection from `E(G)` onto `{1, ..., |E(G)|}`, and the oriented vertex sums are pairwise
distinct. -/
def IsAntimagicOrientation (G : SimpleGraph V) [Finite G.edgeSet] (D : Digraph V)
    (τ : G.EdgeLabeling ℕ) : Prop :=
  D.IsOrientationOf G ∧ G.IsBijectiveEdgeLabeling τ ∧
    Function.Injective (G.orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ)))

/-- Definitional unfolding of `SimpleGraph.IsAntimagicOrientation`. -/
lemma isAntimagicOrientation_def (G : SimpleGraph V) [Finite G.edgeSet] (D : Digraph V)
    (τ : G.EdgeLabeling ℕ) :
    G.IsAntimagicOrientation D τ =
      (D.IsOrientationOf G ∧ G.IsBijectiveEdgeLabeling τ ∧
        Function.Injective (G.orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ)))) := rfl

/-- Characterization of antimagic orientations. -/
@[simp, grind =] lemma isAntimagicOrientation_iff {G : SimpleGraph V} [Finite G.edgeSet]
    {D : Digraph V} {τ : G.EdgeLabeling ℕ} :
    G.IsAntimagicOrientation D τ ↔
      D.IsOrientationOf G ∧ G.IsBijectiveEdgeLabeling τ ∧
        Function.Injective (G.orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ))) := .rfl

/-- A simple graph `G` admits an antimagic orientation if there exist an orientation `D` of `G` and
an edge labeling `τ` making `(D, τ)` an antimagic orientation. -/
def HasAntimagicOrientation (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∃ (D : Digraph V) (τ : G.EdgeLabeling ℕ), G.IsAntimagicOrientation D τ

/-- Definitional unfolding of `SimpleGraph.HasAntimagicOrientation`. -/
lemma hasAntimagicOrientation_def (G : SimpleGraph V) [Finite G.edgeSet] :
    G.HasAntimagicOrientation =
      ∃ (D : Digraph V) (τ : G.EdgeLabeling ℕ), G.IsAntimagicOrientation D τ := rfl

/-- Characterization of graphs admitting an antimagic orientation. -/
@[simp, grind =] lemma hasAntimagicOrientation_iff {G : SimpleGraph V} [Finite G.edgeSet] :
    G.HasAntimagicOrientation ↔
      ∃ (D : Digraph V) (τ : G.EdgeLabeling ℕ), G.IsAntimagicOrientation D τ := .rfl

/-- A simple graph `G` admits an antimagic orientation if and only if some orientation `D` of `G`
is an antimagic digraph. -/
theorem hasAntimagicOrientation_iff_exists_isAntimagic {G : SimpleGraph V} [Finite G.edgeSet] :
    G.HasAntimagicOrientation ↔
      ∃ (D : Digraph V) (hD : D.IsOrientationOf G),
        let : Finite D.arcSet := Finite.of_equiv G.edgeSet (arcSetEquivEdgeSet hD).symm
        D.IsAntimagic := by
  constructor
  · rintro ⟨D, τ, hD, hbij, hinj⟩
    refine ⟨D, hD, ?_⟩
    let : Finite D.arcSet := Finite.of_equiv G.edgeSet (arcSetEquivEdgeSet hD).symm
    let e := arcSetEquivEdgeSet hD
    have hcard : D.arcSet.ncard = G.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr e
    refine ⟨fun a ↦ τ (e a), ?_, ?_⟩
    · rw [Digraph.isBijectiveArcLabeling_iff, hcard]
      have hbijE : Set.BijOn e Set.univ Set.univ :=
        ⟨fun _ _ ↦ trivial, fun _ _ _ _ h ↦ e.injective h,
          fun b _ ↦ ⟨e.symm b, trivial, e.apply_symm_apply b⟩⟩
      exact hbij.comp hbijE
    · intro u v huv
      apply hinj
      rw [orientedVertexSum_eq_digraph hD (τ.compRight (Nat.cast : ℕ → ℤ)) u,
        orientedVertexSum_eq_digraph hD (τ.compRight (Nat.cast : ℕ → ℤ)) v]
      exact huv
  · rintro ⟨D, hD, hanti⟩
    let : Finite D.arcSet := Finite.of_equiv G.edgeSet (arcSetEquivEdgeSet hD).symm
    rcases hanti with ⟨f, hbij, hinj⟩
    let e := arcSetEquivEdgeSet hD
    have hcard : G.edgeSet.ncard = D.arcSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr e.symm
    let τ : G.EdgeLabeling ℕ := fun x ↦ f (e.symm x)
    refine ⟨D, τ, hD, ?_, ?_⟩
    · rw [isBijectiveEdgeLabeling_iff, hcard]
      have hbijE : Set.BijOn e.symm Set.univ Set.univ :=
        ⟨fun _ _ ↦ trivial, fun _ _ _ _ h ↦ e.symm.injective h,
          fun a _ ↦ ⟨e a, trivial, e.symm_apply_apply a⟩⟩
      exact hbij.comp hbijE
    · intro u v huv
      apply hinj
      rw [orientedVertexSum_eq_digraph hD (τ.compRight (Nat.cast : ℕ → ℤ)) u,
        orientedVertexSum_eq_digraph hD (τ.compRight (Nat.cast : ℕ → ℤ)) v] at huv
      simpa [τ, EdgeLabeling.compRight, e] using huv

private lemma hasAntimagicOrientation_of_iso {A B : Type*} {G₁ : SimpleGraph A}
    {G₂ : SimpleGraph B} [Finite G₁.edgeSet] [Finite G₂.edgeSet] (ψ : G₁ ≃g G₂)
    (h₁ : G₁.HasAntimagicOrientation) : G₂.HasAntimagicOrientation := by
  rw [hasAntimagicOrientation_iff_exists_isAntimagic] at h₁ ⊢
  rcases h₁ with ⟨D₁, hD₁, hanti₁⟩
  let D₂ : Digraph B := ⟨fun x y ↦ D₁.Adj (ψ.symm x) (ψ.symm y)⟩
  have hD₂ : D₂.IsOrientationOf G₂ := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun x y hxy hyx ↦ hD₁.isOriented hxy hyx, ?_⟩
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D₂]
    constructor
    · rintro ⟨_, h | h⟩
      · exact (ψ.symm.map_rel_iff).mp (hD₁.adj_of_adj h)
      · exact ((ψ.symm.map_rel_iff).mp (hD₁.adj_of_adj h)).symm
    · intro hxy
      refine ⟨G₂.ne_of_adj hxy, ?_⟩
      exact hD₁.adj_or_adj_of_adj (ψ.symm.map_rel_iff.mpr hxy)
  let : Finite D₁.arcSet := Finite.of_equiv G₁.edgeSet (arcSetEquivEdgeSet hD₁).symm
  let : Finite D₂.arcSet := Finite.of_equiv G₂.edgeSet (arcSetEquivEdgeSet hD₂).symm
  let isoD : D₁.Iso D₂ :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := by intro a b; simp [D₂] }
  exact ⟨D₂, hD₂, (Digraph.Iso.isAntimagic_iff isoD).mp hanti₁⟩

/-- Simple-graph isomorphisms preserve the existence of an antimagic orientation. -/
theorem Iso.hasAntimagicOrientation_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) :
    G.HasAntimagicOrientation ↔ H.HasAntimagicOrientation :=
  ⟨hasAntimagicOrientation_of_iso φ, hasAntimagicOrientation_of_iso φ.symm⟩

/-- A simple graph with two distinct isolated vertices does not admit an antimagic orientation. -/
theorem not_hasAntimagicOrientation_of_two_isolated {G : SimpleGraph V} [Finite G.edgeSet]
    {u v : V} (huv : u ≠ v) (hu : ∀ w, ¬ G.Adj u w) (hv : ∀ w, ¬ G.Adj v w) :
    ¬ G.HasAntimagicOrientation := by
  rintro ⟨D, τ, hD, _, hinj⟩
  have hsu : G.orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ)) u = 0 :=
    orientedVertexSum_eq_zero_of_isolated hD _ hu
  have hsv : G.orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ)) v = 0 :=
    orientedVertexSum_eq_zero_of_isolated hD _ hv
  exact huv (hinj (hsu.trans hsv.symm))

/-- Every graph admitting an antimagic orientation has at most one isolated vertex. -/
theorem HasAntimagicOrientation.isolated_subsingleton {G : SimpleGraph V} [Finite G.edgeSet]
    (hG : G.HasAntimagicOrientation) :
    {v : V | ∀ w : V, ¬ G.Adj v w}.Subsingleton := by
  intro u hu v hv
  by_contra huv
  exact not_hasAntimagicOrientation_of_two_isolated huv hu hv hG

/-- The **Hefetz--Mütze--Schwartz (2010) antimagic orientation conjecture** (D. Hefetz, T. Mütze,
and J. Schwartz, *On antimagic directed graphs*, J. Graph Theory 64 (2010), 219--232): every finite
connected simple graph admits an antimagic orientation. -/
def AntimagicOrientationConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.Connected → G.HasAntimagicOrientation

/-- Definitional unfolding of `SimpleGraph.AntimagicOrientationConjecture`. -/
lemma antimagicOrientationConjecture_def :
    AntimagicOrientationConjecture =
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.Connected → G.HasAntimagicOrientation) := rfl

/-- Universe-polymorphic characterization of `AntimagicOrientationConjecture` over arbitrary
`[Finite V]` vertex types in any universe `u`. -/
theorem antimagicOrientationConjecture_iff_finite.{u} :
    AntimagicOrientationConjecture ↔
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), G.Connected → G.HasAntimagicOrientation := by
  refine ⟨fun h V _ G hconn ↦ ?_, fun h V _ G hconn ↦ ?_⟩
  · let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    exact φ.hasAntimagicOrientation_iff.mpr (h _ (φ.connected_iff.mp hconn))
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    exact φ.hasAntimagicOrientation_iff.mpr (h _ (φ.connected_iff.mp hconn))

/-- Every simple graph on a subsingleton vertex type (`|V| ≤ 1`) admits an antimagic orientation. -/
theorem hasAntimagicOrientation_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.HasAntimagicOrientation := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim u v)⟩
  have hncard : G.edgeSet.ncard = 0 := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_of_isEmpty
  have hGbot : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    exact fun h ↦ G.ne_of_adj h (Subsingleton.elim u v)
  let τ : G.EdgeLabeling ℕ := fun _ ↦ 0
  refine ⟨⊥, τ, ?_, ?_, fun u v _ ↦ Subsingleton.elim u v⟩
  · rw [Digraph.isOrientationOf_iff]
    refine ⟨fun _ _ h _ ↦ h, ?_⟩
    rw [hGbot]
    ext u v
    simp [Digraph.toSimpleGraphInclusive, fromRel_adj]
  · refine ⟨fun e _ ↦ False.elim (hempty.false e), fun e₁ _ ↦ False.elim (hempty.false e₁),
      fun k hk ↦ ?_⟩
    rw [hncard] at hk
    exact absurd hk.1 (by have := hk.2; omega)

/-- The complete graph `K₂` admits an antimagic orientation (unlike undirected antimagic labelings,
which do not exist for `K₂`). -/
theorem hasAntimagicOrientation_completeGraph_fin_two :
    (completeGraph (Fin 2)).HasAntimagicOrientation := by
  classical
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hD : D.IsOrientationOf (completeGraph (Fin 2)) := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun u v h₁ h₂ ↦ by omega, ?_⟩
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [D, Digraph.toSimpleGraphInclusive, fromRel_adj]
  have hedge : ∀ e : (completeGraph (Fin 2)).edgeSet, e.1 = s((0 : Fin 2), 1) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h := (completeGraph (Fin 2)).mem_edgeSet.mp he
      fin_cases u <;> fin_cases v
      · exact absurd rfl h
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h
  have hncard : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    have hset : (completeGraph (Fin 2)).edgeSet =
        (({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2))) : Set (Sym2 (Fin 2))) := by
      ext e
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      exact ⟨fun h ↦ hedge ⟨e, h⟩, fun h ↦ h ▸ by simp⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_singleton]
  let τ : (completeGraph (Fin 2)).EdgeLabeling ℕ := fun _ ↦ 1
  refine ⟨D, τ, hD, ?_, ?_⟩
  · rw [isBijectiveEdgeLabeling_iff, hncard]
    refine ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · intro e₁ _ e₂ _ _
      exact Subtype.ext ((hedge e₁).trans (hedge e₂).symm)
    · intro k hk
      have hk1 : k = 1 := by have := hk.1; have := hk.2; omega
      exact ⟨⟨s(0, 1), by simp⟩, trivial, hk1.symm⟩
  · have hsum : ∀ v : Fin 2,
        (completeGraph (Fin 2)).orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ)) v =
          match v with | 0 => -1 | 1 => 1 := by
      intro v
      rw [orientedVertexSum_eq_sum_filter hD]
      fin_cases v
      · have hf1 : Finset.univ.filter (fun x : Fin 2 ↦ D.Adj x 0) = ∅ := by
          ext x; fin_cases x <;> simp [D]
        have hf2 : Finset.univ.filter (fun x : Fin 2 ↦ D.Adj 0 x) = {1} := by
          ext x; fin_cases x <;> simp [D]
        simp [hf1, hf2, τ, EdgeLabeling.compRight]
      · have hf1 : Finset.univ.filter (fun x : Fin 2 ↦ D.Adj x 1) = {0} := by
          ext x; fin_cases x <;> simp [D]
        have hf2 : Finset.univ.filter (fun x : Fin 2 ↦ D.Adj 1 x) = ∅ := by
          ext x; fin_cases x <;> simp [D]
        simp [hf1, hf2, τ, EdgeLabeling.compRight]
    intro u v huv
    rw [hsum u, hsum v] at huv
    fin_cases u <;> fin_cases v
    · rfl
    · simp at huv
    · simp at huv
    · rfl

/-- The 3-cycle `C₃` admits an antimagic orientation (contrasting with the directed 3-cycle). -/
theorem hasAntimagicOrientation_cycleGraph_three :
    (cycleGraph 3).HasAntimagicOrientation := by
  classical
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)⟩
  have hD : D.IsOrientationOf (cycleGraph 3) := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun u v h₁ h₂ ↦ by fin_cases u <;> fin_cases v <;> simp_all [D], ?_⟩
    ext u v
    simp only [D, Digraph.toSimpleGraphInclusive, fromRel_adj, cycleGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hedge : ∀ e : (cycleGraph 3).edgeSet,
      e.1 = s((0 : Fin 3), 1) ∨ e.1 = s((1 : Fin 3), 2) ∨ e.1 = s((0 : Fin 3), 2) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h := (cycleGraph 3).mem_edgeSet.mp he
      fin_cases u <;> fin_cases v <;>
        simp_all [cycleGraph_adj, Sym2.eq_swap]
  have h01_adj : (cycleGraph 3).Adj 0 1 := by decide
  have h12_adj : (cycleGraph 3).Adj 1 2 := by decide
  have h02_adj : (cycleGraph 3).Adj 0 2 := by decide
  have hncard : (cycleGraph 3).edgeSet.ncard = 3 := by
    have hset : (cycleGraph 3).edgeSet =
        (({s((0 : Fin 3), 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) := by
      ext e
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro h; exact hedge ⟨e, h⟩
      · rintro (rfl | rfl | rfl)
        · exact (cycleGraph 3).mem_edgeSet.mpr h01_adj
        · exact (cycleGraph 3).mem_edgeSet.mpr h12_adj
        · exact (cycleGraph 3).mem_edgeSet.mpr h02_adj
    rw [hset, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  let τ : (cycleGraph 3).EdgeLabeling ℕ := fun e ↦
    if e.1 = s(0, 1) then 1 else if e.1 = s(1, 2) then 2 else 3
  have hτ01 : ∀ e : (cycleGraph 3).edgeSet, e.1 = s(0, 1) → τ e = 1 := fun e h ↦ by simp [τ, h]
  have hτ12 : ∀ e : (cycleGraph 3).edgeSet, e.1 = s(1, 2) → τ e = 2 := fun e h ↦ by
    simp [τ, h]
  have hτ02 : ∀ e : (cycleGraph 3).edgeSet, e.1 = s(0, 2) → τ e = 3 := fun e h ↦ by
    simp [τ, h]
  refine ⟨D, τ, hD, ?_, ?_⟩
  · rw [isBijectiveEdgeLabeling_iff, hncard]
    refine ⟨?_, ?_, ?_⟩
    · intro e _
      rcases hedge e with h | h | h
      · rw [hτ01 e h]; exact ⟨by decide, by decide⟩
      · rw [hτ12 e h]; exact ⟨by decide, by decide⟩
      · rw [hτ02 e h]; exact ⟨by decide, by decide⟩
    · intro e₁ _ e₂ _ hEq
      rcases hedge e₁ with h₁ | h₁ | h₁ <;> rcases hedge e₂ with h₂ | h₂ | h₂
      · exact Subtype.ext (h₁.trans h₂.symm)
      · rw [hτ01 e₁ h₁, hτ12 e₂ h₂] at hEq; omega
      · rw [hτ01 e₁ h₁, hτ02 e₂ h₂] at hEq; omega
      · rw [hτ12 e₁ h₁, hτ01 e₂ h₂] at hEq; omega
      · exact Subtype.ext (h₁.trans h₂.symm)
      · rw [hτ12 e₁ h₁, hτ02 e₂ h₂] at hEq; omega
      · rw [hτ02 e₁ h₁, hτ01 e₂ h₂] at hEq; omega
      · rw [hτ02 e₁ h₁, hτ12 e₂ h₂] at hEq; omega
      · exact Subtype.ext (h₁.trans h₂.symm)
    · intro k hk
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by have := hk.1; have := hk.2; omega
      rcases hk_cases with rfl | rfl | rfl
      · exact ⟨⟨s(0, 1), (cycleGraph 3).mem_edgeSet.mpr h01_adj⟩, trivial, by simp [τ]⟩
      · exact ⟨⟨s(1, 2), (cycleGraph 3).mem_edgeSet.mpr h12_adj⟩, trivial, by simp [τ]⟩
      · exact ⟨⟨s(0, 2), (cycleGraph 3).mem_edgeSet.mpr h02_adj⟩, trivial, by simp [τ]⟩
  · have hsum : ∀ v : Fin 3,
        (cycleGraph 3).orientedVertexSum D (τ.compRight (Nat.cast : ℕ → ℤ)) v =
          match v with | 0 => -4 | 1 => -1 | 2 => 5 := by
      intro v
      rw [orientedVertexSum_eq_sum_filter hD]
      fin_cases v
      · have hf1 : Finset.univ.filter (fun x : Fin 3 ↦ D.Adj x 0) = ∅ := by
          ext x; fin_cases x <;> simp [D]
        have hf2 : Finset.univ.filter (fun x : Fin 3 ↦ D.Adj 0 x) = {1, 2} := by
          ext x; fin_cases x <;> simp [D]
        simp only [EdgeLabeling.compRight, Function.comp_apply, τ, Fin.zero_eta]
        rw [Finset.sum_attach (f := fun x : Fin 3 ↦
            ((if s(x, (0 : Fin 3)) = s(0, 1) then 1
              else if s(x, (0 : Fin 3)) = s(1, 2) then 2 else 3 : ℕ) : ℤ)),
          Finset.sum_attach (f := fun x : Fin 3 ↦
            ((if s((0 : Fin 3), x) = s(0, 1) then 1
              else if s((0 : Fin 3), x) = s(1, 2) then 2 else 3 : ℕ) : ℤ)),
          hf1, hf2]
        simp
      · have hf1 : Finset.univ.filter (fun x : Fin 3 ↦ D.Adj x 1) = {0} := by
          ext x; fin_cases x <;> simp [D]
        have hf2 : Finset.univ.filter (fun x : Fin 3 ↦ D.Adj 1 x) = {2} := by
          ext x; fin_cases x <;> simp [D]
        simp only [EdgeLabeling.compRight, Function.comp_apply, τ, Fin.mk_one]
        rw [Finset.sum_attach (f := fun x : Fin 3 ↦
            ((if s(x, (1 : Fin 3)) = s(0, 1) then 1
              else if s(x, (1 : Fin 3)) = s(1, 2) then 2 else 3 : ℕ) : ℤ)),
          Finset.sum_attach (f := fun x : Fin 3 ↦
            ((if s((1 : Fin 3), x) = s(0, 1) then 1
              else if s((1 : Fin 3), x) = s(1, 2) then 2 else 3 : ℕ) : ℤ)),
          hf1, hf2]
        simp
      · have hf1 : Finset.univ.filter (fun x : Fin 3 ↦ D.Adj x 2) = {0, 1} := by
          ext x; fin_cases x <;> simp [D]
        have hf2 : Finset.univ.filter (fun x : Fin 3 ↦ D.Adj 2 x) = ∅ := by
          ext x; fin_cases x <;> simp [D]
        simp only [EdgeLabeling.compRight, Function.comp_apply, τ]
        have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        rw [h2, Finset.sum_attach (f := fun x : Fin 3 ↦
            ((if s(x, (2 : Fin 3)) = s(0, 1) then 1
              else if s(x, (2 : Fin 3)) = s(1, 2) then 2 else 3 : ℕ) : ℤ)),
          Finset.sum_attach (f := fun x : Fin 3 ↦
            ((if s((2 : Fin 3), x) = s(0, 1) then 1
              else if s((2 : Fin 3), x) = s(1, 2) then 2 else 3 : ℕ) : ℤ)),
          hf1, hf2]
        simp [Sym2.eq_swap]
    intro u v huv
    rw [hsum u, hsum v] at huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

end AntimagicOrientation

end SimpleGraph
