module

public import PaperLib.Computability.Automata.TwoWayNFA
public import Mathlib.Logic.Relation

/-!
# Edge-Labelled Graph Databases, Two-Way Expansions, and Path Reachability

This module develops foundational structures and theorems for edge-labelled directed graph
databases over an arbitrary vertex universe `V : Type u` and label alphabet `A : Type v`:

1. **Graph databases (`GraphDatabase`)**: edge-labelled directed graphs `G` with typed adjacency
   `G.adj x a y : Prop`, per-label binary relation `G.AdjRel a`, and underlying irreflexive
   undirected adjacency `G.UndirectedAdj`.
2. **Two-way expansion (`GraphDatabase.twoWay`)**: symmetric expansion over `TwoWayLetter A`
   orienting forward letters `fwd a` along `G.adj x a y` and backward letters `bwd a` along
   `G.adj y a x`, together with double-expansion transport along `TwoWayLetter.flip`.
3. **Labelled paths (`GraphDatabase.PathWord`) and regular path queries
   (`GraphDatabase.PathInLang`)**: inductive word-labelled walks, concatenation splitting, two-way
   word reversal (`pathWord_twoWay_invWord_iff`), one-way path restriction
   (`pathWord_twoWay_map_fwd_iff`), language reachability `G.PathInLang L x y`, monotonicity,
   concatenation, and two-way language inversion (`pathInLang_twoWay_inv_iff`).
4. **Homomorphisms (`GraphDatabase.Hom`)**: structure-preserving vertex maps functorial with
   respect to `twoWay`, `PathWord`, and `PathInLang`, alongside strong-onto homomorphisms
   (`Hom.IsStrongOnto`) lifting paths back along surjective vertex maps.
5. **Disjoint unions (`GraphDatabase.sum`, `GraphDatabase.sigma`) and induced subdatabases
   (`GraphDatabase.induce`)**: binary and indexed disjoint sums with component isolation and path
   lifting in both `sum`/`sigma` and their two-way expansions, induced subdatabases, canonical
   empty/singleton databases, and explicit reachability/non-reachability witnesses.

## Main declarations

* `ModelTheory.GraphDatabase`, `ModelTheory.GraphDatabase.AdjRel`,
  `ModelTheory.GraphDatabase.UndirectedAdj`: edge-labelled directed graph databases and associated
  adjacency relations.
* `ModelTheory.GraphDatabase.twoWay`, `ModelTheory.GraphDatabase.twoWay_adj_fwd`,
  `ModelTheory.GraphDatabase.twoWay_adj_bwd`, `ModelTheory.GraphDatabase.twoWay_twoWay_adj`:
  two-way expansion over `TwoWayLetter A`.
* `ModelTheory.GraphDatabase.PathWord`, `ModelTheory.GraphDatabase.pathWord_nil_iff`,
  `ModelTheory.GraphDatabase.pathWord_singleton_iff`,
  `ModelTheory.GraphDatabase.pathWord_append_iff`,
  `ModelTheory.GraphDatabase.pathWord_twoWay_invWord_iff`,
  `ModelTheory.GraphDatabase.pathWord_twoWay_map_fwd_iff`: labelled walk algebra and two-way
  reversal/one-way restriction.
* `ModelTheory.GraphDatabase.PathInLang`, `ModelTheory.GraphDatabase.pathInLang_iff`,
  `ModelTheory.GraphDatabase.PathInLang.mono`, `ModelTheory.GraphDatabase.PathInLang.trans_mul`,
  `ModelTheory.GraphDatabase.pathInLang_twoWay_inv_iff`,
  `ModelTheory.GraphDatabase.pathInLang_twoWay_of_isOneWay`: language-constrained path queries.
* `ModelTheory.GraphDatabase.Hom`, `ModelTheory.GraphDatabase.Hom.twoWay`,
  `ModelTheory.GraphDatabase.Hom.map_pathWord`, `ModelTheory.GraphDatabase.Hom.map_pathInLang`,
  `ModelTheory.GraphDatabase.Hom.IsStrongOnto`,
  `ModelTheory.GraphDatabase.Hom.IsStrongOnto.lift_pathInLang`: graph database homomorphisms and
  path lifting.
* `ModelTheory.GraphDatabase.sum`, `ModelTheory.GraphDatabase.sigma`,
  `ModelTheory.GraphDatabase.pathWord_sum_inl_iff`,
  `ModelTheory.GraphDatabase.pathWord_sum_twoWay_inl_iff`,
  `ModelTheory.GraphDatabase.pathWord_sigma_iff`,
  `ModelTheory.GraphDatabase.pathWord_sigma_twoWay_iff`,
  `ModelTheory.GraphDatabase.pathInLang_sum_twoWay_inl_iff`,
  `ModelTheory.GraphDatabase.pathInLang_sigma_twoWay_iff`,
  `ModelTheory.GraphDatabase.induce`: disjoint unions, component isolation, and induced
  subdatabases.
* `ModelTheory.GraphDatabase.emptyDB`, `ModelTheory.GraphDatabase.singletonDB`,
  `ModelTheory.GraphDatabase.WitnessLabel`, `ModelTheory.GraphDatabase.academicWitnessDB`,
  `ModelTheory.GraphDatabase.academicWitness_path`,
  `ModelTheory.GraphDatabase.sum_inl_inr_not_pathInLang`: canonical constructors and concrete
  reachability witnesses.
-/

public section

namespace ModelTheory

universe u v w z

/-- Edge-labelled directed graph database over vertex type `V : Type u` and edge-label alphabet
`A : Type v`, specifying for each ordered pair `(x, y)` and label `a` whether a directed
`a`-labelled edge `x —a→ y` is present. -/
@[ext]
structure GraphDatabase (V : Type u) (A : Type v) : Type (max u v) where
  /-- Directed labelled edge predicate: `adj x a y` holds iff there is an `a`-edge from `x` to
  `y`. -/
  adj : V → A → V → Prop

namespace GraphDatabase

section BasicRelations

variable {V : Type u} {A : Type v}

/-- Per-label binary adjacency relation `G.AdjRel a x y ↔ G.adj x a y` for use with
`Relation.ReflTransGen` and relational composition. -/
def AdjRel (G : GraphDatabase V A) (a : A) (x y : V) : Prop :=
  G.adj x a y

/-- Definitional unfolding of `GraphDatabase.AdjRel`. -/
theorem adjRel_def (G : GraphDatabase V A) (a : A) :
    G.AdjRel a = fun x y ↦ G.adj x a y := by rfl

@[simp, grind =]
theorem adjRel_apply (G : GraphDatabase V A) (a : A) (x y : V) :
    G.AdjRel a x y ↔ G.adj x a y := by rfl

/-- Underlying irreflexive undirected adjacency relation of `G`: distinct vertices `x ≠ y`
connected by at least one directed edge in either direction. -/
def UndirectedAdj (G : GraphDatabase V A) (x y : V) : Prop :=
  x ≠ y ∧ ∃ a : A, G.adj x a y ∨ G.adj y a x

/-- Definitional unfolding of `GraphDatabase.UndirectedAdj`. -/
theorem undirectedAdj_def (G : GraphDatabase V A) :
    G.UndirectedAdj = fun x y ↦ x ≠ y ∧ ∃ a : A, G.adj x a y ∨ G.adj y a x := by rfl

@[simp, grind =]
theorem undirectedAdj_iff (G : GraphDatabase V A) (x y : V) :
    G.UndirectedAdj x y ↔ x ≠ y ∧ ∃ a : A, G.adj x a y ∨ G.adj y a x := by rfl

/-- Symmetry of `GraphDatabase.UndirectedAdj`. -/
theorem undirectedAdj_symm (G : GraphDatabase V A) : Std.Symm G.UndirectedAdj :=
  ⟨by
    rintro x y ⟨hne, a, hxy | hyx⟩
    · exact ⟨hne.symm, a, Or.inr hxy⟩
    · exact ⟨hne.symm, a, Or.inl hyx⟩⟩

/-- Irreflexivity of `GraphDatabase.UndirectedAdj`. -/
theorem undirectedAdj_irrefl (G : GraphDatabase V A) : Std.Irrefl G.UndirectedAdj :=
  ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

end BasicRelations

section TwoWayExpansion

variable {V : Type u} {A : Type v}

/-- Two-way expansion of a graph database `G : GraphDatabase V A` over `TwoWayLetter A`:
forward edges `fwd a` follow `G.adj x a y`, and backward edges `bwd a` follow `G.adj y a x`. -/
def twoWay (G : GraphDatabase V A) : GraphDatabase V (TwoWayLetter A) where
  adj x c y :=
    match c with
    | .fwd a => G.adj x a y
    | .bwd a => G.adj y a x

/-- Definitional unfolding of `GraphDatabase.twoWay`. -/
theorem twoWay_def (G : GraphDatabase V A) :
    G.twoWay =
      { adj := fun x c y ↦
          match c with
          | .fwd a => G.adj x a y
          | .bwd a => G.adj y a x } := by rfl

@[simp, grind =]
theorem twoWay_adj_fwd (G : GraphDatabase V A) (x : V) (a : A) (y : V) :
    G.twoWay.adj x (.fwd a) y ↔ G.adj x a y := by rfl

@[simp, grind =]
theorem twoWay_adj_bwd (G : GraphDatabase V A) (x : V) (a : A) (y : V) :
    G.twoWay.adj x (.bwd a) y ↔ G.adj y a x := by rfl

@[simp, grind =]
theorem twoWay_adj_flip (G : GraphDatabase V A) (x : V) (c : TwoWayLetter A) (y : V) :
    G.twoWay.adj x c.flip y ↔ G.twoWay.adj y c x := by
  cases c with
  | fwd a => rw [TwoWayLetter.flip_fwd, twoWay_adj_bwd, twoWay_adj_fwd]
  | bwd a => rw [TwoWayLetter.flip_bwd, twoWay_adj_fwd, twoWay_adj_bwd]

/-- Double two-way expansion `G.twoWay.twoWay` relates outer and inner `TwoWayLetter.flip`. -/
theorem twoWay_twoWay_adj (G : GraphDatabase V A) (x : V)
    (c : TwoWayLetter (TwoWayLetter A)) (y : V) :
    G.twoWay.twoWay.adj x c y ↔
      match c with
      | .fwd d => G.twoWay.adj x d y
      | .bwd d => G.twoWay.adj x d.flip y := by
  cases c with
  | fwd d => rw [twoWay_adj_fwd]
  | bwd d => rw [twoWay_adj_bwd, ← twoWay_adj_flip]

/-- Undirected adjacency is preserved by `GraphDatabase.twoWay`. -/
@[grind =]
theorem twoWay_undirectedAdj_iff (G : GraphDatabase V A) (x y : V) :
    G.twoWay.UndirectedAdj x y ↔ G.UndirectedAdj x y := by
  simp only [undirectedAdj_iff]
  constructor
  · rintro ⟨hne, c, hxy | hyx⟩
    · cases c with
      | fwd a => exact ⟨hne, a, Or.inl ((twoWay_adj_fwd G x a y).mp hxy)⟩
      | bwd a => exact ⟨hne, a, Or.inr ((twoWay_adj_bwd G x a y).mp hxy)⟩
    · cases c with
      | fwd a => exact ⟨hne, a, Or.inr ((twoWay_adj_fwd G y a x).mp hyx)⟩
      | bwd a => exact ⟨hne, a, Or.inl ((twoWay_adj_bwd G y a x).mp hyx)⟩
  · rintro ⟨hne, a, hxy | hyx⟩
    · exact ⟨hne, .fwd a, Or.inl ((twoWay_adj_fwd G x a y).mpr hxy)⟩
    · exact ⟨hne, .fwd a, Or.inr ((twoWay_adj_fwd G y a x).mpr hyx)⟩

end TwoWayExpansion

section LabelledPaths

variable {V : Type u} {A : Type v}

/-- Inductive predicate `G.PathWord x w y` witnessing a directed walk from `x` to `y` in `G`
labelled by the word `w : List A`. -/
inductive PathWord (G : GraphDatabase V A) : V → List A → V → Prop
  | nil (x : V) : PathWord G x [] x
  | cons {x y z : V} {a : A} {w : List A} :
      G.adj x a y → PathWord G y w z → PathWord G x (a :: w) z

@[simp, grind =]
theorem pathWord_nil_iff (G : GraphDatabase V A) (x y : V) :
    G.PathWord x [] y ↔ x = y := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact PathWord.nil x

@[simp, grind =]
theorem pathWord_cons_iff (G : GraphDatabase V A) (x z : V) (a : A) (w : List A) :
    G.PathWord x (a :: w) z ↔ ∃ y : V, G.adj x a y ∧ G.PathWord y w z := by
  constructor
  · intro h
    cases h with
    | cons hxy hyz => exact ⟨_, hxy, hyz⟩
  · rintro ⟨y, hxy, hyz⟩
    exact PathWord.cons hxy hyz

/-- Single-letter `PathWord` characterization: a length-1 walk is a single directed edge. -/
@[grind =]
theorem pathWord_singleton_iff (G : GraphDatabase V A) (x : V) (a : A) (y : V) :
    G.PathWord x [a] y ↔ G.adj x a y := by
  simp

/-- Concatenation splitting for `PathWord`: a walk labelled `u ++ v` from `x` to `z` splits at an
intermediate vertex `y` into a walk labelled `u` from `x` to `y` and a walk labelled `v` from `y`
to `z`. -/
theorem pathWord_append_iff (G : GraphDatabase V A) (x z : V) (u v : List A) :
    G.PathWord x (u ++ v) z ↔ ∃ y : V, G.PathWord x u y ∧ G.PathWord y v z := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hrz⟩
      obtain ⟨y, hry, hyz⟩ := (ih r).mp hrz
      exact ⟨y, PathWord.cons hxr hry, hyz⟩
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨r, hxr, hry⟩ := (pathWord_cons_iff G x y a u).mp hxy
      exact ⟨r, hxr, (ih r).mpr ⟨y, hry, hyz⟩⟩

/-- Transitivity of `PathWord` under list concatenation. -/
theorem PathWord.trans {G : GraphDatabase V A} {x y z : V} {u v : List A}
    (hu : G.PathWord x u y) (hv : G.PathWord y v z) : G.PathWord x (u ++ v) z :=
  (pathWord_append_iff G x z u v).mpr ⟨y, hu, hv⟩

/-- Single-step suffix extension of a `PathWord`. -/
theorem PathWord.snoc {G : GraphDatabase V A} {x y z : V} {w : List A} {a : A}
    (hw : G.PathWord x w y) (hyz : G.adj y a z) : G.PathWord x (w ++ [a]) z :=
  hw.trans ((pathWord_singleton_iff G y a z).mpr hyz)

/-- In the two-way expansion `G.twoWay`, a path labelled `Language.invWord w` from `x` to `y`
exists if and only if a path labelled `w` exists from `y` to `x`. -/
@[simp, grind =]
theorem pathWord_twoWay_invWord_iff (G : GraphDatabase V A) (x y : V)
    (w : List (TwoWayLetter A)) :
    G.twoWay.PathWord x (Language.invWord w) y ↔ G.twoWay.PathWord y w x := by
  induction w generalizing x y with
  | nil =>
    rw [Language.invWord_nil, pathWord_nil_iff, pathWord_nil_iff, eq_comm]
  | cons c w ih =>
    rw [Language.invWord_cons, pathWord_append_iff, pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hry⟩
      rw [pathWord_singleton_iff, twoWay_adj_flip] at hry
      exact ⟨r, hry, (ih x r).mp hxr⟩
    · rintro ⟨r, hyr, hrx⟩
      rw [← twoWay_adj_flip, ← pathWord_singleton_iff G.twoWay r c.flip y] at hyr
      exact ⟨r, (ih x r).mpr hrx, hyr⟩

/-- One-way restriction theorem: a walk in `G.twoWay` labelled exclusively by forward letters
`w.map TwoWayLetter.fwd` corresponds bijectively to a walk in `G` labelled `w`. -/
@[simp, grind =]
theorem pathWord_twoWay_map_fwd_iff (G : GraphDatabase V A) (x y : V) (w : List A) :
    G.twoWay.PathWord x (w.map TwoWayLetter.fwd) y ↔ G.PathWord x w y := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, pathWord_cons_iff, pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hry⟩
      rw [twoWay_adj_fwd] at hxr
      exact ⟨r, hxr, (ih r).mp hry⟩
    · rintro ⟨r, hxr, hry⟩
      exact ⟨r, (twoWay_adj_fwd G x a r).mpr hxr, (ih r).mpr hry⟩

/-- One-way restriction from an explicit forward-letter hypothesis on
`w : List (TwoWayLetter A)`. -/
theorem pathWord_twoWay_of_forall_fwd (G : GraphDatabase V A) (x y : V)
    (w : List (TwoWayLetter A)) (hw : ∀ c ∈ w, ∃ a, c = TwoWayLetter.fwd a) :
    G.twoWay.PathWord x w y ↔ G.PathWord x (w.map TwoWayLetter.letter) y := by
  have hmap : w = (w.map TwoWayLetter.letter).map TwoWayLetter.fwd := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      obtain ⟨a, rfl⟩ := hw d List.mem_cons_self
      simp only [List.map_cons, TwoWayLetter.letter_fwd]
      congr 1
      exact ih fun e he ↦ hw e (List.mem_cons_of_mem _ he)
  conv_lhs => rw [hmap]
  exact pathWord_twoWay_map_fwd_iff G x y (w.map TwoWayLetter.letter)

/-- Single-letter path reachability in `G` coincides with `Relation.ReflTransGen (G.AdjRel a)`. -/
theorem pathWord_replicate_iff_reflTransGen (G : GraphDatabase V A) (a : A) (x y : V) :
    (∃ k : ℕ, G.PathWord x (List.replicate k a) y) ↔ Relation.ReflTransGen (G.AdjRel a) x y := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero =>
      rw [List.replicate_zero, pathWord_nil_iff] at hk
      subst hk
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [List.replicate_succ, pathWord_cons_iff] at hk
      obtain ⟨r, hxr, hry⟩ := hk
      exact Relation.ReflTransGen.head ((adjRel_apply G a x r).mpr hxr) (ih r hry)
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [List.replicate_succ']
      exact hk.snoc ((adjRel_apply G a b c).mp hbc)

end LabelledPaths

section LanguageReachability

variable {V : Type u} {A : Type v}

/-- Regular path query reachability: `G.PathInLang L x y` holds iff there exists a word `w ∈ L`
labelling a walk from `x` to `y` in `G`. -/
def PathInLang (G : GraphDatabase V A) (L : Language A) (x y : V) : Prop :=
  ∃ w ∈ L, G.PathWord x w y

/-- Definitional unfolding of `GraphDatabase.PathInLang`. -/
theorem pathInLang_def (G : GraphDatabase V A) (L : Language A) :
    G.PathInLang L = fun x y ↦ ∃ w ∈ L, G.PathWord x w y := by rfl

@[simp, grind =]
theorem pathInLang_iff (G : GraphDatabase V A) (L : Language A) (x y : V) :
    G.PathInLang L x y ↔ ∃ w ∈ L, G.PathWord x w y := by rfl

/-- Monotonicity of `PathInLang` in the query language `L`. -/
theorem PathInLang.mono {G : GraphDatabase V A} {L₁ L₂ : Language A} (hL : L₁ ≤ L₂)
    {x y : V} (h : G.PathInLang L₁ x y) : G.PathInLang L₂ x y := by
  obtain ⟨w, hw, hpath⟩ := (pathInLang_iff G L₁ x y).mp h
  exact (pathInLang_iff G L₂ x y).mpr ⟨w, hL hw, hpath⟩

/-- Reflexivity of `PathInLang` whenever the empty word `[]` belongs to `L`. -/
theorem PathInLang.nil_of_one_mem {G : GraphDatabase V A} {L : Language A}
    (h1 : ([] : List A) ∈ L) (x : V) : G.PathInLang L x x :=
  (pathInLang_iff G L x x).mpr ⟨[], h1, PathWord.nil x⟩

/-- Transitivity of `PathInLang` under language concatenation `L₁ * L₂`. -/
theorem PathInLang.trans_mul {G : GraphDatabase V A} {L₁ L₂ : Language A} {x y z : V}
    (h₁ : G.PathInLang L₁ x y) (h₂ : G.PathInLang L₂ y z) : G.PathInLang (L₁ * L₂) x z := by
  obtain ⟨u, hu, hpu⟩ := (pathInLang_iff G L₁ x y).mp h₁
  obtain ⟨v, hv, hpv⟩ := (pathInLang_iff G L₂ y z).mp h₂
  exact (pathInLang_iff G (L₁ * L₂) x z).mpr
    ⟨u ++ v, Language.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩, hpu.trans hpv⟩

/-- Two-way language inversion theorem: reachability in `G.twoWay` under `L.inv` from `x` to `y`
is equivalent to reachability in `G.twoWay` under `L` from `y` to `x`. -/
@[grind =]
theorem pathInLang_twoWay_inv_iff (G : GraphDatabase V A) (L : Language (TwoWayLetter A))
    (x y : V) :
    G.twoWay.PathInLang L.inv x y ↔ G.twoWay.PathInLang L y x := by
  simp only [pathInLang_iff, Language.mem_inv_iff]
  constructor
  · rintro ⟨w, hw, hpath⟩
    exact ⟨Language.invWord w, hw, (pathWord_twoWay_invWord_iff G y x w).mpr hpath⟩
  · rintro ⟨w, hw, hpath⟩
    refine ⟨Language.invWord w, ?_, ?_⟩
    · simpa [Language.invWord_invWord] using hw
    · exact (pathWord_twoWay_invWord_iff G y x (Language.invWord w)).mp
        (by simpa [Language.invWord_invWord] using hpath)

/-- One-way language reachability equivalence: if `L : Language (TwoWayLetter A)` is one-way
(`L.IsOneWay`), then `G.twoWay.PathInLang L x y` holds iff `G.PathInLang (L.map TwoWayLetter.letter)
x y`. -/
theorem pathInLang_twoWay_of_isOneWay (G : GraphDatabase V A) {L : Language (TwoWayLetter A)}
    (hL : L.IsOneWay) (x y : V) :
    G.twoWay.PathInLang L x y ↔ G.PathInLang (L.map TwoWayLetter.letter) x y := by
  rw [Language.isOneWay_iff] at hL
  simp only [pathInLang_iff]
  have hmem : ∀ u, u ∈ L.map TwoWayLetter.letter ↔ ∃ w ∈ L, w.map TwoWayLetter.letter = u :=
    fun _ ↦ Iff.rfl
  simp only [hmem]
  constructor
  · rintro ⟨w, hw, hpath⟩
    exact ⟨w.map TwoWayLetter.letter, ⟨w, hw, rfl⟩,
      (pathWord_twoWay_of_forall_fwd G x y w (hL w hw)).mp hpath⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, hpath⟩
    exact ⟨w, hw, (pathWord_twoWay_of_forall_fwd G x y w (hL w hw)).mpr hpath⟩

/-- Reachability along `G.twoWay` preserves the undirected connected component of `G`. -/
theorem PathWord.twoWay_reflTransGen_undirectedAdj {G : GraphDatabase V A} {x y : V}
    {w : List (TwoWayLetter A)} (h : G.twoWay.PathWord x w y) :
    Relation.ReflTransGen G.UndirectedAdj x y := by
  induction h with
  | nil _ => exact Relation.ReflTransGen.refl
  | @cons x r z c w hxr _ ih =>
    by_cases hne : x = r
    · subst hne; exact ih
    · have hadj : G.UndirectedAdj x r := by
        rw [undirectedAdj_iff]
        cases c with
        | fwd a => exact ⟨hne, a, Or.inl ((twoWay_adj_fwd G x a r).mp hxr)⟩
        | bwd a => exact ⟨hne, a, Or.inr ((twoWay_adj_bwd G x a r).mp hxr)⟩
      exact Relation.ReflTransGen.head hadj ih

end LanguageReachability

section Homomorphisms

variable {V : Type u} {W : Type w} {Z : Type z} {A : Type v}

/-- Homomorphism `f : G.Hom H` between edge-labelled graph databases `G : GraphDatabase V A` and
`H : GraphDatabase W A`, preserving all labelled directed edges. -/
@[ext]
structure Hom (G : GraphDatabase V A) (H : GraphDatabase W A) : Type (max u w v) where
  /-- Underlying vertex map `V → W`. -/
  toFun : V → W
  /-- Preservation of `a`-labelled directed edges. -/
  map_adj' : ∀ {x : V} {a : A} {y : V}, G.adj x a y → H.adj (toFun x) a (toFun y)

namespace Hom

instance (G : GraphDatabase V A) (H : GraphDatabase W A) :
    DFunLike (G.Hom H) V (fun _ ↦ W) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Definitional unfolding of function application on `GraphDatabase.Hom`. -/
theorem coe_def {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) :
    (f : V → W) = f.toFun := by rfl

/-- Homomorphisms preserve labelled directed edges. -/
theorem map_adj {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H)
    {x : V} {a : A} {y : V} (h : G.adj x a y) : H.adj (f x) a (f y) :=
  f.map_adj' h

/-- Identity homomorphism on `G`. -/
def id (G : GraphDatabase V A) : G.Hom G where
  toFun x := x
  map_adj' h := h

/-- Definitional unfolding of `GraphDatabase.Hom.id`. -/
theorem id_def (G : GraphDatabase V A) :
    Hom.id G = ⟨fun x ↦ x, fun h ↦ h⟩ := by rfl

@[simp, grind =]
theorem id_apply (G : GraphDatabase V A) (x : V) : Hom.id G x = x := by rfl

/-- Composition `g.comp f` of graph database homomorphisms. -/
def comp {G : GraphDatabase V A} {H : GraphDatabase W A} {K : GraphDatabase Z A}
    (g : H.Hom K) (f : G.Hom H) : G.Hom K where
  toFun x := g (f x)
  map_adj' h := g.map_adj (f.map_adj h)

/-- Definitional unfolding of `GraphDatabase.Hom.comp`. -/
theorem comp_def {G : GraphDatabase V A} {H : GraphDatabase W A} {K : GraphDatabase Z A}
    (g : H.Hom K) (f : G.Hom H) :
    g.comp f = ⟨fun x ↦ g (f x), fun h ↦ g.map_adj (f.map_adj h)⟩ := by rfl

@[simp, grind =]
theorem comp_apply {G : GraphDatabase V A} {H : GraphDatabase W A} {K : GraphDatabase Z A}
    (g : H.Hom K) (f : G.Hom H) (x : V) : (g.comp f) x = g (f x) := by rfl

/-- Functorial action of `f : G.Hom H` on two-way expansions `G.twoWay.Hom H.twoWay`. -/
def twoWay {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) :
    G.twoWay.Hom H.twoWay where
  toFun x := f x
  map_adj' {x c y} h := by
    cases c with
    | fwd a =>
      exact (twoWay_adj_fwd H (f x) a (f y)).mpr (f.map_adj ((twoWay_adj_fwd G x a y).mp h))
    | bwd a =>
      exact (twoWay_adj_bwd H (f x) a (f y)).mpr (f.map_adj ((twoWay_adj_bwd G x a y).mp h))

/-- Definitional unfolding of `GraphDatabase.Hom.twoWay`. -/
theorem twoWay_def {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) :
    f.twoWay =
      ⟨fun x ↦ f x, fun {x c y} h ↦
        match c with
        | .fwd a => (twoWay_adj_fwd H (f x) a (f y)).mpr
            (f.map_adj ((twoWay_adj_fwd G x a y).mp h))
        | .bwd a => (twoWay_adj_bwd H (f x) a (f y)).mpr
            (f.map_adj ((twoWay_adj_bwd G x a y).mp h))⟩ := by
  ext x
  rfl

@[simp, grind =]
theorem twoWay_apply {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) (x : V) :
    f.twoWay x = f x := by rfl

/-- Homomorphisms preserve `PathWord` walks. -/
theorem map_pathWord {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H)
    {x y : V} {w : List A} (h : G.PathWord x w y) : H.PathWord (f x) w (f y) := by
  induction h with
  | nil x => exact PathWord.nil (f x)
  | cons hxy _ ih => exact PathWord.cons (f.map_adj hxy) ih

/-- Homomorphisms preserve `PathInLang` reachability. -/
theorem map_pathInLang {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H)
    {L : Language A} {x y : V} (h : G.PathInLang L x y) : H.PathInLang L (f x) (f y) := by
  obtain ⟨w, hw, hpath⟩ := (pathInLang_iff G L x y).mp h
  exact (pathInLang_iff H L (f x) (f y)).mpr ⟨w, hw, f.map_pathWord hpath⟩

/-- Strong-onto property for a homomorphism `f : G.Hom H`: vertex surjectivity together with
strong edge reflection (`H.adj (f x) a (f y) → G.adj x a y`). -/
def IsStrongOnto {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) : Prop :=
  Function.Surjective f ∧ ∀ {x : V} {a : A} {y : V}, H.adj (f x) a (f y) → G.adj x a y

/-- Definitional unfolding of `GraphDatabase.Hom.IsStrongOnto`. -/
theorem isStrongOnto_def {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) :
    f.IsStrongOnto =
      (Function.Surjective f ∧ ∀ {x : V} {a : A} {y : V}, H.adj (f x) a (f y) → G.adj x a y) :=
  by rfl

@[simp, grind =]
theorem isStrongOnto_iff {G : GraphDatabase V A} {H : GraphDatabase W A} (f : G.Hom H) :
    f.IsStrongOnto ↔
      Function.Surjective f ∧ ∀ {x : V} {a : A} {y : V}, H.adj (f x) a (f y) → G.adj x a y :=
  by rfl

/-- Strong-onto homomorphisms are preserved under two-way expansion. -/
theorem IsStrongOnto.twoWay {G : GraphDatabase V A} {H : GraphDatabase W A} {f : G.Hom H}
    (hf : f.IsStrongOnto) : f.twoWay.IsStrongOnto := by
  obtain ⟨hsurj, hrefl⟩ := (isStrongOnto_iff f).mp hf
  rw [isStrongOnto_iff]
  refine ⟨hsurj, fun {x c y} h ↦ ?_⟩
  cases c with
  | fwd a =>
    exact (twoWay_adj_fwd G x a y).mpr (hrefl ((twoWay_adj_fwd H (f.twoWay x) a (f.twoWay y)).mp h))
  | bwd a =>
    exact (twoWay_adj_bwd G x a y).mpr (hrefl ((twoWay_adj_bwd H (f.twoWay x) a (f.twoWay y)).mp h))

/-- Strong-onto homomorphisms lift any walk `H.PathWord (f x) w y'` back to a walk
`G.PathWord x w y` over some preimage `y` with `f y = y'`. -/
theorem IsStrongOnto.lift_pathWord {G : GraphDatabase V A} {H : GraphDatabase W A} {f : G.Hom H}
    (hf : f.IsStrongOnto) {x : V} {w : List A} {y' : W}
    (h : H.PathWord (f x) w y') : ∃ y : V, f y = y' ∧ G.PathWord x w y := by
  obtain ⟨hsurj, hrefl⟩ := (isStrongOnto_iff f).mp hf
  induction w generalizing x with
  | nil =>
    rw [pathWord_nil_iff] at h
    exact ⟨x, h, PathWord.nil x⟩
  | cons a w ih =>
    rw [pathWord_cons_iff] at h
    obtain ⟨r', hxr', hr'y⟩ := h
    obtain ⟨r, rfl⟩ := hsurj r'
    obtain ⟨y, hy, hry⟩ := ih hr'y
    exact ⟨y, hy, PathWord.cons (hrefl hxr') hry⟩

/-- Strong-onto homomorphisms lift language reachability `H.PathInLang L (f x) y'` back to a
preimage `y` with `f y = y'` and `G.PathInLang L x y`. -/
theorem IsStrongOnto.lift_pathInLang {G : GraphDatabase V A} {H : GraphDatabase W A} {f : G.Hom H}
    (hf : f.IsStrongOnto) {L : Language A} {x : V} {y' : W}
    (h : H.PathInLang L (f x) y') : ∃ y : V, f y = y' ∧ G.PathInLang L x y := by
  obtain ⟨w, hw, hpath⟩ := (pathInLang_iff H L (f x) y').mp h
  obtain ⟨y, hy, hlift⟩ := hf.lift_pathWord hpath
  exact ⟨y, hy, (pathInLang_iff G L x y).mpr ⟨w, hw, hlift⟩⟩

end Hom

end Homomorphisms

section DisjointSumsAndInduced

variable {V : Type u} {W : Type w} {ι : Type z} {A : Type v}

/-- Binary disjoint union `G₁.sum G₂ : GraphDatabase (V ⊕ W) A` placing `G₁` on `Sum.inl` and
`G₂` on `Sum.inr` with no cross-component edges. -/
def sum (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) : GraphDatabase (V ⊕ W) A where
  adj p a q :=
    match p, q with
    | .inl x, .inl y => G₁.adj x a y
    | .inr x, .inr y => G₂.adj x a y
    | _, _ => False

/-- Definitional unfolding of `GraphDatabase.sum`. -/
theorem sum_def (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) :
    G₁.sum G₂ =
      { adj := fun p a q ↦
          match p, q with
          | .inl x, .inl y => G₁.adj x a y
          | .inr x, .inr y => G₂.adj x a y
          | _, _ => False } := by rfl

@[simp, grind =]
theorem sum_adj_inl_inl (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : V) (a : A) (y : V) :
    (G₁.sum G₂).adj (.inl x) a (.inl y) ↔ G₁.adj x a y := by rfl

@[simp, grind =]
theorem sum_adj_inr_inr (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : W) (a : A) (y : W) :
    (G₁.sum G₂).adj (.inr x) a (.inr y) ↔ G₂.adj x a y := by rfl

@[simp, grind =]
theorem sum_adj_inl_inr_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : V) (a : A) (y : W) :
    (G₁.sum G₂).adj (.inl x) a (.inr y) ↔ False := by rfl

/-- No directed edge in `G₁.sum G₂` crosses from `Sum.inl` to `Sum.inr`. -/
theorem not_sum_adj_inl_inr (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : V) (a : A) (y : W) :
    ¬ (G₁.sum G₂).adj (.inl x) a (.inr y) := by
  intro h; exact h

@[simp, grind =]
theorem sum_adj_inr_inl_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : W) (a : A) (y : V) :
    (G₁.sum G₂).adj (.inr x) a (.inl y) ↔ False := by rfl

/-- No directed edge in `G₁.sum G₂` crosses from `Sum.inr` to `Sum.inl`. -/
theorem not_sum_adj_inr_inl (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : W) (a : A) (y : V) :
    ¬ (G₁.sum G₂).adj (.inr x) a (.inl y) := by
  intro h; exact h

/-- Canonical left inclusion homomorphism `G₁.Hom (G₁.sum G₂)`. -/
def inlHom (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) : G₁.Hom (G₁.sum G₂) where
  toFun := Sum.inl
  map_adj' {x a y} h := (sum_adj_inl_inl G₁ G₂ x a y).mpr h

/-- Definitional unfolding of `GraphDatabase.inlHom`. -/
theorem inlHom_def (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) :
    inlHom G₁ G₂ = ⟨Sum.inl, fun {x a y} h ↦ (sum_adj_inl_inl G₁ G₂ x a y).mpr h⟩ := by rfl

@[simp, grind =]
theorem inlHom_apply (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) (x : V) :
    inlHom G₁ G₂ x = Sum.inl x := by rfl

/-- Canonical right inclusion homomorphism `G₂.Hom (G₁.sum G₂)`. -/
def inrHom (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) : G₂.Hom (G₁.sum G₂) where
  toFun := Sum.inr
  map_adj' {x a y} h := (sum_adj_inr_inr G₁ G₂ x a y).mpr h

/-- Definitional unfolding of `GraphDatabase.inrHom`. -/
theorem inrHom_def (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) :
    inrHom G₁ G₂ = ⟨Sum.inr, fun {x a y} h ↦ (sum_adj_inr_inr G₁ G₂ x a y).mpr h⟩ := by rfl

@[simp, grind =]
theorem inrHom_apply (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A) (x : W) :
    inrHom G₁ G₂ x = Sum.inr x := by rfl

/-- Every walk in `G₁.sum G₂` starting at `.inl x` ends in `.inl y` for a unique `y : V` and
lifts to `G₁.PathWord x w y`. -/
theorem pathWord_sum_inl_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : V) (w : List A) (q : V ⊕ W) :
    (G₁.sum G₂).PathWord (.inl x) w q ↔ ∃ y : V, q = .inl y ∧ G₁.PathWord x w y := by
  induction w generalizing x with
  | nil =>
    rw [pathWord_nil_iff]
    constructor
    · rintro rfl; exact ⟨x, rfl, PathWord.nil x⟩
    · rintro ⟨y, rfl, hy⟩; rw [pathWord_nil_iff] at hy; subst hy; rfl
  | cons a w ih =>
    rw [pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hrq⟩
      cases r with
      | inl x' =>
        obtain ⟨y, rfl, hy⟩ := (ih x').mp hrq
        exact ⟨y, rfl, PathWord.cons ((sum_adj_inl_inl G₁ G₂ x a x').mp hxr) hy⟩
      | inr y' => exact False.elim ((not_sum_adj_inl_inr G₁ G₂ x a y') hxr)
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨x', hxx', hx'y⟩ := (pathWord_cons_iff G₁ x y a w).mp hy
      exact ⟨.inl x', (sum_adj_inl_inl G₁ G₂ x a x').mpr hxx', (ih x').mpr ⟨y, rfl, hx'y⟩⟩

/-- Every walk in `G₁.sum G₂` starting at `.inr x` ends in `.inr y` for a unique `y : W` and
lifts to `G₂.PathWord x w y`. -/
theorem pathWord_sum_inr_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : W) (w : List A) (q : V ⊕ W) :
    (G₁.sum G₂).PathWord (.inr x) w q ↔ ∃ y : W, q = .inr y ∧ G₂.PathWord x w y := by
  induction w generalizing x with
  | nil =>
    rw [pathWord_nil_iff]
    constructor
    · rintro rfl; exact ⟨x, rfl, PathWord.nil x⟩
    · rintro ⟨y, rfl, hy⟩; rw [pathWord_nil_iff] at hy; subst hy; rfl
  | cons a w ih =>
    rw [pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hrq⟩
      cases r with
      | inl x' => exact False.elim ((not_sum_adj_inr_inl G₁ G₂ x a x') hxr)
      | inr y' =>
        obtain ⟨y, rfl, hy⟩ := (ih y').mp hrq
        exact ⟨y, rfl, PathWord.cons ((sum_adj_inr_inr G₁ G₂ x a y').mp hxr) hy⟩
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨y', hyy', hy'y⟩ := (pathWord_cons_iff G₂ x y a w).mp hy
      exact ⟨.inr y', (sum_adj_inr_inr G₁ G₂ x a y').mpr hyy', (ih y').mpr ⟨y, rfl, hy'y⟩⟩

/-- Every two-way walk in `(G₁.sum G₂).twoWay` starting at `.inl x` stays in `Sum.inl` and lifts
to `G₁.twoWay.PathWord x w y`. -/
theorem pathWord_sum_twoWay_inl_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : V) (w : List (TwoWayLetter A)) (q : V ⊕ W) :
    (G₁.sum G₂).twoWay.PathWord (.inl x) w q ↔
      ∃ y : V, q = .inl y ∧ G₁.twoWay.PathWord x w y := by
  induction w generalizing x with
  | nil =>
    rw [pathWord_nil_iff]
    constructor
    · rintro rfl; exact ⟨x, rfl, PathWord.nil x⟩
    · rintro ⟨y, rfl, hy⟩; rw [pathWord_nil_iff] at hy; subst hy; rfl
  | cons c w ih =>
    rw [pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hrq⟩
      cases r with
      | inl x' =>
        obtain ⟨y, rfl, hy⟩ := (ih x').mp hrq
        have hx' : G₁.twoWay.adj x c x' := by
          cases c with
          | fwd a =>
            exact (twoWay_adj_fwd G₁ x a x').mpr
              ((sum_adj_inl_inl G₁ G₂ x a x').mp ((twoWay_adj_fwd _ _ a _).mp hxr))
          | bwd a =>
            exact (twoWay_adj_bwd G₁ x a x').mpr
              ((sum_adj_inl_inl G₁ G₂ x' a x).mp ((twoWay_adj_bwd _ _ a _).mp hxr))
        exact ⟨y, rfl, PathWord.cons hx' hy⟩
      | inr y' =>
        exfalso
        cases c with
        | fwd a => exact (not_sum_adj_inl_inr G₁ G₂ x a y') ((twoWay_adj_fwd _ _ a _).mp hxr)
        | bwd a => exact (not_sum_adj_inr_inl G₁ G₂ y' a x) ((twoWay_adj_bwd _ _ a _).mp hxr)
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨x', hxx', hx'y⟩ := (pathWord_cons_iff G₁.twoWay x y c w).mp hy
      have hx' : (G₁.sum G₂).twoWay.adj (.inl x) c (.inl x') := by
        cases c with
        | fwd a =>
          exact (twoWay_adj_fwd (G₁.sum G₂) (.inl x) a (.inl x')).mpr
            ((sum_adj_inl_inl G₁ G₂ x a x').mpr ((twoWay_adj_fwd G₁ x a x').mp hxx'))
        | bwd a =>
          exact (twoWay_adj_bwd (G₁.sum G₂) (.inl x) a (.inl x')).mpr
            ((sum_adj_inl_inl G₁ G₂ x' a x).mpr ((twoWay_adj_bwd G₁ x a x').mp hxx'))
      exact ⟨.inl x', hx', (ih x').mpr ⟨y, rfl, hx'y⟩⟩

/-- Every two-way walk in `(G₁.sum G₂).twoWay` starting at `.inr x` stays in `Sum.inr` and lifts
to `G₂.twoWay.PathWord x w y`. -/
theorem pathWord_sum_twoWay_inr_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (x : W) (w : List (TwoWayLetter A)) (q : V ⊕ W) :
    (G₁.sum G₂).twoWay.PathWord (.inr x) w q ↔
      ∃ y : W, q = .inr y ∧ G₂.twoWay.PathWord x w y := by
  induction w generalizing x with
  | nil =>
    rw [pathWord_nil_iff]
    constructor
    · rintro rfl; exact ⟨x, rfl, PathWord.nil x⟩
    · rintro ⟨y, rfl, hy⟩; rw [pathWord_nil_iff] at hy; subst hy; rfl
  | cons c w ih =>
    rw [pathWord_cons_iff]
    constructor
    · rintro ⟨r, hxr, hrq⟩
      cases r with
      | inl x' =>
        exfalso
        cases c with
        | fwd a => exact (not_sum_adj_inr_inl G₁ G₂ x a x') ((twoWay_adj_fwd _ _ a _).mp hxr)
        | bwd a => exact (not_sum_adj_inl_inr G₁ G₂ x' a x) ((twoWay_adj_bwd _ _ a _).mp hxr)
      | inr y' =>
        obtain ⟨y, rfl, hy⟩ := (ih y').mp hrq
        have hy' : G₂.twoWay.adj x c y' := by
          cases c with
          | fwd a =>
            exact (twoWay_adj_fwd G₂ x a y').mpr
              ((sum_adj_inr_inr G₁ G₂ x a y').mp ((twoWay_adj_fwd _ _ a _).mp hxr))
          | bwd a =>
            exact (twoWay_adj_bwd G₂ x a y').mpr
              ((sum_adj_inr_inr G₁ G₂ y' a x).mp ((twoWay_adj_bwd _ _ a _).mp hxr))
        exact ⟨y, rfl, PathWord.cons hy' hy⟩
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨y', hyy', hy'y⟩ := (pathWord_cons_iff G₂.twoWay x y c w).mp hy
      have hy' : (G₁.sum G₂).twoWay.adj (.inr x) c (.inr y') := by
        cases c with
        | fwd a =>
          exact (twoWay_adj_fwd (G₁.sum G₂) (.inr x) a (.inr y')).mpr
            ((sum_adj_inr_inr G₁ G₂ x a y').mpr ((twoWay_adj_fwd G₂ x a y').mp hyy'))
        | bwd a =>
          exact (twoWay_adj_bwd (G₁.sum G₂) (.inr x) a (.inr y')).mpr
            ((sum_adj_inr_inr G₁ G₂ y' a x).mpr ((twoWay_adj_bwd G₂ x a y').mp hyy'))
      exact ⟨.inr y', hy', (ih y').mpr ⟨y, rfl, hy'y⟩⟩

/-- Indexed disjoint union `GraphDatabase.sigma G : GraphDatabase (ι × V) A` of an `ι`-indexed
family of graph databases `G : ι → GraphDatabase V A`. -/
def sigma (G : ι → GraphDatabase V A) : GraphDatabase (ι × V) A where
  adj p a q := p.1 = q.1 ∧ (G p.1).adj p.2 a q.2

/-- Definitional unfolding of `GraphDatabase.sigma`. -/
theorem sigma_def (G : ι → GraphDatabase V A) :
    sigma G = { adj := fun p a q ↦ p.1 = q.1 ∧ (G p.1).adj p.2 a q.2 } := by rfl

@[simp, grind =]
theorem sigma_adj_iff (G : ι → GraphDatabase V A) (p : ι × V) (a : A) (q : ι × V) :
    (sigma G).adj p a q ↔ p.1 = q.1 ∧ (G p.1).adj p.2 a q.2 := by rfl

/-- Component inclusion homomorphism `(G i).Hom (sigma G)` for index `i : ι`. -/
def sigmaHom (G : ι → GraphDatabase V A) (i : ι) : (G i).Hom (sigma G) where
  toFun x := (i, x)
  map_adj' {x a y} h := (sigma_adj_iff G (i, x) a (i, y)).mpr ⟨rfl, h⟩

/-- Definitional unfolding of `GraphDatabase.sigmaHom`. -/
theorem sigmaHom_def (G : ι → GraphDatabase V A) (i : ι) :
    sigmaHom G i =
      ⟨fun x ↦ (i, x), fun {x a y} h ↦ (sigma_adj_iff G (i, x) a (i, y)).mpr ⟨rfl, h⟩⟩ :=
  by rfl

@[simp, grind =]
theorem sigmaHom_apply (G : ι → GraphDatabase V A) (i : ι) (x : V) :
    sigmaHom G i x = (i, x) := by rfl

/-- Component isolation and path lifting for `GraphDatabase.sigma`: every walk in `sigma G`
stays within a single fibre `p.1 = q.1` and lifts to `(G p.1).PathWord p.2 w q.2`. -/
@[simp, grind =]
theorem pathWord_sigma_iff (G : ι → GraphDatabase V A) (p : ι × V) (w : List A) (q : ι × V) :
    (sigma G).PathWord p w q ↔ p.1 = q.1 ∧ (G p.1).PathWord p.2 w q.2 := by
  induction w generalizing p with
  | nil =>
    rw [pathWord_nil_iff, pathWord_nil_iff, Prod.ext_iff]
  | cons a w ih =>
    rw [pathWord_cons_iff, pathWord_cons_iff]
    constructor
    · rintro ⟨r, hpr, hrq⟩
      rw [sigma_adj_iff] at hpr
      obtain ⟨hpr1, hadj⟩ := hpr
      obtain ⟨hrq1, hrq2⟩ := (ih r).mp hrq
      rw [← hpr1] at hrq2
      exact ⟨hpr1.trans hrq1, r.2, hadj, hrq2⟩
    · rintro ⟨hpq, y, hadj, hyq⟩
      exact ⟨(p.1, y), (sigma_adj_iff G p a (p.1, y)).mpr ⟨rfl, hadj⟩,
        (ih (p.1, y)).mpr ⟨hpq, hyq⟩⟩

/-- Component isolation and path lifting for two-way expansions of indexed disjoint unions:
every walk in `(sigma G).twoWay` stays within a single fibre `p.1 = q.1` and lifts to
`(G p.1).twoWay.PathWord p.2 w q.2`. -/
@[simp, grind =]
theorem pathWord_sigma_twoWay_iff (G : ι → GraphDatabase V A) (p : ι × V)
    (w : List (TwoWayLetter A)) (q : ι × V) :
    (sigma G).twoWay.PathWord p w q ↔ p.1 = q.1 ∧ (G p.1).twoWay.PathWord p.2 w q.2 := by
  induction w generalizing p with
  | nil =>
    rw [pathWord_nil_iff, pathWord_nil_iff, Prod.ext_iff]
  | cons c w ih =>
    rw [pathWord_cons_iff, pathWord_cons_iff]
    constructor
    · rintro ⟨r, hpr, hrq⟩
      have hpr1 : p.1 = r.1 := by
        cases c with
        | fwd a => exact ((sigma_adj_iff G p a r).mp ((twoWay_adj_fwd _ _ a _).mp hpr)).1
        | bwd a => exact ((sigma_adj_iff G r a p).mp ((twoWay_adj_bwd _ _ a _).mp hpr)).1.symm
      have hadj : (G p.1).twoWay.adj p.2 c r.2 := by
        cases c with
        | fwd a =>
          exact (twoWay_adj_fwd (G p.1) p.2 a r.2).mpr
            ((sigma_adj_iff G p a r).mp ((twoWay_adj_fwd _ _ a _).mp hpr)).2
        | bwd a =>
          rw [twoWay_adj_bwd]
          have h' := ((sigma_adj_iff G r a p).mp ((twoWay_adj_bwd _ _ a _).mp hpr)).2
          rwa [← hpr1] at h'
      obtain ⟨hrq1, hrq2⟩ := (ih r).mp hrq
      rw [← hpr1] at hrq2
      exact ⟨hpr1.trans hrq1, r.2, hadj, hrq2⟩
    · rintro ⟨hpq, y, hadj, hyq⟩
      refine ⟨(p.1, y), ?_, (ih (p.1, y)).mpr ⟨hpq, hyq⟩⟩
      cases c with
      | fwd a =>
        exact (twoWay_adj_fwd (sigma G) p a (p.1, y)).mpr
          ((sigma_adj_iff G p a (p.1, y)).mpr ⟨rfl, (twoWay_adj_fwd (G p.1) p.2 a y).mp hadj⟩)
      | bwd a =>
        exact (twoWay_adj_bwd (sigma G) p a (p.1, y)).mpr
          ((sigma_adj_iff G (p.1, y) a p).mpr ⟨rfl, (twoWay_adj_bwd (G p.1) p.2 a y).mp hadj⟩)

/-- Component isolation and path lifting for `PathInLang` on binary disjoint sums: a two-way
language query from `.inl x` reaches `.inl y` in `(G₁.sum G₂).twoWay` iff it reaches from `x` to
`y` in `G₁.twoWay`. -/
@[grind =]
theorem pathInLang_sum_twoWay_inl_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (L : Language (TwoWayLetter A)) (x y : V) :
    (G₁.sum G₂).twoWay.PathInLang L (.inl x) (.inl y) ↔ G₁.twoWay.PathInLang L x y := by
  simp only [pathInLang_iff, pathWord_sum_twoWay_inl_iff]
  constructor
  · rintro ⟨w, hw, y', hy', hpath⟩
    injection hy' with hy''
    subst hy''
    exact ⟨w, hw, hpath⟩
  · rintro ⟨w, hw, hpath⟩
    exact ⟨w, hw, y, rfl, hpath⟩

/-- Component isolation and path lifting for `PathInLang` on the right summand of `G₁.sum G₂`. -/
@[grind =]
theorem pathInLang_sum_twoWay_inr_iff (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (L : Language (TwoWayLetter A)) (x y : W) :
    (G₁.sum G₂).twoWay.PathInLang L (.inr x) (.inr y) ↔ G₂.twoWay.PathInLang L x y := by
  simp only [pathInLang_iff, pathWord_sum_twoWay_inr_iff]
  constructor
  · rintro ⟨w, hw, y', hy', hpath⟩
    injection hy' with hy''
    subst hy''
    exact ⟨w, hw, hpath⟩
  · rintro ⟨w, hw, hpath⟩
    exact ⟨w, hw, y, rfl, hpath⟩

/-- Component isolation and path lifting for `PathInLang` on `(sigma G).twoWay`. -/
@[grind =]
theorem pathInLang_sigma_twoWay_iff (G : ι → GraphDatabase V A)
    (L : Language (TwoWayLetter A)) (p q : ι × V) :
    (sigma G).twoWay.PathInLang L p q ↔ p.1 = q.1 ∧ (G p.1).twoWay.PathInLang L p.2 q.2 := by
  simp only [pathInLang_iff, pathWord_sigma_twoWay_iff]
  constructor
  · rintro ⟨w, hw, hpq, hpath⟩
    exact ⟨hpq, w, hw, hpath⟩
  · rintro ⟨hpq, w, hw, hpath⟩
    exact ⟨w, hw, hpq, hpath⟩

/-- Induced subdatabase `G.induce S : GraphDatabase S A` on a vertex subset `S : Set V`. -/
def induce (G : GraphDatabase V A) (S : Set V) : GraphDatabase S A where
  adj x a y := G.adj x.1 a y.1

/-- Definitional unfolding of `GraphDatabase.induce`. -/
theorem induce_def (G : GraphDatabase V A) (S : Set V) :
    G.induce S = { adj := fun x a y ↦ G.adj x.1 a y.1 } := by rfl

@[simp, grind =]
theorem induce_adj_iff (G : GraphDatabase V A) (S : Set V) (x : S) (a : A) (y : S) :
    (G.induce S).adj x a y ↔ G.adj x.1 a y.1 := by rfl

/-- Canonical inclusion homomorphism `(G.induce S).Hom G` for `S : Set V`. -/
def induceHom (G : GraphDatabase V A) (S : Set V) : (G.induce S).Hom G where
  toFun x := x.1
  map_adj' {x a y} h := (induce_adj_iff G S x a y).mp h

/-- Definitional unfolding of `GraphDatabase.induceHom`. -/
theorem induceHom_def (G : GraphDatabase V A) (S : Set V) :
    G.induceHom S = ⟨Subtype.val, fun {x a y} h ↦ (induce_adj_iff G S x a y).mp h⟩ := by rfl

@[simp, grind =]
theorem induceHom_apply (G : GraphDatabase V A) (S : Set V) (x : S) :
    G.induceHom S x = x.1 := by rfl

end DisjointSumsAndInduced

section ConstructorsAndWitnesses

variable {V : Type u} {W : Type w} {A : Type v}

/-- Edge-empty graph database on vertex type `V` and label alphabet `A`. -/
def emptyDB (V : Type u) (A : Type v) : GraphDatabase V A where
  adj _ _ _ := False

/-- Definitional unfolding of `GraphDatabase.emptyDB`. -/
theorem emptyDB_def (V : Type u) (A : Type v) :
    emptyDB V A = { adj := fun _ _ _ ↦ False } := by rfl

@[simp, grind =]
theorem emptyDB_adj_iff (V : Type u) (A : Type v) (x : V) (a : A) (y : V) :
    (emptyDB V A).adj x a y ↔ False := by rfl

/-- No directed edge holds in `emptyDB V A`. -/
theorem not_emptyDB_adj (V : Type u) (A : Type v) (x : V) (a : A) (y : V) :
    ¬ (emptyDB V A).adj x a y := by
  intro h; exact h

/-- Single-vertex edge-empty graph database on `Unit`. -/
def singletonDB (A : Type v) : GraphDatabase Unit A :=
  emptyDB Unit A

/-- Definitional unfolding of `GraphDatabase.singletonDB`. -/
theorem singletonDB_def (A : Type v) :
    singletonDB A = emptyDB Unit A := by rfl

@[simp, grind =]
theorem singletonDB_adj_iff (A : Type v) (x : Unit) (a : A) (y : Unit) :
    (singletonDB A).adj x a y ↔ False := by rfl

/-- No directed edge holds in `singletonDB A`. -/
theorem not_singletonDB_adj (A : Type v) (x : Unit) (a : A) (y : Unit) :
    ¬ (singletonDB A).adj x a y := by
  intro h; exact h

/-- Two-label schema (`adv` for advising, `coauth` for co-authorship) for concrete graph database
witnesses. -/
inductive WitnessLabel : Type
  /-- Advising relation label. -/
  | adv
  /-- Co-authorship relation label. -/
  | coauth
  deriving DecidableEq, Repr

/-- Concrete 8-vertex graph database witness over `Fin 8` and `WitnessLabel`:
vertices `0 —adv→ 1 —coauth→ 2 —adv→ 3` form a multi-hop advising/co-authorship chain while
vertices `4, 5, 6, 7` carry internal co-authorship edges disjoint from `{0, 1, 2, 3}`. -/
def academicWitnessDB : GraphDatabase (Fin 8) WitnessLabel where
  adj x a y :=
    match a with
    | .adv => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)
    | .coauth => (x = 1 ∧ y = 2) ∨ (x = 4 ∧ y = 5) ∨ (x = 6 ∧ y = 7)

/-- Definitional unfolding of `GraphDatabase.academicWitnessDB`. -/
theorem academicWitnessDB_def :
    academicWitnessDB =
      { adj := fun x a y ↦
          match a with
          | .adv => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)
          | .coauth => (x = 1 ∧ y = 2) ∨ (x = 4 ∧ y = 5) ∨ (x = 6 ∧ y = 7) } := by rfl

@[simp, grind =]
theorem academicWitnessDB_adj_adv (x y : Fin 8) :
    academicWitnessDB.adj x .adv y ↔ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) := by rfl

@[simp, grind =]
theorem academicWitnessDB_adj_coauth (x y : Fin 8) :
    academicWitnessDB.adj x .coauth y ↔
      (x = 1 ∧ y = 2) ∨ (x = 4 ∧ y = 5) ∨ (x = 6 ∧ y = 7) := by rfl

/-- Positive reachability witness on `academicWitnessDB`: vertex `0` reaches vertex `3` via the
3-edge word `[.adv, .coauth, .adv]`, witnessing non-vacuity of `PathWord` and `PathInLang`. -/
theorem academicWitness_path :
    academicWitnessDB.PathWord 0 [.adv, .coauth, .adv] 3 ∧
      academicWitnessDB.PathInLang {[.adv, .coauth, .adv]} 0 3 := by
  have h01 : academicWitnessDB.adj 0 .adv 1 :=
    (academicWitnessDB_adj_adv 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : academicWitnessDB.adj 1 .coauth 2 :=
    (academicWitnessDB_adj_coauth 1 2).mpr (Or.inl ⟨rfl, rfl⟩)
  have h23 : academicWitnessDB.adj 2 .adv 3 :=
    (academicWitnessDB_adj_adv 2 3).mpr (Or.inr ⟨rfl, rfl⟩)
  have hp : academicWitnessDB.PathWord 0 [.adv, .coauth, .adv] 3 :=
    PathWord.cons h01 (PathWord.cons h12 (PathWord.cons h23 (PathWord.nil 3)))
  exact ⟨hp, [.adv, .coauth, .adv], rfl, hp⟩

/-- Negative reachability witness on disjoint sums: for any databases `G₁ : GraphDatabase V A` and
`G₂ : GraphDatabase W A`, any language `L : Language (TwoWayLetter A)`, and any vertices `x : V`
and `y : W`, no two-way path in `(G₁.sum G₂).twoWay` connects `.inl x` to `.inr y`. -/
theorem sum_inl_inr_not_pathInLang (G₁ : GraphDatabase V A) (G₂ : GraphDatabase W A)
    (L : Language (TwoWayLetter A)) (x : V) (y : W) :
    ¬ (G₁.sum G₂).twoWay.PathInLang L (.inl x) (.inr y) := by
  rintro ⟨w, -, hpath⟩
  obtain ⟨z, hz, -⟩ := (pathWord_sum_twoWay_inl_iff G₁ G₂ x w (.inr y)).mp hpath
  cases hz

end ConstructorsAndWitnesses

end GraphDatabase

end ModelTheory
