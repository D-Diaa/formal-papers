module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.NormalWord
public import TauCeti.GroupTheory.GraphOfGroups.BassSerreTree
public import TauCeti.GroupTheory.GTree.Basic
public import TauCeti.GroupTheory.GTree.Line
public import TauCeti.Combinatorics.Graph.Serre.Quotient
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Tactic.Group

/-!
# Universal Bass–Serre Trees, Quotient Isomorphisms, and Vertex Valence

For an arbitrary graph of groups `𝔸 : GraphOfGroups.{u, v, w, x} Γ` over a Serre graph `Γ`,
base vertex `a : Γ.V`, and spanning tree `T : Γ.SpanningTree`, this module extends the canonical
upstream Bass–Serre tree `TauCeti.GraphOfGroups.bassSerreTree`
(`TauCeti.GroupTheory.GraphOfGroups.BassSerreTree`):
1. Pulls back `bassSerreTree 𝔸 a` to the spanning-tree fundamental group `π₁Tree 𝔸 T.darts`
   (`treeBassSerreGTree`, `treeVertexMk`, `treeDartMk`, `treeBaseVertex`, `treeBaseDart`),
   proving stabilizer and orbit characterizations and the quotient graph isomorphism
   `treeQuotientIso : (𝔸.treeBassSerreGTree T a).quotient.Iso Γ`.
2. Constructs the local incident-dart bijection `bassSerreIncidentDartEquiv` and proves the
   coset-index vertex-valence formulas `natCard_bassSerreIncidentDarts` and
   `card_bassSerreIncidentDarts`.
3. Constructs Serre's `(2, 3)`-biregular Bass–Serre tree for the amalgamated product
   `ZMod 4 *_{ZMod 2} ZMod 6`.
-/

public section

universe u v w x

/-! ### Section 1: Spanning-tree Bass–Serre `G`-trees on `TauCeti.GraphOfGroups.bassSerreTree` -/

namespace TauCeti.GraphOfGroups

section UpstreamBassSerreHelpers

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)

private theorem bassSerreDart_eq_of_val {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (f : b ⟶ c)
    (e : Γ.E) (he : f.1 = e) (hb : b = Γ.src e) (hc : c = Γ.tgt e) :
    bassSerreDart p f =
      bassSerreDart (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) hb) p) (Γ.dart e) := by
  subst hb; subst hc
  congr 1
  exact Subtype.ext (he.trans (Γ.dart_val e).symm)

private theorem bassSerreDart_reverse_dart {a : Γ.V} {e : Γ.E} (p : 𝔸.Path ⟨a⟩ ⟨Γ.tgt e⟩) :
    bassSerreDart p (Quiver.reverse (Γ.dart e)) =
      bassSerreDart (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) (Γ.src_rev e).symm) p)
        (Γ.dart (Γ.rev e)) :=
  bassSerreDart_eq_of_val 𝔸 p (Quiver.reverse (Γ.dart e)) (Γ.rev e)
    (by simp [Γ.reverse_val]) (Γ.src_rev e).symm (Γ.tgt_rev e).symm

/-- Eliminate a property over vertices of `bassSerreTree 𝔸 a` via `bassSerreVertex`. -/
@[elab_as_elim] theorem bassSerreTree_vertex_induction_on
    {P : (bassSerreTree 𝔸 a).V → Prop} (y : (bassSerreTree 𝔸 a).V)
    (h : ∀ {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩), P (bassSerreVertex p)) : P y := by
  obtain ⟨v, p, rfl⟩ := bassSerreVertex_surjective y
  exact h p

/-- Eliminate a property over darts of `bassSerreTree 𝔸 a` via `bassSerreDart p (Γ.dart e)`. -/
@[elab_as_elim] theorem bassSerreTree_dart_induction_on
    {P : (bassSerreTree 𝔸 a).E → Prop} (d : (bassSerreTree 𝔸 a).E)
    (h : ∀ (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩), P (bassSerreDart p (Γ.dart e))) : P d := by
  obtain ⟨b, c, p, ⟨e, hb, hc⟩, rfl⟩ := bassSerreDart_surjective d
  subst hb; subst hc
  have hdart : (⟨e, rfl, rfl⟩ : Γ.src e ⟶ Γ.tgt e) = Γ.dart e :=
    Subtype.ext (Γ.dart_val e).symm
  rw [hdart]
  exact h e p

/-- Exact equality criterion for `bassSerreVertex` across possibly distinct target vertices. -/
theorem bassSerreVertex_eq_iff {a : Γ.V} {v w : Γ.V} {p : 𝔸.Path ⟨a⟩ ⟨v⟩}
    {q : 𝔸.Path ⟨a⟩ ⟨w⟩} :
    bassSerreVertex p = bassSerreVertex q ↔ ∃ h : v = w, ∃ g : 𝔸.vertexGroup w,
      (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) h) p).Homotopic (q.cons (.vertex g)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨h, g, hg⟩ ↦ ?_⟩
  · have hv : v = w := by
      have hp := congrArg (bassSerreProjection 𝔸 a).mapV heq
      simpa only [bassSerreProjection_mapV_bassSerreVertex] using hp
    subst hv
    obtain ⟨g, hg⟩ := bassSerreVertex_eq_bassSerreVertex_iff.mp heq.symm
    exact ⟨rfl, g, hg⟩
  · subst h
    exact (bassSerreVertex_eq_bassSerreVertex_iff.mpr ⟨g, hg⟩).symm

private theorem exists_αArrow_eq_of_val {u v : Γ.V} (f : u ⟶ v) {e : Γ.E} (hf : f.1 = e)
    (hu : u = Γ.src e) (c : 𝔸.edgeGroup (Γ.toGeomEdge f.1)) :
    ∃ c' : 𝔸.edgeGroup (Γ.toGeomEdge e),
      𝔸.α e c' = MulEquiv.cast (M := 𝔸.vertexGroup) hu (𝔸.αArrow f c) := by
  rcases f with ⟨e', hs, ht⟩; dsimp only at hf; subst hf; subst hu
  exact ⟨c, by simp [𝔸.αArrow_apply]⟩

private theorem exists_αArrow_dart_eq {e : Γ.E} (c : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.dart e).1)) :
    ∃ c' : 𝔸.edgeGroup (Γ.toGeomEdge e), 𝔸.α e c' = 𝔸.αArrow (Γ.dart e) c := by
  simpa only [MulEquiv.cast_apply, cast_eq] using
    exists_αArrow_eq_of_val 𝔸 (Γ.dart e) (Γ.dart_val e) rfl c

private theorem exists_dart_αArrow_eq_of_val {u v : Γ.V} (f : u ⟶ v) {e : Γ.E} (hf : f.1 = e)
    (hu : u = Γ.src e) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    ∃ c' : 𝔸.edgeGroup (Γ.toGeomEdge f.1),
      MulEquiv.cast (M := 𝔸.vertexGroup) hu (𝔸.αArrow f c') = 𝔸.α e c := by
  rcases f with ⟨e', hs, ht⟩; dsimp only at hf; subst hf; subst hu
  exact ⟨c, by simp [𝔸.αArrow_apply]⟩

private theorem exists_dart_αArrow_eq {e : Γ.E} (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    ∃ c' : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.dart e).1), 𝔸.αArrow (Γ.dart e) c' = 𝔸.α e c := by
  simpa only [MulEquiv.cast_apply, cast_eq] using
    exists_dart_αArrow_eq_of_val 𝔸 (Γ.dart e) (Γ.dart_val e) rfl c

/-- Exact equality criterion for `bassSerreDart p (Γ.dart e)`. -/
theorem bassSerreDart_eq_dart_iff {a : Γ.V} {e₁ e₂ : Γ.E} {p : 𝔸.Path ⟨a⟩ ⟨Γ.src e₁⟩}
    {q : 𝔸.Path ⟨a⟩ ⟨Γ.src e₂⟩} :
    bassSerreDart p (Γ.dart e₁) = bassSerreDart q (Γ.dart e₂) ↔
      ∃ h : e₁ = e₂, ∃ c : 𝔸.edgeGroup (Γ.toGeomEdge e₂),
        (cast (congrArg (fun d ↦ 𝔸.Path ⟨a⟩ ⟨Γ.src d⟩) h) p).Homotopic
          (q.cons (.vertex (𝔸.α e₂ c))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨h, c, hc⟩ ↦ ?_⟩
  · have he : e₁ = e₂ := by
      have hp := congrArg (bassSerreProjection 𝔸 a).mapE heq
      simpa only [bassSerreProjection_mapE_bassSerreDart, Γ.dart_val] using hp
    subst he
    obtain ⟨c, hc⟩ := bassSerreDart_eq_bassSerreDart_iff.mp heq.symm
    obtain ⟨c', hc'⟩ := exists_αArrow_dart_eq 𝔸 c
    refine ⟨rfl, c', ?_⟩
    simpa only [cast_eq, hc'] using hc
  · subst h
    obtain ⟨c', hc'⟩ := exists_dart_αArrow_eq 𝔸 c
    refine (bassSerreDart_eq_bassSerreDart_iff.mpr ⟨c', ?_⟩).symm
    simpa only [cast_eq, hc'] using hc

/-- Two vertices of `bassSerreTree 𝔸 a` lie in the same `π₁(𝔸, a)`-orbit iff they have the same
projection to `Γ`. -/
theorem orbit_bassSerreTreeVertex_eq_iff (x y : (bassSerreTree 𝔸 a).V) :
    (∃ γ : π₁ 𝔸 a, γ • x = y) ↔
      (bassSerreProjection 𝔸 a).mapV x = (bassSerreProjection 𝔸 a).mapV y := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ (bassSerreProjection_mapV_smul γ x).symm, fun hproj ↦ ?_⟩
  induction x using 𝔸.bassSerreTree_vertex_induction_on a with | h p =>
  induction y using 𝔸.bassSerreTree_vertex_induction_on a with | h q =>
  rw [bassSerreProjection_mapV_bassSerreVertex, bassSerreProjection_mapV_bassSerreVertex] at hproj
  subst hproj
  exact exists_smul_bassSerreVertex_eq p q

/-- Two darts of `bassSerreTree 𝔸 a` lie in the same `π₁(𝔸, a)`-orbit iff they have the same
projection to `Γ`. -/
theorem orbit_bassSerreTreeDart_eq_iff (d₁ d₂ : (bassSerreTree 𝔸 a).E) :
    (∃ γ : π₁ 𝔸 a, γ • d₁ = d₂) ↔
      (bassSerreProjection 𝔸 a).mapE d₁ = (bassSerreProjection 𝔸 a).mapE d₂ := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ (bassSerreProjection_mapE_smul γ d₁).symm, fun hproj ↦ ?_⟩
  induction d₁ using 𝔸.bassSerreTree_dart_induction_on a with | h e₁ p =>
  induction d₂ using 𝔸.bassSerreTree_dart_induction_on a with | h e₂ q =>
  rw [bassSerreProjection_mapE_bassSerreDart, bassSerreProjection_mapE_bassSerreDart,
    Γ.dart_val, Γ.dart_val] at hproj
  subst hproj
  exact exists_smul_bassSerreDart_eq p q (Γ.dart e₁)

end UpstreamBassSerreHelpers

section TreeBassSerre

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- **Spanning-Tree Universal Bass–Serre `G`-Tree** `X(𝔸, T)` over `π₁Tree 𝔸 T.darts`, obtained by
pulling back `TauCeti.GraphOfGroups.bassSerreTree 𝔸 a` along `T.π₁Equivπ₁Tree a 𝔸`. -/
@[expose] noncomputable def treeBassSerreGTree (T : Γ.SpanningTree) (a : Γ.V) :
    GTree.{max u v w, max u v w} (π₁Tree 𝔸 T.darts) where
  toSerreGraph := (bassSerreTree 𝔸 a).toSerreGraph
  isTree := (bassSerreTree 𝔸 a).isTree
  action := (bassSerreTree 𝔸 a).action.comp (T.π₁Equivπ₁Tree a 𝔸).symm.toMonoidHom
  action_smul_ne_rev γ d :=
    (bassSerreTree 𝔸 a).action_smul_ne_rev ((T.π₁Equivπ₁Tree a 𝔸).symm γ) d

/-- Definitional unfolding of `treeBassSerreGTree`. -/
theorem treeBassSerreGTree_def (T : Γ.SpanningTree) (a : Γ.V) : 𝔸.treeBassSerreGTree T a =
    ⟨(bassSerreTree 𝔸 a).toSerreGraph, (bassSerreTree 𝔸 a).isTree,
      (bassSerreTree 𝔸 a).action.comp (T.π₁Equivπ₁Tree a 𝔸).symm.toMonoidHom,
      fun γ d ↦ (bassSerreTree 𝔸 a).action_smul_ne_rev ((T.π₁Equivπ₁Tree a 𝔸).symm γ) d⟩ :=
  rfl

/-- Underlying Serre graph of `𝔸.treeBassSerreGTree T a` is `(bassSerreTree 𝔸 a).toSerreGraph`. -/
theorem treeBassSerreGTree_toSerreGraph (T : Γ.SpanningTree) (a : Γ.V) :
    (𝔸.treeBassSerreGTree T a).toSerreGraph = (bassSerreTree 𝔸 a).toSerreGraph := rfl

/-- Vertex action of `π₁Tree 𝔸 T.darts` on `treeBassSerreGTree T a` via `bassSerreTree 𝔸 a`. -/
theorem treeBassSerreGTree_smul_vertex (T : Γ.SpanningTree) (a : Γ.V) (γ : π₁Tree 𝔸 T.darts)
    (y : (𝔸.treeBassSerreGTree T a).V) :
    γ • y = (T.fromπ₁Tree a 𝔸 γ) • (show (bassSerreTree 𝔸 a).V from y) := by
  rw [← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply]
  rfl

/-- Dart action of `π₁Tree 𝔸 T.darts` on `treeBassSerreGTree T a` via `bassSerreTree 𝔸 a`. -/
theorem treeBassSerreGTree_smul_dart (T : Γ.SpanningTree) (a : Γ.V) (γ : π₁Tree 𝔸 T.darts)
    (d : (𝔸.treeBassSerreGTree T a).E) :
    γ • d = (T.fromπ₁Tree a 𝔸 γ) • (show (bassSerreTree 𝔸 a).E from d) := by
  rw [← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply]
  rfl

/-- Vertex of `𝔸.treeBassSerreGTree T a` represented by an `𝔸`-path `p`. -/
@[expose] noncomputable def treeVertexMk (T : Γ.SpanningTree) (a : Γ.V) {v : Γ.V}
    (p : 𝔸.Path ⟨a⟩ ⟨v⟩) : (𝔸.treeBassSerreGTree T a).V :=
  bassSerreVertex p

/-- Definitional unfolding of `treeVertexMk`. -/
theorem treeVertexMk_def (T : Γ.SpanningTree) (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    𝔸.treeVertexMk T a p = bassSerreVertex p := rfl

/-- Dart of `𝔸.treeBassSerreGTree T a` represented by `e : Γ.E` and an `𝔸`-path `p`. -/
@[expose] noncomputable def treeDartMk (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E)
    (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) : (𝔸.treeBassSerreGTree T a).E :=
  bassSerreDart p (Γ.dart e)

/-- Definitional unfolding of `treeDartMk`. -/
theorem treeDartMk_def (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    𝔸.treeDartMk T a e p = bassSerreDart p (Γ.dart e) := rfl

/-- Source of `treeDartMk T a e p`. -/
@[simp, grind =] theorem treeBassSerre_src_mk (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E)
    (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.treeBassSerreGTree T a).src (𝔸.treeDartMk T a e p) = 𝔸.treeVertexMk T a p := by
  rw [treeDartMk_def, treeVertexMk_def]
  exact src_bassSerreDart p (Γ.dart e)

/-- Target of `treeDartMk T a e p`. -/
@[simp, grind =] theorem treeBassSerre_tgt_mk (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E)
    (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.treeBassSerreGTree T a).tgt (𝔸.treeDartMk T a e p) =
      𝔸.treeVertexMk T a (p.cons (.dart (Γ.dart e))) := by
  rw [treeDartMk_def, treeVertexMk_def]
  exact tgt_bassSerreDart p (Γ.dart e)

/-- Reversal of `treeDartMk T a e p`. -/
@[simp, grind =] theorem treeBassSerre_rev_mk (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E)
    (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (𝔸.treeBassSerreGTree T a).rev (𝔸.treeDartMk T a e p) =
      𝔸.treeDartMk T a (Γ.rev e)
        (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) (Γ.src_rev e).symm)
          (p.cons (.dart (Γ.dart e)))) := by
  rw [treeDartMk_def, treeDartMk_def]
  change (bassSerreTree 𝔸 a).rev (bassSerreDart p (Γ.dart e)) = _
  rw [rev_bassSerreDart, bassSerreDart_reverse_dart]

/-- Action of `r.toπ₁Tree T.darts` on a vertex left-concatenates `r`. -/
@[simp, grind =] theorem treeBassSerreGTree_smul_vertex_mk (T : Γ.SpanningTree) (a : Γ.V)
    (r : 𝔸.Path ⟨a⟩ ⟨a⟩) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    r.toπ₁Tree T.darts • 𝔸.treeVertexMk T a p = 𝔸.treeVertexMk T a (r.comp p) := by
  rw [treeBassSerreGTree_smul_vertex, ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply,
    ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk T a 𝔸 r, MulEquiv.symm_apply_apply,
    treeVertexMk_def, treeVertexMk_def]
  exact smul_bassSerreVertex r p

/-- Action of `r.toπ₁Tree T.darts` on a dart left-concatenates `r`. -/
@[simp, grind =] theorem treeBassSerreGTree_smul_dart_mk (T : Γ.SpanningTree) (a : Γ.V)
    (r : 𝔸.Path ⟨a⟩ ⟨a⟩) (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    r.toπ₁Tree T.darts • 𝔸.treeDartMk T a e p = 𝔸.treeDartMk T a e (r.comp p) := by
  rw [treeBassSerreGTree_smul_dart, ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply,
    ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk T a 𝔸 r, MulEquiv.symm_apply_apply,
    treeDartMk_def, treeDartMk_def]
  exact smul_bassSerreDart r p (Γ.dart e)

/-- Canonical spanning-tree vertex lift `treeBaseVertex T a v` along `T.path a v`. -/
@[expose] noncomputable def treeBaseVertex (T : Γ.SpanningTree) (a v : Γ.V) :
    (𝔸.treeBassSerreGTree T a).V :=
  𝔸.treeVertexMk T a (Path.ofGraphPath 𝔸 (T.path a v))

/-- Definitional unfolding of `treeBaseVertex`. -/
theorem treeBaseVertex_def (T : Γ.SpanningTree) (a v : Γ.V) :
    𝔸.treeBaseVertex T a v = bassSerreVertex (Path.ofGraphPath 𝔸 (T.path a v)) := rfl

/-- Projection of `treeBaseVertex T a v` is `v`. -/
@[simp, grind =] theorem bassSerreProjection_mapV_treeBaseVertex (T : Γ.SpanningTree) (a v : Γ.V) :
    (bassSerreProjection 𝔸 a).mapV (𝔸.treeBaseVertex T a v) = v := by
  rw [treeBaseVertex_def, bassSerreProjection_mapV_bassSerreVertex]

/-- Canonical spanning-tree dart lift `treeBaseDart T a e` along `T.path a (Γ.src e)`. -/
@[expose] noncomputable def treeBaseDart (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    (𝔸.treeBassSerreGTree T a).E :=
  𝔸.treeDartMk T a e (Path.ofGraphPath 𝔸 (T.path a (Γ.src e)))

/-- Definitional unfolding of `treeBaseDart`. -/
theorem treeBaseDart_def (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    𝔸.treeBaseDart T a e = bassSerreDart (Path.ofGraphPath 𝔸 (T.path a (Γ.src e))) (Γ.dart e) :=
  rfl

/-- Projection of `treeBaseDart T a e` is `e`. -/
@[simp, grind =] theorem bassSerreProjection_mapE_treeBaseDart (T : Γ.SpanningTree) (a : Γ.V)
    (e : Γ.E) : (bassSerreProjection 𝔸 a).mapE (𝔸.treeBaseDart T a e) = e := by
  rw [treeBaseDart_def, bassSerreProjection_mapE_bassSerreDart, Γ.dart_val]

/-- The source of `treeBaseDart T a e` is `treeBaseVertex T a (Γ.src e)`. -/
@[simp, grind =] theorem treeBassSerre_src_baseDart (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    (𝔸.treeBassSerreGTree T a).src (𝔸.treeBaseDart T a e) = 𝔸.treeBaseVertex T a (Γ.src e) := by
  rw [treeBaseDart_def, treeBaseVertex_def]
  change (bassSerreTree 𝔸 a).src
    (bassSerreDart (Path.ofGraphPath 𝔸 (T.path a (Γ.src e))) (Γ.dart e)) =
      bassSerreVertex (Path.ofGraphPath 𝔸 (T.path a (Γ.src e)))
  exact src_bassSerreDart _ (Γ.dart e)

private theorem tree_edge_path_homotopic (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    Path.Homotopic ((((Path.ofGraphPath 𝔸 (T.path a (Γ.src e))).cons (.dart (Γ.dart e))).comp
      (Path.ofGraphPath 𝔸 (T.path (Γ.tgt e) a))).comp (Path.ofGraphPath 𝔸 (T.path a (Γ.tgt e))))
      ((Path.ofGraphPath 𝔸 (T.path a (Γ.src e))).cons (.dart (Γ.dart e))) := by
  rw [← T.reverse_path a (Γ.tgt e), Path.ofGraphPath_reverse]
  exact Path.Homotopic.comp_reverse_comp _ _

/-- The target of `treeBaseDart T a e` is
`π₁Tree.edge T.darts e • treeBaseVertex T a (Γ.tgt e)`. -/
@[simp, grind =] theorem treeBassSerre_tgt_baseDart (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    (𝔸.treeBassSerreGTree T a).tgt (𝔸.treeBaseDart T a e) =
      π₁Tree.edge (𝔸 := 𝔸) T.darts e • 𝔸.treeBaseVertex T a (Γ.tgt e) := by
  rw [treeBassSerreGTree_smul_vertex, ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply,
    SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_edge, treeBaseDart_def, treeBaseVertex_def]
  change (bassSerreTree 𝔸 a).tgt
      (bassSerreDart (Path.ofGraphPath 𝔸 (T.path a (Γ.src e))) (Γ.dart e)) =
    (π₁.mk _ : π₁ 𝔸 a) • bassSerreVertex (Path.ofGraphPath 𝔸 (T.path a (Γ.tgt e)))
  rw [tgt_bassSerreDart, smul_bassSerreVertex]
  exact (bassSerreVertex_congr (tree_edge_path_homotopic 𝔸 T a e)).symm

/-- On `e ∈ T.darts`, `tgt (treeBaseDart T a e) = treeBaseVertex T a (Γ.tgt e)`. -/
theorem treeBassSerre_tgt_baseDart_of_mem (T : Γ.SpanningTree) (a : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts) :
    (𝔸.treeBassSerreGTree T a).tgt (𝔸.treeBaseDart T a e) = 𝔸.treeBaseVertex T a (Γ.tgt e) := by
  rw [treeBassSerre_tgt_baseDart, π₁Tree.edge_eq_one he, one_smul]

private theorem bassSerreDart_cast_congr_eq {a : Γ.V} {e : Γ.E} {v : Γ.V} (hv : v = Γ.src (Γ.rev e))
    (p : 𝔸.Path ⟨a⟩ ⟨v⟩) (q : 𝔸.Path ⟨a⟩ ⟨Γ.src (Γ.rev e)⟩)
    (hpq : (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) hv) p).Homotopic q) :
    bassSerreDart (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) hv) p) (Γ.dart (Γ.rev e)) =
      bassSerreDart q (Γ.dart (Γ.rev e)) :=
  bassSerreDart_congr hpq (Γ.dart (Γ.rev e))

/-- Reversing `treeBaseDart T a e` gives `π₁Tree.edge T.darts e • treeBaseDart T a (Γ.rev e)`. -/
@[simp, grind =] theorem treeBassSerre_rev_baseDart (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    (𝔸.treeBassSerreGTree T a).rev (𝔸.treeBaseDart T a e) =
      π₁Tree.edge (𝔸 := 𝔸) T.darts e • 𝔸.treeBaseDart T a (Γ.rev e) := by
  rw [treeBassSerreGTree_smul_dart, ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply,
    SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_edge, treeBaseDart_def, treeBaseDart_def]
  change (bassSerreTree 𝔸 a).rev
      (bassSerreDart (Path.ofGraphPath 𝔸 (T.path a (Γ.src e))) (Γ.dart e)) =
    (π₁.mk _ : π₁ 𝔸 a) •
      bassSerreDart (Path.ofGraphPath 𝔸 (T.path a (Γ.src (Γ.rev e)))) (Γ.dart (Γ.rev e))
  rw [rev_bassSerreDart, bassSerreDart_reverse_dart, smul_bassSerreDart]
  refine bassSerreDart_cast_congr_eq 𝔸 (Γ.src_rev e).symm _ _ ?_
  have h1 := (tree_edge_path_homotopic 𝔸 T a e).symm
  have hsr : Γ.tgt e = Γ.src (Γ.rev e) := (Γ.src_rev e).symm
  generalize hq : Path.ofGraphPath 𝔸 (T.path a (Γ.tgt e)) = p₁ at h1
  generalize hq2 : Path.ofGraphPath 𝔸 (T.path a (Γ.src (Γ.rev e))) = p₂
  have hp12 : cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) hsr) p₁ = p₂ := by
    rw [← hq, ← hq2]; clear hq hq2; cases hsr; rfl
  rw [← hp12]
  clear hq hq2 hp12 p₂
  cases hsr
  exact h1

/-- On `e ∈ T.darts`, `rev (treeBaseDart T a e) = treeBaseDart T a (Γ.rev e)`. -/
theorem treeBassSerre_rev_baseDart_of_mem (T : Γ.SpanningTree) (a : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts) :
    (𝔸.treeBassSerreGTree T a).rev (𝔸.treeBaseDart T a e) = 𝔸.treeBaseDart T a (Γ.rev e) := by
  rw [treeBassSerre_rev_baseDart, π₁Tree.edge_eq_one he, one_smul]

/-- **General Vertex Stabilizer Formula** in `π₁(𝔸, T.darts)`. -/
theorem stabilizer_treeVertexMk (T : Γ.SpanningTree) (a : Γ.V) {v : Γ.V}
    (p : 𝔸.Path ⟨a⟩ ⟨v⟩) : MulAction.stabilizer (π₁Tree 𝔸 T.darts) (𝔸.treeVertexMk T a p) =
      ((π₁Tree.of (𝔸 := 𝔸) T.darts v).range).map
        (MulAut.conj (p.toπ₁Tree T.darts) : π₁Tree 𝔸 T.darts →* π₁Tree 𝔸 T.darts) := by
  ext γ; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MonoidHom.mem_range]
  have hst : γ • 𝔸.treeVertexMk T a p = 𝔸.treeVertexMk T a p ↔
      (T.π₁Equivπ₁Tree a 𝔸).symm γ ∈ MulAction.stabilizer (π₁ 𝔸 a) (bassSerreVertex p) := by
    rw [MulAction.mem_stabilizer_iff, treeBassSerreGTree_smul_vertex,
      ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply, treeVertexMk_def]; rfl
  rw [hst, stabilizer_bassSerreVertex p, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨π₁Tree.of T.darts v g, ⟨g, rfl⟩, ?_⟩
    simp only [MonoidHom.coe_ofClass, MulAut.conj_apply]
    rw [← SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom T a 𝔸 p g, hg,
      MulEquiv.apply_symm_apply]
  · rintro ⟨_, ⟨g, rfl⟩, hg⟩
    refine ⟨g, (MulEquiv.eq_symm_apply (T.π₁Equivπ₁Tree a 𝔸)).mpr ?_⟩
    rw [SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom]
    simpa only [MonoidHom.coe_ofClass, MulAut.conj_apply] using hg

/-- **Spanning-Tree Base Vertex Stabilizer Formula**: stabilizer of `treeBaseVertex T a v`. -/
@[simp, grind =] theorem stabilizer_treeBaseVertex (T : Γ.SpanningTree) (a v : Γ.V) :
    MulAction.stabilizer (π₁Tree 𝔸 T.darts) (𝔸.treeBaseVertex T a v) =
      (π₁Tree.of (𝔸 := 𝔸) T.darts v).range := by
  rw [treeBaseVertex, stabilizer_treeVertexMk, Path.toπ₁Tree_ofGraphPath_eq_one 𝔸 _
    (fun _ ↦ T.mem_of_mem_darts_path), map_one]; ext x; simp

/-- **Spanning-Tree Base Dart Stabilizer Formula**: stabilizer of `treeBaseDart T a e`. -/
@[simp, grind =] theorem stabilizer_treeBaseDart (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    MulAction.stabilizer (π₁Tree 𝔸 T.darts) (𝔸.treeBaseDart T a e) =
      (π₁Tree.edgeHom (𝔸 := 𝔸) T.darts e).range := by
  ext γ; simp only [MulAction.mem_stabilizer_iff, MonoidHom.mem_range]
  have hst : γ • 𝔸.treeBaseDart T a e = 𝔸.treeBaseDart T a e ↔
      (T.π₁Equivπ₁Tree a 𝔸).symm γ ∈ MulAction.stabilizer (π₁ 𝔸 a)
        (bassSerreDart (Path.ofGraphPath 𝔸 (T.path a (Γ.src e))) (Γ.dart e)) := by
    rw [MulAction.mem_stabilizer_iff, treeBassSerreGTree_smul_dart,
      ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply, treeBaseDart_def]; rfl
  rw [hst, stabilizer_bassSerreDart]
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  have heq (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
      (T.π₁Equivπ₁Tree a 𝔸)
          (π₁.vertexHom (Path.ofGraphPath 𝔸 (T.path a (Γ.src e))) (𝔸.α e c)) =
        π₁Tree.edgeHom (𝔸 := 𝔸) T.darts e c := by
    rw [SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom,
      Path.toπ₁Tree_ofGraphPath_eq_one 𝔸 _ (fun _ ↦ T.mem_of_mem_darts_path),
      one_mul, inv_one, mul_one, π₁Tree.edgeHom_apply]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hc⟩
    obtain ⟨c', hc'⟩ := exists_αArrow_dart_eq 𝔸 c
    refine ⟨c', ?_⟩
    have hc_app := congrArg (T.π₁Equivπ₁Tree a 𝔸) hc
    rw [MulEquiv.apply_symm_apply] at hc_app
    rw [← hc_app, ← hc', heq c']
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := exists_dart_αArrow_eq 𝔸 c
    refine ⟨_, ⟨c', rfl⟩, (MulEquiv.eq_symm_apply (T.π₁Equivπ₁Tree a 𝔸)).mpr ?_⟩
    rw [hc', heq c, hc]

private theorem orbit_fromπ₁Tree_iff {T : Γ.SpanningTree} {a : Γ.V} {α : Type*}
    (smul₁ : π₁ 𝔸 a → α → α) (smul₂ : π₁Tree 𝔸 T.darts → α → α)
    (h : ∀ γ x, smul₂ γ x = smul₁ (T.fromπ₁Tree a 𝔸 γ) x) (x y : α) :
    (∃ γ, smul₂ γ x = y) ↔ (∃ γ₀, smul₁ γ₀ x = y) :=
  ⟨fun ⟨γ, hγ⟩ ↦ ⟨T.fromπ₁Tree a 𝔸 γ, (h γ x).symm.trans hγ⟩,
   fun ⟨γ₀, hγ₀⟩ ↦ ⟨T.π₁Equivπ₁Tree a 𝔸 γ₀, by
     rw [h, ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_apply, MulEquiv.symm_apply_apply]
     exact hγ₀⟩⟩

/-- Two vertices of `𝔸.treeBassSerreGTree T a` lie in the same orbit iff they project to the same
vertex of `Γ`. -/
theorem orbit_treeBassSerreVertex_eq_iff (T : Γ.SpanningTree) (a : Γ.V)
    (x y : (𝔸.treeBassSerreGTree T a).V) : (∃ γ : π₁Tree 𝔸 T.darts, γ • x = y) ↔
      (bassSerreProjection 𝔸 a).mapV x = (bassSerreProjection 𝔸 a).mapV y :=
  (orbit_fromπ₁Tree_iff 𝔸 (fun (γ₀ : π₁ 𝔸 a) (z : (bassSerreTree 𝔸 a).V) ↦ γ₀ • z)
    (fun (γ : π₁Tree 𝔸 T.darts) (z : (𝔸.treeBassSerreGTree T a).V) ↦ γ • z)
    (𝔸.treeBassSerreGTree_smul_vertex T a) x y).trans (𝔸.orbit_bassSerreTreeVertex_eq_iff a x y)

/-- Two darts of `𝔸.treeBassSerreGTree T a` lie in the same orbit iff they project to the same
dart of `Γ`. -/
theorem orbit_treeBassSerreDart_eq_iff (T : Γ.SpanningTree) (a : Γ.V)
    (d₁ d₂ : (𝔸.treeBassSerreGTree T a).E) : (∃ γ : π₁Tree 𝔸 T.darts, γ • d₁ = d₂) ↔
      (bassSerreProjection 𝔸 a).mapE d₁ = (bassSerreProjection 𝔸 a).mapE d₂ :=
  (orbit_fromπ₁Tree_iff 𝔸 (fun (γ₀ : π₁ 𝔸 a) (z : (bassSerreTree 𝔸 a).E) ↦ γ₀ • z)
    (fun (γ : π₁Tree 𝔸 T.darts) (z : (𝔸.treeBassSerreGTree T a).E) ↦ γ • z)
    (𝔸.treeBassSerreGTree_smul_dart T a) d₁ d₂).trans (𝔸.orbit_bassSerreTreeDart_eq_iff a d₁ d₂)

end TreeBassSerre

/-! ### Section 2: Quotient graph isomorphism and vertex valence formula -/

section QuotientAndValence

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

private theorem quotientLift_mapV_bijective {X : SerreGraph} {G : Type*} [Group G]
    {act : G →* X.Aut} (hnoinv : ∀ γ d, act γ • d ≠ X.rev d) (π : X.Hom Γ)
    (hinv : ∀ γ, π.comp (act γ).toHom = π)
    (horb : ∀ x y : X.V, (∃ γ : G, act γ • x = y) ↔ π.mapV x = π.mapV y)
    (hsurj : ∀ v : Γ.V, ∃ x : X.V, π.mapV x = v) :
    Function.Bijective (SerreGraph.quotientLift hnoinv π hinv).mapV :=
  ⟨fun x y hxy ↦ by
    obtain ⟨x, rfl⟩ := SerreGraph.quotientMap_mapV_surjective _ _ _ x
    obtain ⟨y, rfl⟩ := SerreGraph.quotientMap_mapV_surjective _ _ _ y
    rw [SerreGraph.quotientLift_mapV_quotientMap, SerreGraph.quotientLift_mapV_quotientMap] at hxy
    exact SerreGraph.quotientMap_mapV_eq_iff.mpr ((horb x y).mpr hxy),
  fun v ↦ let ⟨x, hx⟩ := hsurj v
    ⟨(X.quotientMap act hnoinv).mapV x, (SerreGraph.quotientLift_mapV_quotientMap ..).trans hx⟩⟩

private theorem quotientLift_mapE_bijective {X : SerreGraph} {G : Type*} [Group G]
    {act : G →* X.Aut} (hnoinv : ∀ γ d, act γ • d ≠ X.rev d) (π : X.Hom Γ)
    (hinv : ∀ γ, π.comp (act γ).toHom = π)
    (horb : ∀ d₁ d₂ : X.E, (∃ γ : G, act γ • d₁ = d₂) ↔ π.mapE d₁ = π.mapE d₂)
    (hsurj : ∀ e : Γ.E, ∃ d : X.E, π.mapE d = e) :
    Function.Bijective (SerreGraph.quotientLift hnoinv π hinv).mapE :=
  ⟨fun d₁ d₂ hd ↦ by
    obtain ⟨d₁, rfl⟩ := SerreGraph.quotientMap_mapE_surjective _ _ _ d₁
    obtain ⟨d₂, rfl⟩ := SerreGraph.quotientMap_mapE_surjective _ _ _ d₂
    rw [SerreGraph.quotientLift_mapE_quotientMap, SerreGraph.quotientLift_mapE_quotientMap] at hd
    exact SerreGraph.quotientMap_mapE_eq_iff.mpr ((horb d₁ d₂).mpr hd),
  fun e ↦ let ⟨d, hd⟩ := hsurj e
    ⟨(X.quotientMap act hnoinv).mapE d, (SerreGraph.quotientLift_mapE_quotientMap ..).trans hd⟩⟩

private noncomputable def treeProj (T : Γ.SpanningTree) (a : Γ.V) :
    (𝔸.treeBassSerreGTree T a).toSerreGraph.Hom Γ := bassSerreProjection 𝔸 a

private noncomputable def treeQuotientHom (T : Γ.SpanningTree) (a : Γ.V) :
    (𝔸.treeBassSerreGTree T a).quotient.Hom Γ :=
  SerreGraph.quotientLift (𝔸.treeBassSerreGTree T a).smul_ne_rev (treeProj 𝔸 T a) (fun γ ↦ by
    ext x
    · simp only [SerreGraph.Hom.comp_mapV]
      exact bassSerreProjection_mapV_smul ((T.π₁Equivπ₁Tree a 𝔸).symm γ) x
    · simp only [SerreGraph.Hom.comp_mapE]
      exact bassSerreProjection_mapE_smul ((T.π₁Equivπ₁Tree a 𝔸).symm γ) x)

private theorem treeQuotientHom_bijectiveV (T : Γ.SpanningTree) (a : Γ.V) :
    Function.Bijective (treeQuotientHom 𝔸 T a).mapV :=
  have hΓ : Γ.Preconnected := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).2
  quotientLift_mapV_bijective _ _ _ (fun x y ↦ by
    change (∃ γ, γ • x = y) ↔ _; exact 𝔸.orbit_treeBassSerreVertex_eq_iff T a x y)
    fun v ↦ let ⟨p⟩ := Γ.preconnected_iff.mp hΓ a v
      ⟨bassSerreVertex (Path.ofGraphPath 𝔸 p), bassSerreProjection_mapV_bassSerreVertex _⟩

private theorem treeQuotientHom_bijectiveE (T : Γ.SpanningTree) (a : Γ.V) :
    Function.Bijective (treeQuotientHom 𝔸 T a).mapE :=
  have hΓ : Γ.Preconnected := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).2
  quotientLift_mapE_bijective _ _ _ (fun d₁ d₂ ↦ by
    change (∃ γ, γ • d₁ = d₂) ↔ _; exact 𝔸.orbit_treeBassSerreDart_eq_iff T a d₁ d₂)
    fun e ↦ let ⟨p⟩ := Γ.preconnected_iff.mp hΓ a (Γ.src e)
      ⟨bassSerreDart (Path.ofGraphPath 𝔸 p) (Γ.dart e), by simp [treeProj]⟩

/-- **Quotient Graph Isomorphism** `X(𝔸, T) / π₁(𝔸, T) ≃ Γ` for any spanning tree `T`. -/
noncomputable def treeQuotientIso (T : Γ.SpanningTree) (a : Γ.V) :
    (𝔸.treeBassSerreGTree T a).quotient.Iso Γ := (treeQuotientHom 𝔸 T a).toIso
  (treeQuotientHom_bijectiveV 𝔸 T a) (treeQuotientHom_bijectiveE 𝔸 T a)

/-- `treeQuotientIso` factors `bassSerreProjection` through `quotientMap`. -/
@[simp, grind =] theorem treeQuotientIso_toHom_comp_quotientMap (T : Γ.SpanningTree) (a : Γ.V) :
    (𝔸.treeQuotientIso T a).toHom.comp (𝔸.treeBassSerreGTree T a).quotientMap =
      bassSerreProjection 𝔸 a := by
  rw [treeQuotientIso, SerreGraph.Hom.toIso_toHom, treeQuotientHom,
    SerreGraph.quotientLift_comp_quotientMap]; rfl

/-- Evaluating `treeQuotientIso.equivV` on a quotient vertex. -/
@[simp, grind =] theorem treeQuotientIso_equivV_quotientMap (T : Γ.SpanningTree) (a : Γ.V)
    (x : (𝔸.treeBassSerreGTree T a).V) : (𝔸.treeQuotientIso T a).equivV
      ((𝔸.treeBassSerreGTree T a).quotientMap.mapV x) = (bassSerreProjection 𝔸 a).mapV x := by
  rw [treeQuotientIso, SerreGraph.Hom.toIso_equivV_apply, treeQuotientHom,
    SerreGraph.quotientLift_mapV_quotientMap]; rfl

/-- Evaluating `treeQuotientIso.equivE` on a quotient dart. -/
@[simp, grind =] theorem treeQuotientIso_equivE_quotientMap (T : Γ.SpanningTree) (a : Γ.V)
    (d : (𝔸.treeBassSerreGTree T a).E) : (𝔸.treeQuotientIso T a).equivE
      ((𝔸.treeBassSerreGTree T a).quotientMap.mapE d) = (bassSerreProjection 𝔸 a).mapE d := by
  rw [treeQuotientIso, SerreGraph.Hom.toIso_equivE_apply, treeQuotientHom,
    SerreGraph.quotientLift_mapE_quotientMap]; rfl

/-- Inverse of `treeQuotientIso.equivV` lifts `v` to the orbit of `treeBaseVertex T a v`. -/
@[simp, grind =] theorem treeQuotientIso_equivV_symm (T : Γ.SpanningTree) (a v : Γ.V) :
    (𝔸.treeQuotientIso T a).equivV.symm v =
      (𝔸.treeBassSerreGTree T a).quotientMap.mapV (𝔸.treeBaseVertex T a v) := by
  apply (𝔸.treeQuotientIso T a).equivV.injective; simp

/-- Inverse of `treeQuotientIso.equivE` lifts `e` to the orbit of `treeBaseDart T a e`. -/
@[simp, grind =] theorem treeQuotientIso_equivE_symm (T : Γ.SpanningTree) (a : Γ.V) (e : Γ.E) :
    (𝔸.treeQuotientIso T a).equivE.symm e =
      (𝔸.treeBassSerreGTree T a).quotientMap.mapE (𝔸.treeBaseDart T a e) := by
  apply (𝔸.treeQuotientIso T a).equivE.injective; simp

private theorem exists_bassSerreDart_rep (a : Γ.V) (d : (bassSerreTree 𝔸 a).E) :
    ∃ q : 𝔸.Path ⟨a⟩ ⟨Γ.src ((bassSerreProjection 𝔸 a).mapE d)⟩,
      bassSerreDart q (Γ.dart ((bassSerreProjection 𝔸 a).mapE d)) = d := by
  induction d using 𝔸.bassSerreTree_dart_induction_on a with | h e q =>
  rw [bassSerreProjection_mapE_bassSerreDart, Γ.dart_val]; exact ⟨q, rfl⟩

private theorem exists_incident_vertexGroup {a v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) {e : Γ.E}
    (he : Γ.src e = v) (q : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩)
    (hq : bassSerreVertex q = bassSerreVertex p) : ∃ g : 𝔸.vertexGroup v,
      (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) he) q).Homotopic (p.cons (.vertex g)) := by
  obtain ⟨_, g, hg⟩ := (𝔸.bassSerreVertex_eq_iff).mp hq; exact ⟨g, hg⟩

private theorem incident_coset_eq_of_dart_eq {a v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    {e : Γ.E} (he : Γ.src e = v) {q₁ q₂ : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩}
    (hd : bassSerreDart q₁ (Γ.dart e) = bassSerreDart q₂ (Γ.dart e)) {g₁ g₂ : 𝔸.vertexGroup v}
    (h₁ : (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) he) q₁).Homotopic (p.cons (.vertex g₁)))
    (h₂ : (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) he) q₂).Homotopic (p.cons (.vertex g₂))) :
    (QuotientGroup.mk g₁ : 𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e, he, rfl⟩).range) =
      QuotientGroup.mk g₂ := by
  obtain ⟨_, c, hc⟩ := (𝔸.bassSerreDart_eq_dart_iff).mp hd; subst he
  have hcast : q₁.Homotopic (p.cons (.vertex (g₂ * 𝔸.α e c))) :=
    hc.trans ((h₂.cons _).trans (Path.Homotopic.mul p g₂ (𝔸.α e c)))
  have hmk : π₁.vertexHom p g₁ = π₁.vertexHom p (g₂ * 𝔸.α e c) := by
    rw [π₁.vertexHom_apply, π₁.vertexHom_apply, π₁.mk_eq_mk_iff, Path.comp_ofVertex,
      Path.comp_ofVertex]
    exact (h₁.symm.trans hcast).comp_right p.reverse
  have hg := π₁.vertexHom_injective p hmk
  rw [QuotientGroup.eq]; refine ⟨c⁻¹, ?_⟩; rw [hg, 𝔸.αArrow_mk, map_inv]; group

private noncomputable def bassSerreIncidentToFun (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (d : {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p}) :
    Σ e : {e : Γ.E // Γ.src e = v}, 𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range :=
  let e₀ := (bassSerreProjection 𝔸 a).mapE d.1
  let he : Γ.src e₀ = v := ((bassSerreProjection 𝔸 a).map_src d.1).trans
    (by rw [d.2, bassSerreProjection_mapV_bassSerreVertex])
  let q₀ := (exists_bassSerreDart_rep 𝔸 a d.1).choose
  have hq₀ : bassSerreDart q₀ (Γ.dart e₀) = d.1 := (exists_bassSerreDart_rep 𝔸 a d.1).choose_spec
  have hsrc : bassSerreVertex q₀ = bassSerreVertex p :=
    (src_bassSerreDart q₀ (Γ.dart e₀)).symm.trans ((congrArg (bassSerreTree 𝔸 a).src hq₀).trans d.2)
  ⟨⟨e₀, he⟩, QuotientGroup.mk (exists_incident_vertexGroup 𝔸 p he q₀ hsrc).choose⟩

private noncomputable def bassSerreIncidentInvFun (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (x : Σ e : {e : Γ.E // Γ.src e = v}, 𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range) :
    {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p} :=
  ⟨Quotient.liftOn x.2 (fun g ↦ bassSerreDart
      (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) x.1.2.symm) (p.cons (.vertex g))) (Γ.dart x.1.1))
    (fun g₁ g₂ h ↦ by
      rcases QuotientGroup.leftRel_apply.mp h with ⟨c, hc⟩
      have hg₂ : g₂ = g₁ * 𝔸.αArrow ⟨x.1.1, x.1.2, rfl⟩ c := by
        rw [hc]; exact (mul_inv_cancel_left g₁ g₂).symm
      rcases x with ⟨⟨e, he⟩, _⟩; subst he
      simp only [cast_eq, hg₂, 𝔸.αArrow_mk]
      obtain ⟨c', hc'⟩ := exists_dart_αArrow_eq 𝔸 c
      refine Eq.trans ?_ (bassSerreDart_congr (Path.Homotopic.mul p g₁ (𝔸.α e c)) (Γ.dart e))
      rw [← hc']
      exact (bassSerreDart_cons_vertex_αArrow (p.cons (.vertex g₁)) (Γ.dart e) c').symm),
    by rcases x with ⟨⟨e, he⟩, qH⟩; induction qH using Quotient.ind with | _ g =>
       subst he
       change (bassSerreTree 𝔸 a).src (bassSerreDart (p.cons (.vertex g)) (Γ.dart e)) =
         bassSerreVertex p
       rw [src_bassSerreDart, bassSerreVertex_cons_vertex]⟩

private theorem bassSerreIncidentToFun_eq_mk (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    (d : {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p})
    {e : Γ.E} (he : Γ.src e = v) (q₀ : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩)
    (hd : d.1 = bassSerreDart q₀ (Γ.dart e)) (g₀ : 𝔸.vertexGroup v)
    (hg₀ : (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) he) q₀).Homotopic (p.cons (.vertex g₀))) :
    bassSerreIncidentToFun 𝔸 a p d = ⟨⟨e, he⟩, QuotientGroup.mk g₀⟩ := by
  have he' : (bassSerreProjection 𝔸 a).mapE d.1 = e := by
    rw [hd, bassSerreProjection_mapE_bassSerreDart, Γ.dart_val]
  rcases d with ⟨d', hd_src⟩
  dsimp only [bassSerreIncidentToFun]
  have he_pf : Γ.src ((bassSerreProjection 𝔸 a).mapE d') = v :=
    ((bassSerreProjection 𝔸 a).map_src d').trans (by rw [hd_src,
      bassSerreProjection_mapV_bassSerreVertex])
  have hex := exists_bassSerreDart_rep 𝔸 a d'
  have hsrc : bassSerreVertex hex.choose = bassSerreVertex p :=
    (src_bassSerreDart hex.choose (Γ.dart ((bassSerreProjection 𝔸 a).mapE d'))).symm.trans
      ((congrArg (bassSerreTree 𝔸 a).src hex.choose_spec).trans hd_src)
  have hg := (exists_incident_vertexGroup 𝔸 p he_pf hex.choose hsrc).choose_spec
  generalize hres : (exists_incident_vertexGroup 𝔸 p he_pf hex.choose hsrc).choose = g₁ at hg
  subst he'
  refine Sigma.ext (Subtype.ext rfl) (heq_of_eq ?_)
  exact incident_coset_eq_of_dart_eq 𝔸 p he (hex.choose_spec.trans hd) hg hg₀

/-- **Bass–Serre Incident-Dart Bijection**: darts of `bassSerreTree 𝔸 a` issuing from
`bassSerreVertex p` biject with `Σ e : {e // Γ.src e = v}, A_v / α_e(A_e)`. -/
noncomputable def bassSerreIncidentDartEquiv (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩) :
    {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p} ≃
      Σ e : {e : Γ.E // Γ.src e = v}, 𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range where
  toFun := bassSerreIncidentToFun 𝔸 a p
  invFun := bassSerreIncidentInvFun 𝔸 a p
  left_inv d := by
    rcases d with ⟨d', hd⟩; apply Subtype.ext
    dsimp only [bassSerreIncidentToFun, bassSerreIncidentInvFun]
    set e₀ := (bassSerreProjection 𝔸 a).mapE d'
    have he_pf : Γ.src e₀ = v := ((bassSerreProjection 𝔸 a).map_src d').trans
      (by rw [hd, bassSerreProjection_mapV_bassSerreVertex])
    set hex := exists_bassSerreDart_rep 𝔸 a d'
    have hsrc : bassSerreVertex hex.choose = bassSerreVertex p :=
      (src_bassSerreDart hex.choose (Γ.dart e₀)).symm.trans
        ((congrArg (bassSerreTree 𝔸 a).src hex.choose_spec).trans hd)
    set hinc := exists_incident_vertexGroup 𝔸 p he_pf hex.choose hsrc
    have hdart_eq : bassSerreDart (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) he_pf.symm)
          (p.cons (.vertex hinc.choose))) (Γ.dart e₀) =
        bassSerreDart hex.choose (Γ.dart e₀) := by
      have hg_hom := hinc.choose_spec
      cases he_pf
      exact bassSerreDart_congr hg_hom.symm _
    exact hdart_eq.trans hex.choose_spec
  right_inv := by
    rintro ⟨⟨e, he⟩, qH⟩; induction qH using Quotient.ind with | _ g =>
    exact bassSerreIncidentToFun_eq_mk 𝔸 a p _ he _ rfl g (by subst he; exact .refl _)

/-- Evaluating `bassSerreIncidentDartEquiv` on a generator dart. -/
@[simp, grind =] theorem bassSerreIncidentDartEquiv_apply_mk (a : Γ.V) {v : Γ.V}
    (p : 𝔸.Path ⟨a⟩ ⟨v⟩) (e : {e : Γ.E // Γ.src e = v}) (g : 𝔸.vertexGroup v) :
    𝔸.bassSerreIncidentDartEquiv a p
      ⟨bassSerreDart (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) e.2.symm)
        (p.cons (.vertex g))) (Γ.dart e.1), by
        rcases e with ⟨e, he⟩; subst he
        change (bassSerreTree 𝔸 a).src (bassSerreDart (p.cons (.vertex g)) (Γ.dart e)) =
          bassSerreVertex p
        rw [src_bassSerreDart, bassSerreVertex_cons_vertex]⟩ =
      ⟨e, QuotientGroup.mk g⟩ :=
  bassSerreIncidentToFun_eq_mk 𝔸 a p _ e.2 _ rfl g
    (by rcases e with ⟨e, he⟩; subst he; exact .refl _)

/-- Evaluating `(bassSerreIncidentDartEquiv 𝔸 a p).symm` on `⟨e, QuotientGroup.mk g⟩`. -/
@[simp, grind =] theorem bassSerreIncidentDartEquiv_symm_mk (a : Γ.V) {v : Γ.V}
    (p : 𝔸.Path ⟨a⟩ ⟨v⟩) (e : {e : Γ.E // Γ.src e = v}) (g : 𝔸.vertexGroup v) :
    ((𝔸.bassSerreIncidentDartEquiv a p).symm ⟨e, QuotientGroup.mk g⟩).1 = bassSerreDart
      (cast (congrArg (fun u ↦ 𝔸.Path ⟨a⟩ ⟨u⟩) e.2.symm) (p.cons (.vertex g))) (Γ.dart e.1) := by
  rfl

/-- **Bass–Serre Vertex Valence Formula (`Nat.card`)**. -/
theorem natCard_bassSerreIncidentDarts (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    [Fintype {e : Γ.E // Γ.src e = v}] [∀ e : {e : Γ.E // Γ.src e = v},
      Finite (𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range)] :
    Nat.card {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p} =
      ∑ e : {e : Γ.E // Γ.src e = v}, (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range.index := by
  rw [Nat.card_congr (𝔸.bassSerreIncidentDartEquiv a p), Nat.card_sigma]
  simp only [Subgroup.index_eq_card]

/-- **Bass–Serre Vertex Valence Formula (`Fintype.card`)**. -/
theorem card_bassSerreIncidentDarts (a : Γ.V) {v : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨v⟩)
    [Fintype {e : Γ.E // Γ.src e = v}] [∀ e : {e : Γ.E // Γ.src e = v},
      Finite (𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range)]
    [Fintype {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p}] :
    Fintype.card {d : (bassSerreTree 𝔸 a).E // (bassSerreTree 𝔸 a).src d = bassSerreVertex p} =
      ∑ e : {e : Γ.E // Γ.src e = v}, (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range.index := by
  rw [Fintype.card_eq_nat_card, 𝔸.natCard_bassSerreIncidentDarts a p]

end QuotientAndValence

/-! ### Section 3: Serre's `(2, 3)`-biregular Bass–Serre tree example -/

private def zmodTwoHom {n : ℕ} (k : ZMod n)
    (hmul : ∀ a b : ZMod 2, k * (a + b).val = k * a.val + k * b.val) :
    Multiplicative (ZMod 2) →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd (k * (Multiplicative.toAdd x).val)
  map_one' := Multiplicative.toAdd.injective (by simp)
  map_mul' _ _ := Multiplicative.toAdd.injective (hmul _ _)

private theorem zmodTwoHom_inj {n : ℕ} (k : ZMod n)
    (hmul : ∀ a b : ZMod 2, k * (a + b).val = k * a.val + k * b.val)
    (hinj : ∀ a b : ZMod 2, k * a.val = k * b.val → a = b) :
    Function.Injective (zmodTwoHom k hmul) := fun _ _ h ↦ by
  dsimp only [zmodTwoHom] at h
  exact Multiplicative.toAdd.injective (hinj _ _ (Multiplicative.ofAdd.injective h))

private theorem zmodTwoHom_index {n m : ℕ} (k : ZMod n)
    (hmul : ∀ a b : ZMod 2, k * (a + b).val = k * a.val + k * b.val)
    (hinj : Function.Injective (zmodTwoHom k hmul)) (hn : n = 2 * m) :
    (zmodTwoHom k hmul).range.index = m := by
  have hm := Subgroup.index_mul_card (zmodTwoHom k hmul).range
  have hsub : Nat.card (zmodTwoHom k hmul).range = 2 := by
    let e₀ : Multiplicative (ZMod 2) ≃ (zmodTwoHom k hmul).range := Equiv.ofBijective
      (fun x ↦ ⟨zmodTwoHom k hmul x, x, rfl⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
    rw [Nat.card_congr e₀.symm, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have htot : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hsub, htot] at hm; omega

private theorem segment_natCard_bassSerreIncidentDarts {A B : Type u} {C : Type v}
    [Group A] [Group B] [Group C] (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) [Finite A] [Finite B]
    (v : SerreGraph.segment.V)
    (p : (GraphOfGroups.segment f g hf hg).Path ⟨(false : SerreGraph.segment.V)⟩ ⟨v⟩) :
    Nat.card {d : (bassSerreTree (GraphOfGroups.segment f g hf hg)
        (false : SerreGraph.segment.V)).E //
        (bassSerreTree (GraphOfGroups.segment f g hf hg) (false : SerreGraph.segment.V)).src d =
          bassSerreVertex p} =
      ((GraphOfGroups.segment f g hf hg).α (v : SerreGraph.segment.E)).range.index := by
  let 𝔸 := GraphOfGroups.segment f g hf hg
  let _ : Unique {e : SerreGraph.segment.E // SerreGraph.segment.src e = v} :=
    ⟨⟨⟨v, rfl⟩⟩, fun ⟨e, he⟩ ↦ Subtype.ext he⟩
  have hfinV : Finite (𝔸.vertexGroup v) := by
    cases v
    · change Finite A; infer_instance
    · change Finite B; infer_instance
  have : ∀ e : {e : SerreGraph.segment.E // SerreGraph.segment.src e = v},
      Finite (𝔸.vertexGroup v ⧸ (𝔸.αArrow ⟨e.1, e.2, rfl⟩).range) :=
    fun _ ↦ Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  rw [𝔸.natCard_bassSerreIncidentDarts (false : SerreGraph.segment.V) p, Fintype.sum_unique]
  change (𝔸.αArrow (⟨v, rfl, rfl⟩ :
    SerreGraph.segment.src (v : SerreGraph.segment.E) ⟶ _)).range.index = _
  rw [𝔸.αArrow_mk (v : SerreGraph.segment.E)]

/-- **Serre's `(2, 3)`-Biregular Bass–Serre Tree** for `ZMod 4 *_{ZMod 2} ZMod 6`: every vertex
over `false` has degree `2` and every vertex over `true` has degree `3`. -/
theorem exists_biregular_two_three_bassSerreTree :
    ∃ (f₂ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4))
      (f₃ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 6))
      (hf₂ : Function.Injective f₂) (hf₃ : Function.Injective f₃),
      let 𝔸 := GraphOfGroups.segment f₂ f₃ hf₂ hf₃
      (∀ x : (bassSerreTree 𝔸 (false : SerreGraph.segment.V)).V,
        (bassSerreProjection 𝔸 (false : SerreGraph.segment.V)).mapV x = false →
        Nat.card {d : (bassSerreTree 𝔸 (false : SerreGraph.segment.V)).E //
          (bassSerreTree 𝔸 (false : SerreGraph.segment.V)).src d = x} = 2) ∧
      (∀ y : (bassSerreTree 𝔸 (false : SerreGraph.segment.V)).V,
        (bassSerreProjection 𝔸 (false : SerreGraph.segment.V)).mapV y = true →
        Nat.card {d : (bassSerreTree 𝔸 (false : SerreGraph.segment.V)).E //
          (bassSerreTree 𝔸 (false : SerreGraph.segment.V)).src d = y} = 3) := by
  have hm4 : ∀ a b : ZMod 2,
      (2 : ZMod 4) * (a + b).val = (2 : ZMod 4) * a.val + (2 : ZMod 4) * b.val := by decide
  have hm6 : ∀ a b : ZMod 2,
      (3 : ZMod 6) * (a + b).val = (3 : ZMod 6) * a.val + (3 : ZMod 6) * b.val := by decide
  have hi4 := zmodTwoHom_inj (2 : ZMod 4) hm4 (by decide)
  have hi6 := zmodTwoHom_inj (3 : ZMod 6) hm6 (by decide)
  refine ⟨zmodTwoHom (2 : ZMod 4) hm4, zmodTwoHom (3 : ZMod 6) hm6, hi4, hi6, ?_⟩
  let _ : Finite (Multiplicative (ZMod 4)) :=
    (Equiv.finite_iff Multiplicative.toAdd).mpr inferInstance
  let _ : Finite (Multiplicative (ZMod 6)) :=
    (Equiv.finite_iff Multiplicative.toAdd).mpr inferInstance
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · induction x using (GraphOfGroups.segment _ _ hi4 hi6).bassSerreTree_vertex_induction_on
        (false : SerreGraph.segment.V) with | h p =>
    erw [bassSerreProjection_mapV_bassSerreVertex] at hx; subst hx
    exact (segment_natCard_bassSerreIncidentDarts _ _ hi4 hi6 false p).trans
      (by rw [segment_α_false]; exact zmodTwoHom_index (2 : ZMod 4) hm4 hi4 (by norm_num))
  · induction y using (GraphOfGroups.segment _ _ hi4 hi6).bassSerreTree_vertex_induction_on
        (false : SerreGraph.segment.V) with | h p =>
    erw [bassSerreProjection_mapV_bassSerreVertex] at hy; subst hy
    exact (segment_natCard_bassSerreIncidentDarts _ _ hi4 hi6 true p).trans
      (by rw [segment_α_true]; exact zmodTwoHom_index (3 : ZMod 6) hm6 hi6 (by norm_num))

end TauCeti.GraphOfGroups
