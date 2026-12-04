module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.RepresentationTheory.RepresentationStability.FISet
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathrm{FI}$-Graphs, Morphisms, Edge $\mathrm{FI}$-Sets, Degree Classes, and Canonical Families

Covariant functors from the skeletal category $\mathrm{FI}$ (objects $\mathrm{Fin}\,n$,
morphisms `Fin m ↪ Fin n`) to simple graphs and graph homomorphisms,
following Ramos–White and Guan–Ramos.

## Main declarations

* `FIGraph`, `mapHom`, `stepGraphHom`, `castLEGraphHom`, `permGraphIso`, `permGraphIso_adj`,
  `map_adj_iff_castLEMap`, `ne_of_adj`: core structure, morphisms, and $\mathfrak{S}_n$-action.
* `IsInduced`, `IsEventuallyInduced`, `IsEmbeddingInduced`, `IsEventuallyEmbeddingInduced`,
  `mapEmbedding`, `compl_map_adj_iff_isEmbeddingInduced`, `compl`: inducedness and complement.
* `orderedEdgesFISubset`, `orderedEdges`, `edges`, `orderedEdgesToEdgesHom`, `nonEdges`,
  `IsFiniteDegree`, `IsVertexFinitelyGenerated`, `IsFinitelyGenerated`,
  `isFinitelyGenerated_orderedEdges_iff_edges`, `isFinitelyGenerated_of_isInduced`,
  `isFinitelyGenerated_of_isEventuallyInduced`: edge $\mathrm{FI}$-sets and finite generation.
* `Hom`, `Iso`, `TailIsoFrom`, `shift`, `isInduced_shift_of_eventuallyInduced`: morphisms & shift.
* `indepNumSeq`, `cliqueNumSeq`, `indepNumSeq_mono`, `cliqueNumSeq_mono`, `HasVertexDegreeLE`,
  `HasVertexPolyDegLE`, `hasVertexPolyDegLE_one_iff_exists_linear_int`, `linearVertexModel`,
  `quadraticVertexModel`, `HasLinearVertexTail`, `HasQuadraticVertexTail`, `IsVertexLinear`,
  `IsVertexQuadratic`: extremal invariants and vertex growth classes.
* `empty`, `bot`, `top`, `constGraph`, `complete`, `edgeless`, `disjointUnion`, `sigma`,
  `replicate`, `join`, `completeBipartiteFin`, `completeBipartiteConst`, `kneser`, `johnson`,
  `compl_kneser_two`, `wedge`, `ofChain`: graph algebra and classical $\mathrm{FI}$-graph families.
* `edgeAt`, `collapseGraph`, `not_isFinitelyGenerated_bot_powerset`,
  `not_hasVertexPolyDegLE_one_kneser_two`: separation examples.
-/

@[expose] public section

universe u v w

/-- An $\mathrm{FI}$-graph: a covariant functor from $\mathrm{FI}$ to simple graphs. -/
structure FIGraph : Type (u + 1) where
  /-- Underlying $\mathrm{FI}$-set of vertices. -/
  vertices : FISet.{u}
  /-- Simple graph at degree $n$. -/
  graph : ∀ n : ℕ, SimpleGraph (vertices.obj n)
  /-- Transition maps preserve adjacency (not necessarily induced). -/
  map_adj : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) {u v : vertices.obj m},
    (graph m).Adj u v → (graph n).Adj (vertices.map f u) (vertices.map f v)

namespace FIGraph

section Core
variable (G : FIGraph.{u})

lemma eq_of_graph_eq {X : FISet.{u}} {g₁ g₂ : ∀ n, SimpleGraph (X.obj n)} {h₁ h₂}
    (heq : ∀ n, g₁ n = g₂ n) : (⟨X, g₁, h₁⟩ : FIGraph.{u}) = ⟨X, g₂, h₂⟩ := by
  have : g₁ = g₂ := funext heq; subst this; rfl
lemma ne_of_adj {m n : ℕ} (f : Fin m ↪ Fin n) {u v : G.vertices.obj m} (h : (G.graph m).Adj u v) :
    G.vertices.map f u ≠ G.vertices.map f v := (G.graph n).ne_of_adj (G.map_adj f h)

/-- Graph homomorphism `G.graph m →g G.graph n` induced by `f : Fin m ↪ Fin n`. -/
def mapHom {m n : ℕ} (f : Fin m ↪ Fin n) : G.graph m →g G.graph n := ⟨G.vertices.map f, G.map_adj f⟩
@[simp, grind =] lemma mapHom_apply {m n : ℕ} (f : Fin m ↪ Fin n) (x : G.vertices.obj m) :
    G.mapHom f x = G.vertices.map f x := rfl
@[simp] lemma mapHom_id (n : ℕ) : G.mapHom (.refl (Fin n)) = .id := by
  ext x; exact G.vertices.map_id n x
lemma mapHom_comp {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) :
    G.mapHom (f.trans g) = (G.mapHom g).comp (G.mapHom f) := by
  ext x; exact G.vertices.map_comp g f x

/-- One-step graph homomorphism `G.graph n →g G.graph (n + 1)`. -/
def stepGraphHom (n : ℕ) : G.graph n →g G.graph (n + 1) := G.mapHom (FISet.stepEmb n)
@[simp, grind =] lemma stepGraphHom_apply (n : ℕ) (x : G.vertices.obj n) :
    G.stepGraphHom n x = G.vertices.stepMap n x := rfl

/-- Order-preserving graph homomorphism `G.graph m →g G.graph n` for $m \le n$. -/
def castLEGraphHom {m n : ℕ} (h : m ≤ n) : G.graph m →g G.graph n := G.mapHom (Fin.castLEEmb h)
@[simp, grind =] lemma castLEGraphHom_apply {m n : ℕ} (h : m ≤ n) (x : G.vertices.obj m) :
    G.castLEGraphHom h x = G.vertices.castLEMap h x := rfl
@[simp] lemma castLEGraphHom_refl (n : ℕ) : G.castLEGraphHom (le_refl n) = .id := by
  ext x; exact G.vertices.castLEMap_refl n x
@[simp] lemma castLEGraphHom_succ (n : ℕ) : G.castLEGraphHom (Nat.le_succ n) = G.stepGraphHom n :=
  by ext x; exact G.vertices.castLEMap_succ n x
lemma castLEGraphHom_trans {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (G.castLEGraphHom h₂).comp (G.castLEGraphHom h₁) = G.castLEGraphHom (h₁.trans h₂) := by
  ext x; exact G.vertices.castLEMap_trans h₁ h₂ x

/-- Every permutation $\sigma \in \mathfrak{S}_n$ acts on `G.graph n` as a graph automorphism. -/
def permGraphIso {n : ℕ} (σ : Equiv.Perm (Fin n)) : G.graph n ≃g G.graph n where
  toEquiv := G.vertices.permEquiv σ
  map_rel_iff' := ⟨fun h ↦ by
      simpa only [FISet.permEquiv_apply, FISet.map_toEmbedding, inv_smul_smul]
        using G.map_adj σ⁻¹.toEmbedding h, fun h ↦ G.map_adj σ.toEmbedding h⟩
@[simp, grind =] lemma permGraphIso_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : G.vertices.obj n) :
    G.permGraphIso σ x = σ • x := rfl
@[simp, grind =] lemma permGraphIso_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : G.vertices.obj n) : (G.permGraphIso σ).symm x = σ⁻¹ • x := rfl
/-- The $\mathfrak{S}_n$-action preserves and reflects adjacency in `G.graph n`. -/
@[simp, grind =] theorem permGraphIso_adj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : G.vertices.obj n) : (G.graph n).Adj (σ • u) (σ • v) ↔ (G.graph n).Adj u v :=
  (G.permGraphIso σ).map_rel_iff'

/-- Adjacency under any `f : Fin m ↪ Fin n` agrees with adjacency under `castLEMap`. -/
theorem map_adj_iff_castLEMap {m n : ℕ} (f : Fin m ↪ Fin n) (u v : G.vertices.obj m) :
    (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔
      (G.graph n).Adj (G.vertices.castLEMap (Fin.le_of_embedding f) u)
        (G.vertices.castLEMap (Fin.le_of_embedding f) v) := by
  obtain ⟨σ, hσ⟩ := G.vertices.exists_perm_smul_castLEMap f
  rw [hσ u, hσ v, G.permGraphIso_adj σ]
end Core

/-! ### Inducedness, Embedding-Inducedness, and Complementation -/

section Induced
variable (G : FIGraph.{u})

/-- An $\mathrm{FI}$-graph is induced if transition maps reflect as well as preserve edges. -/
def IsInduced : Prop := ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (u v : G.vertices.obj m),
  (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔ (G.graph m).Adj u v
lemma isInduced_def : G.IsInduced ↔ ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (u v : G.vertices.obj m),
    (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔ (G.graph m).Adj u v := Iff.rfl

/-- An $\mathrm{FI}$-graph is eventually induced if transition maps from $m \ge N$ reflect edges. -/
def IsEventuallyInduced : Prop :=
  ∃ N, ∀ {m n : ℕ}, N ≤ m → ∀ (f : Fin m ↪ Fin n) (u v : G.vertices.obj m),
    (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔ (G.graph m).Adj u v
lemma IsInduced.isEventuallyInduced {G : FIGraph.{u}} (h : G.IsInduced) : G.IsEventuallyInduced :=
  ⟨0, fun _ f u v ↦ h f u v⟩

private lemma map_adj_iff_of_stepMap {G : FIGraph.{u}} {N m n : ℕ} (hm : N ≤ m)
    (f : Fin m ↪ Fin n) (u v : G.vertices.obj m)
    (hstep : ∀ k ≥ N, ∀ x y : G.vertices.obj k,
      (G.graph (k + 1)).Adj (G.vertices.stepMap k x) (G.vertices.stepMap k y) ↔
        (G.graph k).Adj x y) :
    (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔ (G.graph m).Adj u v := by
  rw [G.map_adj_iff_castLEMap f u v]
  have hcast : ∀ {r : ℕ} (hmr : m ≤ r),
      (G.graph r).Adj (G.vertices.castLEMap hmr u) (G.vertices.castLEMap hmr v) ↔
        (G.graph m).Adj u v := fun hmr ↦ by
    induction hmr with
    | refl => simp only [FISet.castLEMap_refl]
    | @step k hmk ih =>
      rw [← G.vertices.castLEMap_trans hmk (Nat.le_succ k),
        ← G.vertices.castLEMap_trans hmk (Nat.le_succ k),
        FISet.castLEMap_succ, FISet.castLEMap_succ, hstep k (hm.trans hmk), ih]
  exact hcast (Fin.le_of_embedding f)

/-- An $\mathrm{FI}$-graph is induced iff every `stepMap n` reflects adjacency. -/
theorem isInduced_iff_stepMap : G.IsInduced ↔ ∀ n (u v : G.vertices.obj n),
    (G.graph (n + 1)).Adj (G.vertices.stepMap n u) (G.vertices.stepMap n v) ↔
      (G.graph n).Adj u v :=
  ⟨fun h n u v ↦ h (FISet.stepEmb n) u v,
   fun h {_ _} f u v ↦ map_adj_iff_of_stepMap (Nat.zero_le _) f u v fun k _ ↦ h k⟩

/-- An $\mathrm{FI}$-graph is eventually induced iff `stepMap n` reflects adjacency for
$n \gg 0$. -/
theorem isEventuallyInduced_iff_stepMap : G.IsEventuallyInduced ↔
    ∃ N, ∀ n ≥ N, ∀ u v : G.vertices.obj n,
      (G.graph (n + 1)).Adj (G.vertices.stepMap n u) (G.vertices.stepMap n v) ↔
        (G.graph n).Adj u v :=
  ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n hn u v ↦ hN hn (FISet.stepEmb n) u v⟩,
   fun ⟨N, hN⟩ ↦ ⟨N, fun hm f u v ↦ map_adj_iff_of_stepMap hm f u v hN⟩⟩

/-- Embedding-induced $\mathrm{FI}$-graph: both vertex-injective and induced. -/
def IsEmbeddingInduced : Prop := G.vertices.IsInjective ∧ G.IsInduced
/-- Eventually embedding-induced $\mathrm{FI}$-graph. -/
def IsEventuallyEmbeddingInduced : Prop := G.vertices.IsEventuallyInjective ∧ G.IsEventuallyInduced
lemma IsEmbeddingInduced.isEventuallyEmbeddingInduced {G : FIGraph.{u}} (h : G.IsEmbeddingInduced) :
    G.IsEventuallyEmbeddingInduced :=
  ⟨FISet.IsInjective.isEventuallyInjective h.1, IsInduced.isEventuallyInduced h.2⟩

section Embeddings
variable {G : FIGraph.{u}} (h : G.IsEmbeddingInduced)
/-- Induced graph embedding `G.graph m ↪g G.graph n`. -/
def mapEmbedding {m n : ℕ} (f : Fin m ↪ Fin n) : G.graph m ↪g G.graph n :=
  ⟨⟨G.vertices.map f, h.1 f⟩, h.2 f _ _⟩
@[simp, grind =] lemma mapEmbedding_apply {m n : ℕ} (f : Fin m ↪ Fin n) (x : G.vertices.obj m) :
    G.mapEmbedding h f x = G.vertices.map f x := rfl
/-- One-step induced graph embedding `G.graph n ↪g G.graph (n + 1)`. -/
def stepGraphEmbedding (n : ℕ) : G.graph n ↪g G.graph (n + 1) := G.mapEmbedding h (FISet.stepEmb n)
@[simp, grind =] lemma stepGraphEmbedding_apply (n : ℕ) (x : G.vertices.obj n) :
    G.stepGraphEmbedding h n x = G.vertices.stepMap n x := rfl
/-- Order-preserving induced graph embedding `G.graph m ↪g G.graph n` for $m \le n$. -/
def castLEGraphEmbedding {m n : ℕ} (hle : m ≤ n) : G.graph m ↪g G.graph n :=
  G.mapEmbedding h (Fin.castLEEmb hle)
@[simp, grind =] lemma castLEGraphEmbedding_apply {m n : ℕ} (hle : m ≤ n) (x : G.vertices.obj m) :
    G.castLEGraphEmbedding h hle x = G.vertices.castLEMap hle x := rfl
end Embeddings

/-- Degreewise complements `(G.graph n)ᶜ` preserve adjacency under all $\mathrm{FI}$-morphisms
iff `G` is embedding-induced. -/
theorem compl_map_adj_iff_isEmbeddingInduced :
    (∀ {m n : ℕ} (f : Fin m ↪ Fin n) {u v : G.vertices.obj m},
      (G.graph m)ᶜ.Adj u v → (G.graph n)ᶜ.Adj (G.vertices.map f u) (G.vertices.map f v)) ↔
      G.IsEmbeddingInduced := by
  refine ⟨fun h ↦ ⟨fun {_ _} f u v heq ↦ ?_, fun {_ _} f u v ↦ ⟨fun hadj ↦ ?_, G.map_adj f⟩⟩,
    fun ⟨hinj, hind⟩ {_ _} f {u v} hadj ↦ ?_⟩
  · by_contra hne; by_cases hadj : (G.graph _).Adj u v
    · exact G.ne_of_adj f hadj heq
    · exact ((SimpleGraph.compl_adj _ _ _).mp
        (h f ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hadj⟩))).1 heq
  · by_contra hnot; by_cases heq : u = v
    · subst heq; exact (G.graph _).loopless.irrefl _ hadj
    · exact ((SimpleGraph.compl_adj _ _ _).mp
        (h f ((SimpleGraph.compl_adj _ _ _).mpr ⟨heq, hnot⟩))).2 hadj
  · rw [SimpleGraph.compl_adj] at hadj ⊢
    exact ⟨fun heq ↦ hadj.1 (hinj f heq), fun hm ↦ hadj.2 ((hind f u v).mp hm)⟩

section Compl
variable (hind : G.IsInduced) (hinj : G.vertices.IsInjective)
/-- Degreewise graph complement of an induced, vertex-injective $\mathrm{FI}$-graph. -/
def compl : FIGraph.{u} :=
  ⟨G.vertices, fun n ↦ (G.graph n)ᶜ,
   fun f _ _ hadj ↦ (G.compl_map_adj_iff_isEmbeddingInduced.mpr ⟨hinj, hind⟩) f hadj⟩
@[simp, grind =] lemma compl_vertices : (G.compl hind hinj).vertices = G.vertices := rfl
@[simp, grind =] lemma compl_graph (n : ℕ) : (G.compl hind hinj).graph n = (G.graph n)ᶜ := rfl
lemma isInduced_compl : (G.compl hind hinj).IsInduced := fun f u v ↦ by
  simp only [compl_graph, compl_vertices, SimpleGraph.compl_adj, ne_eq, hind f u v]
  exact and_congr_left' (not_congr (hinj f).eq_iff)
lemma isEmbeddingInduced_compl : (G.compl hind hinj).IsEmbeddingInduced :=
  ⟨hinj, G.isInduced_compl hind hinj⟩
/-- Taking the complement twice recovers `G`. -/
theorem compl_compl : (G.compl hind hinj).compl (G.isInduced_compl hind hinj) hinj = G :=
  eq_of_graph_eq fun n ↦ _root_.compl_compl (G.graph n)
end Compl
end Induced

/-! ### Edge $\mathrm{FI}$-Sets and Finite Generation -/

section Edges
variable (G : FIGraph.{u})

/-- The $\mathrm{FI}$-subset of ordered adjacent pairs inside `G.vertices.prod G.vertices`. -/
def orderedEdgesFISubset : FISubset (G.vertices.prod G.vertices) :=
  ⟨fun n ↦ {p : G.vertices.obj n × G.vertices.obj n | (G.graph n).Adj p.1 p.2},
   fun f _ hadj ↦ G.map_adj f hadj⟩
@[simp, grind =] lemma mem_orderedEdgesFISubset_iff {n : ℕ}
    (p : (G.vertices.prod G.vertices).obj n) :
    p ∈ G.orderedEdgesFISubset.carrier n ↔ (G.graph n).Adj p.1 p.2 := Iff.rfl

/-- The $\mathrm{FI}$-set of ordered (directed) edges of `G`. -/
def orderedEdges : FISet.{u} := G.orderedEdgesFISubset.toFISet
@[simp, grind =] lemma orderedEdges_obj (n : ℕ) : G.orderedEdges.obj n =
    {p : G.vertices.obj n × G.vertices.obj n // (G.graph n).Adj p.1 p.2} := rfl
@[simp, grind =] lemma orderedEdges_map_val {m n : ℕ} (f : Fin m ↪ Fin n)
    (p : G.orderedEdges.obj m) :
    (G.orderedEdges.map f p).1 = (G.vertices.map f p.1.1, G.vertices.map f p.1.2) := rfl

/-- The $\mathrm{FI}$-set of unordered edges `(G.graph n).edgeSet` (subtypes of `Sym2`). -/
def edges : FISet.{u} where
  obj n := (G.graph n).edgeSet
  map f := (G.mapHom f).mapEdgeSet
  map_id n e := Subtype.ext <| by
    change Sym2.map (G.vertices.map (.refl (Fin n))) e.1 = e.1
    rw [show G.vertices.map (.refl (Fin n)) = id
      from funext (G.vertices.map_id n), Sym2.map_id]; rfl
  map_comp g f e := Subtype.ext <| by
    change Sym2.map (G.vertices.map (f.trans g)) e.1 =
      Sym2.map (G.vertices.map g) (Sym2.map (G.vertices.map f) e.1)
    rw [show G.vertices.map (f.trans g) = G.vertices.map g ∘ G.vertices.map f from
      funext (G.vertices.map_comp g f), Sym2.map_map]
@[simp, grind =] lemma edges_obj (n : ℕ) : G.edges.obj n = (G.graph n).edgeSet := rfl
@[simp, grind =] lemma edges_map_val {m n : ℕ} (f : Fin m ↪ Fin n) (e : G.edges.obj m) :
    (G.edges.map f e).1 = e.1.map (G.vertices.map f) := rfl

/-- Canonical 2-to-1 quotient morphism `G.orderedEdges → G.edges` forgetting orientation. -/
def orderedEdgesToEdgesHom : FISet.Hom G.orderedEdges G.edges :=
  ⟨fun _ p ↦ ⟨s(p.1.1, p.1.2), p.2⟩, fun _ _ ↦ Subtype.ext rfl⟩
@[simp, grind =] lemma orderedEdgesToEdgesHom_toFun_val (n : ℕ) (p : G.orderedEdges.obj n) :
    (G.orderedEdgesToEdgesHom.toFun n p).1 = s(p.1.1, p.1.2) := rfl
lemma orderedEdgesToEdgesHom_surjective (n : ℕ) :
    Function.Surjective (G.orderedEdgesToEdgesHom.toFun n) := fun ⟨e, he⟩ ↦ by
  induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, Subtype.ext rfl⟩

/-- `G.orderedEdges` has finite degrees iff `G.edges` has finite degrees. -/
theorem isFiniteDegree_orderedEdges_iff_edges :
    G.orderedEdges.IsFiniteDegree ↔ G.edges.IsFiniteDegree := by
  classical
  refine ⟨FISet.isFiniteDegree_of_surjective G.orderedEdgesToEdgesHom
      G.orderedEdgesToEdgesHom_surjective, fun hfin n ↦ ?_⟩
  have : Finite (G.edges.obj n) := hfin n
  have : ∀ e : G.edges.obj n,
      Finite {p : G.orderedEdges.obj n // G.orderedEdgesToEdgesHom.toFun n p = e} := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ u v =>
      let φ : {p : G.orderedEdges.obj n //
          G.orderedEdgesToEdgesHom.toFun n p = ⟨s(u, v), he⟩} → Bool :=
        fun p ↦ decide (p.1.1.1 = u ∧ p.1.1.2 = v)
      refine Finite.of_injective φ fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hφ ↦ Subtype.ext (Subtype.ext ?_)
      have h1 := Sym2.eq_iff.mp (congrArg Subtype.val hp₁)
      have h2 := Sym2.eq_iff.mp (congrArg Subtype.val hp₂)
      have hiff : (p₁.1.1 = u ∧ p₁.1.2 = v) ↔ (p₂.1.1 = u ∧ p₂.1.2 = v) := by
        simpa only [φ, decide_eq_decide] using hφ
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Prod.ext (ha.trans hc.symm) (hb.trans hd.symm)
      · obtain ⟨ha', hb'⟩ := hiff.mp ⟨ha, hb⟩
        exact Prod.ext (ha.trans ha'.symm) (hb.trans hb'.symm)
      · obtain ⟨ha', hb'⟩ := hiff.mpr ⟨hc, hd⟩
        exact Prod.ext (ha'.trans hc.symm) (hb'.trans hd.symm)
      · exact Prod.ext (ha.trans hc.symm) (hb.trans hd.symm)
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (G.orderedEdgesToEdgesHom.toFun n))

/-- `G.orderedEdges` is generated in degree $\le d$ iff `G.edges` is generated in degree $\le d$. -/
theorem isGeneratedInDegreeLE_orderedEdges_iff_edges (d : ℕ) :
    G.orderedEdges.IsGeneratedInDegreeLE d ↔ G.edges.IsGeneratedInDegreeLE d := by
  refine ⟨FISet.isGeneratedInDegreeLE_of_surjective G.orderedEdgesToEdgesHom
      G.orderedEdgesToEdgesHom_surjective, fun h n ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
  obtain ⟨m, hmd, f, ⟨e₀, he₀⟩, heq⟩ := h n ⟨s(u, v), hadj⟩
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨m, hmd, f, ⟨(u₀, v₀), he₀⟩, Subtype.ext (Prod.ext h₁ h₂)⟩
    · exact ⟨m, hmd, f, ⟨(v₀, u₀), (G.graph m).adj_symm he₀⟩, Subtype.ext (Prod.ext h₂ h₁)⟩

/-- `G.orderedEdges` is finitely generated iff `G.edges` is finitely generated. -/
theorem isFinitelyGenerated_orderedEdges_iff_edges :
    G.orderedEdges.IsFinitelyGenerated ↔ G.edges.IsFinitelyGenerated := by
  simp only [FISet.isFinitelyGenerated_def, G.isFiniteDegree_orderedEdges_iff_edges,
    G.isGeneratedInDegreeLE_orderedEdges_iff_edges]

lemma isInjective_orderedEdges_of_vertices (h : G.vertices.IsInjective) :
    G.orderedEdges.IsInjective := fun f _ _ heq ↦
  Subtype.ext (Prod.ext (h f (congrArg (fun p ↦ p.1.1) heq)) (h f (congrArg (fun p ↦ p.1.2) heq)))
lemma isInjective_edges_of_vertices (h : G.vertices.IsInjective) : G.edges.IsInjective :=
  fun f ↦ SimpleGraph.Hom.mapEdgeSet.injective (G.mapHom f) (h f)

/-- The $\mathrm{FI}$-set of non-edges (unordered edges of `G.compl hind hinj`). -/
def nonEdges (hind : G.IsInduced) (hinj : G.vertices.IsInjective) : FISet.{u} :=
  (G.compl hind hinj).edges
@[simp, grind =] lemma nonEdges_obj (hind : G.IsInduced) (hinj : G.vertices.IsInjective) (n : ℕ) :
    (G.nonEdges hind hinj).obj n = (G.graph n)ᶜ.edgeSet := rfl
@[simp, grind =] lemma nonEdges_map_val (hind : G.IsInduced) (hinj : G.vertices.IsInjective)
    {m n : ℕ} (f : Fin m ↪ Fin n) (e : (G.nonEdges hind hinj).obj m) :
    ((G.nonEdges hind hinj).map f e).1 = e.1.map (G.vertices.map f) := rfl

/-- An $\mathrm{FI}$-graph has finite degrees if every vertex type `G.vertices.obj n` is finite. -/
def IsFiniteDegree : Prop := G.vertices.IsFiniteDegree
lemma IsFiniteDegree.orderedEdges {G : FIGraph.{u}} (h : G.IsFiniteDegree) :
    G.orderedEdges.IsFiniteDegree := fun n ↦ by
  have := FISet.isFiniteDegree_prod h h n; exact Subtype.finite
lemma IsFiniteDegree.edges {G : FIGraph.{u}} (h : G.IsFiniteDegree) : G.edges.IsFiniteDegree :=
  G.isFiniteDegree_orderedEdges_iff_edges.mp h.orderedEdges

/-- An $\mathrm{FI}$-graph is vertex-finitely-generated if `G.vertices.IsFinitelyGenerated`. -/
def IsVertexFinitelyGenerated : Prop := G.vertices.IsFinitelyGenerated
/-- An $\mathrm{FI}$-graph is finitely generated if `G.vertices` and `G.edges` are f.g. -/
def IsFinitelyGenerated : Prop := G.vertices.IsFinitelyGenerated ∧ G.edges.IsFinitelyGenerated
lemma isFinitelyGenerated_def :
    G.IsFinitelyGenerated ↔ G.vertices.IsFinitelyGenerated ∧ G.edges.IsFinitelyGenerated := Iff.rfl
/-- Finite generation of `G` is equivalent to finite generation of `G.vertices` and
`G.orderedEdges`. -/
theorem isFinitelyGenerated_iff_orderedEdges :
    G.IsFinitelyGenerated ↔ G.vertices.IsFinitelyGenerated ∧ G.orderedEdges.IsFinitelyGenerated :=
  and_congr_right fun _ ↦ G.isFinitelyGenerated_orderedEdges_iff_edges.symm

/-- For an induced $\mathrm{FI}$-graph with vertices generated in degree $\le d$, `G.orderedEdges`
is generated in degree $\le d + d$. -/
theorem isGeneratedInDegreeLE_orderedEdges_of_isInduced (hind : G.IsInduced) {d : ℕ}
    (hd : G.vertices.IsGeneratedInDegreeLE d) : G.orderedEdges.IsGeneratedInDegreeLE (d + d) := by
  intro n ⟨⟨u, v⟩, hadj⟩
  obtain ⟨m, hm, f, ⟨u₀, v₀⟩, heq⟩ := FISet.isGeneratedInDegreeLE_prod hd hd n (u, v)
  obtain ⟨hu, hv⟩ := Prod.mk.inj heq
  exact ⟨m, hm, f, ⟨(u₀, v₀), (hind f u₀ v₀).mp (by rw [hu, hv]; exact hadj)⟩,
    Subtype.ext (Prod.ext hu hv)⟩

/-- Every induced $\mathrm{FI}$-graph with finitely generated vertices is finitely generated. -/
theorem isFinitelyGenerated_of_isInduced (hind : G.IsInduced)
    (hV : G.vertices.IsFinitelyGenerated) : G.IsFinitelyGenerated :=
  G.isFinitelyGenerated_iff_orderedEdges.mpr
    ⟨hV, (show G.IsFiniteDegree from hV.1).orderedEdges,
     let ⟨d, hd⟩ := hV.2; ⟨d + d, G.isGeneratedInDegreeLE_orderedEdges_of_isInduced hind hd⟩⟩

/-- Every eventually induced $\mathrm{FI}$-graph with finitely generated vertices is finitely
generated (with ordered edges generated in degree $\le \max(N, d + d)$). -/
theorem isFinitelyGenerated_of_isEventuallyInduced (hev : G.IsEventuallyInduced)
    (hV : G.vertices.IsFinitelyGenerated) : G.IsFinitelyGenerated := by
  obtain ⟨N, hN⟩ := hev; obtain ⟨hfin, d, hd⟩ := hV
  refine G.isFinitelyGenerated_iff_orderedEdges.mpr
    ⟨⟨hfin, d, hd⟩, (show G.IsFiniteDegree from hfin).orderedEdges, max N (d + d), ?_⟩
  intro n ⟨⟨u, v⟩, hadj⟩
  by_cases hn : n ≤ max N (d + d)
  · exact ⟨n, hn, .refl (Fin n), ⟨(u, v), hadj⟩,
      Subtype.ext (Prod.ext (G.vertices.map_id n u) (G.vertices.map_id n v))⟩
  · have hNn : N ≤ n := (le_max_left N (d + d)).trans (Nat.le_of_not_ge hn)
    obtain ⟨m, hm, f, ⟨u₀, v₀⟩, heq⟩ := FISet.isGeneratedInDegreeLE_prod hd hd n (u, v)
    obtain ⟨hu, hv⟩ := Prod.mk.inj heq
    obtain ⟨σ, hσ⟩ := FISet.exists_perm_trans_castLEEmb f
    let g : Fin (max m N) ↪ Fin n :=
      (Fin.castLEEmb (max_le (Fin.le_of_embedding f) hNn)).trans σ.toEmbedding
    have hfg : (Fin.castLEEmb (le_max_left m N)).trans g = f := by
      rw [← hσ]; exact Function.Embedding.ext fun _ ↦ rfl
    let u₁ := G.vertices.castLEMap (le_max_left m N) u₀
    let v₁ := G.vertices.castLEMap (le_max_left m N) v₀
    have hu₁ : G.vertices.map g u₁ = u := by
      dsimp only [u₁]; rw [FISet.castLEMap_def, ← G.vertices.map_comp, hfg, hu]
    have hv₁ : G.vertices.map g v₁ = v := by
      dsimp only [v₁]; rw [FISet.castLEMap_def, ← G.vertices.map_comp, hfg, hv]
    exact ⟨max m N, max_le (hm.trans (le_max_right N (d + d))) (le_max_left _ _), g,
      ⟨(u₁, v₁), (hN (le_max_right m N) g u₁ v₁).mp (by rw [hu₁, hv₁]; exact hadj)⟩,
      Subtype.ext (Prod.ext hu₁ hv₁)⟩

lemma isFinitelyGenerated_compl (hind : G.IsInduced) (hinj : G.vertices.IsInjective)
    (hV : G.vertices.IsFinitelyGenerated) : (G.compl hind hinj).IsFinitelyGenerated :=
  (G.compl hind hinj).isFinitelyGenerated_of_isInduced (G.isInduced_compl hind hinj) hV
end Edges

/-! ### Morphisms, Isomorphisms, Tail Isomorphisms, and Shift -/

/-- A morphism of $\mathrm{FI}$-graphs preserving adjacency in every degree. -/
@[ext] structure Hom (G : FIGraph.{u}) (H : FIGraph.{v}) : Type (max u v) where
  /-- Underlying morphism of vertex $\mathrm{FI}$-sets. -/
  toFISetHom : FISet.Hom G.vertices H.vertices
  /-- Degreewise preservation of adjacency. -/
  map_adj : ∀ {n : ℕ} {u v : G.vertices.obj n},
    (G.graph n).Adj u v → (H.graph n).Adj (toFISetHom.toFun n u) (toFISetHom.toFun n v)

namespace Hom
variable {G : FIGraph.{u}} {H : FIGraph.{v}} {K : FIGraph.{w}}
/-- Identity morphism on an $\mathrm{FI}$-graph. -/
def id (G : FIGraph.{u}) : Hom G G := ⟨FISet.Hom.id G.vertices, fun h ↦ h⟩
/-- Composition of $\mathrm{FI}$-graph morphisms. -/
def comp (ψ : Hom H K) (φ : Hom G H) : Hom G K :=
  ⟨ψ.toFISetHom.comp φ.toFISetHom, fun h ↦ ψ.map_adj (φ.map_adj h)⟩
/-- Degree-$n$ graph homomorphism induced by `φ`. -/
def graphHom (φ : Hom G H) (n : ℕ) : G.graph n →g H.graph n := ⟨φ.toFISetHom.toFun n, φ.map_adj⟩
/-- Induced morphism on unordered-edge $\mathrm{FI}$-sets. -/
def edgesHom (φ : Hom G H) : FISet.Hom G.edges H.edges where
  toFun n := (φ.graphHom n).mapEdgeSet
  naturality f e := Subtype.ext <| by
    change Sym2.map (φ.toFISetHom.toFun _) (Sym2.map (G.vertices.map f) e.1) =
      Sym2.map (H.vertices.map f) (Sym2.map (φ.toFISetHom.toFun _) e.1)
    rw [Sym2.map_map, Sym2.map_map]
    exact congrArg (fun g ↦ e.1.map g) (funext fun x ↦ φ.toFISetHom.naturality f x)
@[simp, grind =] lemma id_toFISetHom : (Hom.id G).toFISetHom = FISet.Hom.id G.vertices := rfl
@[simp, grind =] lemma comp_toFISetHom (ψ : Hom H K) (φ : Hom G H) :
    (ψ.comp φ).toFISetHom = ψ.toFISetHom.comp φ.toFISetHom := rfl
@[simp, grind =] lemma graphHom_apply (φ : Hom G H) (n : ℕ) (x : G.vertices.obj n) :
    φ.graphHom n x = φ.toFISetHom.toFun n x := rfl
@[simp] lemma id_comp (φ : Hom G H) : (Hom.id H).comp φ = φ := by ext n x; rfl
@[simp] lemma comp_id (φ : Hom G H) : φ.comp (Hom.id G) = φ := by ext n x; rfl
end Hom

/-- An isomorphism of $\mathrm{FI}$-graphs preserving and reflecting adjacency in every degree. -/
@[ext] structure Iso (G : FIGraph.{u}) (H : FIGraph.{v}) : Type (max u v) where
  /-- Underlying isomorphism of vertex $\mathrm{FI}$-sets. -/
  toFISetIso : FISet.Iso G.vertices H.vertices
  /-- Degreewise preservation and reflection of adjacency. -/
  map_adj_iff : ∀ {n : ℕ} (u v : G.vertices.obj n),
    (H.graph n).Adj (toFISetIso.objEquiv n u) (toFISetIso.objEquiv n v) ↔ (G.graph n).Adj u v

namespace Iso
variable {G : FIGraph.{u}} {H : FIGraph.{v}} {K : FIGraph.{w}}
/-- Identity isomorphism on an $\mathrm{FI}$-graph. -/
def refl (G : FIGraph.{u}) : Iso G G := ⟨FISet.Iso.refl G.vertices, fun _ _ ↦ Iff.rfl⟩
/-- Inverse isomorphism $H \cong G$. -/
def symm (e : Iso G H) : Iso H G where
  toFISetIso := e.toFISetIso.symm
  map_adj_iff {n} u v := by
    have h := e.map_adj_iff ((e.toFISetIso.objEquiv n).symm u) ((e.toFISetIso.objEquiv n).symm v)
    simp only [Equiv.apply_symm_apply] at h; exact h.symm
/-- Composition of $\mathrm{FI}$-graph isomorphisms. -/
def trans (e₁ : Iso G H) (e₂ : Iso H K) : Iso G K :=
  ⟨e₁.toFISetIso.trans e₂.toFISetIso, fun u v ↦ (e₂.map_adj_iff _ _).trans (e₁.map_adj_iff u v)⟩
/-- Underlying morphism of an isomorphism. -/
def toHom (e : Iso G H) : Hom G H := ⟨e.toFISetIso.toHom, fun h ↦ (e.map_adj_iff _ _).mpr h⟩
/-- Degree-$n$ graph isomorphism `G.graph n ≃g H.graph n`. -/
def graphIso (e : Iso G H) (n : ℕ) : G.graph n ≃g H.graph n :=
  ⟨e.toFISetIso.objEquiv n, e.map_adj_iff _ _⟩
/-- Induced isomorphism on unordered-edge $\mathrm{FI}$-sets. -/
def edgesIso (e : Iso G H) : FISet.Iso G.edges H.edges :=
  ⟨fun n ↦ (e.graphIso n).mapEdgeSet, fun f p ↦ e.toHom.edgesHom.naturality f p⟩
@[simp, grind =] lemma refl_toFISetIso : (refl G).toFISetIso = FISet.Iso.refl G.vertices := rfl
@[simp, grind =] lemma symm_toFISetIso (e : Iso G H) : e.symm.toFISetIso = e.toFISetIso.symm := rfl
@[simp, grind =] lemma trans_toFISetIso (e₁ : Iso G H) (e₂ : Iso H K) :
    (e₁.trans e₂).toFISetIso = e₁.toFISetIso.trans e₂.toFISetIso := rfl
@[simp, grind =] lemma graphIso_apply (e : Iso G H) (n : ℕ) (x : G.vertices.obj n) :
    e.graphIso n x = e.toFISetIso.objEquiv n x := rfl
@[simp, grind =] lemma graphIso_symm_apply (e : Iso G H) (n : ℕ) (y : H.vertices.obj n) :
    (e.graphIso n).symm y = (e.toFISetIso.objEquiv n).symm y := rfl
lemma isFiniteDegree_iff (e : Iso G H) : G.IsFiniteDegree ↔ H.IsFiniteDegree :=
  e.toFISetIso.isFiniteDegree_iff
lemma isFinitelyGenerated_iff (e : Iso G H) : G.IsFinitelyGenerated ↔ H.IsFinitelyGenerated :=
  and_congr e.toFISetIso.isFinitelyGenerated_iff e.edgesIso.isFinitelyGenerated_iff
private lemma isInduced_fwd {A : FIGraph.{u}} {B : FIGraph.{v}} (e : Iso A B) (h : A.IsInduced) :
    B.IsInduced := fun f u v ↦ by
  rw [← e.symm.map_adj_iff, symm_toFISetIso, FISet.Iso.symm_objEquiv,
    e.toFISetIso.naturality_symm, e.toFISetIso.naturality_symm, h f]
  exact e.symm.map_adj_iff u v
lemma isInduced_iff (e : Iso G H) : G.IsInduced ↔ H.IsInduced :=
  ⟨isInduced_fwd e, isInduced_fwd e.symm⟩
lemma isEmbeddingInduced_iff (e : Iso G H) : G.IsEmbeddingInduced ↔ H.IsEmbeddingInduced :=
  and_congr e.toFISetIso.isInjective_iff e.isInduced_iff
end Iso

/-- A tail isomorphism between $\mathrm{FI}$-graphs $G$ and $H$ starting at degree $N$. -/
@[ext] structure TailIsoFrom (N : ℕ) (G : FIGraph.{u}) (H : FIGraph.{v}) : Type (max u v) where
  /-- Underlying tail isomorphism of vertex $\mathrm{FI}$-sets. -/
  toFISetTailIso : FISet.TailIsoFrom N G.vertices H.vertices
  /-- Preservation and reflection of adjacency in all degrees $n \ge N$. -/
  map_adj_iff : ∀ {n : ℕ} (hn : N ≤ n) (u v : G.vertices.obj n),
    (H.graph n).Adj (toFISetTailIso.objEquiv hn u) (toFISetTailIso.objEquiv hn v) ↔
      (G.graph n).Adj u v

namespace TailIsoFrom
variable {N : ℕ} {G : FIGraph.{u}} {H : FIGraph.{v}} {K : FIGraph.{w}}
/-- Identity tail isomorphism from degree $N$. -/
def refl (N : ℕ) (G : FIGraph.{u}) : TailIsoFrom N G G :=
  ⟨FISet.TailIsoFrom.refl N G.vertices, fun _ _ _ ↦ Iff.rfl⟩
/-- Inverse tail isomorphism. -/
def symm (e : TailIsoFrom N G H) : TailIsoFrom N H G where
  toFISetTailIso := e.toFISetTailIso.symm
  map_adj_iff hn u v := by
    have h := e.map_adj_iff hn ((e.toFISetTailIso.objEquiv hn).symm u)
      ((e.toFISetTailIso.objEquiv hn).symm v)
    simp only [Equiv.apply_symm_apply] at h; exact h.symm
/-- Composition of tail isomorphisms from the same threshold $N$. -/
def trans (e₁ : TailIsoFrom N G H) (e₂ : TailIsoFrom N H K) : TailIsoFrom N G K :=
  ⟨e₁.toFISetTailIso.trans e₂.toFISetTailIso,
   fun hn u v ↦ (e₂.map_adj_iff hn _ _).trans (e₁.map_adj_iff hn u v)⟩
/-- Restricting a tail isomorphism from threshold $N$ to $N' \ge N$. -/
def mono {N' : ℕ} (e : TailIsoFrom N G H) (h : N ≤ N') : TailIsoFrom N' G H :=
  ⟨e.toFISetTailIso.mono h, fun hn u v ↦ e.map_adj_iff (h.trans hn) u v⟩
/-- Promoting a global isomorphism to a tail isomorphism from degree $N$. -/
def ofIso (N : ℕ) (e : Iso G H) : TailIsoFrom N G H :=
  ⟨FISet.TailIsoFrom.ofIso N e.toFISetIso, fun _ u v ↦ e.map_adj_iff u v⟩
/-- Degree-$n$ graph isomorphism `G.graph n ≃g H.graph n` for $n \ge N$. -/
def graphIso (e : TailIsoFrom N G H) {n : ℕ} (hn : N ≤ n) : G.graph n ≃g H.graph n :=
  ⟨e.toFISetTailIso.objEquiv hn, e.map_adj_iff hn _ _⟩
/-- Induced tail isomorphism on unordered-edge $\mathrm{FI}$-sets. -/
def edgesTailIso (e : TailIsoFrom N G H) : FISet.TailIsoFrom N G.edges H.edges where
  objEquiv hn := (e.graphIso hn).mapEdgeSet
  naturality {_ _} hm f p := Subtype.ext <| by
    change Sym2.map (e.toFISetTailIso.objEquiv _) (Sym2.map (G.vertices.map f) p.1) =
      Sym2.map (H.vertices.map f) (Sym2.map (e.toFISetTailIso.objEquiv hm) p.1)
    rw [Sym2.map_map, Sym2.map_map]
    exact congrArg (fun g ↦ p.1.map g) (funext fun x ↦ e.toFISetTailIso.naturality hm f x)
@[simp, grind =] lemma symm_toFISetTailIso (e : TailIsoFrom N G H) :
    e.symm.toFISetTailIso = e.toFISetTailIso.symm := rfl
@[simp, grind =] lemma graphIso_apply (e : TailIsoFrom N G H) {n : ℕ} (hn : N ≤ n)
    (x : G.vertices.obj n) : e.graphIso hn x = e.toFISetTailIso.objEquiv hn x := rfl
@[simp, grind =] lemma graphIso_symm_apply (e : TailIsoFrom N G H) {n : ℕ} (hn : N ≤ n)
    (y : H.vertices.obj n) : (e.graphIso hn).symm y = (e.toFISetTailIso.objEquiv hn).symm y := rfl
private lemma isEventuallyInduced_fwd {A : FIGraph.{u}} {B : FIGraph.{v}}
    (e : TailIsoFrom N A B) (h : A.IsEventuallyInduced) : B.IsEventuallyInduced := by
  obtain ⟨M, hM⟩ := h; refine ⟨max M N, fun {m n} hm f u v ↦ ?_⟩
  have hNm : N ≤ m := (le_max_right M N).trans hm
  have hNn : N ≤ n := hNm.trans (Fin.le_of_embedding f)
  rw [← e.symm.map_adj_iff hNn, symm_toFISetTailIso, FISet.TailIsoFrom.symm_objEquiv,
    e.toFISetTailIso.naturality_symm hNm f u, e.toFISetTailIso.naturality_symm hNm f v,
    hM ((le_max_left M N).trans hm) f]
  exact e.symm.map_adj_iff hNm u v
lemma isEventuallyInduced_iff (e : TailIsoFrom N G H) :
    G.IsEventuallyInduced ↔ H.IsEventuallyInduced :=
  ⟨isEventuallyInduced_fwd e, isEventuallyInduced_fwd e.symm⟩
lemma isEventuallyEmbeddingInduced_iff (e : TailIsoFrom N G H) :
    G.IsEventuallyEmbeddingInduced ↔ H.IsEventuallyEmbeddingInduced :=
  and_congr e.toFISetTailIso.isEventuallyInjective_iff e.isEventuallyInduced_iff
lemma isFinitelyGenerated_of_lt (e : TailIsoFrom N G H) (hG : G.IsFinitelyGenerated)
    (hfin : ∀ n < N, Finite (H.vertices.obj n)) : H.IsFinitelyGenerated := by
  have hV := e.toFISetTailIso.isFinitelyGenerated_of_lt hG.1 hfin
  exact ⟨hV, e.edgesTailIso.isFinitelyGenerated_of_lt hG.2 fun n _ ↦
    (show H.IsFiniteDegree from hV.1).edges n⟩
end TailIsoFrom

lemma Iso.isEventuallyInduced_iff {G : FIGraph.{u}} {H : FIGraph.{v}} (e : Iso G H) :
    G.IsEventuallyInduced ↔ H.IsEventuallyInduced :=
  (TailIsoFrom.ofIso 0 e).isEventuallyInduced_iff

section Shift
variable (k : ℕ) (G : FIGraph.{u})
/-- The $k$-fold shift functor $\Sigma^k G$: `vertices := G.vertices.shift k`. -/
def shift : FIGraph.{u} :=
  ⟨G.vertices.shift k, fun n ↦ G.graph (n + k), fun f _ _ h ↦ G.map_adj (FISet.shiftEmb k f) h⟩
@[simp, grind =] lemma shift_vertices : (G.shift k).vertices = G.vertices.shift k := rfl
@[simp, grind =] lemma shift_graph (n : ℕ) : (G.shift k).graph n = G.graph (n + k) := rfl
lemma isFiniteDegree_shift {G : FIGraph.{u}} (hG : G.IsFiniteDegree) :
    (G.shift k).IsFiniteDegree := FISet.isFiniteDegree_shift k hG
lemma isInduced_shift {G : FIGraph.{u}} (hG : G.IsInduced) : (G.shift k).IsInduced :=
  fun f u v ↦ hG (FISet.shiftEmb k f) u v
lemma isEventuallyInduced_shift {G : FIGraph.{u}} (hG : G.IsEventuallyInduced) :
    (G.shift k).IsEventuallyInduced :=
  let ⟨N, hN⟩ := hG
  ⟨N, fun hm f u v ↦ hN (hm.trans (Nat.le_add_right _ k)) (FISet.shiftEmb k f) u v⟩
lemma isEmbeddingInduced_shift {G : FIGraph.{u}} (hG : G.IsEmbeddingInduced) :
    (G.shift k).IsEmbeddingInduced := ⟨FISet.isInjective_shift k hG.1, isInduced_shift k hG.2⟩
/-- If `G` is induced on all degrees $\ge k$, then `G.shift k` is globally induced. -/
theorem isInduced_shift_of_eventuallyInduced {G : FIGraph.{u}}
    (h : ∀ {m n : ℕ}, k ≤ m → ∀ (f : Fin m ↪ Fin n) (u v : G.vertices.obj m),
      (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔ (G.graph m).Adj u v) :
    (G.shift k).IsInduced := fun f u v ↦ h (Nat.le_add_left k _) (FISet.shiftEmb k f) u v
/-- Canonical isomorphism `(G.shift k).edges ≅ G.edges.shift k`. -/
def edgesShiftIso : FISet.Iso (G.shift k).edges (G.edges.shift k) :=
  ⟨fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩
lemma isFinitelyGenerated_shift {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    (G.shift k).IsFinitelyGenerated :=
  ⟨FISet.isFinitelyGenerated_shift k hG.1,
   (G.edgesShiftIso k).isFinitelyGenerated_iff.mpr (FISet.isFinitelyGenerated_shift k hG.2)⟩
end Shift

/-! ### Extremal Invariants and Vertex Growth Classes -/

/-- Canonical linear vertex $\mathrm{FI}$-set model: $A$ copies of `fin` plus $C$ singletons. -/
abbrev linearVertexModel (A C : ℕ) : FISet.{0} :=
  FISet.sum (FISet.prod (FISet.const (Fin A)) FISet.fin) (FISet.const (Fin C))

/-- Canonical quadratic vertex $\mathrm{FI}$-set model: $c_1$ copies of `orderedTuple 2`,
$c_2$ copies of `powersetCard 2`, $c_3$ copies of `fin`, and $c_4$ singletons. -/
abbrev quadraticVertexModel (c₁ c₂ c₃ c₄ : ℕ) : FISet.{0} :=
  FISet.sum
    (FISet.sum (FISet.prod (FISet.const (Fin c₁)) (FISet.orderedTuple 2))
      (FISet.prod (FISet.const (Fin c₂)) (FISet.powersetCard 2)))
    (linearVertexModel c₃ c₄)

section InvariantsAndDegrees
variable (G : FIGraph.{u})

/-- Sequence of independence numbers $n \mapsto \alpha(G_n)$ of an $\mathrm{FI}$-graph. -/
noncomputable def indepNumSeq (n : ℕ) : ℕ := (G.graph n).indepNum
lemma indepNumSeq_def (n : ℕ) : G.indepNumSeq n = (G.graph n).indepNum := rfl
/-- Sequence of clique numbers $n \mapsto \omega(G_n)$ of an $\mathrm{FI}$-graph. -/
noncomputable def cliqueNumSeq (n : ℕ) : ℕ := (G.graph n).cliqueNum
lemma cliqueNumSeq_def (n : ℕ) : G.cliqueNumSeq n = (G.graph n).cliqueNum := rfl
@[simp, grind =] lemma indepNumSeq_compl (hind : G.IsInduced) (hinj : G.vertices.IsInjective)
    (n : ℕ) : (G.compl hind hinj).indepNumSeq n = G.cliqueNumSeq n := SimpleGraph.indepNum_compl
@[simp, grind =] lemma cliqueNumSeq_compl (hind : G.IsInduced) (hinj : G.vertices.IsInjective)
    (n : ℕ) : (G.compl hind hinj).cliqueNumSeq n = G.indepNumSeq n := SimpleGraph.cliqueNum_compl
@[simp, grind =] lemma indepNumSeq_shift (k n : ℕ) :
    (G.shift k).indepNumSeq n = G.indepNumSeq (n + k) := rfl
@[simp, grind =] lemma cliqueNumSeq_shift (k n : ℕ) :
    (G.shift k).cliqueNumSeq n = G.cliqueNumSeq (n + k) := rfl
lemma Iso.indepNumSeq_eq {H : FIGraph.{v}} (e : Iso G H) (n : ℕ) :
    G.indepNumSeq n = H.indepNumSeq n := SimpleGraph.indepNum_eq_of_iso (e.graphIso n)
lemma Iso.cliqueNumSeq_eq {H : FIGraph.{v}} (e : Iso G H) (n : ℕ) :
    G.cliqueNumSeq n = H.cliqueNumSeq n := SimpleGraph.cliqueNum_eq_of_iso (e.graphIso n)
lemma TailIsoFrom.indepNumSeq_eq {N : ℕ} {H : FIGraph.{v}} (e : TailIsoFrom N G H) {n : ℕ}
    (hn : N ≤ n) : G.indepNumSeq n = H.indepNumSeq n :=
  SimpleGraph.indepNum_eq_of_iso (e.graphIso hn)
lemma TailIsoFrom.cliqueNumSeq_eq {N : ℕ} {H : FIGraph.{v}} (e : TailIsoFrom N G H) {n : ℕ}
    (hn : N ≤ n) : G.cliqueNumSeq n = H.cliqueNumSeq n :=
  SimpleGraph.cliqueNum_eq_of_iso (e.graphIso hn)

/-- Monotonicity of independence numbers for finite-degree embedding-induced graphs. -/
theorem indepNumSeq_mono (hfin : G.IsFiniteDegree) (hemb : G.IsEmbeddingInduced) {m n : ℕ}
    (hmn : m ≤ n) : G.indepNumSeq m ≤ G.indepNumSeq n := by
  have := hfin n; exact SimpleGraph.indepNum_mono_embedding (G.castLEGraphEmbedding hemb hmn)

/-- Monotonicity of clique numbers for finite-degree vertex-injective $\mathrm{FI}$-graphs. -/
theorem cliqueNumSeq_mono (hfin : G.IsFiniteDegree) (hinj : G.vertices.IsInjective) {m n : ℕ}
    (hmn : m ≤ n) : G.cliqueNumSeq m ≤ G.cliqueNumSeq n := by
  classical
  have := hfin m; have := hfin n
  obtain ⟨s, hs⟩ := (G.graph m).exists_isNClique_cliqueNum
  let fEmb : G.vertices.obj m ↪ G.vertices.obj n :=
    ⟨G.vertices.castLEMap hmn, hinj (Fin.castLEEmb hmn)⟩
  have hcl : (G.graph n).IsClique ((s.map fEmb : Finset _) : Set (G.vertices.obj n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact G.map_adj (Fin.castLEEmb hmn) (hs.isClique hu hv fun huv ↦ hxy (congrArg fEmb huv))
  simpa only [cliqueNumSeq, Finset.card_map, hs.card_eq] using hcl.card_le_cliqueNum

/-- An $\mathrm{FI}$-graph has vertex generation degree $\le d$. -/
def HasVertexDegreeLE (d : ℕ) : Prop :=
  G.vertices.IsFinitelyGenerated ∧ G.vertices.IsGeneratedInDegreeLE d

/-- Eventual rational-polynomial vertex growth of degree $\le d$. -/
def HasVertexPolyDegLE (d : ℕ) : Prop :=
  ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
    ∃ N, ∀ n ≥ N, (Nat.card (G.vertices.obj n) : ℚ) = P.eval (n : ℚ)
lemma HasVertexPolyDegLE.mono {G : FIGraph.{u}} {d d' : ℕ} (h : G.HasVertexPolyDegLE d)
    (hdd' : d ≤ d') : G.HasVertexPolyDegLE d' :=
  let ⟨P, hP, N, hN⟩ := h; ⟨P, hP.trans hdd', N, hN⟩

/-- Eventual rational-polynomial linearity is equivalent to eventual integer linearity. -/
theorem hasVertexPolyDegLE_one_iff_exists_linear_int :
    G.HasVertexPolyDegLE 1 ↔
      ∃ (A B : ℤ) (N : ℕ), ∀ n ≥ N, (Nat.card (G.vertices.obj n) : ℤ) = A * n + B := by
  refine ⟨fun ⟨P, hP, N, hN⟩ ↦ ?_, fun ⟨A, B, N, hN⟩ ↦ ?_⟩
  · have hEval (n : ℕ) : P.eval (n : ℚ) = P.coeff 1 * (n : ℚ) + P.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set A : ℤ := (Nat.card (G.vertices.obj (N + 1)) : ℤ) - (Nat.card (G.vertices.obj N) : ℤ)
    set B : ℤ := (Nat.card (G.vertices.obj N) : ℤ) - A * (N : ℤ)
    have h0 := hN N (le_refl N); have h1 := hN (N + 1) (Nat.le_succ N)
    rw [hEval] at h0 h1; push_cast at h1
    have hA : P.coeff 1 = (A : ℚ) := by push_cast [A]; linarith
    have hB : P.coeff 0 = (B : ℚ) := by rw [hA] at h0; push_cast [B]; linarith
    refine ⟨A, B, N, fun n hn ↦ Int.cast_injective (α := ℚ) ?_⟩
    have hn' := hN n hn; rw [hEval, hA, hB] at hn'; push_cast; exact hn'
  · refine ⟨Polynomial.C (A : ℚ) * Polynomial.X + Polynomial.C (B : ℚ),
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])) (by simp)),
      N, fun n hn ↦ ?_⟩
    have hq := congrArg (Int.cast (R := ℚ)) (hN n hn); push_cast at hq
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using hq

/-- Structural tail characterization of linear vertex $\mathrm{FI}$-sets. -/
def HasLinearVertexTail : Prop :=
  ∃ (A C N : ℕ), Nonempty (FISet.TailIsoFrom N (linearVertexModel A C) G.vertices)
/-- Structural tail characterization of quadratic vertex $\mathrm{FI}$-sets. -/
def HasQuadraticVertexTail : Prop :=
  ∃ (c₁ c₂ c₃ c₄ N : ℕ),
    Nonempty (FISet.TailIsoFrom N (quadraticVertexModel c₁ c₂ c₃ c₄) G.vertices)
/-- A finitely generated $\mathrm{FI}$-graph with eventually linear vertex growth. -/
def IsVertexLinear : Prop := G.IsFinitelyGenerated ∧ G.HasVertexPolyDegLE 1
/-- A finitely generated $\mathrm{FI}$-graph with eventually quadratic vertex growth. -/
def IsVertexQuadratic : Prop := G.IsFinitelyGenerated ∧ G.HasVertexPolyDegLE 2

private lemma finite_const_fin (k n : ℕ) : Finite ((FISet.const (Fin k)).obj n) :=
  (FISet.isFiniteDegree_const_iff (Fin k)).mpr inferInstance n

/-- A linear vertex tail implies eventual vertex polynomial growth of degree $\le 1$. -/
theorem HasLinearVertexTail.hasVertexPolyDegLE {G : FIGraph.{u}} (h : G.HasLinearVertexTail) :
    G.HasVertexPolyDegLE 1 := by
  obtain ⟨A, C, N, ⟨e⟩⟩ := h
  refine G.hasVertexPolyDegLE_one_iff_exists_linear_int.mpr ⟨(A : ℤ), (C : ℤ), N, fun n hn ↦ ?_⟩
  have hcard : Nat.card (G.vertices.obj n) = A * n + C := by
    rw [← e.natCard_eq hn]
    have := FISet.isFiniteDegree_prod (finite_const_fin A) FISet.isFiniteDegree_fin n
    have := finite_const_fin C n
    rw [FISet.natCard_sum, FISet.natCard_prod, FISet.natCard_const, FISet.natCard_fin,
      FISet.natCard_const, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard]; push_cast; rfl

/-- A linear vertex tail is a special case of a quadratic vertex tail ($c_1 = c_2 = 0$). -/
theorem HasLinearVertexTail.hasQuadraticVertexTail {G : FIGraph.{u}} (h : G.HasLinearVertexTail) :
    G.HasQuadraticVertexTail := by
  obtain ⟨A, C, N, ⟨e⟩⟩ := h
  let iso : FISet.Iso (quadraticVertexModel 0 0 A C) (linearVertexModel A C) :=
    ⟨fun _ ↦ ⟨fun | .inl (.inl p) => Fin.elim0 p.1 | .inl (.inr p) => Fin.elim0 p.1 | .inr x => x,
       Sum.inr,
       fun | .inl (.inl p) => Fin.elim0 p.1 | .inl (.inr p) => Fin.elim0 p.1 | .inr _ => rfl,
       fun _ ↦ rfl⟩,
     fun _ x ↦ match x with
       | .inl (.inl p) => Fin.elim0 p.1 | .inl (.inr p) => Fin.elim0 p.1 | .inr _ => rfl⟩
  exact ⟨0, 0, A, C, N, ⟨(FISet.TailIsoFrom.ofIso N iso).trans e⟩⟩

private lemma descFactorial_two_cast_rat (n : ℕ) :
    ((n.descFactorial 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [show (k + 1).descFactorial 2 = k * (k + 1) by simp [Nat.descFactorial_succ]]
    push_cast; ring

private lemma choose_two_cast_rat (n : ℕ) :
    ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h : n.descFactorial 2 = 2 * n.choose 2 := by
    simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose n 2
  have hq : ((n.descFactorial 2 : ℕ) : ℚ) = 2 * ((n.choose 2 : ℕ) : ℚ) := by exact_mod_cast h
  rw [descFactorial_two_cast_rat] at hq; linarith

/-- A quadratic vertex tail implies eventual vertex polynomial growth of degree $\le 2$. -/
theorem HasQuadraticVertexTail.hasVertexPolyDegLE {G : FIGraph.{u}}
    (h : G.HasQuadraticVertexTail) : G.HasVertexPolyDegLE 2 := by
  obtain ⟨c₁, c₂, c₃, c₄, N, ⟨e⟩⟩ := h
  let a : ℚ := (c₁ : ℚ) + (c₂ : ℚ) / 2; let b : ℚ := (c₃ : ℚ) - (c₁ : ℚ) - (c₂ : ℚ) / 2
  let P : Polynomial ℚ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C (c₄ : ℚ)
  refine ⟨P, ?_, N, fun n hn ↦ ?_⟩
  · have hd1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_pow])
    have hd2 : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le hd1 (hd2.trans (by omega)))) (by simp))
  · rw [← e.natCard_eq hn]
    have h1 := FISet.isFiniteDegree_prod (finite_const_fin c₁) (FISet.isFiniteDegree_orderedTuple 2)
    have h2 := FISet.isFiniteDegree_prod (finite_const_fin c₂) (FISet.isFiniteDegree_powersetCard 2)
    have h3 := FISet.isFiniteDegree_prod (finite_const_fin c₃) FISet.isFiniteDegree_fin
    have := h1 n; have := h2 n; have := h3 n; have := finite_const_fin c₄ n
    have := FISet.isFiniteDegree_sum h1 h2 n
    have := FISet.isFiniteDegree_sum h3 (finite_const_fin c₄) n
    rw [FISet.natCard_sum, FISet.natCard_sum, FISet.natCard_sum,
      FISet.natCard_prod, FISet.natCard_prod, FISet.natCard_prod,
      FISet.natCard_orderedTuple, FISet.natCard_powersetCard, FISet.natCard_fin,
      FISet.natCard_const, FISet.natCard_const, FISet.natCard_const, FISet.natCard_const]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      descFactorial_two_cast_rat, choose_two_cast_rat, P, a, b, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

lemma TailIsoFrom.hasVertexPolyDegLE_iff {N : ℕ} {G : FIGraph.{u}} {H : FIGraph.{v}}
    (e : TailIsoFrom N G H) (d : ℕ) : G.HasVertexPolyDegLE d ↔ H.HasVertexPolyDegLE d :=
  ⟨fun ⟨P, hP, M, hM⟩ ↦ ⟨P, hP, max M N, fun n hn ↦ by
      rw [← e.toFISetTailIso.natCard_eq ((le_max_right M N).trans hn)]
      exact hM n ((le_max_left M N).trans hn)⟩,
   fun ⟨P, hP, M, hM⟩ ↦ ⟨P, hP, max M N, fun n hn ↦ by
      rw [e.toFISetTailIso.natCard_eq ((le_max_right M N).trans hn)]
      exact hM n ((le_max_left M N).trans hn)⟩⟩
lemma TailIsoFrom.hasLinearVertexTail_iff {N : ℕ} {G : FIGraph.{u}} {H : FIGraph.{v}}
    (e : TailIsoFrom N G H) : G.HasLinearVertexTail ↔ H.HasLinearVertexTail :=
  ⟨fun ⟨A, C, M, ⟨t⟩⟩ ↦ ⟨A, C, max M N,
      ⟨(t.mono (le_max_left M N)).trans (e.toFISetTailIso.mono (le_max_right M N))⟩⟩,
   fun ⟨A, C, M, ⟨t⟩⟩ ↦ ⟨A, C, max M N,
      ⟨(t.mono (le_max_left M N)).trans (e.symm.toFISetTailIso.mono (le_max_right M N))⟩⟩⟩
lemma TailIsoFrom.hasQuadraticVertexTail_iff {N : ℕ} {G : FIGraph.{u}} {H : FIGraph.{v}}
    (e : TailIsoFrom N G H) : G.HasQuadraticVertexTail ↔ H.HasQuadraticVertexTail :=
  ⟨fun ⟨c₁, c₂, c₃, c₄, M, ⟨t⟩⟩ ↦ ⟨c₁, c₂, c₃, c₄, max M N,
      ⟨(t.mono (le_max_left M N)).trans (e.toFISetTailIso.mono (le_max_right M N))⟩⟩,
   fun ⟨c₁, c₂, c₃, c₄, M, ⟨t⟩⟩ ↦ ⟨c₁, c₂, c₃, c₄, max M N,
      ⟨(t.mono (le_max_left M N)).trans (e.symm.toFISetTailIso.mono (le_max_right M N))⟩⟩⟩
end InvariantsAndDegrees

/-! ### Graph Algebra and Classical $\mathrm{FI}$-Graph Families -/

section Families

/-- The empty $\mathrm{FI}$-graph (`vertices := FISet.empty`, `graph _ := ⊥`). -/
def empty : FIGraph.{u} := ⟨FISet.empty, fun _ ↦ ⊥, fun _ _ _ h ↦ h⟩
@[simp, grind =] lemma empty_vertices : empty.{u}.vertices = FISet.empty := rfl
@[simp, grind =] lemma empty_graph (n : ℕ) : empty.{u}.graph n = ⊥ := rfl
@[simp, grind =] lemma indepNumSeq_empty (n : ℕ) : empty.{u}.indepNumSeq n = 0 := by
  simp [indepNumSeq]
@[simp, grind =] lemma cliqueNumSeq_empty (n : ℕ) : empty.{u}.cliqueNumSeq n = 0 :=
  SimpleGraph.cliqueNum_of_isEmpty (⊥ : SimpleGraph PEmpty)
lemma isInduced_empty : empty.{u}.IsInduced := fun _ u ↦ u.elim
lemma isEmbeddingInduced_empty : empty.{u}.IsEmbeddingInduced :=
  ⟨FISet.isInjective_empty, isInduced_empty⟩
lemma isFinitelyGenerated_empty : empty.{u}.IsFinitelyGenerated :=
  empty.isFinitelyGenerated_of_isInduced isInduced_empty FISet.isFinitelyGenerated_empty

section BotTop
variable (X : FISet.{u})
/-- The edgeless $\mathrm{FI}$-graph on any $\mathrm{FI}$-set $X$. -/
def bot : FIGraph.{u} := ⟨X, fun _ ↦ ⊥, fun _ _ _ h ↦ h⟩
@[simp, grind =] lemma bot_vertices : (bot X).vertices = X := rfl
@[simp, grind =] lemma bot_graph (n : ℕ) : (bot X).graph n = ⊥ := rfl
@[simp, grind =] lemma indepNumSeq_bot (n : ℕ) : (bot X).indepNumSeq n = Nat.card (X.obj n) :=
  SimpleGraph.indepNum_bot (X.obj n)
lemma cliqueNumSeq_bot_of_nonempty (n : ℕ) [Nonempty (X.obj n)] [Finite (X.obj n)] :
    (bot X).cliqueNumSeq n = 1 := SimpleGraph.cliqueNum_bot (X.obj n)
lemma isInduced_bot : (bot X).IsInduced := fun _ _ _ ↦ Iff.rfl
lemma isEmbeddingInduced_bot_iff : (bot X).IsEmbeddingInduced ↔ X.IsInjective :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isInduced_bot X⟩⟩
lemma isFinitelyGenerated_bot_iff : (bot X).IsFinitelyGenerated ↔ X.IsFinitelyGenerated :=
  ⟨fun h ↦ h.1, fun h ↦ (bot X).isFinitelyGenerated_of_isInduced (isInduced_bot X) h⟩

variable (hinj : X.IsInjective)
/-- The complete $\mathrm{FI}$-graph on any injective $\mathrm{FI}$-set $X$. -/
def top : FIGraph.{u} := ⟨X, fun _ ↦ ⊤, fun f _ _ h heq ↦ h (hinj f heq)⟩
@[simp, grind =] lemma top_vertices : (top X hinj).vertices = X := rfl
@[simp, grind =] lemma top_graph (n : ℕ) : (top X hinj).graph n = ⊤ := rfl
@[simp, grind =] lemma cliqueNumSeq_top (n : ℕ) :
    (top X hinj).cliqueNumSeq n = Nat.card (X.obj n) := SimpleGraph.cliqueNum_top (X.obj n)
lemma indepNumSeq_top_of_nonempty (n : ℕ) [Nonempty (X.obj n)] [Finite (X.obj n)] :
    (top X hinj).indepNumSeq n = 1 := SimpleGraph.indepNum_top_of_nonempty (V := X.obj n)
lemma isInduced_top : (top X hinj).IsInduced := fun f _ _ ↦ not_congr (hinj f).eq_iff
lemma isEmbeddingInduced_top : (top X hinj).IsEmbeddingInduced := ⟨hinj, isInduced_top X hinj⟩
lemma isFinitelyGenerated_top_iff : (top X hinj).IsFinitelyGenerated ↔ X.IsFinitelyGenerated :=
  ⟨fun h ↦ h.1, fun h ↦ (top X hinj).isFinitelyGenerated_of_isInduced (isInduced_top X hinj) h⟩
end BotTop

section ConstGraph
variable {V : Type u} (H : SimpleGraph V)
/-- The constant $\mathrm{FI}$-graph at a fixed simple graph $H$. -/
def constGraph : FIGraph.{u} := ⟨FISet.const V, fun _ ↦ H, fun _ _ _ h ↦ h⟩
@[simp, grind =] lemma constGraph_vertices : (constGraph H).vertices = FISet.const V := rfl
@[simp, grind =] lemma constGraph_graph (n : ℕ) : (constGraph H).graph n = H := rfl
@[simp, grind =] lemma indepNumSeq_constGraph (n : ℕ) : (constGraph H).indepNumSeq n = H.indepNum :=
  rfl
@[simp, grind =] lemma cliqueNumSeq_constGraph (n : ℕ) :
    (constGraph H).cliqueNumSeq n = H.cliqueNum := rfl
lemma isEmbeddingInduced_constGraph : (constGraph H).IsEmbeddingInduced :=
  ⟨FISet.isInjective_const V, fun _ _ _ ↦ Iff.rfl⟩
lemma isFinitelyGenerated_constGraph_iff : (constGraph H).IsFinitelyGenerated ↔ Finite V :=
  ⟨fun h ↦ (FISet.isFinitelyGenerated_const_iff V).mp h.1,
   fun h ↦ (constGraph H).isFinitelyGenerated_of_isInduced (fun _ _ _ ↦ Iff.rfl)
     ((FISet.isFinitelyGenerated_const_iff V).mpr h)⟩
end ConstGraph

private def finIsoLinearModel : FISet.Iso (linearVertexModel 1 0) FISet.fin :=
  ⟨fun _ ↦ ⟨fun | .inl (_, i) => i | .inr z => Fin.elim0 z, fun i ↦ .inl ((0 : Fin 1), i),
     fun | .inl (j, _) => congrArg Sum.inl (Prod.ext (@Subsingleton.elim (Fin 1) _ 0 j) rfl)
         | .inr z => Fin.elim0 z,
     fun _ ↦ rfl⟩,
   fun _ x ↦ match x with | .inl _ => rfl | .inr z => Fin.elim0 z⟩

/-- The complete $\mathrm{FI}$-graph $K_\bullet$ (`vertices := FISet.fin`, `graph n := ⊤`). -/
def complete : FIGraph.{0} := top FISet.fin FISet.isInjective_fin
@[simp, grind =] lemma complete_vertices : complete.vertices = FISet.fin := rfl
@[simp, grind =] lemma complete_graph (n : ℕ) : complete.graph n = ⊤ := rfl
/-- Independence number of $K_n$: `0` at $n = 0$ and `1` for $n \ge 1$. -/
theorem indepNumSeq_complete (n : ℕ) : complete.indepNumSeq n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => exact SimpleGraph.indepNum_top_of_isEmpty (V := Fin 0)
  | succ k => exact SimpleGraph.indepNum_top_of_nonempty (V := Fin (k + 1))
@[simp, grind =] lemma cliqueNumSeq_complete (n : ℕ) : complete.cliqueNumSeq n = n := by
  simp [complete]
lemma isEmbeddingInduced_complete : complete.IsEmbeddingInduced :=
  isEmbeddingInduced_top FISet.fin FISet.isInjective_fin
lemma isFinitelyGenerated_complete : complete.IsFinitelyGenerated :=
  (isFinitelyGenerated_top_iff FISet.fin FISet.isInjective_fin).mpr FISet.isFinitelyGenerated_fin
lemma hasLinearVertexTail_complete : complete.HasLinearVertexTail :=
  ⟨1, 0, 0, ⟨FISet.TailIsoFrom.ofIso 0 finIsoLinearModel⟩⟩
lemma isVertexLinear_complete : complete.IsVertexLinear :=
  ⟨isFinitelyGenerated_complete, hasLinearVertexTail_complete.hasVertexPolyDegLE⟩

/-- The edgeless $\mathrm{FI}$-graph $E_\bullet$ (`vertices := FISet.fin`, `graph n := ⊥`). -/
def edgeless : FIGraph.{0} := bot FISet.fin
@[simp, grind =] lemma edgeless_vertices : edgeless.vertices = FISet.fin := rfl
@[simp, grind =] lemma edgeless_graph (n : ℕ) : edgeless.graph n = ⊥ := rfl
@[simp, grind =] lemma indepNumSeq_edgeless (n : ℕ) : edgeless.indepNumSeq n = n := by
  simp [edgeless]
/-- Clique number of $E_n$: `0` at $n = 0$ and `1` for $n \ge 1$. -/
theorem cliqueNumSeq_edgeless (n : ℕ) : edgeless.cliqueNumSeq n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => exact SimpleGraph.cliqueNum_of_isEmpty (⊥ : SimpleGraph (Fin 0))
  | succ k => exact SimpleGraph.cliqueNum_bot (Fin (k + 1))
lemma isEmbeddingInduced_edgeless : edgeless.IsEmbeddingInduced :=
  (isEmbeddingInduced_bot_iff FISet.fin).mpr FISet.isInjective_fin
lemma isFinitelyGenerated_edgeless : edgeless.IsFinitelyGenerated :=
  (isFinitelyGenerated_bot_iff FISet.fin).mpr FISet.isFinitelyGenerated_fin
lemma hasLinearVertexTail_edgeless : edgeless.HasLinearVertexTail := hasLinearVertexTail_complete
lemma isVertexLinear_edgeless : edgeless.IsVertexLinear :=
  ⟨isFinitelyGenerated_edgeless, hasLinearVertexTail_edgeless.hasVertexPolyDegLE⟩

section BinaryOps
variable (G : FIGraph.{u}) (H : FIGraph.{v})

/-- Binary disjoint union $G \sqcup H$ of two $\mathrm{FI}$-graphs. -/
def disjointUnion : FIGraph.{max u v} where
  vertices := G.vertices.sum H.vertices
  graph n := G.graph n ⊕g H.graph n
  map_adj {_ _} f {u v} hadj := by
    cases u <;> cases v
    · exact SimpleGraph.sum_adj_inl.mpr (G.map_adj f (SimpleGraph.sum_adj_inl.mp hadj))
    · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
    · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
    · exact SimpleGraph.sum_adj_inr.mpr (H.map_adj f (SimpleGraph.sum_adj_inr.mp hadj))
@[simp, grind =] lemma disjointUnion_vertices :
    (G.disjointUnion H).vertices = G.vertices.sum H.vertices := rfl
@[simp, grind =] lemma disjointUnion_graph (n : ℕ) :
    (G.disjointUnion H).graph n = (G.graph n ⊕g H.graph n) := rfl

/-- Complete join of two $\mathrm{FI}$-graphs. -/
def join : FIGraph.{max u v} where
  vertices := G.vertices.sum H.vertices
  graph n := (G.graph n).completeJoin (H.graph n)
  map_adj {_ _} f {u v} hadj := by
    cases u <;> cases v
    · exact (SimpleGraph.completeJoin_adj_inl _ _ _ _).mpr
        (G.map_adj f ((SimpleGraph.completeJoin_adj_inl _ _ _ _).mp hadj))
    · exact SimpleGraph.completeJoin_adj_inl_inr _ _ _ _
    · exact SimpleGraph.completeJoin_adj_inr_inl _ _ _ _
    · exact (SimpleGraph.completeJoin_adj_inr _ _ _ _).mpr
        (H.map_adj f ((SimpleGraph.completeJoin_adj_inr _ _ _ _).mp hadj))
@[simp, grind =] lemma join_vertices : (G.join H).vertices = G.vertices.sum H.vertices := rfl
@[simp, grind =] lemma join_graph (n : ℕ) :
    (G.join H).graph n = (G.graph n).completeJoin (H.graph n) := rfl
end BinaryOps

section BinaryOpProps
variable {G : FIGraph.{u}} {H : FIGraph.{v}}

lemma indepNumSeq_disjointUnion (n : ℕ) [Finite (G.vertices.obj n)] [Finite (H.vertices.obj n)] :
    (G.disjointUnion H).indepNumSeq n = G.indepNumSeq n + H.indepNumSeq n :=
  SimpleGraph.indepNum_sum_eq_add (G.graph n) (H.graph n)
lemma cliqueNumSeq_disjointUnion (n : ℕ) [Finite (G.vertices.obj n)] [Finite (H.vertices.obj n)] :
    (G.disjointUnion H).cliqueNumSeq n = max (G.cliqueNumSeq n) (H.cliqueNumSeq n) :=
  SimpleGraph.cliqueNum_sum_eq_max (G.graph n) (H.graph n)
lemma isInduced_disjointUnion (hG : G.IsInduced) (hH : H.IsInduced) :
    (G.disjointUnion H).IsInduced := fun f u v ↦ by cases u <;> cases v <;> simp [hG f, hH f]
lemma isEmbeddingInduced_disjointUnion (hG : G.IsEmbeddingInduced) (hH : H.IsEmbeddingInduced) :
    (G.disjointUnion H).IsEmbeddingInduced :=
  ⟨FISet.isInjective_sum hG.1 hH.1, isInduced_disjointUnion hG.2 hH.2⟩
lemma isFinitelyGenerated_disjointUnion (hG : G.IsFinitelyGenerated) (hH : H.IsFinitelyGenerated) :
    (G.disjointUnion H).IsFinitelyGenerated := by
  refine (G.disjointUnion H).isFinitelyGenerated_iff_orderedEdges.mpr
    ⟨FISet.isFinitelyGenerated_sum hG.1 hH.1,
     (show (G.disjointUnion H).IsFiniteDegree from FISet.isFiniteDegree_sum hG.1.1 hH.1.1)
       |>.orderedEdges, ?_⟩
  obtain ⟨d₁, hd₁⟩ := (G.isFinitelyGenerated_iff_orderedEdges.mp hG).2.2
  obtain ⟨d₂, hd₂⟩ := (H.isFinitelyGenerated_iff_orderedEdges.mp hH).2.2
  refine ⟨max d₁ d₂, fun n ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
  have hadj' : (G.graph n ⊕g H.graph n).Adj u v := hadj
  rcases u with u | u <;> rcases v with v | v
  · obtain ⟨m, hm, f, ⟨⟨u₀, v₀⟩, h₀⟩, heq⟩ := hd₁ n ⟨(u, v), SimpleGraph.sum_adj_inl.mp hadj'⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj (congrArg Subtype.val heq)
    have h₁ : ((G.disjointUnion H).graph m).Adj (.inl u₀) (.inl v₀) :=
      SimpleGraph.sum_adj_inl.mpr h₀
    exact ⟨m, hm.trans (le_max_left _ _), f, ⟨(.inl u₀, .inl v₀), h₁⟩,
      Subtype.ext (Prod.ext (congrArg Sum.inl hu) (congrArg Sum.inl hv))⟩
  · exact (SimpleGraph.not_adj_sum_inl_inr u v hadj').elim
  · exact (SimpleGraph.not_adj_sum_inl_inr v u hadj'.symm).elim
  · obtain ⟨m, hm, f, ⟨⟨u₀, v₀⟩, h₀⟩, heq⟩ := hd₂ n ⟨(u, v), SimpleGraph.sum_adj_inr.mp hadj'⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj (congrArg Subtype.val heq)
    have h₁ : ((G.disjointUnion H).graph m).Adj (.inr u₀) (.inr v₀) :=
      SimpleGraph.sum_adj_inr.mpr h₀
    exact ⟨m, hm.trans (le_max_right _ _), f, ⟨(.inr u₀, .inr v₀), h₁⟩,
      Subtype.ext (Prod.ext (congrArg Sum.inr hu) (congrArg Sum.inr hv))⟩

@[simp] lemma indepNumSeq_join (n : ℕ) [Finite (G.vertices.obj n)] [Finite (H.vertices.obj n)] :
    (G.join H).indepNumSeq n = max (G.indepNumSeq n) (H.indepNumSeq n) :=
  SimpleGraph.indepNum_completeJoin (G.graph n) (H.graph n)
@[simp] lemma cliqueNumSeq_join (n : ℕ) [Finite (G.vertices.obj n)] [Finite (H.vertices.obj n)] :
    (G.join H).cliqueNumSeq n = G.cliqueNumSeq n + H.cliqueNumSeq n :=
  SimpleGraph.cliqueNum_completeJoin (G.graph n) (H.graph n)
lemma isInduced_join (hG : G.IsInduced) (hH : H.IsInduced) : (G.join H).IsInduced := fun f u v ↦ by
  cases u <;> cases v
  · exact hG f _ _
  · exact iff_of_true trivial trivial
  · exact iff_of_true trivial trivial
  · exact hH f _ _
lemma isEmbeddingInduced_join (hG : G.IsEmbeddingInduced) (hH : H.IsEmbeddingInduced) :
    (G.join H).IsEmbeddingInduced := ⟨FISet.isInjective_sum hG.1 hH.1, isInduced_join hG.2 hH.2⟩
lemma isFinitelyGenerated_join (hG : G.IsFinitelyGenerated) (hH : H.IsFinitelyGenerated) :
    (G.join H).IsFinitelyGenerated := by
  refine (G.join H).isFinitelyGenerated_iff_orderedEdges.mpr
    ⟨FISet.isFinitelyGenerated_sum hG.1 hH.1,
     (show (G.join H).IsFiniteDegree from FISet.isFiniteDegree_sum hG.1.1 hH.1.1).orderedEdges, ?_⟩
  obtain ⟨dv₁, hdv₁⟩ := hG.1.2; obtain ⟨dv₂, hdv₂⟩ := hH.1.2
  obtain ⟨de₁, hde₁⟩ := (G.isFinitelyGenerated_iff_orderedEdges.mp hG).2.2
  obtain ⟨de₂, hde₂⟩ := (H.isFinitelyGenerated_iff_orderedEdges.mp hH).2.2
  refine ⟨max (max de₁ de₂) (dv₁ + dv₂), fun n ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
  have hadj' : ((G.graph n).completeJoin (H.graph n)).Adj u v := hadj
  rcases u with u | u <;> rcases v with v | v
  · obtain ⟨m, hm, f, ⟨⟨u₀, v₀⟩, h₀⟩, heq⟩ :=
      hde₁ n ⟨(u, v), (SimpleGraph.completeJoin_adj_inl _ _ _ _).mp hadj'⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj (congrArg Subtype.val heq)
    have h₁ : ((G.join H).graph m).Adj (.inl u₀) (.inl v₀) :=
      (SimpleGraph.completeJoin_adj_inl (G.graph m) (H.graph m) u₀ v₀).mpr h₀
    exact ⟨m, hm.trans ((le_max_left _ _).trans (le_max_left _ _)), f, ⟨(.inl u₀, .inl v₀), h₁⟩,
      Subtype.ext (Prod.ext (congrArg Sum.inl hu) (congrArg Sum.inl hv))⟩
  · obtain ⟨m, hm, f, ⟨u₀, v₀⟩, heq⟩ := FISet.isGeneratedInDegreeLE_prod hdv₁ hdv₂ n (u, v)
    obtain ⟨hu, hv⟩ := Prod.mk.inj heq
    exact ⟨m, hm.trans (le_max_right _ _), f, ⟨(.inl u₀, .inr v₀), trivial⟩,
      Subtype.ext (Prod.ext (congrArg Sum.inl hu) (congrArg Sum.inr hv))⟩
  · obtain ⟨m, hm, f, ⟨u₀, v₀⟩, heq⟩ := FISet.isGeneratedInDegreeLE_prod hdv₂ hdv₁ n (u, v)
    obtain ⟨hu, hv⟩ := Prod.mk.inj heq
    exact ⟨m, (by rw [add_comm] at hm; exact hm.trans (le_max_right _ _)), f,
      ⟨(.inr u₀, .inl v₀), trivial⟩,
      Subtype.ext (Prod.ext (congrArg Sum.inr hu) (congrArg Sum.inl hv))⟩
  · obtain ⟨m, hm, f, ⟨⟨u₀, v₀⟩, h₀⟩, heq⟩ :=
      hde₂ n ⟨(u, v), (SimpleGraph.completeJoin_adj_inr _ _ _ _).mp hadj'⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj (congrArg Subtype.val heq)
    have h₁ : ((G.join H).graph m).Adj (.inr u₀) (.inr v₀) :=
      (SimpleGraph.completeJoin_adj_inr (G.graph m) (H.graph m) u₀ v₀).mpr h₀
    exact ⟨m, hm.trans ((le_max_right _ _).trans (le_max_left _ _)), f, ⟨(.inr u₀, .inr v₀), h₁⟩,
      Subtype.ext (Prod.ext (congrArg Sum.inr hu) (congrArg Sum.inr hv))⟩
end BinaryOpProps

section SigmaFamily
variable {ι : Type u}
/-- Indexed disjoint union $\bigsqcup_{i \in \iota} G_i$ of a family of $\mathrm{FI}$-graphs. -/
def sigma (G : ι → FIGraph.{v}) : FIGraph.{max u v} where
  vertices := FISet.sigma (fun i ↦ (G i).vertices)
  graph n := SimpleGraph.disjointUnion (fun i ↦ (G i).graph n)
  map_adj {_ _} f {u v} hadj := by
    rcases u with ⟨i, u⟩; rcases v with ⟨j, v⟩
    obtain ⟨h, hadj'⟩ := (SimpleGraph.disjointUnion_adj _ _ _).mp hadj
    dsimp only at h hadj'; subst h
    exact (SimpleGraph.disjointUnion_adj_mk_mk _ i _ _).mpr ((G i).map_adj f hadj')
@[simp, grind =] lemma sigma_vertices (G : ι → FIGraph.{v}) :
    (sigma G).vertices = FISet.sigma (fun i ↦ (G i).vertices) := rfl
@[simp, grind =] lemma sigma_graph (G : ι → FIGraph.{v}) (n : ℕ) :
    (sigma G).graph n = SimpleGraph.disjointUnion (fun i ↦ (G i).graph n) := rfl
lemma indepNumSeq_sigma [Fintype ι] (G : ι → FIGraph.{v}) (n : ℕ)
    [∀ i, Finite ((G i).vertices.obj n)] :
    (sigma G).indepNumSeq n = ∑ i : ι, (G i).indepNumSeq n :=
  SimpleGraph.indepNum_disjointUnion (fun i ↦ (G i).graph n)
lemma isInduced_sigma {G : ι → FIGraph.{v}} (hG : ∀ i, (G i).IsInduced) : (sigma G).IsInduced :=
  fun f ⟨i, u⟩ ⟨j, v⟩ ↦ by
    by_cases hij : i = j
    · subst hij
      simpa only [sigma_graph, sigma_vertices, FISet.sigma_map,
        SimpleGraph.disjointUnion_adj_mk_mk] using hG i f u v
    · exact ⟨fun h ↦ (SimpleGraph.not_disjointUnion_adj_of_ne (fun k ↦ (G k).graph _) hij h).elim,
        fun h ↦ (SimpleGraph.not_disjointUnion_adj_of_ne (fun k ↦ (G k).graph _) hij h).elim⟩
lemma isEmbeddingInduced_sigma {G : ι → FIGraph.{v}} (hG : ∀ i, (G i).IsEmbeddingInduced) :
    (sigma G).IsEmbeddingInduced :=
  ⟨FISet.isInjective_sigma fun i ↦ (hG i).1, isInduced_sigma fun i ↦ (hG i).2⟩
lemma isFinitelyGenerated_sigma [Finite ι] {G : ι → FIGraph.{v}}
    (hG : ∀ i, (G i).IsFinitelyGenerated) : (sigma G).IsFinitelyGenerated := by
  classical
  refine (sigma G).isFinitelyGenerated_iff_orderedEdges.mpr
    ⟨FISet.isFinitelyGenerated_sigma fun i ↦ (hG i).1,
     (show (sigma G).IsFiniteDegree from FISet.isFiniteDegree_sigma fun i ↦ (hG i).1.1)
       |>.orderedEdges, ?_⟩
  choose d hd using fun i ↦ ((G i).isFinitelyGenerated_iff_orderedEdges.mp (hG i)).2.2
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  refine ⟨D, fun n ⟨⟨⟨i, u⟩, ⟨j, v⟩⟩, hadj⟩ ↦ ?_⟩
  have hadj0 : (SimpleGraph.disjointUnion (fun k ↦ (G k).graph n)).Adj ⟨i, u⟩ ⟨j, v⟩ := hadj
  obtain ⟨hij, hadj'⟩ := (SimpleGraph.disjointUnion_adj _ _ _).mp hadj0
  dsimp only at hij hadj'; subst hij
  obtain ⟨m, hm, f, ⟨⟨u₀, v₀⟩, h₀⟩, heq⟩ := hd i n ⟨(u, v), hadj'⟩
  obtain ⟨hu, hv⟩ := Prod.mk.inj (congrArg Subtype.val heq)
  have h₁ : ((sigma G).graph m).Adj ⟨i, u₀⟩ ⟨i, v₀⟩ :=
    (SimpleGraph.disjointUnion_adj_mk_mk (fun k ↦ (G k).graph m) i u₀ v₀).mpr h₀
  exact ⟨m, hm.trans (hD ⟨i, rfl⟩), f, ⟨(⟨i, u₀⟩, ⟨i, v₀⟩), h₁⟩,
    Subtype.ext (Prod.ext (Sigma.ext rfl (heq_of_eq hu)) (Sigma.ext rfl (heq_of_eq hv)))⟩
end SigmaFamily

/-- Disjoint union of $k$ copies of an $\mathrm{FI}$-graph $G$. -/
def replicate (k : ℕ) (G : FIGraph.{u}) : FIGraph.{u} := sigma (fun _ : Fin k ↦ G)
@[simp, grind =] lemma replicate_vertices (k : ℕ) (G : FIGraph.{u}) :
    (replicate k G).vertices = FISet.sigma (fun _ : Fin k ↦ G.vertices) := rfl
@[simp, grind =] lemma replicate_graph (k : ℕ) (G : FIGraph.{u}) (n : ℕ) :
    (replicate k G).graph n = SimpleGraph.disjointUnion (fun _ : Fin k ↦ G.graph n) := rfl
/-- The independence number of `replicate k G` is `k * G.indepNumSeq n`. -/
theorem indepNumSeq_replicate (k : ℕ) (G : FIGraph.{u}) (n : ℕ) [Finite (G.vertices.obj n)] :
    (replicate k G).indepNumSeq n = k * G.indepNumSeq n := by
  rw [replicate, indepNumSeq_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul]
lemma isEmbeddingInduced_replicate (k : ℕ) {G : FIGraph.{u}} (hG : G.IsEmbeddingInduced) :
    (replicate k G).IsEmbeddingInduced := isEmbeddingInduced_sigma fun _ ↦ hG
lemma isFinitelyGenerated_replicate (k : ℕ) {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    (replicate k G).IsFinitelyGenerated := isFinitelyGenerated_sigma fun _ ↦ hG

/-- Complete bipartite $\mathrm{FI}$-graph $K_{n, n} = E_n * E_n$. -/
def completeBipartiteFin : FIGraph.{0} := edgeless.join edgeless
@[simp, grind =] lemma indepNumSeq_completeBipartiteFin (n : ℕ) :
    completeBipartiteFin.indepNumSeq n = n := by
  have : Finite (edgeless.vertices.obj n) := FISet.isFiniteDegree_fin n
  change (edgeless.join edgeless).indepNumSeq n = n
  rw [indepNumSeq_join, indepNumSeq_edgeless, max_self]
lemma isEmbeddingInduced_completeBipartiteFin : completeBipartiteFin.IsEmbeddingInduced :=
  isEmbeddingInduced_join isEmbeddingInduced_edgeless isEmbeddingInduced_edgeless
lemma isFinitelyGenerated_completeBipartiteFin : completeBipartiteFin.IsFinitelyGenerated :=
  isFinitelyGenerated_join isFinitelyGenerated_edgeless isFinitelyGenerated_edgeless
lemma hasLinearVertexTail_completeBipartiteFin : completeBipartiteFin.HasLinearVertexTail :=
  ⟨2, 0, 0, ⟨FISet.TailIsoFrom.ofIso 0
    ⟨fun _ ↦ ⟨fun | .inl ((j : Fin 2), i) => if j = 0 then .inl i else .inr i
                  | .inr z => Fin.elim0 z,
       fun | .inl i => .inl ((0 : Fin 2), i) | .inr i => .inl ((1 : Fin 2), i),
       fun | .inl ((j : Fin 2), _) => by fin_cases j <;> rfl | .inr z => Fin.elim0 z,
       fun | .inl _ => rfl | .inr _ => rfl⟩,
     fun _ x ↦ match x with
       | .inl ((j : Fin 2), _) => by fin_cases j <;> rfl | .inr z => Fin.elim0 z⟩⟩⟩
lemma isVertexLinear_completeBipartiteFin : completeBipartiteFin.IsVertexLinear :=
  ⟨isFinitelyGenerated_completeBipartiteFin,
   hasLinearVertexTail_completeBipartiteFin.hasVertexPolyDegLE⟩

/-- Complete bipartite $\mathrm{FI}$-graph $K_{n, a} = E_n * \overline{K}_a$ for fixed $a$. -/
def completeBipartiteConst (a : ℕ) : FIGraph.{0} := edgeless.join (bot (FISet.const (Fin a)))
@[simp, grind =] lemma indepNumSeq_completeBipartiteConst (a n : ℕ) :
    (completeBipartiteConst a).indepNumSeq n = max n a := by
  have : Finite (edgeless.vertices.obj n) := FISet.isFiniteDegree_fin n
  have : Finite ((bot (FISet.const (Fin a))).vertices.obj n) := finite_const_fin a n
  change (edgeless.join (bot (FISet.const (Fin a)))).indepNumSeq n = max n a
  rw [indepNumSeq_join, indepNumSeq_edgeless, indepNumSeq_bot, FISet.natCard_const,
    Nat.card_eq_fintype_card, Fintype.card_fin]
lemma isEmbeddingInduced_completeBipartiteConst (a : ℕ) :
    (completeBipartiteConst a).IsEmbeddingInduced :=
  isEmbeddingInduced_join isEmbeddingInduced_edgeless
    ((isEmbeddingInduced_bot_iff _).mpr (FISet.isInjective_const (Fin a)))
lemma isFinitelyGenerated_completeBipartiteConst (a : ℕ) :
    (completeBipartiteConst a).IsFinitelyGenerated :=
  isFinitelyGenerated_join isFinitelyGenerated_edgeless
    ((isFinitelyGenerated_bot_iff _).mpr
      ((FISet.isFinitelyGenerated_const_iff (Fin a)).mpr inferInstance))
lemma hasLinearVertexTail_completeBipartiteConst (a : ℕ) :
    (completeBipartiteConst a).HasLinearVertexTail :=
  ⟨1, a, 0, ⟨FISet.TailIsoFrom.ofIso 0
    ⟨fun _ ↦ ⟨fun | .inl (_, i) => .inl i | .inr j => .inr j,
       fun | .inl i => .inl ((0 : Fin 1), i) | .inr j => .inr j,
       fun | .inl (j, _) => congrArg Sum.inl (Prod.ext (@Subsingleton.elim (Fin 1) _ 0 j) rfl)
           | .inr _ => rfl,
       fun | .inl _ => rfl | .inr _ => rfl⟩,
     fun _ x ↦ match x with | .inl _ => rfl | .inr _ => rfl⟩⟩⟩
lemma isVertexLinear_completeBipartiteConst (a : ℕ) : (completeBipartiteConst a).IsVertexLinear :=
  ⟨isFinitelyGenerated_completeBipartiteConst a,
   (hasLinearVertexTail_completeBipartiteConst a).hasVertexPolyDegLE⟩

private def powersetCardTwoIsoQuadModel :
    FISet.Iso (quadraticVertexModel 0 1 0 0) (FISet.powersetCard 2) :=
  ⟨fun _ ↦ ⟨fun | .inl (.inl p) => Fin.elim0 p.1 | .inl (.inr (_, s)) => s
                | .inr (.inl p) => Fin.elim0 p.1 | .inr (.inr z) => Fin.elim0 z,
     fun s ↦ .inl (.inr ((0 : Fin 1), s)),
     fun | .inl (.inl p) => Fin.elim0 p.1
         | .inl (.inr (j, _)) => congrArg (Sum.inl ∘ Sum.inr)
             (Prod.ext (@Subsingleton.elim (Fin 1) _ 0 j) rfl)
         | .inr (.inl p) => Fin.elim0 p.1 | .inr (.inr z) => Fin.elim0 z,
     fun _ ↦ rfl⟩,
   fun _ x ↦ match x with
     | .inl (.inl p) => Fin.elim0 p.1 | .inl (.inr _) => rfl
     | .inr (.inl p) => Fin.elim0 p.1 | .inr (.inr z) => Fin.elim0 z⟩

/-- The Kneser $\mathrm{FI}$-graph $KG_{\bullet, r}$ on $r$-element subsets of $\mathrm{Fin}\,n$. -/
def kneser (r : ℕ) : FIGraph.{0} :=
  ⟨FISet.powersetCard r, fun n ↦ SimpleGraph.kneserGraph (Fin n) r,
   fun f _ _ h ↦ (SimpleGraph.kneserGraphMap f r).map_rel_iff'.mpr h⟩
@[simp, grind =] lemma kneser_vertices (r : ℕ) : (kneser r).vertices = FISet.powersetCard r := rfl
@[simp, grind =] lemma kneser_graph (r n : ℕ) :
    (kneser r).graph n = SimpleGraph.kneserGraph (Fin n) r := rfl
lemma isInduced_kneser (r : ℕ) : (kneser r).IsInduced :=
  fun f _ _ ↦ (SimpleGraph.kneserGraphMap f r).map_rel_iff'
lemma isEmbeddingInduced_kneser (r : ℕ) : (kneser r).IsEmbeddingInduced :=
  ⟨FISet.isInjective_powersetCard r, isInduced_kneser r⟩
lemma isFinitelyGenerated_kneser (r : ℕ) : (kneser r).IsFinitelyGenerated :=
  (kneser r).isFinitelyGenerated_of_isInduced (isInduced_kneser r)
    (FISet.isFinitelyGenerated_powersetCard r)
/-- Independence number of $KG_{n, 0}$ is $1$ for all $n$. -/
@[simp, grind =] theorem indepNumSeq_kneser_zero (n : ℕ) : (kneser 0).indepNumSeq n = 1 :=
  SimpleGraph.indepNum_kneserGraph_zero (Fin n)
/-- When $n < 2r$, $\alpha(KG_{n, r}) = \binom{n}{r}$. -/
theorem indepNumSeq_kneser_of_lt_two_mul {r n : ℕ} (h : n < 2 * r) :
    (kneser r).indepNumSeq n = n.choose r := by
  simpa [indepNumSeq_def] using
    SimpleGraph.indepNum_kneserGraph_of_lt_two_mul (V := Fin n) (r := r) (by simpa)
/-- **Erdős–Ko–Rado**: for $1 \le r$ and $2r \le n$, $\alpha(KG_{n, r}) = \binom{n - 1}{r - 1}$. -/
theorem indepNumSeq_kneser {r n : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    (kneser r).indepNumSeq n = (n - 1).choose (r - 1) := by
  simpa [indepNumSeq_def] using
    SimpleGraph.indepNum_kneserGraph (V := Fin n) (r := r) hr (by simpa)
/-- Exact clique number of $KG_{n, r}$: for $1 \le r$,
$\omega(KG_{n, r}) = \lfloor n / r \rfloor$. -/
theorem cliqueNumSeq_kneser {r n : ℕ} (hr : 1 ≤ r) : (kneser r).cliqueNumSeq n = n / r := by
  simpa [cliqueNumSeq_def] using SimpleGraph.cliqueNum_kneserGraph (V := Fin n) (r := r) hr
lemma hasQuadraticVertexTail_kneser_two : (kneser 2).HasQuadraticVertexTail :=
  ⟨0, 1, 0, 0, 0, ⟨FISet.TailIsoFrom.ofIso 0 powersetCardTwoIsoQuadModel⟩⟩
lemma isVertexQuadratic_kneser_two : (kneser 2).IsVertexQuadratic :=
  ⟨isFinitelyGenerated_kneser 2, hasQuadraticVertexTail_kneser_two.hasVertexPolyDegLE⟩

/-- The Johnson $\mathrm{FI}$-graph $J_{\bullet, r}$ on $r$-element subsets of $\mathrm{Fin}\,n$. -/
def johnson (r : ℕ) : FIGraph.{0} :=
  ⟨FISet.powersetCard r, fun n ↦ SimpleGraph.johnsonGraph (Fin n) r,
   fun f _ _ h ↦ (SimpleGraph.johnsonGraphMap f r).map_rel_iff'.mpr h⟩
@[simp, grind =] lemma johnson_vertices (r : ℕ) : (johnson r).vertices = FISet.powersetCard r := rfl
@[simp, grind =] lemma johnson_graph (r n : ℕ) :
    (johnson r).graph n = SimpleGraph.johnsonGraph (Fin n) r := rfl
lemma isInduced_johnson (r : ℕ) : (johnson r).IsInduced :=
  fun f _ _ ↦ (SimpleGraph.johnsonGraphMap f r).map_rel_iff'
lemma isEmbeddingInduced_johnson (r : ℕ) : (johnson r).IsEmbeddingInduced :=
  ⟨FISet.isInjective_powersetCard r, isInduced_johnson r⟩
lemma isFinitelyGenerated_johnson (r : ℕ) : (johnson r).IsFinitelyGenerated :=
  (johnson r).isFinitelyGenerated_of_isInduced (isInduced_johnson r)
    (FISet.isFinitelyGenerated_powersetCard r)
/-- Complementation duality: `(kneser 2).compl = johnson 2`. -/
theorem compl_kneser_two :
    (kneser 2).compl (isInduced_kneser 2) (FISet.isInjective_powersetCard 2) = johnson 2 :=
  eq_of_graph_eq fun n ↦ SimpleGraph.compl_kneserGraph_two (Fin n)
/-- Exact independence number of $J_{n, 2}$: $\alpha(J_{n, 2}) = \lfloor n / 2 \rfloor$. -/
@[simp, grind =] theorem indepNumSeq_johnson_two (n : ℕ) : (johnson 2).indepNumSeq n = n / 2 := by
  simpa [indepNumSeq_def] using SimpleGraph.indepNum_johnsonGraph_two (V := Fin n)
/-- Exact clique number of $J_{n, 2}$ for $n \ge 4$: $\omega(J_{n, 2}) = n - 1$. -/
theorem cliqueNumSeq_johnson_two {n : ℕ} (h4 : 4 ≤ n) : (johnson 2).cliqueNumSeq n = n - 1 := by
  simpa [cliqueNumSeq_def] using SimpleGraph.cliqueNum_johnsonGraph_two (V := Fin n) (by simpa)
lemma hasQuadraticVertexTail_johnson_two : (johnson 2).HasQuadraticVertexTail :=
  hasQuadraticVertexTail_kneser_two
lemma isVertexQuadratic_johnson_two : (johnson 2).IsVertexQuadratic :=
  ⟨isFinitelyGenerated_johnson 2, hasQuadraticVertexTail_johnson_two.hasVertexPolyDegLE⟩

section Wedge
variable {V : Type u} (H : SimpleGraph V) (v₀ : V)

/-- The $n$-fold wedge $\bigvee_{i = 1}^n (H, v_0)$ glued at the basepoint $v_0$. -/
def wedge : FIGraph.{u} where
  vertices :=
    FISet.sum (FISet.prod (FISet.const {x : V // x ≠ v₀}) FISet.fin) (FISet.const PUnit.{u + 1})
  graph _ :=
    { Adj
        | .inl (x, i), .inl (y, j) => i = j ∧ H.Adj x.1 y.1
        | .inl (x, _), .inr _ => H.Adj x.1 v₀
        | .inr _, .inl (y, _) => H.Adj v₀ y.1
        | .inr _, .inr _ => False
      symm.symm
        | .inl _, .inl _ => fun ⟨hij, h⟩ ↦ ⟨hij.symm, H.adj_symm h⟩
        | .inl _, .inr _ => fun h ↦ H.adj_symm h
        | .inr _, .inl _ => fun h ↦ H.adj_symm h
        | .inr _, .inr _ => fun h ↦ h
      loopless := ⟨fun | .inl _ => fun h ↦ H.loopless.irrefl _ h.2 | .inr _ => fun h ↦ h⟩ }
  map_adj {_ _} f {u v} hadj := by
    rcases u with ⟨x, i⟩ | ⟨⟩ <;> rcases v with ⟨y, j⟩ | ⟨⟩
    · exact ⟨congrArg f hadj.1, hadj.2⟩
    · exact hadj
    · exact hadj
    · exact hadj
@[simp, grind =] lemma wedge_vertices : (wedge H v₀).vertices =
    FISet.sum (FISet.prod (FISet.const {x : V // x ≠ v₀}) FISet.fin)
      (FISet.const PUnit.{u + 1}) := rfl
@[simp, grind =] lemma wedge_adj_inl_inl (n : ℕ) (x y : {x : V // x ≠ v₀}) (i j : Fin n) :
    ((wedge H v₀).graph n).Adj (.inl (x, i)) (.inl (y, j)) ↔ i = j ∧ H.Adj x.1 y.1 := Iff.rfl
@[simp, grind =] lemma wedge_adj_inl_inr (n : ℕ) (x : {x : V // x ≠ v₀}) (i : Fin n)
    (p : PUnit.{u + 1}) : ((wedge H v₀).graph n).Adj (.inl (x, i)) (.inr p) ↔ H.Adj x.1 v₀ :=
  Iff.rfl
@[simp, grind =] lemma wedge_adj_inr_inl (n : ℕ) (p : PUnit.{u + 1}) (y : {x : V // x ≠ v₀})
    (j : Fin n) : ((wedge H v₀).graph n).Adj (.inr p) (.inl (y, j)) ↔ H.Adj v₀ y.1 := Iff.rfl
@[simp] lemma wedge_adj_inr_inr (n : ℕ) (p q : PUnit.{u + 1}) :
    ¬ ((wedge H v₀).graph n).Adj (.inr p) (.inr q) := fun h ↦ h
lemma isInduced_wedge : (wedge H v₀).IsInduced := fun f u v ↦ by
  rcases u with ⟨_, _⟩ | ⟨⟩ <;> rcases v with ⟨_, _⟩ | ⟨⟩
  · exact and_congr_left' f.injective.eq_iff
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
lemma isEmbeddingInduced_wedge : (wedge H v₀).IsEmbeddingInduced :=
  ⟨FISet.isInjective_sum
      (FISet.isInjective_prod (FISet.isInjective_const _) FISet.isInjective_fin)
      (FISet.isInjective_const _), isInduced_wedge H v₀⟩
lemma isFinitelyGenerated_wedge [Finite V] : (wedge H v₀).IsFinitelyGenerated :=
  (wedge H v₀).isFinitelyGenerated_of_isInduced (isInduced_wedge H v₀)
    (FISet.isFinitelyGenerated_sum
      (FISet.isFinitelyGenerated_prod
        ((FISet.isFinitelyGenerated_const_iff _).mpr Subtype.finite) FISet.isFinitelyGenerated_fin)
      ((FISet.isFinitelyGenerated_const_iff _).mpr inferInstance))
/-- Vertex count of the $n$-fold wedge: $|V(\bigvee_{i=1}^n H)| = (|V(H)| - 1) \cdot n + 1$. -/
theorem natCard_wedge [Finite V] (n : ℕ) :
    Nat.card ((wedge H v₀).vertices.obj n) = (Nat.card V - 1) * n + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub : Nat.card {x : V // x ≠ v₀} = Nat.card V - 1 := by
    have he : Option {x : V // x ≠ v₀} ≃ V :=
      ⟨fun | none => v₀ | some x => x.1, fun x ↦ if hx : x = v₀ then none else some ⟨x, hx⟩,
       fun | none => by simp | some ⟨x, hx⟩ => by simp [hx],
       fun x ↦ by dsimp only; split_ifs with h <;> simp [h]⟩
    have hcard := Nat.card_congr he
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hcard; omega
  have : Finite ((FISet.prod (FISet.const {x : V // x ≠ v₀}) FISet.fin).obj n) :=
    FISet.isFiniteDegree_prod ((FISet.isFiniteDegree_const_iff _).mpr Subtype.finite)
      FISet.isFiniteDegree_fin n
  have : Finite ((FISet.const PUnit.{u + 1}).obj n) :=
    (FISet.isFiniteDegree_const_iff PUnit.{u + 1}).mpr inferInstance n
  rw [wedge_vertices, FISet.natCard_sum, FISet.natCard_prod, FISet.natCard_const,
    FISet.natCard_fin, FISet.natCard_const, hsub, Nat.card_unique (α := PUnit.{u + 1})]
lemma hasLinearVertexTail_wedge [Finite V] : (wedge H v₀).HasLinearVertexTail := by
  classical
  have : Fintype {x : V // x ≠ v₀} := Fintype.ofFinite _
  let eA : Fin (Nat.card {x : V // x ≠ v₀}) ≃ {x : V // x ≠ v₀} :=
    (finCongr (Nat.card_eq_fintype_card (α := {x : V // x ≠ v₀}))).trans (Fintype.equivFin _).symm
  let e1 : Fin 1 ≃ PUnit.{u + 1} :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
  exact ⟨Nat.card {x : V // x ≠ v₀}, 1, 0, ⟨FISet.TailIsoFrom.ofIso 0
    ⟨fun n ↦ Equiv.sumCongr (Equiv.prodCongr eA (Equiv.refl (Fin n))) e1,
     fun _ x ↦ match x with | .inl _ => rfl | .inr _ => rfl⟩⟩⟩
lemma isVertexLinear_wedge [Finite V] : (wedge H v₀).IsVertexLinear :=
  ⟨isFinitelyGenerated_wedge H v₀, (hasLinearVertexTail_wedge H v₀).hasVertexPolyDegLE⟩
end Wedge

/-- An $\mathrm{FI}$-graph built from a monotone chain $G_0 \le G_1 \le \dots$ on $V$. -/
def ofChain {V : Type u} (G : ℕ → SimpleGraph V) (hG : Monotone G) : FIGraph.{u} :=
  ⟨FISet.const V, G, fun f _ _ hadj ↦ hG (Fin.le_of_embedding f) hadj⟩
@[simp, grind =] lemma ofChain_vertices {V : Type u} (G : ℕ → SimpleGraph V) (hG : Monotone G) :
    (ofChain G hG).vertices = FISet.const V := rfl
@[simp, grind =] lemma ofChain_graph {V : Type u} (G : ℕ → SimpleGraph V) (hG : Monotone G)
    (n : ℕ) : (ofChain G hG).graph n = G n := rfl
end Families

/-! ### Separation and Non-Vacuity Witnesses -/

section Witnesses

/-- Vertex-injective, f.g., eventually induced $\mathrm{FI}$-graph on `Fin 2` (`⊥` for $n \le k$,
`⊤` for $n > k$), witnessing failure of `IsInduced` and complementation without `IsInduced`. -/
def edgeAt (k : ℕ) : FIGraph.{0} :=
  ofChain (fun n ↦ if n ≤ k then (⊥ : SimpleGraph (Fin 2)) else ⊤)
    (fun _ _ hmn ↦ by
      dsimp only; split_ifs with h₁ h₂ h₃
      · exact le_rfl
      · exact bot_le
      · exact absurd (hmn.trans h₃) h₁
      · exact le_rfl)
@[simp, grind =] lemma edgeAt_vertices (k : ℕ) : (edgeAt k).vertices = FISet.const (Fin 2) := rfl
@[simp, grind =] lemma edgeAt_graph (k n : ℕ) :
    (edgeAt k).graph n = if n ≤ k then (⊥ : SimpleGraph (Fin 2)) else ⊤ := rfl
lemma isInjective_edgeAt (k : ℕ) : (edgeAt k).vertices.IsInjective := FISet.isInjective_const _
lemma isEventuallyInduced_edgeAt (k : ℕ) : (edgeAt k).IsEventuallyInduced := by
  refine ⟨k + 1, fun {m n} hm f u v ↦ ?_⟩
  have h1 : ¬ m ≤ k := by omega
  have h2 : ¬ n ≤ k := by have := Fin.le_of_embedding f; omega
  simp only [edgeAt_graph, h1, h2, ↓reduceIte]; rfl
lemma isFinitelyGenerated_edgeAt (k : ℕ) : (edgeAt k).IsFinitelyGenerated :=
  (edgeAt k).isFinitelyGenerated_of_isEventuallyInduced (isEventuallyInduced_edgeAt k)
    ((FISet.isFinitelyGenerated_const_iff (Fin 2)).mpr inferInstance)
/-- `edgeAt k` is not induced: the single edge `{0, 1}` appears at step $k \to k + 1$. -/
theorem not_isInduced_edgeAt (k : ℕ) : ¬ (edgeAt k).IsInduced := fun h ↦ by
  have hiff := h (FISet.stepEmb k) (0 : Fin 2) (1 : Fin 2)
  have h1 : ((edgeAt k).graph (k + 1)).Adj (0 : Fin 2) (1 : Fin 2) := by simp
  have h0 : ¬ ((edgeAt k).graph k).Adj (0 : Fin 2) (1 : Fin 2) := by simp
  exact h0 (hiff.mp h1)
/-- Pointwise complement of `edgeAt k` fails `map_adj`. -/
theorem not_compl_map_adj_edgeAt (k : ℕ) :
    ¬ (∀ {m n : ℕ} (f : Fin m ↪ Fin n) {u v : (edgeAt k).vertices.obj m},
        ((edgeAt k).graph m)ᶜ.Adj u v →
          ((edgeAt k).graph n)ᶜ.Adj ((edgeAt k).vertices.map f u) ((edgeAt k).vertices.map f v)) :=
  fun h ↦ not_isInduced_edgeAt k (((edgeAt k).compl_map_adj_iff_isEmbeddingInduced.mp h).2)

/-- Induced, f.g., eventually embedding-induced $\mathrm{FI}$-graph on `FISet.collapseAt k` that
is not vertex-injective, witnessing failure of complementation without vertex injectivity. -/
def collapseGraph (k : ℕ) : FIGraph.{0} := bot (FISet.collapseAt k)
@[simp, grind =] lemma collapseGraph_vertices (k : ℕ) :
    (collapseGraph k).vertices = FISet.collapseAt k := rfl
@[simp, grind =] lemma collapseGraph_graph (k n : ℕ) : (collapseGraph k).graph n = ⊥ := rfl
lemma isInduced_collapseGraph (k : ℕ) : (collapseGraph k).IsInduced := isInduced_bot _
lemma isFinitelyGenerated_collapseGraph (k : ℕ) : (collapseGraph k).IsFinitelyGenerated :=
  (isFinitelyGenerated_bot_iff _).mpr (FISet.isFinitelyGenerated_collapseAt k)
lemma isEventuallyEmbeddingInduced_collapseGraph (k : ℕ) :
    (collapseGraph k).IsEventuallyEmbeddingInduced :=
  ⟨FISet.isEventuallyInjective_collapseAt k,
   IsInduced.isEventuallyInduced (isInduced_collapseGraph k)⟩
/-- `collapseGraph k` is not vertex-injective and hence not embedding-induced. -/
theorem not_isEmbeddingInduced_collapseGraph (k : ℕ) : ¬ (collapseGraph k).IsEmbeddingInduced :=
  fun h ↦ FISet.not_isInjective_collapseAt k h.1
/-- Pointwise complement of `collapseGraph k` fails `map_adj`. -/
theorem not_compl_map_adj_collapseGraph (k : ℕ) :
    ¬ (∀ {m n : ℕ} (f : Fin m ↪ Fin n) {u v : (collapseGraph k).vertices.obj m},
        ((collapseGraph k).graph m)ᶜ.Adj u v →
          ((collapseGraph k).graph n)ᶜ.Adj ((collapseGraph k).vertices.map f u)
            ((collapseGraph k).vertices.map f v)) :=
  fun h ↦ not_isEmbeddingInduced_collapseGraph k
    ((collapseGraph k).compl_map_adj_iff_isEmbeddingInduced.mp h)

/-- `bot FISet.powerset` is finite-degree and embedding-induced, yet not finitely generated. -/
theorem not_isFinitelyGenerated_bot_powerset : ¬ (bot FISet.powerset).IsFinitelyGenerated :=
  fun h ↦ FISet.not_isFinitelyGenerated_powerset h.1

/-- The Kneser $\mathrm{FI}$-graph $KG_{\bullet, 2}$ is vertex-quadratic but not vertex-linear. -/
theorem not_hasVertexPolyDegLE_one_kneser_two : ¬ (kneser 2).HasVertexPolyDegLE 1 := by
  intro h
  obtain ⟨A, B, N, hN⟩ := (kneser 2).hasVertexPolyDegLE_one_iff_exists_linear_int.mp h
  have h0 := hN N (le_refl N); have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 := hN (N + 2) (Nat.le_add_right N 2)
  simp only [kneser_vertices, FISet.natCard_powersetCard] at h0 h1 h2
  have hc1 : (N + 1).choose 2 = N.choose 2 + N := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hc2 : (N + 2).choose 2 = N.choose 2 + 2 * N + 1 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, hc1]; omega
  rw [hc1] at h1; rw [hc2] at h2; push_cast at h0 h1 h2; linarith
end Witnesses

end FIGraph
