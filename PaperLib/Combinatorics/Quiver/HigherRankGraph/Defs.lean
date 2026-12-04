module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Higher-Rank Graphs: Core Definitions, $1$-Skeletons, Connectivity, and Higher-Rank Trees

This module develops the foundational categorical theory of higher-rank graphs ($k$-graphs) in the
sense of Kumjian and Pask, together with their $1$-skeleton simple graphs, connectivity, single
connectedness, higher-rank trees (via the fundamental groupoid `CategoryTheory.FreeGroupoid`), and
basic degree-zero and loop-freeness properties.

## Main definitions

- `PaperLib.CategoryTheory.KGraph.basisVec`: the $i$-th standard generator
  $\varepsilon_i \in \mathbb{N}^k$.
- `PaperLib.CategoryTheory.KGraph`: countable category $\Lambda$ equipped with an additive degree
  functor $d \colon \Lambda \to \mathbb{N}^k$ satisfying the unique factorisation property (with
  morphisms `u ⟶ v` having range `u` and source `v`, so `μ ≫ ν` corresponds to right-to-left
  composition $\mu\nu$).
- `PaperLib.CategoryTheory.KGraph.TotalHom`: bundled total morphism type `Σ u v : Λ, (u ⟶ v)` with
  `rge` and `src` projections.
- `PaperLib.CategoryTheory.KGraph.oneSkeleton`: the undirected underlying simple graph
  $\mathrm{Sk}_\Lambda$ joining distinct vertices connected by a colour-$i$ edge in either
  direction.
- `PaperLib.CategoryTheory.KGraph.IsConnected`,
  `PaperLib.CategoryTheory.KGraph.IsSinglyConnected`,
  `PaperLib.CategoryTheory.KGraph.IsHigherRankTree`: connectedness, single connectedness, and
  trivial fundamental groupoid vertex groups (`CategoryTheory.FreeGroupoid`).

## Main results

- `PaperLib.CategoryTheory.KGraph.eq_id_of_degree_eq_zero`,
  `PaperLib.CategoryTheory.KGraph.no_nontrivial_endo`,
  `PaperLib.CategoryTheory.KGraph.exists_edge_of_degree_ne_zero`,
  `PaperLib.CategoryTheory.KGraph.exists_edge_of_isConnected_nontrivial`,
  `PaperLib.CategoryTheory.KGraph.oneSkeleton_preconnected_of_isConnected`,
  `PaperLib.CategoryTheory.KGraph.oneSkeleton_connected_of_isConnected`,
  `PaperLib.CategoryTheory.KGraph.isHigherRankTree_of_terminal`,
  `PaperLib.CategoryTheory.KGraph.isHigherRankTree_of_initial`.

## References

- A. Kumjian and D. Pask, *Higher rank graph C*-algebras*, New York J. Math. 6 (2000), 1–20,
  DOI `10.48550/arxiv.math/0007029`.
- I. Raeburn, A. Sims, and T. Yeend, *Higher-rank graphs and their C*-algebras*,
  Proc. Edinb. Math. Soc. 46 (2003), 99–115, DOI `10.1017/s0013091501000645`.
- R. Hazlewood, I. Raeburn, A. Sims, and S. B. G. Webster, *Remarks on some fundamental results
  about higher-rank graphs and their C*-algebras*, Proc. Edinb. Math. Soc. 56 (2013), 575–597,
  DOI `10.1017/s0013091512000338`.
-/

public section

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

universe v u

/-- A **higher-rank graph of rank `k`** ($k$-graph) on a category `Λ` equips `Λ` with a countable
object and morphism structure and an additive functor `degree : (u ⟶ v) → (Fin k → ℕ)` satisfying
the unique factorisation property.

Convention: a morphism `f : u ⟶ v` represents an element of `u Λ v` with range `u` and source
`v`, so categorical composition `μ ≫ ν` (`μ : u ⟶ v`, `ν : v ⟶ w`) matches path composition `μν`
with `s(μ) = r(ν) = v`. -/
class KGraph (k : ℕ) (Λ : Type u) [Category.{v} Λ] where
  /-- The vertex (object) type `Λ` is countable. -/
  countableObj : Countable Λ
  /-- Each morphism set `u ⟶ v` is countable. -/
  countableHom : ∀ u v : Λ, Countable (u ⟶ v)
  /-- Degree map `d : Λ → ℕ^k`. -/
  degree : ∀ {u v : Λ}, (u ⟶ v) → (Fin k → ℕ)
  /-- Identity morphisms have degree `0`. -/
  degree_id : ∀ v : Λ, degree (𝟙 v) = 0
  /-- Degree is additive under categorical composition. -/
  degree_comp : ∀ {u v w : Λ} (μ : u ⟶ v) (ν : v ⟶ w),
    degree (μ ≫ ν) = degree μ + degree ν
  /-- Unique factorisation: any morphism of degree `m + n` decomposes uniquely as `μ ≫ ν`
  with `degree μ = m` and `degree ν = n`. -/
  factorisation : ∀ {u w : Λ} (f : u ⟶ w) (m n : Fin k → ℕ),
    degree f = m + n →
      ∃! x : Σ v : Λ, (u ⟶ v) × (v ⟶ w),
        degree x.2.1 = m ∧ degree x.2.2 = n ∧ x.2.1 ≫ x.2.2 = f

namespace KGraph

section BasisVec

/-- The `i`-th standard basis vector `ε_i : Fin k → ℕ`, equal to `1` at `i` and `0` elsewhere. -/
def basisVec {k : ℕ} (i : Fin k) : Fin k → ℕ :=
  fun j ↦ if j = i then 1 else 0

/-- Definitional unfolding of `KGraph.basisVec`. -/
lemma basisVec_def {k : ℕ} (i : Fin k) :
    basisVec i = fun j ↦ if j = i then 1 else 0 := by rfl

/-- Evaluation of `KGraph.basisVec i` at `j`. -/
@[grind =]
lemma basisVec_apply {k : ℕ} (i j : Fin k) :
    basisVec i j = if j = i then 1 else 0 := by rfl

/-- Evaluation of `KGraph.basisVec i` at `i`. -/
@[simp]
lemma basisVec_self {k : ℕ} (i : Fin k) : basisVec i i = 1 := by
  simp [basisVec_apply]

/-- Evaluation of `KGraph.basisVec i` at `j ≠ i`. -/
@[simp]
lemma basisVec_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) : basisVec i j = 0 := by
  simp [basisVec_apply, h]

/-- `KGraph.basisVec` is injective. -/
lemma basisVec_injective {k : ℕ} : Function.Injective (basisVec (k := k)) := by
  intro i j hij
  have h := congrFun hij i
  rw [basisVec_self] at h
  by_contra hne
  rw [basisVec_ne hne] at h
  exact one_ne_zero h

/-- `basisVec i = basisVec j` holds if and only if `i = j`. -/
@[simp, grind =]
lemma basisVec_inj {k : ℕ} {i j : Fin k} : basisVec i = basisVec j ↔ i = j :=
  basisVec_injective.eq_iff

/-- Every `basisVec i` is nonzero. -/
lemma basisVec_ne_zero {k : ℕ} (i : Fin k) : basisVec i ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

/-- Two-element sums of basis vectors `basisVec a + basisVec b` determine `{a, b}` uniquely. -/
lemma basisVec_add_basisVec_eq_iff {k : ℕ} {a b c d : Fin k} :
    basisVec a + basisVec b = basisVec c + basisVec d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : (basisVec a + basisVec b) a ≠ 0 := by simp
    rw [h, Pi.add_apply] at ha
    by_cases hac : a = c
    · subst hac
      have hb := congrFun h b
      have hbd : b = d := by
        by_contra hne
        have : (basisVec a + basisVec b) b = (basisVec a + basisVec d) b := hb
        simp [hne] at this
      exact Or.inl ⟨rfl, hbd⟩
    · have had : a = d := by
        by_contra hne
        simp [hac, hne] at ha
      subst had
      have hb : b = c := by
        by_contra hne
        have := congrFun h b
        simp [hne] at this
      exact Or.inr ⟨rfl, hb⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- A single basis vector cannot equal a sum of two basis vectors. -/
lemma basisVec_ne_basisVec_add {k : ℕ} (a b c : Fin k) :
    basisVec a ≠ basisVec b + basisVec c := by
  intro h
  have hsum : (∑ x : Fin k, basisVec a x) = ∑ x : Fin k, (basisVec b + basisVec c) x :=
    congrArg (∑ x : Fin k, · x) h
  simp [basisVec_def, Finset.sum_add_distrib] at hsum

end BasisVec

section TotalHomSection

variable {Λ : Type u} [Category.{v} Λ]

/-- Bundled total morphism in `Λ`, recording range `rge`, source `src`, and arrow `hom`. -/
@[ext]
structure TotalHom (Λ : Type u) [Category.{v} Λ] : Type max u v where
  /-- Range vertex `r(f)`. -/
  rge : Λ
  /-- Source vertex `s(f)`. -/
  src : Λ
  /-- Underlying morphism `r(f) ⟶ s(f)`. -/
  hom : rge ⟶ src

/-- The degree of a bundled total morphism. -/
def TotalHom.degree (k : ℕ) [KGraph k Λ] (f : TotalHom Λ) : Fin k → ℕ :=
  KGraph.degree f.hom

/-- Definitional unfolding of `TotalHom.degree`. -/
lemma TotalHom.degree_def (k : ℕ) [KGraph k Λ] (f : TotalHom Λ) :
    f.degree k = KGraph.degree f.hom := by rfl

/-- Evaluation of `TotalHom.degree`. -/
@[simp, grind =]
lemma TotalHom.degree_mk (k : ℕ) [KGraph k Λ] (u v : Λ) (f : u ⟶ v) :
    (TotalHom.mk u v f).degree k = KGraph.degree f := by rfl

end TotalHomSection

section Basic

variable {k : ℕ} {Λ : Type u} [Category.{v} Λ]

section WithKGraph

variable [KGraph k Λ]

/-- Degree of the identity morphism is `0`. -/
@[simp, grind =]
lemma degree_id' (v : Λ) : degree (k := k) (𝟙 v) = 0 := KGraph.degree_id v

/-- Degree of a composite morphism is the sum of degrees. -/
@[simp, grind =]
lemma degree_comp' {u v w : Λ} (μ : u ⟶ v) (ν : v ⟶ w) :
    degree (k := k) (μ ≫ ν) = degree (k := k) μ + degree (k := k) ν :=
  KGraph.degree_comp μ ν

/-- In a $k$-graph, any morphism of degree `0` is an identity morphism (so its range and source
coincide). -/
theorem eq_id_of_degree_eq_zero {u v : Λ} (f : u ⟶ v) (hf : degree (k := k) f = 0) :
    ∃ h : u = v, f = eqToHom h := by
  have h0 : degree (k := k) f = (0 : Fin k → ℕ) + 0 := by simp [hf]
  obtain ⟨x, _, huniq⟩ := KGraph.factorisation f 0 0 h0
  have h1 : degree (k := k) (𝟙 u) = 0 ∧ degree (k := k) f = 0 ∧ 𝟙 u ≫ f = f :=
    ⟨KGraph.degree_id u, hf, Category.id_comp f⟩
  have h2 : degree (k := k) f = 0 ∧ degree (k := k) (𝟙 v) = 0 ∧ f ≫ 𝟙 v = f :=
    ⟨hf, KGraph.degree_id v, Category.comp_id f⟩
  have e1 : (⟨u, 𝟙 u, f⟩ : Σ w : Λ, (u ⟶ w) × (w ⟶ v)) = x := huniq _ h1
  have e2 : (⟨v, f, 𝟙 v⟩ : Σ w : Λ, (u ⟶ w) × (w ⟶ v)) = x := huniq _ h2
  have eq12 : (⟨u, 𝟙 u, f⟩ : Σ w : Λ, (u ⟶ w) × (w ⟶ v)) = ⟨v, f, 𝟙 v⟩ := e1.trans e2.symm
  have huv : u = v := congrArg Sigma.fst eq12
  subst huv
  have hp : (𝟙 u, f) = (f, 𝟙 u) := eq_of_heq (Sigma.ext_iff.mp eq12).2
  exact ⟨rfl, by simpa [eqToHom_refl] using (congrArg _root_.Prod.fst hp).symm⟩

/-- In a $k$-graph, every endomorphism of degree `0` equals the identity `𝟙 v`. -/
theorem endo_eq_id_of_degree_eq_zero {v : Λ} (f : v ⟶ v) (hf : degree (k := k) f = 0) :
    f = 𝟙 v := by
  obtain ⟨_, h⟩ := eq_id_of_degree_eq_zero (k := k) f hf
  exact h

/-- Factorisation into a colour-`i` edge followed by a remainder when `(degree f) i ≥ 1`. -/
theorem exists_edge_comp_of_degree_pos {u w : Λ} (f : u ⟶ w) {i : Fin k}
    (hi : 0 < degree (k := k) f i) :
    ∃ (v : Λ) (e : u ⟶ v) (g : v ⟶ w),
      degree (k := k) e = basisVec i ∧ e ≫ g = f := by
  let m : Fin k → ℕ := fun j ↦ degree (k := k) f j - basisVec i j
  have hdeg : degree (k := k) f = basisVec i + m := by
    ext j
    simp only [m, Pi.add_apply, basisVec_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  obtain ⟨⟨v, e, g⟩, ⟨he, _, heq⟩, _⟩ := KGraph.factorisation f (basisVec i) m hdeg
  exact ⟨v, e, g, he, heq⟩

/-- Every morphism of nonzero degree factors as a sequence of edges; in particular it yields at
least one edge. -/
theorem exists_edge_of_degree_ne_zero {u w : Λ} (f : u ⟶ w) (hf : degree (k := k) f ≠ 0) :
    ∃ (i : Fin k) (a b : Λ) (e : a ⟶ b), degree (k := k) e = basisVec i := by
  have hex : ∃ i : Fin k, 0 < degree (k := k) f i := by
    by_contra hall
    push Not at hall
    apply hf
    ext i
    exact Nat.eq_zero_of_le_zero (hall i)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨v, e, _, he, _⟩ := exists_edge_comp_of_degree_pos (k := k) f hi
  exact ⟨i, u, v, e, he⟩

variable (k Λ) in
/-- The **1-skeleton** $\mathrm{Sk}_\Lambda$ of a $k$-graph `Λ` as an undirected `SimpleGraph Λ`:
two distinct vertices are adjacent if and only if they are joined by a colour-`i` edge (a morphism
of degree `basisVec i`) in either direction. -/
def oneSkeleton : SimpleGraph Λ :=
  SimpleGraph.fromRel fun u v ↦ ∃ (i : Fin k) (e : u ⟶ v), degree (k := k) e = basisVec i

/-- Definitional unfolding of `KGraph.oneSkeleton`. -/
lemma oneSkeleton_def :
    oneSkeleton k Λ =
      SimpleGraph.fromRel fun u v ↦ ∃ (i : Fin k) (e : u ⟶ v), degree (k := k) e = basisVec i :=
  by rfl

/-- Adjacency characterization for `KGraph.oneSkeleton`. -/
@[simp, grind =]
lemma oneSkeleton_adj {u v : Λ} :
    (oneSkeleton k Λ).Adj u v ↔
      u ≠ v ∧
        ((∃ (i : Fin k) (e : u ⟶ v), degree (k := k) e = basisVec i) ∨
          (∃ (i : Fin k) (e : v ⟶ u), degree (k := k) e = basisVec i)) :=
  SimpleGraph.fromRel_adj ..

/-- Two distinct endpoints of a colour-`i` edge are adjacent in `oneSkeleton k Λ`. -/
lemma oneSkeleton_adj_of_edge {u v : Λ} {i : Fin k} (e : u ⟶ v)
    (he : degree (k := k) e = basisVec i) (huv : u ≠ v) :
    (oneSkeleton k Λ).Adj u v :=
  oneSkeleton_adj.mpr ⟨huv, Or.inl ⟨i, e, he⟩⟩

variable (Λ) in
/-- A category (or $k$-graph) `Λ` is **connected** if the equivalence relation on vertices
generated by `{(u, v) | Nonempty (u ⟶ v)}` is all of `Λ × Λ`. -/
def IsConnected : Prop :=
  ∀ u v : Λ, Relation.EqvGen (fun x y : Λ ↦ Nonempty (x ⟶ y)) u v

/-- Definitional unfolding of `KGraph.IsConnected`. -/
lemma isConnected_def :
    IsConnected Λ = ∀ u v : Λ, Relation.EqvGen (fun x y : Λ ↦ Nonempty (x ⟶ y)) u v := by rfl

/-- Characterization of `KGraph.IsConnected` via paths in the symmetrized quiver. -/
theorem isConnected_iff_nonempty_path_symmetrify :
    IsConnected Λ ↔ ∀ u v : Λ, Nonempty (@Quiver.Path (Quiver.Symmetrify Λ) _ u v) := by
  simp only [IsConnected, Quiver.nonempty_path_symmetrify_iff_eqvGen]

variable (Λ) in
/-- A category (or $k$-graph) `Λ` is **singly connected** if `u ⟶ v` has at most one element for
all vertices `u, v : Λ`. -/
def IsSinglyConnected : Prop :=
  ∀ u v : Λ, Subsingleton (u ⟶ v)

/-- Definitional unfolding of `KGraph.IsSinglyConnected`. -/
lemma isSinglyConnected_def :
    IsSinglyConnected Λ = ∀ u v : Λ, Subsingleton (u ⟶ v) := by rfl

/-- Point-free characterization of `KGraph.IsSinglyConnected`. -/
@[grind =]
lemma isSinglyConnected_iff :
    IsSinglyConnected Λ ↔ ∀ u v : Λ, Subsingleton (u ⟶ v) := Iff.rfl

/-- **No directed loops**: in a singly connected $k$-graph, any endomorphism `f : v ⟶ v` has
degree `0` and equals `𝟙 v`. -/
theorem no_nontrivial_endo (hsc : IsSinglyConnected Λ) {v : Λ} (f : v ⟶ v) :
    degree (k := k) f = 0 ∧ f = 𝟙 v := by
  have : Subsingleton (v ⟶ v) := hsc v v
  have h : f = 𝟙 v := Subsingleton.elim f (𝟙 v)
  exact ⟨h ▸ KGraph.degree_id v, h⟩

/-- Distinctness of endpoints of any edge in a singly connected $k$-graph. -/
theorem ne_of_edge_of_isSinglyConnected (hsc : IsSinglyConnected Λ) {u v : Λ} {i : Fin k}
    (e : u ⟶ v) (he : degree (k := k) e = basisVec i) : u ≠ v := by
  rintro rfl
  have h0 := (no_nontrivial_endo (k := k) hsc e).1
  rw [he] at h0
  exact basisVec_ne_zero i h0

/-- A connected $k$-graph with more than one vertex (`Nontrivial Λ`) has at least one edge. -/
theorem exists_edge_of_isConnected_nontrivial (hconn : IsConnected Λ) [Nontrivial Λ] :
    ∃ (i : Fin k) (u v : Λ) (e : u ⟶ v), degree (k := k) e = basisVec i := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Λ
  by_contra hnone
  push Not at hnone
  have hsame : ∀ a b : Λ, Nonempty (a ⟶ b) → a = b := by
    intro a b ⟨f⟩
    by_contra hab
    have hnz : degree (k := k) f ≠ 0 := by
      intro h0
      obtain ⟨h, _⟩ := eq_id_of_degree_eq_zero (k := k) f h0
      exact hab h
    obtain ⟨i, u, v, e, he⟩ := exists_edge_of_degree_ne_zero (k := k) f hnz
    exact hnone i u v e he
  have hxeq : x = y := by
    refine Relation.EqvGen.rec ?_ (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm)
      (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2) (hconn x y)
    intro a b h
    exact hsame a b h
  exact hxy hxeq

private lemma oneSkeleton_reachable_of_hom {u v : Λ} (f : u ⟶ v) :
    (oneSkeleton k Λ).Reachable u v := by
  generalize hs : (∑ i : Fin k, degree (k := k) f i) = n
  induction n using Nat.strong_induction_on generalizing u v f with
  | _ n ih =>
    by_cases h0 : degree (k := k) f = 0
    · obtain ⟨rfl, _⟩ := eq_id_of_degree_eq_zero (k := k) f h0
      exact SimpleGraph.Reachable.rfl
    · have hex : ∃ i : Fin k, 0 < degree (k := k) f i := by
        by_contra hall
        push Not at hall
        apply h0
        ext i
        exact Nat.eq_zero_of_le_zero (hall i)
      obtain ⟨i, hi⟩ := hex
      obtain ⟨w, e, g, he, heq⟩ := exists_edge_comp_of_degree_pos (k := k) f hi
      have hdeg_f : degree (k := k) f = degree (k := k) e + degree (k := k) g := by
        rw [← heq, degree_comp']
      have hsum_e : (∑ j : Fin k, degree (k := k) e j) = 1 := by
        simp [he, basisVec_apply]
      have hsum_eq : (∑ j : Fin k, degree (k := k) f j) =
          (∑ j : Fin k, degree (k := k) e j) + ∑ j : Fin k, degree (k := k) g j := by
        rw [hdeg_f]
        simp [Pi.add_apply, Finset.sum_add_distrib]
      have hlt : (∑ j : Fin k, degree (k := k) g j) < n := by
        omega
      have hg : (oneSkeleton k Λ).Reachable w v := ih _ hlt g rfl
      by_cases huw : u = w
      · subst huw; exact hg
      · exact (oneSkeleton_adj_of_edge e he huw).reachable.trans hg

/-- If `Λ` is connected as a $k$-graph, then its `1`-skeleton `oneSkeleton k Λ` is
preconnected. -/
theorem oneSkeleton_preconnected_of_isConnected (hconn : IsConnected Λ) :
    (oneSkeleton k Λ).Preconnected := by
  intro u v
  refine Relation.EqvGen.rec ?_ (fun _ ↦ SimpleGraph.Reachable.rfl) (fun _ _ _ ih ↦ ih.symm)
    (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2) (hconn u v)
  intro _ _ h
  exact h.elim fun f ↦ oneSkeleton_reachable_of_hom (k := k) f

/-- If `Λ` is nonempty and connected as a $k$-graph, then `oneSkeleton k Λ` is connected. -/
theorem oneSkeleton_connected_of_isConnected [Nonempty Λ] (hconn : IsConnected Λ) :
    (oneSkeleton k Λ).Connected :=
  ⟨oneSkeleton_preconnected_of_isConnected (k := k) hconn⟩

variable (Λ) in
/-- A **higher-rank tree** is a connected $k$-graph whose fundamental groupoid
`CategoryTheory.FreeGroupoid Λ` has trivial vertex groups at every vertex. -/
def IsHigherRankTree : Prop :=
  IsConnected Λ ∧ ∀ v : Λ, Subsingleton (FreeGroupoid.mk v ⟶ FreeGroupoid.mk v)

/-- Definitional unfolding of `KGraph.IsHigherRankTree`. -/
lemma isHigherRankTree_def :
    IsHigherRankTree Λ =
      (IsConnected Λ ∧ ∀ v : Λ, Subsingleton (FreeGroupoid.mk v ⟶ FreeGroupoid.mk v)) :=
  by rfl

/-- Characterization of `KGraph.IsHigherRankTree`. -/
@[grind =]
lemma isHigherRankTree_iff :
    IsHigherRankTree Λ ↔
      IsConnected Λ ∧ ∀ v : Λ, Subsingleton (FreeGroupoid.mk v ⟶ FreeGroupoid.mk v) :=
  Iff.rfl

/-- Any category `Λ` admitting a vertex `t` with a unique morphism `x ⟶ t` for every `x : Λ`
is connected and has trivial vertex groups in `FreeGroupoid Λ` (hence satisfies
`KGraph.IsHigherRankTree`). -/
theorem isHigherRankTree_of_terminal (t : Λ)
    (ht : ∀ x : Λ, Nonempty (x ⟶ t) ∧ Subsingleton (x ⟶ t)) :
    IsHigherRankTree Λ := by
  have hto : ∀ x : Λ, Nonempty (x ⟶ t) := fun x ↦ (ht x).1
  have huniq : ∀ {x : Λ} (f g : x ⟶ t), f = g := fun {x} f g ↦ (ht x).2.elim f g
  have hconn : IsConnected Λ := fun u v ↦
    Relation.EqvGen.trans u t v
      (Relation.EqvGen.rel u t (hto u))
      (Relation.EqvGen.symm v t (Relation.EqvGen.rel v t (hto v)))
  refine ⟨hconn, fun v ↦ ⟨fun α β ↦ ?_⟩⟩
  let u₀ (x : Λ) : x ⟶ t := (hto x).some
  let ch (x : FreeGroupoid Λ) : Λ := (FreeGroupoid.of_obj_bijective.2 x).choose
  have hch (x : FreeGroupoid Λ) : FreeGroupoid.mk (ch x) = x :=
    (FreeGroupoid.of_obj_bijective.2 x).choose_spec
  let g₀ (x : FreeGroupoid Λ) : x ⟶ FreeGroupoid.mk t :=
    eqToHom (hch x).symm ≫ FreeGroupoid.homMk (u₀ (ch x))
  have hg₀_mk : ∀ x : Λ, g₀ (FreeGroupoid.mk x) = FreeGroupoid.homMk (u₀ x) := fun x ↦ by
    have hx : ch (FreeGroupoid.mk x) = x :=
      FreeGroupoid.of_obj_bijective.1 (hch (FreeGroupoid.mk x))
    dsimp [g₀]
    generalize hch (FreeGroupoid.mk x) = heq
    generalize hy : ch (FreeGroupoid.mk x) = y at hx heq ⊢
    subst hx
    simp
  have hcan : ∀ {a b : FreeGroupoid Λ} (γ : a ⟶ b),
      γ = g₀ a ≫ _root_.CategoryTheory.inv (g₀ b) := by
    intro a b γ
    induction γ using FreeGroupoid.hom_rec with
    | @homMk x y f =>
      simp only [hg₀_mk]
      have hcomm : f ≫ u₀ y = u₀ x := huniq _ _
      have hgrp : FreeGroupoid.homMk f ≫ FreeGroupoid.homMk (u₀ y) =
          FreeGroupoid.homMk (u₀ x) := by
        rw [← Functor.map_comp, hcomm]
      calc FreeGroupoid.homMk f
          = FreeGroupoid.homMk f ≫
              (FreeGroupoid.homMk (u₀ y) ≫ _root_.CategoryTheory.inv (FreeGroupoid.homMk (u₀ y))) :=
            by rw [IsIso.hom_inv_id, Category.comp_id]
        _ = (FreeGroupoid.homMk f ≫ FreeGroupoid.homMk (u₀ y)) ≫
              _root_.CategoryTheory.inv (FreeGroupoid.homMk (u₀ y)) := (Category.assoc _ _ _).symm
        _ = FreeGroupoid.homMk (u₀ x) ≫ _root_.CategoryTheory.inv (FreeGroupoid.homMk (u₀ y)) := by
            rw [hgrp]
    | inv γ ih =>
      rw [ih, IsIso.inv_comp, IsIso.inv_inv]
    | comp γ₁ γ₂ ih₁ ih₂ =>
      rw [ih₁, ih₂, Category.assoc]
      congr 1
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  exact (hcan α).trans (hcan β).symm

/-- Any category `Λ` admitting a vertex `s` with a unique morphism `s ⟶ x` for every `x : Λ`
is connected and has trivial vertex groups in `FreeGroupoid Λ` (hence satisfies
`KGraph.IsHigherRankTree`). -/
theorem isHigherRankTree_of_initial (s : Λ)
    (hs : ∀ x : Λ, Nonempty (s ⟶ x) ∧ Subsingleton (s ⟶ x)) :
    IsHigherRankTree Λ := by
  have hfrom : ∀ x : Λ, Nonempty (s ⟶ x) := fun x ↦ (hs x).1
  have huniq : ∀ {x : Λ} (f g : s ⟶ x), f = g := fun {x} f g ↦ (hs x).2.elim f g
  have hconn : IsConnected Λ := fun u v ↦
    Relation.EqvGen.trans u s v
      (Relation.EqvGen.symm s u (Relation.EqvGen.rel s u (hfrom u)))
      (Relation.EqvGen.rel s v (hfrom v))
  refine ⟨hconn, fun v ↦ ⟨fun α β ↦ ?_⟩⟩
  let u₀ (x : Λ) : s ⟶ x := (hfrom x).some
  let ch (x : FreeGroupoid Λ) : Λ := (FreeGroupoid.of_obj_bijective.2 x).choose
  have hch (x : FreeGroupoid Λ) : FreeGroupoid.mk (ch x) = x :=
    (FreeGroupoid.of_obj_bijective.2 x).choose_spec
  let g₀ (x : FreeGroupoid Λ) : FreeGroupoid.mk s ⟶ x :=
    FreeGroupoid.homMk (u₀ (ch x)) ≫ eqToHom (hch x)
  have hg₀_mk : ∀ x : Λ, g₀ (FreeGroupoid.mk x) = FreeGroupoid.homMk (u₀ x) := fun x ↦ by
    have hx : ch (FreeGroupoid.mk x) = x :=
      FreeGroupoid.of_obj_bijective.1 (hch (FreeGroupoid.mk x))
    dsimp [g₀]
    generalize hch (FreeGroupoid.mk x) = heq
    generalize hy : ch (FreeGroupoid.mk x) = y at hx heq ⊢
    subst hx
    simp
  have hcan : ∀ {a b : FreeGroupoid Λ} (γ : a ⟶ b),
      γ = _root_.CategoryTheory.inv (g₀ a) ≫ g₀ b := by
    intro a b γ
    induction γ using FreeGroupoid.hom_rec with
    | @homMk x y f =>
      simp only [hg₀_mk]
      have hcomm : u₀ x ≫ f = u₀ y := huniq _ _
      have hgrp : FreeGroupoid.homMk (u₀ x) ≫ FreeGroupoid.homMk f =
          FreeGroupoid.homMk (u₀ y) := by
        rw [← Functor.map_comp, hcomm]
      calc FreeGroupoid.homMk f
          = (_root_.CategoryTheory.inv (FreeGroupoid.homMk (u₀ x)) ≫
              FreeGroupoid.homMk (u₀ x)) ≫ FreeGroupoid.homMk f := by
            rw [IsIso.inv_hom_id, Category.id_comp]
        _ = _root_.CategoryTheory.inv (FreeGroupoid.homMk (u₀ x)) ≫
              (FreeGroupoid.homMk (u₀ x) ≫ FreeGroupoid.homMk f) := Category.assoc _ _ _
        _ = _root_.CategoryTheory.inv (FreeGroupoid.homMk (u₀ x)) ≫ FreeGroupoid.homMk (u₀ y) := by
            rw [hgrp]
    | inv γ ih =>
      rw [ih, IsIso.inv_comp, IsIso.inv_inv]
    | comp γ₁ γ₂ ih₁ ih₂ =>
      rw [ih₁, ih₂, Category.assoc]
      congr 1
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  exact (hcan α).trans (hcan β).symm

end WithKGraph

end Basic

end KGraph

end PaperLib.CategoryTheory

end
