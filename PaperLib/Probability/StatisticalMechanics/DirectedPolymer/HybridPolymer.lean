module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hybrid Non-Intersecting Multi-Path Directed Polymers (`β-Γ` and `Γ log Γ` Models)

This module formalizes the finite hybrid directed acyclic graph `G_{p,m}` (`p, m ≥ 1`), the finite
ensemble of `p`-tuples of vertex-disjoint directed paths on `G_{p,m}`, the `y`-axis intersection
slice statistic, general edge-weighted multi-path polymer measures, and two integrable vertex-driven
models:

* the **Beta--Gamma (`β-Γ`) multi-path polymer** with inhomogeneous parameters `(τ, η, ξ)` and its
  homogeneous specialization `(α, β)`; and
* the **Gamma--log-Gamma (`Γ log Γ`) multi-path polymer** with inhomogeneous parameters `(ψ, φ, θ)`.

All definitions and theorems are established under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Hybrid Directed Graph `G_{p, m}` -/

/-- Vertex predicate of the hybrid directed graph `G_{p, m}` in `ℤ × ℤ`. -/
def HybridVertexPred (p m : ℕ) (v : ℤ × ℤ) : Prop :=
  (-(m : ℤ) ≤ v.1 ∧ v.1 ≤ -1 ∧ -(m : ℤ) - p ≤ v.2 ∧ v.2 ≤ -1 ∧ -(m : ℤ) - p ≤ v.1 + v.2) ∨
    (-(m : ℤ) - p ≤ v.2 ∧ v.2 ≤ -1 ∧ 0 ≤ v.1 ∧ v.1 ≤ min ((p : ℤ) - 1) (v.2 + m + p))

theorem hybridVertexPred_iff (p m : ℕ) (v : ℤ × ℤ) :
    HybridVertexPred p m v ↔
      (-(m : ℤ) ≤ v.1 ∧ v.1 ≤ -1 ∧ -(m : ℤ) - p ≤ v.2 ∧ v.2 ≤ -1 ∧ -(m : ℤ) - p ≤ v.1 + v.2) ∨
        (-(m : ℤ) - p ≤ v.2 ∧ v.2 ≤ -1 ∧ 0 ≤ v.1 ∧ v.1 ≤ min ((p : ℤ) - 1) (v.2 + m + p)) := by
  rfl

instance instDecidablePredHybridVertexPred (p m : ℕ) : DecidablePred (HybridVertexPred p m) :=
  fun v ↦ decidable_of_iff' _ (hybridVertexPred_iff p m v)

/-- Finite vertex set of the hybrid directed graph `G_{p, m}`. -/
def hybridPolymerVertices (p m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(m : ℤ)) ((p : ℤ) - 1)) ×ˢ (Finset.Icc (-(m : ℤ) - p) (-1))).filter
    (HybridVertexPred p m)

theorem hybridPolymerVertices_def (p m : ℕ) :
    hybridPolymerVertices p m =
      ((Finset.Icc (-(m : ℤ)) ((p : ℤ) - 1)) ×ˢ (Finset.Icc (-(m : ℤ) - p) (-1))).filter
        (HybridVertexPred p m) := by rfl

@[simp]
theorem mem_hybridPolymerVertices_iff (p m : ℕ) (v : ℤ × ℤ) :
    v ∈ hybridPolymerVertices p m ↔ HybridVertexPred p m v := by
  rw [hybridPolymerVertices_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · intro hv
    refine ⟨?_, hv⟩
    rw [hybridVertexPred_iff] at hv
    rcases hv with ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨⟨h1, by omega⟩, ⟨h3, h4⟩⟩
    · have h4' := le_min_iff.mp h4
      exact ⟨⟨by omega, h4'.1⟩, ⟨h1, h2⟩⟩

/-- A vertex of the hybrid directed graph `G_{p, m}`. -/
@[ext]
structure HybridVertex (p m : ℕ) where
  /-- The integer lattice coordinates of the vertex. -/
  val : ℤ × ℤ
  /-- Membership in the finite vertex set `hybridPolymerVertices p m`. -/
  property : val ∈ hybridPolymerVertices p m

instance instDecidableEqHybridVertex (p m : ℕ) : DecidableEq (HybridVertex p m) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) HybridVertex.ext_iff.symm

instance instFintypeHybridVertex (p m : ℕ) : Fintype (HybridVertex p m) :=
  Fintype.ofEquiv { v : ℤ × ℤ // v ∈ hybridPolymerVertices p m }
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun v ↦ ⟨v.val, v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Directed adjacency relation of the hybrid directed graph `G_{p, m}`. -/
def HybridPolymerAdj (p m : ℕ) (u v : ℤ × ℤ) : Prop :=
  HybridVertexPred p m u ∧ HybridVertexPred p m v ∧
    ((u.1 ≤ -1 ∧ (v = (u.1 + 1, u.2) ∨ v = (u.1 + 1, u.2 - 1))) ∨
      (0 ≤ u.1 ∧ (v = (u.1, u.2 - 1) ∨ v = (u.1 + 1, u.2))))

theorem hybridPolymerAdj_iff (p m : ℕ) (u v : ℤ × ℤ) :
    HybridPolymerAdj p m u v ↔
      HybridVertexPred p m u ∧ HybridVertexPred p m v ∧
        ((u.1 ≤ -1 ∧ (v = (u.1 + 1, u.2) ∨ v = (u.1 + 1, u.2 - 1))) ∨
          (0 ≤ u.1 ∧ (v = (u.1, u.2 - 1) ∨ v = (u.1 + 1, u.2)))) := by rfl

instance instDecidableRelHybridPolymerAdj (p m : ℕ) :
    DecidableRel (HybridPolymerAdj p m) :=
  fun u v ↦ decidable_of_iff' _ (hybridPolymerAdj_iff p m u v)

/-- Every directed edge of `G_{p, m}` strictly increases `x - y`, proving that `G_{p, m}` is
acyclic. -/
theorem HybridPolymerAdj.strictMono_sub {p m : ℕ} {u v : ℤ × ℤ}
    (h : HybridPolymerAdj p m u v) : u.1 - u.2 < v.1 - v.2 := by
  rw [hybridPolymerAdj_iff] at h
  rcases h.2.2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> dsimp <;> omega

/-- Every directed edge of `G_{p, m}` increases the first coordinate by at most `1`. -/
theorem HybridPolymerAdj.fst_le_succ {p m : ℕ} {u v : ℤ × ℤ}
    (h : HybridPolymerAdj p m u v) : v.1 ≤ u.1 + 1 := by
  rw [hybridPolymerAdj_iff] at h
  rcases h.2.2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> dsimp <;> omega

/-- Finite set of all directed edges of `G_{p, m}`. -/
def hybridEdgeSet (p m : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (hybridPolymerVertices p m ×ˢ hybridPolymerVertices p m).filter
    fun e ↦ HybridPolymerAdj p m e.1 e.2

theorem hybridEdgeSet_def (p m : ℕ) :
    hybridEdgeSet p m =
      (hybridPolymerVertices p m ×ˢ hybridPolymerVertices p m).filter
        fun e ↦ HybridPolymerAdj p m e.1 e.2 := by rfl

@[simp]
theorem mem_hybridEdgeSet_iff (p m : ℕ) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    e ∈ hybridEdgeSet p m ↔ HybridPolymerAdj p m e.1 e.2 := by
  rw [hybridEdgeSet_def, Finset.mem_filter, Finset.mem_product,
    mem_hybridPolymerVertices_iff, mem_hybridPolymerVertices_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have h' := (hybridPolymerAdj_iff p m e.1 e.2).mp h
    exact ⟨⟨h'.1, h'.2.1⟩, h⟩

/-! ### Directed Paths and Non-Intersecting Multi-Path Configurations -/

/-- A directed path in `G_{p, m}` from `u` to `v`.

A degenerate length-0 path `vertices = [u]` with `u = v` satisfies `chain` vacuously without
requiring `u ∈ hybridPolymerVertices p m`; every path with at least one edge (in particular,
whenever `u ≠ v`) has all vertices in `hybridPolymerVertices p m`. -/
@[ext]
structure HybridDirectedPath (p m : ℕ) (u v : ℤ × ℤ) where
  /-- The nonempty list of vertices visited along the path. -/
  vertices : List (ℤ × ℤ)
  /-- The path starts at `u`. -/
  head_eq : vertices.head? = some u
  /-- The path ends at `v`. -/
  last_eq : vertices.getLast? = some v
  /-- Consecutive vertices are joined by directed edges of `G_{p, m}`. -/
  chain : vertices.IsChain (HybridPolymerAdj p m)

namespace HybridDirectedPath

variable {p m : ℕ} {u v : ℤ × ℤ}

/-- The finite set of vertices visited by a directed path in `G_{p, m}`. -/
def vertexSet (π : HybridDirectedPath p m u v) : Finset (ℤ × ℤ) :=
  π.vertices.toFinset

theorem vertexSet_def (π : HybridDirectedPath p m u v) :
    π.vertexSet = π.vertices.toFinset := by rfl

@[simp]
theorem mem_vertexSet_iff (π : HybridDirectedPath p m u v) (w : ℤ × ℤ) :
    w ∈ π.vertexSet ↔ w ∈ π.vertices := by
  simp [vertexSet_def]

/-- The list of directed edges traversed by a directed path in `G_{p, m}`. -/
def edges (π : HybridDirectedPath p m u v) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  π.vertices.zip π.vertices.tail

theorem edges_def (π : HybridDirectedPath p m u v) :
    π.edges = π.vertices.zip π.vertices.tail := by rfl

private theorem isChain_pairwise_lt {l : List (ℤ × ℤ)}
    (hl : l.IsChain (HybridPolymerAdj p m)) :
    l.Pairwise fun a b ↦ a.1 - a.2 < b.1 - b.2 := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t' =>
      rw [List.isChain_cons_cons] at hl
      have hpw := ih hl.2
      have hab : a.1 - a.2 < b.1 - b.2 := hl.1.strictMono_sub
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hab
      · exact lt_trans hab ((List.pairwise_cons.mp hpw).1 c hc')

/-- All vertices along a directed path in `G_{p, m}` are pairwise distinct. -/
theorem vertices_nodup (π : HybridDirectedPath p m u v) : π.vertices.Nodup := by
  exact (isChain_pairwise_lt π.chain).imp fun {a b} h hab ↦ by rw [hab] at h; exact lt_irrefl _ h

private theorem mem_insert_vertices_of_isChain {l : List (ℤ × ℤ)} {u : ℤ × ℤ}
    (hu : l.head? = some u) (hl : l.IsChain (HybridPolymerAdj p m)) :
    ∀ w ∈ l, w ∈ insert u (hybridPolymerVertices p m) := by
  cases l with
  | nil => simp at hu
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    cases t with
    | nil =>
      intro w hw
      simp only [List.mem_singleton] at hw
      rw [hw]; exact Finset.mem_insert_self _ _
    | cons b t' =>
      intro w hw
      have hpred : ∀ x ∈ a :: b :: t', HybridVertexPred p m x := by
        clear w hw
        induction t' generalizing a b with
        | nil =>
          rw [List.isChain_cons_cons] at hl
          have hadj := (hybridPolymerAdj_iff p m a b).mp hl.1
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hadj.1
          · exact hadj.2.1
        | cons c t'' ih =>
          rw [List.isChain_cons_cons] at hl
          have hadj := (hybridPolymerAdj_iff p m a b).mp hl.1
          intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hadj.1
          · exact ih b c hl.2 x hx'
      exact Finset.mem_insert_of_mem ((mem_hybridPolymerVertices_iff p m w).mpr (hpred w hw))

/-- Every directed edge along a path `π` belongs to `hybridEdgeSet p m`. -/
theorem mem_hybridEdgeSet_of_mem_edges (π : HybridDirectedPath p m u v)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ π.edges) : e ∈ hybridEdgeSet p m := by
  rw [edges_def] at he
  rw [mem_hybridEdgeSet_iff]
  have hgen : ∀ l : List (ℤ × ℤ), l.IsChain (HybridPolymerAdj p m) →
      ∀ e ∈ l.zip l.tail, HybridPolymerAdj p m e.1 e.2 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t' =>
        rw [List.isChain_cons_cons] at hl
        intro e he'
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he'
        rcases he' with rfl | he''
        · exact hl.1
        · exact ih hl.2 e he''
  exact hgen π.vertices π.chain e he

/-- Product of edge weights along a single directed path in `G_{p, m}`. -/
def weight (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ) (π : HybridDirectedPath p m u v) : ℝ :=
  (π.edges.map w).prod

theorem weight_def (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ) (π : HybridDirectedPath p m u v) :
    π.weight w = (π.edges.map w).prod := by rfl

theorem weight_pos {w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ} (hw : ∀ e ∈ hybridEdgeSet p m, 0 < w e)
    (π : HybridDirectedPath p m u v) : 0 < π.weight w := by
  rw [weight_def]
  exact List.prod_pos fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
    exact hw e (π.mem_hybridEdgeSet_of_mem_edges he)

end HybridDirectedPath

instance instDecidableEqHybridDirectedPath (p m : ℕ) (u v : ℤ × ℤ) :
    DecidableEq (HybridDirectedPath p m u v) :=
  fun a b ↦ decidable_of_iff (a.vertices = b.vertices) HybridDirectedPath.ext_iff.symm

/-- The type of directed paths in `G_{p, m}` between fixed endpoints is finite. -/
theorem hybridDirectedPath_finite (p m : ℕ) (u v : ℤ × ℤ) :
    Finite (HybridDirectedPath p m u v) := by
  let S : Finset (ℤ × ℤ) := insert u (hybridPolymerVertices p m)
  let enc : HybridDirectedPath p m u v → Σ k : Fin (S.card + 1), Fin k.val → { w // w ∈ S } :=
    fun π ↦
      have hsub : π.vertices.toFinset ⊆ S := by
        intro w hw
        exact HybridDirectedPath.mem_insert_vertices_of_isChain π.head_eq π.chain w
          (List.mem_toFinset.mp hw)
      have hlen : π.vertices.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup π.vertices_nodup]
        exact Finset.card_le_card hsub
      ⟨⟨π.vertices.length, Nat.lt_succ_of_le hlen⟩,
        fun i ↦ ⟨π.vertices[i.val]'i.isLt,
          hsub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))⟩⟩
  refine Finite.of_injective enc ?_
  intro a b hab
  have hlen : a.vertices.length = b.vertices.length := by
    have h1 := congrArg Sigma.fst hab
    exact congrArg Fin.val h1
  apply HybridDirectedPath.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hsig := Sigma.mk.inj_iff.mp hab
  have hget : ∀ {k₁ k₂ : Fin (S.card + 1)} {f₁ : Fin k₁.val → { w // w ∈ S }}
      {f₂ : Fin k₂.val → { w // w ∈ S }}, k₁ = k₂ → HEq f₁ f₂ →
      ∀ (j : ℕ) (hj₁ : j < k₁.val) (hj₂ : j < k₂.val), f₁ ⟨j, hj₁⟩ = f₂ ⟨j, hj₂⟩ := by
    rintro k _ f₁ f₂ rfl h j hj₁ hj₂
    cases eq_of_heq h
    rfl
  exact congrArg Subtype.val (hget hsig.1 hsig.2 i hi₁ hi₂)

noncomputable instance instFintypeHybridDirectedPath (p m : ℕ) (u v : ℤ × ℤ) :
    Fintype (HybridDirectedPath p m u v) :=
  @Fintype.ofFinite _ (hybridDirectedPath_finite p m u v)

/-- A `p`-tuple of pairwise vertex-disjoint directed paths in `G_{p, m}` connecting the left
boundary sources `(-m, -(j + 1))` to the bottom-right sinks `(p - (j + 1), -m - (j + 1))`. -/
@[ext]
structure HybridNonIntersectingPaths (p m : ℕ) where
  /-- The `p` directed paths indexed by `j : Fin p`. -/
  paths : ∀ j : Fin p,
    HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))
  /-- Distinct paths in the tuple are vertex-disjoint. -/
  disjoint : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → Disjoint (paths j₁).vertexSet (paths j₂).vertexSet

instance instDecidableEqHybridNonIntersectingPaths (p m : ℕ) :
    DecidableEq (HybridNonIntersectingPaths p m) :=
  fun a b ↦ decidable_of_iff (a.paths = b.paths) HybridNonIntersectingPaths.ext_iff.symm

noncomputable instance instFintypeHybridNonIntersectingPaths (p m : ℕ) :
    Fintype (HybridNonIntersectingPaths p m) :=
  @Fintype.ofFinite _ (Finite.of_injective HybridNonIntersectingPaths.paths fun _ _ h ↦
    HybridNonIntersectingPaths.ext h)

instance instMeasurableSpaceHybridNonIntersectingPaths (p m : ℕ) :
    MeasurableSpace (HybridNonIntersectingPaths p m) := ⊤

instance instDiscreteMeasurableSpaceHybridNonIntersectingPaths (p m : ℕ) :
    DiscreteMeasurableSpace (HybridNonIntersectingPaths p m) :=
  ⟨fun _ ↦ trivial⟩

/-! ### Nonemptiness Witness for `HybridNonIntersectingPaths p m` (`1 ≤ p`, `1 ≤ m`) -/

private theorem isChain_map_range {α : Type*} (R : α → α → Prop) (f : ℕ → α) (n : ℕ)
    (hstep : ∀ k, k + 1 < n → R (f k) (f (k + 1))) :
    ((List.range n).map f).IsChain R := by
  have hgen : ∀ a m, (∀ k, k + 1 < m → R (f (a + k)) (f (a + k + 1))) →
      ((List.range' a m).map f).IsChain R := by
    intro a m
    induction m generalizing a with
    | zero => intro _; simp
    | succ m ih =>
      intro hs
      cases m with
      | zero => simp
      | succ m' =>
        simp only [List.range'_succ, List.map_cons, List.isChain_cons_cons]
        refine ⟨?_, ih (a + 1) fun k hk ↦ ?_⟩
        · simpa using hs 0 (by omega)
        · have := hs (k + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  rw [List.range_eq_range']
  exact hgen 0 n (by simpa using hstep)

private theorem isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b t₂ =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hlink a b rfl rfl, h₂⟩
    | cons b t' =>
      rw [List.isChain_cons_cons] at h₁
      simp only [List.cons_append, List.isChain_cons_cons]
      refine ⟨h₁.1, ih h₁.2 fun x y hx hy ↦ hlink x y ?_ hy⟩
      simpa using hx

private def canonicalHybridPath {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (j : Fin p) :
    HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)) :=
  let leftL : List (ℤ × ℤ) :=
    (List.range (m + 1)).map fun k : ℕ ↦ (-(m : ℤ) + (k : ℤ), -((j.val : ℤ) + 1) - (k : ℤ))
  let rightL : List (ℤ × ℤ) :=
    (List.range (p - 1 - j.val)).map fun r : ℕ ↦ ((r : ℤ) + 1, -(m : ℤ) - ((j.val : ℤ) + 1))
  have hleft_pred : ∀ k ≤ m,
      HybridVertexPred p m (-(m : ℤ) + (k : ℤ), -((j.val : ℤ) + 1) - (k : ℤ)) := by
    intro k hk
    rw [hybridVertexPred_iff]
    by_cases hkm : k < m
    · left; dsimp; omega
    · right
      have hkeq : k = m := by omega
      subst hkeq; dsimp; omega
  have hright_pred : ∀ r < p - 1 - j.val,
      HybridVertexPred p m ((r : ℤ) + 1, -(m : ℤ) - ((j.val : ℤ) + 1)) := by
    intro r hr
    rw [hybridVertexPred_iff]; right; dsimp; omega
  have hleft_last : leftL.getLast? = some (0, -(m : ℤ) - ((j.val : ℤ) + 1)) := by
    dsimp only [leftL]
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil]
    · simp only [List.getLast?_singleton, Option.some.injEq]
      exact Prod.ext (by omega) (by omega)
    · simp
  { vertices := leftL ++ rightL
    head_eq := by
      dsimp only [leftL]
      rw [List.head?_append_of_ne_nil]
      · cases m with
        | zero => omega
        | succ m' => simp [List.range_eq_range', List.range'_succ]
      · simp
    last_eq := by
      by_cases hr : p - 1 - j.val = 0
      · have hnil : rightL = [] := by simp [rightL, hr]
        rw [hnil, List.append_nil, hleft_last]
        congr 1
        exact Prod.ext (by omega) rfl
      · have hne : rightL ≠ [] := by simp [rightL, hr]
        rw [List.getLast?_append_of_ne_nil _ hne]
        obtain ⟨q, hq⟩ : ∃ q, p - 1 - j.val = q + 1 := Nat.exists_eq_succ_of_ne_zero hr
        dsimp only [rightL]
        rw [hq, List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)]
        simp only [List.getLast?_singleton, Option.some.injEq]
        exact Prod.ext (by omega) rfl
    chain := by
      refine isChain_append_of_adj ?_ ?_ ?_
      · refine isChain_map_range _ _ _ fun k hk ↦ ?_
        rw [hybridPolymerAdj_iff]
        refine ⟨hleft_pred k (by omega), hleft_pred (k + 1) (by omega),
          Or.inl ⟨by dsimp; omega, ?_⟩⟩
        right; exact Prod.ext (by push_cast; omega) (by push_cast; omega)
      · refine isChain_map_range _ _ _ fun r hr ↦ ?_
        rw [hybridPolymerAdj_iff]
        refine ⟨hright_pred r (by omega), hright_pred (r + 1) (by omega),
          Or.inr ⟨by dsimp; omega, ?_⟩⟩
        right; exact Prod.ext (by push_cast; omega) rfl
      · intro a b ha hb
        rw [hleft_last, Option.some.injEq] at ha
        subst ha
        have hpos : 0 < p - 1 - j.val := by
          by_contra h0
          have hnil : rightL = [] := by simp [rightL]; omega
          rw [hnil] at hb; simp at hb
        obtain ⟨q, hq⟩ : ∃ q, p - 1 - j.val = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hhead : rightL.head? = some (1, -(m : ℤ) - ((j.val : ℤ) + 1)) := by
          simp [rightL, hq, List.range_eq_range', List.range'_succ]
        rw [hhead, Option.some.injEq] at hb
        subst hb
        rw [hybridPolymerAdj_iff]
        refine ⟨?_, ?_, Or.inr ⟨by dsimp; omega, Or.inr (Prod.ext (by norm_num) rfl)⟩⟩
        · have := hleft_pred m le_rfl
          have heq : (-(m : ℤ) + (m : ℤ), -((j.val : ℤ) + 1) - (m : ℤ)) =
              (0, -(m : ℤ) - ((j.val : ℤ) + 1)) := Prod.ext (by omega) (by omega)
          rwa [heq] at this
        · have := hright_pred 0 hpos
          simpa using this }

/-- Canonical non-intersecting `p`-tuple witness in `G_{p, m}` for `1 ≤ p` and `1 ≤ m`. -/
def canonicalHybridNonIntersectingPaths {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    HybridNonIntersectingPaths p m where
  paths j := canonicalHybridPath hp hm j
  disjoint j₁ j₂ hne := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hkey : ∀ (j : Fin p), v ∈ (canonicalHybridPath hp hm j).vertexSet →
        (if v.1 ≤ 0 then v.1 + v.2 else v.2) = -(m : ℤ) - ((j.val : ℤ) + 1) := by
      intro j hv
      rw [HybridDirectedPath.mem_vertexSet_iff] at hv
      dsimp only [canonicalHybridPath] at hv
      rw [List.mem_append] at hv
      rcases hv with hL | hR
      · rcases List.mem_map.mp hL with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        dsimp; rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]; omega
      · rcases List.mem_map.mp hR with ⟨r, hr, rfl⟩
        dsimp; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have e₁ := hkey j₁ hv₁
    have e₂ := hkey j₂ hv₂
    have hj : j₁.val = j₂.val := by omega
    exact hne (Fin.ext hj)

/-- Definitional vertex-list unfolding of `canonicalHybridNonIntersectingPaths`. -/
theorem canonicalHybridNonIntersectingPaths_def {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (j : Fin p) :
    ((canonicalHybridNonIntersectingPaths hp hm).paths j).vertices =
      ((List.range (m + 1)).map fun k : ℕ ↦
        (-(m : ℤ) + (k : ℤ), -((j.val : ℤ) + 1) - (k : ℤ))) ++
        ((List.range (p - 1 - j.val)).map fun r : ℕ ↦
          ((r : ℤ) + 1, -(m : ℤ) - ((j.val : ℤ) + 1))) := by
  rfl

theorem nonempty_hybridNonIntersectingPaths {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    Nonempty (HybridNonIntersectingPaths p m) :=
  ⟨canonicalHybridNonIntersectingPaths hp hm⟩

/-! ### Y-Axis Intersection Statistic and Polymer Slice -/

private theorem exists_fst_zero_of_isChain {p m : ℕ} {l : List (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hhead : l.head? = some u) (hlast : l.getLast? = some v)
    (hchain : l.IsChain (HybridPolymerAdj p m)) (hu : u.1 ≤ 0) (hv : 0 ≤ v.1) :
    ∃ y : ℤ, (0, y) ∈ l := by
  induction l generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have ha0 : a.1 = 0 := by omega
      exact ⟨a.2, by rw [← ha0]; simp⟩
    | cons b t' =>
      by_cases ha0 : a.1 = 0
      · exact ⟨a.2, by rw [← ha0]; simp⟩
      · rw [List.isChain_cons_cons] at hchain
        have hb : b.1 ≤ 0 := by
          have := hchain.1.fst_le_succ
          omega
        have hlast' : (b :: t').getLast? = some v := by simpa using hlast
        rcases ih rfl hlast' hchain.2 hb with ⟨y, hy⟩
        exact ⟨y, List.mem_cons_of_mem a hy⟩

/-- Every directed path connecting a left source to a bottom-right sink intersects the `y`-axis
at some vertex `(0, -y)` with `1 ≤ y ≤ m + p`. -/
theorem exists_yAxisHit_mem {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦ (0, -(y : ℤ)) ∈ π.vertexSet).Nonempty := by
  rcases exists_fst_zero_of_isChain π.head_eq π.last_eq π.chain (by dsimp; omega)
      (by dsimp; omega) with ⟨y, hy⟩
  have hmem_v : (0, y) ∈ hybridPolymerVertices p m := by
    have hmem_ins := HybridDirectedPath.mem_insert_vertices_of_isChain π.head_eq π.chain
      (0, y) hy
    rw [Finset.mem_insert] at hmem_ins
    rcases hmem_ins with heq | hmem
    · exfalso
      have h1 := congrArg Prod.fst heq
      dsimp at h1; omega
    · exact hmem
  have hpred := (mem_hybridPolymerVertices_iff p m (0, y)).mp hmem_v
  rw [hybridVertexPred_iff] at hpred
  have hy_bounds : -(m : ℤ) - p ≤ y ∧ y ≤ -1 := by
    rcases hpred with ⟨_, _, h1, h2, _⟩ | ⟨h1, h2, _, _⟩ <;> exact ⟨h1, h2⟩
  refine ⟨(-y).toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [HybridDirectedPath.mem_vertexSet_iff]
  have hy_eq : -((-y).toNat : ℤ) = y := by omega
  rwa [hy_eq]

/-- Minimum `y ∈ {1, …, m + p}` such that `(0, -y)` is visited by the directed path `π`. -/
def hybridPathYAxisHit {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) : ℕ :=
  ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦ (0, -(y : ℤ)) ∈ π.vertexSet).min'
    (exists_yAxisHit_mem hm π)

theorem hybridPathYAxisHit_def {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    hybridPathYAxisHit hm π =
      ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦ (0, -(y : ℤ)) ∈ π.vertexSet).min'
        (exists_yAxisHit_mem hm π) := by rfl

theorem hybridPathYAxisHit_mem_Icc {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    hybridPathYAxisHit hm π ∈ Finset.Icc 1 (m + p) := by
  rw [hybridPathYAxisHit_def]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦ (0, -(y : ℤ)) ∈ π.vertexSet)
      (exists_yAxisHit_mem hm π))).1

theorem hybridPathYAxisHit_mem_vertexSet {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    (0, -(hybridPathYAxisHit hm π : ℤ)) ∈ π.vertexSet := by
  rw [hybridPathYAxisHit_def]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦ (0, -(y : ℤ)) ∈ π.vertexSet)
      (exists_yAxisHit_mem hm π))).2

theorem hybridPathYAxisHit_le_of_mem {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    {y : ℕ} (hy : y ∈ Finset.Icc 1 (m + p)) (hmem : (0, -(y : ℤ)) ∈ π.vertexSet) :
    hybridPathYAxisHit hm π ≤ y := by
  rw [hybridPathYAxisHit_def]
  exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hmem⟩)

/-- The `p`-element subset of `{1, …, m + p}` recording the minimal `y`-axis intersection heights
of a non-intersecting `p`-tuple of paths in `G_{p, m}`. -/
def hybridPolymerSlice {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m) : Finset ℕ :=
  Finset.univ.image fun j : Fin p ↦ hybridPathYAxisHit hm (πs.paths j)

theorem hybridPolymerSlice_def {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m) :
    hybridPolymerSlice hm πs =
      Finset.univ.image fun j : Fin p ↦ hybridPathYAxisHit hm (πs.paths j) := by rfl

theorem hybridPolymerSlice_subset {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m) :
    hybridPolymerSlice hm πs ⊆ Finset.Icc 1 (m + p) := by
  intro y hy
  rw [hybridPolymerSlice_def, Finset.mem_image] at hy
  rcases hy with ⟨j, _, rfl⟩
  exact hybridPathYAxisHit_mem_Icc hm (πs.paths j)

theorem card_hybridPolymerSlice {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m) :
    (hybridPolymerSlice hm πs).card = p := by
  rw [hybridPolymerSlice_def, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ heq
    dsimp only at heq
    by_contra hne
    have hdisj := Finset.disjoint_left.mp (πs.disjoint j₁ j₂ hne)
    have h1 := hybridPathYAxisHit_mem_vertexSet hm (πs.paths j₁)
    have h2 := hybridPathYAxisHit_mem_vertexSet hm (πs.paths j₂)
    rw [heq] at h1
    exact hdisj h1 h2

/-! ### General Hybrid Multi-Path Polymer Weights, Partition Function, and Measures -/

/-- Total weight of a non-intersecting `p`-tuple `πs` in edge environment `w`. -/
def hybridPolymerWeight {p m : ℕ} (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ)
    (πs : HybridNonIntersectingPaths p m) : ℝ :=
  ∏ j : Fin p, (πs.paths j).weight w

theorem hybridPolymerWeight_def {p m : ℕ} (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ)
    (πs : HybridNonIntersectingPaths p m) :
    hybridPolymerWeight w πs = ∏ j : Fin p, (πs.paths j).weight w := by rfl

/-- Partition function of the hybrid multi-path polymer on `G_{p, m}`. -/
noncomputable def hybridPolymerPartitionFn (p m : ℕ) (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ) : ℝ :=
  ∑ πs : HybridNonIntersectingPaths p m, hybridPolymerWeight w πs

theorem hybridPolymerPartitionFn_def (p m : ℕ) (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ) :
    hybridPolymerPartitionFn p m w =
      ∑ πs : HybridNonIntersectingPaths p m, hybridPolymerWeight w πs := by rfl

/-- Quenched probability of a non-intersecting `p`-tuple `πs` in edge environment `w`. -/
noncomputable def hybridPolymerQuenchedProb (p m : ℕ) (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ)
    (πs : HybridNonIntersectingPaths p m) : ℝ :=
  hybridPolymerWeight w πs / hybridPolymerPartitionFn p m w

theorem hybridPolymerQuenchedProb_def (p m : ℕ) (w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ)
    (πs : HybridNonIntersectingPaths p m) :
    hybridPolymerQuenchedProb p m w πs =
      hybridPolymerWeight w πs / hybridPolymerPartitionFn p m w := by rfl

/-- Annealed probability of a non-intersecting `p`-tuple `πs` under an edge-environment law `μ`. -/
noncomputable def hybridPolymerAnnealedProb (p m : ℕ) (μ : Measure ((ℤ × ℤ) × (ℤ × ℤ) → ℝ))
    (πs : HybridNonIntersectingPaths p m) : ℝ :=
  ∫ w, hybridPolymerQuenchedProb p m w πs ∂μ

theorem hybridPolymerAnnealedProb_def (p m : ℕ) (μ : Measure ((ℤ × ℤ) × (ℤ × ℤ) → ℝ))
    (πs : HybridNonIntersectingPaths p m) :
    hybridPolymerAnnealedProb p m μ πs = ∫ w, hybridPolymerQuenchedProb p m w πs ∂μ := by rfl

/-- Annealed probability measure on `HybridNonIntersectingPaths p m` induced by an
edge-environment law `μ`. -/
noncomputable def hybridPolymerAnnealedMeasure (p m : ℕ) (μ : Measure ((ℤ × ℤ) × (ℤ × ℤ) → ℝ)) :
    Measure (HybridNonIntersectingPaths p m) :=
  Measure.sum fun πs ↦
    ENNReal.ofReal (hybridPolymerAnnealedProb p m μ πs) • Measure.dirac πs

theorem hybridPolymerAnnealedMeasure_def (p m : ℕ) (μ : Measure ((ℤ × ℤ) × (ℤ × ℤ) → ℝ)) :
    hybridPolymerAnnealedMeasure p m μ =
      Measure.sum fun πs ↦
        ENNReal.ofReal (hybridPolymerAnnealedProb p m μ πs) • Measure.dirac πs := by rfl

theorem hybridPolymerWeight_pos {p m : ℕ} {w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ}
    (hw : ∀ e ∈ hybridEdgeSet p m, 0 < w e) (πs : HybridNonIntersectingPaths p m) :
    0 < hybridPolymerWeight w πs := by
  rw [hybridPolymerWeight_def]
  exact Finset.prod_pos fun j _ ↦ (πs.paths j).weight_pos hw

theorem hybridPolymerPartitionFn_pos {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ} (hw : ∀ e ∈ hybridEdgeSet p m, 0 < w e) :
    0 < hybridPolymerPartitionFn p m w := by
  rw [hybridPolymerPartitionFn_def]
  have : Nonempty (HybridNonIntersectingPaths p m) := nonempty_hybridNonIntersectingPaths hp hm
  exact Finset.sum_pos (fun πs _ ↦ hybridPolymerWeight_pos hw πs) Finset.univ_nonempty

theorem hybridPolymerQuenchedProb_nonneg {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ} (hw : ∀ e ∈ hybridEdgeSet p m, 0 < w e)
    (πs : HybridNonIntersectingPaths p m) : 0 ≤ hybridPolymerQuenchedProb p m w πs :=
  div_nonneg (hybridPolymerWeight_pos hw πs).le (hybridPolymerPartitionFn_pos hp hm hw).le

theorem hybridPolymerQuenchedProb_le_one {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ} (hw : ∀ e ∈ hybridEdgeSet p m, 0 < w e)
    (πs : HybridNonIntersectingPaths p m) : hybridPolymerQuenchedProb p m w πs ≤ 1 := by
  rw [hybridPolymerQuenchedProb_def, div_le_one (hybridPolymerPartitionFn_pos hp hm hw),
    hybridPolymerPartitionFn_def]
  exact Finset.single_le_sum (fun πs' _ ↦ (hybridPolymerWeight_pos hw πs').le) (Finset.mem_univ πs)

theorem sum_hybridPolymerQuenchedProb {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {w : (ℤ × ℤ) × (ℤ × ℤ) → ℝ} (hw : ∀ e ∈ hybridEdgeSet p m, 0 < w e) :
    ∑ πs : HybridNonIntersectingPaths p m, hybridPolymerQuenchedProb p m w πs = 1 := by
  simp only [hybridPolymerQuenchedProb_def, ← Finset.sum_div, ← hybridPolymerPartitionFn_def]
  exact div_self (hybridPolymerPartitionFn_pos hp hm hw).ne'

private theorem ae_all_pi_hybrid {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {P : ι → ℝ → Prop}
    (hP : ∀ i, ∀ᵐ x ∂ν i, P i x) :
    ∀ᵐ ω ∂Measure.pi ν, ∀ i, P i (ω i) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hP i)

private theorem isProbabilityMeasure_vertexDriven {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (ew : (HybridVertex p m → ℝ) → (ℤ × ℤ) × (ℤ × ℤ) → ℝ)
    (hew_meas : ∀ e : (ℤ × ℤ) × (ℤ × ℤ), Measurable fun ω ↦ ew ω e)
    (μ : Measure (HybridVertex p m → ℝ)) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ ω ∂μ, ∀ e ∈ hybridEdgeSet p m, 0 < ew ω e) :
    IsProbabilityMeasure (Measure.sum fun πs : HybridNonIntersectingPaths p m ↦
      ENNReal.ofReal (∫ ω, hybridPolymerQuenchedProb p m (ew ω) πs ∂μ) • Measure.dirac πs) := by
  have hm_list : ∀ l : List ((ℤ × ℤ) × (ℤ × ℤ)), Measurable fun ω ↦ (l.map (ew ω)).prod := by
    intro l
    induction l with
    | nil => simp [measurable_const]
    | cons e t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hew_meas e).mul ih
  have hm_w : ∀ πs : HybridNonIntersectingPaths p m,
      Measurable fun ω ↦ hybridPolymerWeight (ew ω) πs := fun πs ↦ by
    simp only [hybridPolymerWeight_def]
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    simp only [HybridDirectedPath.weight_def]
    exact hm_list (πs.paths j).edges
  have hm_Z : Measurable fun ω ↦ hybridPolymerPartitionFn p m (ew ω) := by
    simp only [hybridPolymerPartitionFn_def]
    exact Finset.measurable_sum _ fun πs _ ↦ hm_w πs
  have hm_q : ∀ πs : HybridNonIntersectingPaths p m,
      Measurable fun ω ↦ hybridPolymerQuenchedProb p m (ew ω) πs := fun πs ↦
    (hm_w πs).div hm_Z
  have hint : ∀ πs : HybridNonIntersectingPaths p m,
      Integrable (fun ω ↦ hybridPolymerQuenchedProb p m (ew ω) πs) μ := fun πs ↦ by
    refine Integrable.of_bound (hm_q πs).aestronglyMeasurable 1 ?_
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hybridPolymerQuenchedProb_nonneg hp hm hω πs)]
    exact hybridPolymerQuenchedProb_le_one hp hm hω πs
  have hnn : ∀ πs : HybridNonIntersectingPaths p m,
      0 ≤ ∫ ω, hybridPolymerQuenchedProb p m (ew ω) πs ∂μ := fun πs ↦
    integral_nonneg_of_ae (hpos.mono fun ω hω ↦ hybridPolymerQuenchedProb_nonneg hp hm hω πs)
  have hsum : ∑ πs : HybridNonIntersectingPaths p m,
      ∫ ω, hybridPolymerQuenchedProb p m (ew ω) πs ∂μ = 1 := by
    rw [← integral_finsetSum _ fun πs _ ↦ hint πs]
    have hae : (fun ω ↦ ∑ πs, hybridPolymerQuenchedProb p m (ew ω) πs) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hpos.mono fun ω hω ↦ sum_hybridPolymerQuenchedProb hp hm hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun πs _ ↦ hnn πs), hsum, ENNReal.ofReal_one]

/-! ### The `β-Γ` Multi-Path Polymer -/

/-- Edge weight assignment of the `β-Γ` polymer from vertex variables `ω : HybridVertex p m → ℝ`:
left vertices `(x ≤ -1)` assign `ω(v)` to `(x, y) → (x + 1, y)` and `1 - ω(v)` to
`(x, y) → (x + 1, y - 1)`; right vertices `(x ≥ 0)` assign `ω(v)` to `(x, y) → (x + 1, y)` and
`1` to `(x, y) → (x, y - 1)`. -/
def betaGammaEdgeWeight {p m : ℕ} (ω : HybridVertex p m → ℝ) (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
  if hu : e.1 ∈ hybridPolymerVertices p m then
    if e.1.1 ≤ -1 then
      if e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
      else if e.2 = (e.1.1 + 1, e.1.2 - 1) then 1 - ω ⟨e.1, hu⟩
      else 0
    else
      if e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
      else if e.2 = (e.1.1, e.1.2 - 1) then 1
      else 0
  else 0

theorem betaGammaEdgeWeight_def {p m : ℕ} (ω : HybridVertex p m → ℝ) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    betaGammaEdgeWeight ω e =
      if hu : e.1 ∈ hybridPolymerVertices p m then
        if e.1.1 ≤ -1 then
          if e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
          else if e.2 = (e.1.1 + 1, e.1.2 - 1) then 1 - ω ⟨e.1, hu⟩
          else 0
        else
          if e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
          else if e.2 = (e.1.1, e.1.2 - 1) then 1
          else 0
      else 0 := by rfl

private theorem measurable_betaGammaEdgeWeight {p m : ℕ} (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    Measurable fun ω : HybridVertex p m → ℝ ↦ betaGammaEdgeWeight ω e := by
  simp only [betaGammaEdgeWeight_def]
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const.sub (measurable_pi_apply _)
  · exact measurable_const
  · exact measurable_pi_apply _
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

/-- Vertex distribution of the inhomogeneous `β-Γ` polymer with parameters
`τ : Fin m → ℝ`, `η ξ : Fin (m + p) → ℝ`. Using 0-based `Fin` indices, the 1-based parameters
`τ(-x)`, `η(-y)`, `ξ(-x - y - 1)` (left), and `ξ(x - y)` (right) correspond to
`(-x - 1).toNat`, `(-y - 1).toNat`, `(-x - y - 2).toNat`, and `(x - y - 1).toNat`. -/
@[expose]
noncomputable def betaGammaVertexLaw {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ)
    (v : HybridVertex p m) : Measure ℝ :=
  have hv := (mem_hybridPolymerVertices_iff p m v.val).mp v.property
  if hx : v.val.1 ≤ -1 then
    have hL : -(m : ℤ) ≤ v.val.1 ∧ v.val.1 ≤ -1 ∧ -(m : ℤ) - p ≤ v.val.2 ∧ v.val.2 ≤ -1 ∧
        -(m : ℤ) - p ≤ v.val.1 + v.val.2 := by
      rw [hybridVertexPred_iff] at hv
      rcases hv with h | h
      · exact h
      · omega
    betaMeasure
      (η ⟨(-v.val.2 - 1).toNat, by omega⟩ + τ ⟨(-v.val.1 - 1).toNat, by omega⟩)
      (ξ ⟨(-v.val.1 - v.val.2 - 2).toNat, by omega⟩ - τ ⟨(-v.val.1 - 1).toNat, by omega⟩)
  else
    have hR : -(m : ℤ) - p ≤ v.val.2 ∧ v.val.2 ≤ -1 ∧ 0 ≤ v.val.1 ∧
        v.val.1 ≤ min ((p : ℤ) - 1) (v.val.2 + m + p) := by
      rw [hybridVertexPred_iff] at hv
      rcases hv with h | h
      · omega
      · exact h
    have hmin := le_min_iff.mp hR.2.2.2
    gammaMeasure
      (η ⟨(-v.val.2 - 1).toNat, by omega⟩ + ξ ⟨(v.val.1 - v.val.2 - 1).toNat, by omega⟩) 1

/-- Unfolding of `betaGammaVertexLaw` at a left vertex `x ≤ -1`. -/
theorem betaGammaVertexLaw_of_left {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ)
    (v : HybridVertex p m) (hx : v.val.1 ≤ -1)
    (h1 : (-v.val.2 - 1).toNat < m + p) (h2 : (-v.val.1 - 1).toNat < m)
    (h3 : (-v.val.1 - v.val.2 - 2).toNat < m + p) :
    betaGammaVertexLaw τ η ξ v =
      betaMeasure (η ⟨(-v.val.2 - 1).toNat, h1⟩ + τ ⟨(-v.val.1 - 1).toNat, h2⟩)
        (ξ ⟨(-v.val.1 - v.val.2 - 2).toNat, h3⟩ - τ ⟨(-v.val.1 - 1).toNat, h2⟩) := by
  unfold betaGammaVertexLaw
  simp only [hx, dite_true]

/-- Unfolding of `betaGammaVertexLaw` at a right vertex `0 ≤ x`. -/
theorem betaGammaVertexLaw_of_right {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ)
    (v : HybridVertex p m) (hx : 0 ≤ v.val.1)
    (h1 : (-v.val.2 - 1).toNat < m + p) (h2 : (v.val.1 - v.val.2 - 1).toNat < m + p) :
    betaGammaVertexLaw τ η ξ v =
      gammaMeasure
        (η ⟨(-v.val.2 - 1).toNat, h1⟩ + ξ ⟨(v.val.1 - v.val.2 - 1).toNat, h2⟩) 1 := by
  unfold betaGammaVertexLaw
  have hnx : ¬ v.val.1 ≤ -1 := by omega
  simp only [hnx, dite_false]

/-- Independent vertex-environment measure of the inhomogeneous `β-Γ` polymer. -/
noncomputable def betaGammaEnvMeasure {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ) :
    Measure (HybridVertex p m → ℝ) :=
  Measure.pi (betaGammaVertexLaw τ η ξ)

theorem betaGammaEnvMeasure_def {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ) :
    betaGammaEnvMeasure τ η ξ = Measure.pi (betaGammaVertexLaw τ η ξ) := by rfl

/-- Annealed path probability of the inhomogeneous `β-Γ` polymer. -/
noncomputable def betaGammaAnnealedProb {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ)
    (πs : HybridNonIntersectingPaths p m) : ℝ :=
  ∫ ω, hybridPolymerQuenchedProb p m (betaGammaEdgeWeight ω) πs ∂betaGammaEnvMeasure τ η ξ

theorem betaGammaAnnealedProb_def {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ)
    (πs : HybridNonIntersectingPaths p m) :
    betaGammaAnnealedProb τ η ξ πs =
      ∫ ω, hybridPolymerQuenchedProb p m (betaGammaEdgeWeight ω) πs
        ∂betaGammaEnvMeasure τ η ξ := by rfl

/-- Annealed multi-path measure of the inhomogeneous `β-Γ` polymer. -/
noncomputable def betaGammaAnnealedMeasure {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ) :
    Measure (HybridNonIntersectingPaths p m) :=
  Measure.sum fun πs ↦ ENNReal.ofReal (betaGammaAnnealedProb τ η ξ πs) • Measure.dirac πs

theorem betaGammaAnnealedMeasure_def {p m : ℕ} (τ : Fin m → ℝ) (η ξ : Fin (m + p) → ℝ) :
    betaGammaAnnealedMeasure τ η ξ =
      Measure.sum fun πs ↦
        ENNReal.ofReal (betaGammaAnnealedProb τ η ξ πs) • Measure.dirac πs := by rfl

theorem isProbabilityMeasure_betaGammaEnvMeasure {p m : ℕ} {τ : Fin m → ℝ}
    {η ξ : Fin (m + p) → ℝ}
    (h1 : ∀ j i, 0 < η j + τ i) (h2 : ∀ j i, 0 < ξ j - τ i) (h3 : ∀ j j', 0 < η j + ξ j') :
    IsProbabilityMeasure (betaGammaEnvMeasure τ η ξ) := by
  rw [betaGammaEnvMeasure_def]
  have : ∀ v : HybridVertex p m, IsProbabilityMeasure (betaGammaVertexLaw τ η ξ v) := fun v ↦ by
    unfold betaGammaVertexLaw
    split_ifs
    · exact isProbabilityMeasureBeta (h1 _ _) (h2 _ _)
    · exact isProbabilityMeasure_gammaMeasure (h3 _ _) zero_lt_one
  infer_instance

theorem isProbabilityMeasure_betaGammaAnnealedMeasure {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {τ : Fin m → ℝ} {η ξ : Fin (m + p) → ℝ}
    (h1 : ∀ j i, 0 < η j + τ i) (h2 : ∀ j i, 0 < ξ j - τ i) (h3 : ∀ j j', 0 < η j + ξ j') :
    IsProbabilityMeasure (betaGammaAnnealedMeasure τ η ξ) := by
  rw [betaGammaAnnealedMeasure_def]
  simp only [betaGammaAnnealedProb_def]
  have := isProbabilityMeasure_betaGammaEnvMeasure h1 h2 h3
  have hae_v : ∀ᵐ ω ∂betaGammaEnvMeasure τ η ξ, ∀ v : HybridVertex p m,
      if v.val.1 ≤ -1 then ω v ∈ Set.Ioo (0 : ℝ) 1 else 0 < ω v := by
    rw [betaGammaEnvMeasure_def]
    have : ∀ v : HybridVertex p m, IsProbabilityMeasure (betaGammaVertexLaw τ η ξ v) := fun v ↦ by
      unfold betaGammaVertexLaw
      split_ifs
      · exact isProbabilityMeasureBeta (h1 _ _) (h2 _ _)
      · exact isProbabilityMeasure_gammaMeasure (h3 _ _) zero_lt_one
    refine ae_all_pi_hybrid (ν := betaGammaVertexLaw τ η ξ)
      (P := fun v x ↦ if v.val.1 ≤ -1 then x ∈ Set.Ioo (0 : ℝ) 1 else 0 < x) fun v ↦ ?_
    unfold betaGammaVertexLaw
    split_ifs with hx
    · exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
    · exact TauCeti.Probability.ae_pos_gammaMeasure _ _
  have hpos : ∀ᵐ ω ∂betaGammaEnvMeasure τ η ξ,
      ∀ e ∈ hybridEdgeSet p m, 0 < betaGammaEdgeWeight ω e := by
    filter_upwards [hae_v] with ω hω e he
    rw [mem_hybridEdgeSet_iff, hybridPolymerAdj_iff] at he
    have hu : e.1 ∈ hybridPolymerVertices p m := (mem_hybridPolymerVertices_iff p m e.1).mpr he.1
    rw [betaGammaEdgeWeight_def]
    simp only [hu, dite_true]
    have hv := hω ⟨e.1, hu⟩
    rcases he.2.2 with ⟨hx, hstep | hstep⟩ | ⟨hx, hstep | hstep⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)] at hv ⊢
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hstep).elim)]; exact hv.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)] at hv ⊢
      have hne : e.2 ≠ (e.1.1 + 1, e.1.2) := by
        rw [hstep]; intro h; have := congrArg Prod.snd h; dsimp at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hstep).elim)]
      linarith [hv.2]
    · have hnx : ¬ e.1.1 ≤ -1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnx h).elim)] at hv ⊢
      have hne : e.2 ≠ (e.1.1 + 1, e.1.2) := by
        rw [hstep]; intro h; have := congrArg Prod.fst h; dsimp at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hstep).elim)]
      exact zero_lt_one
    · have hnx : ¬ e.1.1 ≤ -1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnx h).elim)] at hv ⊢
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hstep).elim)]; exact hv
  exact isProbabilityMeasure_vertexDriven hp hm betaGammaEdgeWeight
    measurable_betaGammaEdgeWeight (betaGammaEnvMeasure τ η ξ) hpos

/-- Homogeneous specialization of the `β-Γ` polymer environment measure: `Beta(α, β)` on left
vertices (`x ≤ -1`) and `Gamma(α + β, 1)` on right vertices (`x ≥ 0`). -/
noncomputable def betaGammaHomEnvMeasure (p m : ℕ) (α β : ℝ) : Measure (HybridVertex p m → ℝ) :=
  betaGammaEnvMeasure (fun _ : Fin m ↦ (0 : ℝ)) (fun _ : Fin (m + p) ↦ α)
    (fun _ : Fin (m + p) ↦ β)

theorem betaGammaHomEnvMeasure_def (p m : ℕ) (α β : ℝ) :
    betaGammaHomEnvMeasure p m α β =
      betaGammaEnvMeasure (fun _ : Fin m ↦ (0 : ℝ)) (fun _ : Fin (m + p) ↦ α)
        (fun _ : Fin (m + p) ↦ β) := by rfl

/-- Annealed multi-path measure of the homogeneous `β-Γ` polymer. -/
noncomputable def betaGammaHomAnnealedMeasure (p m : ℕ) (α β : ℝ) :
    Measure (HybridNonIntersectingPaths p m) :=
  betaGammaAnnealedMeasure (fun _ : Fin m ↦ (0 : ℝ)) (fun _ : Fin (m + p) ↦ α)
    (fun _ : Fin (m + p) ↦ β)

theorem betaGammaHomAnnealedMeasure_def (p m : ℕ) (α β : ℝ) :
    betaGammaHomAnnealedMeasure p m α β =
      betaGammaAnnealedMeasure (fun _ : Fin m ↦ (0 : ℝ)) (fun _ : Fin (m + p) ↦ α)
        (fun _ : Fin (m + p) ↦ β) := by rfl

theorem isProbabilityMeasure_betaGammaHomAnnealedMeasure {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaGammaHomAnnealedMeasure p m α β) := by
  rw [betaGammaHomAnnealedMeasure_def]
  exact isProbabilityMeasure_betaGammaAnnealedMeasure hp hm
    (fun _ _ ↦ by simpa using hα) (fun _ _ ↦ by simpa using hβ) (fun _ _ ↦ add_pos hα hβ)

/-! ### The `Γ log Γ` Multi-Path Polymer -/

/-- Edge weight assignment of the `Γ log Γ` polymer from vertex variables
`ω : HybridVertex p m → ℝ`: left vertices (`x ≤ -1`) assign `ω(v)` to `(x, y) → (x + 1, y)` and
`1` to `(x, y) → (x + 1, y - 1)`; right vertices (`x ≥ 0`) assign `ω(v)` to both outgoing edges
`(x, y) → (x, y - 1)` and `(x, y) → (x + 1, y)`. -/
def gammaLogGammaEdgeWeight {p m : ℕ} (ω : HybridVertex p m → ℝ) (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
  if hu : e.1 ∈ hybridPolymerVertices p m then
    if e.1.1 ≤ -1 then
      if e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
      else if e.2 = (e.1.1 + 1, e.1.2 - 1) then 1
      else 0
    else
      if e.2 = (e.1.1, e.1.2 - 1) ∨ e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
      else 0
  else 0

theorem gammaLogGammaEdgeWeight_def {p m : ℕ} (ω : HybridVertex p m → ℝ)
    (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    gammaLogGammaEdgeWeight ω e =
      if hu : e.1 ∈ hybridPolymerVertices p m then
        if e.1.1 ≤ -1 then
          if e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
          else if e.2 = (e.1.1 + 1, e.1.2 - 1) then 1
          else 0
        else
          if e.2 = (e.1.1, e.1.2 - 1) ∨ e.2 = (e.1.1 + 1, e.1.2) then ω ⟨e.1, hu⟩
          else 0
      else 0 := by rfl

private theorem measurable_gammaLogGammaEdgeWeight {p m : ℕ} (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    Measurable fun ω : HybridVertex p m → ℝ ↦ gammaLogGammaEdgeWeight ω e := by
  simp only [gammaLogGammaEdgeWeight_def]
  split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const

/-- Vertex distribution of the `Γ log Γ` polymer with parameters `ψ : Fin m → ℝ`,
`φ : Fin p → ℝ` (indexing `φ_{1 - p + x}` via `x.toNat`), and `θ : Fin (m + p) → ℝ`. -/
@[expose]
noncomputable def gammaLogGammaVertexLaw {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) (v : HybridVertex p m) : Measure ℝ :=
  have hv := (mem_hybridPolymerVertices_iff p m v.val).mp v.property
  if hx : v.val.1 ≤ -1 then
    have hL : -(m : ℤ) ≤ v.val.1 ∧ v.val.1 ≤ -1 ∧ -(m : ℤ) - p ≤ v.val.2 ∧ v.val.2 ≤ -1 ∧
        -(m : ℤ) - p ≤ v.val.1 + v.val.2 := by
      rw [hybridVertexPred_iff] at hv
      rcases hv with h | h
      · exact h
      · omega
    gammaMeasure
      (ψ ⟨(m + v.val.1).toNat, by omega⟩ + θ ⟨(-v.val.2 - 1).toNat, by omega⟩) 1
  else
    have hR : -(m : ℤ) - p ≤ v.val.2 ∧ v.val.2 ≤ -1 ∧ 0 ≤ v.val.1 ∧
        v.val.1 ≤ min ((p : ℤ) - 1) (v.val.2 + m + p) := by
      rw [hybridVertexPred_iff] at hv
      rcases hv with h | h
      · omega
      · exact h
    have hmin := le_min_iff.mp hR.2.2.2
    TauCeti.Probability.inverseGammaMeasure
      (φ ⟨v.val.1.toNat, by omega⟩ - θ ⟨(-v.val.2 - 1).toNat, by omega⟩) 1

/-- Unfolding of `gammaLogGammaVertexLaw` at a left vertex `x ≤ -1`. -/
theorem gammaLogGammaVertexLaw_of_left {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) (v : HybridVertex p m) (hx : v.val.1 ≤ -1)
    (h1 : (m + v.val.1).toNat < m) (h2 : (-v.val.2 - 1).toNat < m + p) :
    gammaLogGammaVertexLaw ψ φ θ v =
      gammaMeasure (ψ ⟨(m + v.val.1).toNat, h1⟩ + θ ⟨(-v.val.2 - 1).toNat, h2⟩) 1 := by
  unfold gammaLogGammaVertexLaw
  simp only [hx, dite_true]

/-- Unfolding of `gammaLogGammaVertexLaw` at a right vertex `0 ≤ x`. -/
theorem gammaLogGammaVertexLaw_of_right {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) (v : HybridVertex p m) (hx : 0 ≤ v.val.1)
    (h1 : v.val.1.toNat < p) (h2 : (-v.val.2 - 1).toNat < m + p) :
    gammaLogGammaVertexLaw ψ φ θ v =
      TauCeti.Probability.inverseGammaMeasure
        (φ ⟨v.val.1.toNat, h1⟩ - θ ⟨(-v.val.2 - 1).toNat, h2⟩) 1 := by
  unfold gammaLogGammaVertexLaw
  have hnx : ¬ v.val.1 ≤ -1 := by omega
  simp only [hnx, dite_false]

/-- Independent vertex-environment measure of the `Γ log Γ` polymer. -/
noncomputable def gammaLogGammaEnvMeasure {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) : Measure (HybridVertex p m → ℝ) :=
  Measure.pi (gammaLogGammaVertexLaw ψ φ θ)

theorem gammaLogGammaEnvMeasure_def {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) :
    gammaLogGammaEnvMeasure ψ φ θ = Measure.pi (gammaLogGammaVertexLaw ψ φ θ) := by rfl

/-- Annealed path probability of the `Γ log Γ` polymer. -/
noncomputable def gammaLogGammaAnnealedProb {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) (πs : HybridNonIntersectingPaths p m) : ℝ :=
  ∫ ω, hybridPolymerQuenchedProb p m (gammaLogGammaEdgeWeight ω) πs
    ∂gammaLogGammaEnvMeasure ψ φ θ

theorem gammaLogGammaAnnealedProb_def {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) (πs : HybridNonIntersectingPaths p m) :
    gammaLogGammaAnnealedProb ψ φ θ πs =
      ∫ ω, hybridPolymerQuenchedProb p m (gammaLogGammaEdgeWeight ω) πs
        ∂gammaLogGammaEnvMeasure ψ φ θ := by rfl

/-- Annealed multi-path measure of the `Γ log Γ` polymer. -/
noncomputable def gammaLogGammaAnnealedMeasure {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) : Measure (HybridNonIntersectingPaths p m) :=
  Measure.sum fun πs ↦
    ENNReal.ofReal (gammaLogGammaAnnealedProb ψ φ θ πs) • Measure.dirac πs

theorem gammaLogGammaAnnealedMeasure_def {p m : ℕ} (ψ : Fin m → ℝ) (φ : Fin p → ℝ)
    (θ : Fin (m + p) → ℝ) :
    gammaLogGammaAnnealedMeasure ψ φ θ =
      Measure.sum fun πs ↦
        ENNReal.ofReal (gammaLogGammaAnnealedProb ψ φ θ πs) • Measure.dirac πs := by rfl

theorem isProbabilityMeasure_gammaLogGammaEnvMeasure {p m : ℕ} {ψ : Fin m → ℝ}
    {φ : Fin p → ℝ} {θ : Fin (m + p) → ℝ}
    (h1 : ∀ j i, 0 < ψ j + θ i) (h2 : ∀ k i, 0 < φ k - θ i) :
    IsProbabilityMeasure (gammaLogGammaEnvMeasure ψ φ θ) := by
  rw [gammaLogGammaEnvMeasure_def]
  have : ∀ v : HybridVertex p m, IsProbabilityMeasure (gammaLogGammaVertexLaw ψ φ θ v) :=
    fun v ↦ by
      unfold gammaLogGammaVertexLaw
      split_ifs
      · exact isProbabilityMeasure_gammaMeasure (h1 _ _) zero_lt_one
      · exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure (h2 _ _) zero_lt_one
  infer_instance

theorem isProbabilityMeasure_gammaLogGammaAnnealedMeasure {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {ψ : Fin m → ℝ} {φ : Fin p → ℝ} {θ : Fin (m + p) → ℝ}
    (h1 : ∀ j i, 0 < ψ j + θ i) (h2 : ∀ k i, 0 < φ k - θ i) :
    IsProbabilityMeasure (gammaLogGammaAnnealedMeasure ψ φ θ) := by
  rw [gammaLogGammaAnnealedMeasure_def]
  simp only [gammaLogGammaAnnealedProb_def]
  have := isProbabilityMeasure_gammaLogGammaEnvMeasure h1 h2
  have hae_v : ∀ᵐ ω ∂gammaLogGammaEnvMeasure ψ φ θ, ∀ v : HybridVertex p m, 0 < ω v := by
    rw [gammaLogGammaEnvMeasure_def]
    have : ∀ v : HybridVertex p m, IsProbabilityMeasure (gammaLogGammaVertexLaw ψ φ θ v) :=
      fun v ↦ by
        unfold gammaLogGammaVertexLaw
        split_ifs
        · exact isProbabilityMeasure_gammaMeasure (h1 _ _) zero_lt_one
        · exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure (h2 _ _) zero_lt_one
    refine ae_all_pi_hybrid fun v ↦ ?_
    unfold gammaLogGammaVertexLaw
    split_ifs
    · exact TauCeti.Probability.ae_pos_gammaMeasure _ _
    · exact TauCeti.Probability.ae_pos_inverseGammaMeasure _ _
  have hpos : ∀ᵐ ω ∂gammaLogGammaEnvMeasure ψ φ θ,
      ∀ e ∈ hybridEdgeSet p m, 0 < gammaLogGammaEdgeWeight ω e := by
    filter_upwards [hae_v] with ω hω e he
    rw [mem_hybridEdgeSet_iff, hybridPolymerAdj_iff] at he
    have hu : e.1 ∈ hybridPolymerVertices p m := (mem_hybridPolymerVertices_iff p m e.1).mpr he.1
    rw [gammaLogGammaEdgeWeight_def]
    simp only [hu, dite_true]
    have hv := hω ⟨e.1, hu⟩
    rcases he.2.2 with ⟨hx, hstep | hstep⟩ | ⟨hx, hstep | hstep⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hstep).elim)]
      exact hv
    · have hne : e.2 ≠ (e.1.1 + 1, e.1.2) := by
        rw [hstep]; intro h; have := congrArg Prod.snd h; dsimp at this; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hstep).elim)]
      exact zero_lt_one
    · have hnx : ¬ e.1.1 ≤ -1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnx h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl hstep)).elim)]
      exact hv
    · have hnx : ¬ e.1.1 ≤ -1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnx h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr hstep)).elim)]
      exact hv
  exact isProbabilityMeasure_vertexDriven hp hm gammaLogGammaEdgeWeight
    measurable_gammaLogGammaEdgeWeight (gammaLogGammaEnvMeasure ψ φ θ) hpos

/-! ### Concrete Witnesses for `p = 1, m = 1` -/

/-- The vertex set of `G_{1, 1}` consists of exactly three vertices:
`(-1, -1)`, `(0, -1)`, and `(0, -2)`. -/
theorem hybridPolymerVertices_one_one :
    hybridPolymerVertices 1 1 = {(-1, -1), (0, -1), (0, -2)} := by
  ext ⟨x, y⟩
  simp only [mem_hybridPolymerVertices_iff, hybridVertexPred_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- The direct diagonal path `[(-1, -1), (0, -2)]` in `G_{1, 1}`. -/
@[expose]
def hybridOneOneDirect : HybridNonIntersectingPaths 1 1 where
  paths j :=
    have hj : j = 0 := Fin.eq_zero j
    hj ▸
      { vertices := [(-1, -1), (0, -2)]
        head_eq := rfl
        last_eq := rfl
        chain := by decide }
  disjoint j₁ j₂ hne := (hne (by rw [Fin.eq_zero j₁, Fin.eq_zero j₂])).elim

/-- The two-step bent path `[(-1, -1), (0, -1), (0, -2)]` in `G_{1, 1}`. -/
@[expose]
def hybridOneOneBent : HybridNonIntersectingPaths 1 1 where
  paths j :=
    have hj : j = 0 := Fin.eq_zero j
    hj ▸
      { vertices := [(-1, -1), (0, -1), (0, -2)]
        head_eq := rfl
        last_eq := rfl
        chain := by decide }
  disjoint j₁ j₂ hne := (hne (by rw [Fin.eq_zero j₁, Fin.eq_zero j₂])).elim

/-- Every path configuration in `HybridNonIntersectingPaths 1 1` is either `hybridOneOneDirect`
or `hybridOneOneBent`. -/
theorem hybridNonIntersectingPaths_one_one_eq (πs : HybridNonIntersectingPaths 1 1) :
    πs = hybridOneOneDirect ∨ πs = hybridOneOneBent := by
  let hπ := πs.paths 0
  have hhead : hπ.vertices.head? = some (-1, -1) := hπ.head_eq
  have hlast : hπ.vertices.getLast? = some (0, -2) := hπ.last_eq
  have hchain := hπ.chain
  have hlist :
      hπ.vertices = [(-1, -1), (0, -2)] ∨ hπ.vertices = [(-1, -1), (0, -1), (0, -2)] := by
    cases h : hπ.vertices with
    | nil => rw [h] at hhead; simp at hhead
    | cons a t =>
      rw [h] at hhead hlast hchain
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil => simp at hlast
      | cons b t' =>
        rw [List.isChain_cons_cons] at hchain
        have hadj := (hybridPolymerAdj_iff 1 1 (-1, -1) b).mp hchain.1
        have hb : b = (0, -1) ∨ b = (0, -2) := by
          rcases hadj.2.2 with ⟨_, h1 | h1⟩ | ⟨h0, _⟩
          · left; exact h1
          · right; exact h1
          · dsimp at h0; omega
        rcases hb with rfl | rfl
        · cases t' with
          | nil => simp at hlast
          | cons c t'' =>
            rw [List.isChain_cons_cons] at hchain
            have hadj2 := (hybridPolymerAdj_iff 1 1 (0, -1) c).mp hchain.2.1
            have hc : c = (0, -2) := by
              have hcv := (hybridVertexPred_iff 1 1 c).mp hadj2.2.1
              rcases hadj2.2.2 with ⟨h0, _⟩ | ⟨_, h1 | h1⟩
              · dsimp at h0; omega
              · exact h1
              · rw [h1] at hcv; dsimp at hcv; omega
            subst hc
            cases t'' with
            | nil => right; rfl
            | cons d t''' =>
              rw [List.isChain_cons_cons] at hchain
              have hadj3 := (hybridPolymerAdj_iff 1 1 (0, -2) d).mp hchain.2.2.1
              have hdv := (hybridVertexPred_iff 1 1 d).mp hadj3.2.1
              rcases hadj3.2.2 with ⟨h0, _⟩ | ⟨_, h1 | h1⟩
              · dsimp at h0; omega
              · rw [h1] at hdv; dsimp at hdv; omega
              · rw [h1] at hdv; dsimp at hdv; omega
        · cases t' with
          | nil => left; rfl
          | cons c t'' =>
            rw [List.isChain_cons_cons] at hchain
            have hadj2 := (hybridPolymerAdj_iff 1 1 (0, -2) c).mp hchain.2.1
            have hcv := (hybridVertexPred_iff 1 1 c).mp hadj2.2.1
            rcases hadj2.2.2 with ⟨h0, _⟩ | ⟨_, h1 | h1⟩
            · dsimp at h0; omega
            · rw [h1] at hcv; dsimp at hcv; omega
            · rw [h1] at hcv; dsimp at hcv; omega
  rcases hlist with h1 | h2
  · left
    apply HybridNonIntersectingPaths.ext
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact HybridDirectedPath.ext (by simpa [hybridOneOneDirect] using h1)
  · right
    apply HybridNonIntersectingPaths.ext
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact HybridDirectedPath.ext (by simpa [hybridOneOneBent] using h2)

/-- There are exactly two path configurations in `HybridNonIntersectingPaths 1 1`. -/
theorem card_hybridNonIntersectingPaths_one_one :
    Fintype.card (HybridNonIntersectingPaths 1 1) = 2 := by
  have hne : hybridOneOneDirect ≠ hybridOneOneBent := by
    intro h
    have hv := congrArg (fun πs : HybridNonIntersectingPaths 1 1 ↦ (πs.paths 0).vertices) h
    simp [hybridOneOneDirect, hybridOneOneBent] at hv
  have huniv : (Finset.univ : Finset (HybridNonIntersectingPaths 1 1)) =
      {hybridOneOneDirect, hybridOneOneBent} := by
    ext πs
    simp [hybridNonIntersectingPaths_one_one_eq πs]
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- The y-axis slice of the direct diagonal path in `G_{1, 1}` is `{2}`. -/
theorem hybridPolymerSlice_one_one_direct :
    hybridPolymerSlice (le_refl 1) hybridOneOneDirect = {2} := by
  have hverts : (hybridOneOneDirect.paths 0).vertices = [(-1, -1), (0, -2)] := rfl
  have hhit : hybridPathYAxisHit (le_refl 1) (hybridOneOneDirect.paths 0) = 2 := by
    have hmem := hybridPathYAxisHit_mem_vertexSet (le_refl 1) (hybridOneOneDirect.paths 0)
    rw [HybridDirectedPath.mem_vertexSet_iff, hverts] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    omega
  ext y
  simp [hybridPolymerSlice_def, hhit]

/-- The y-axis slice of the bent path in `G_{1, 1}` is `{1}`. -/
theorem hybridPolymerSlice_one_one_bent :
    hybridPolymerSlice (le_refl 1) hybridOneOneBent = {1} := by
  have hhit : hybridPathYAxisHit (le_refl 1) (hybridOneOneBent.paths 0) = 1 := by
    have hle : hybridPathYAxisHit (le_refl 1) (hybridOneOneBent.paths 0) ≤ 1 := by
      apply hybridPathYAxisHit_le_of_mem (le_refl 1)
      · simp
      · simp [hybridOneOneBent]
    have hge := (Finset.mem_Icc.mp (hybridPathYAxisHit_mem_Icc (le_refl 1)
      (hybridOneOneBent.paths 0))).1
    omega
  ext y
  simp [hybridPolymerSlice_def, hhit]

end PaperLib.ProbabilityTheory
