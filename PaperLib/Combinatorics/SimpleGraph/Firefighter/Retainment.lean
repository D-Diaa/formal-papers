/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.Basic

import PaperLib.Probability.Independence.DependencyGraph

/-!
# The Firefighter Game, Containment, and Fire Retainment on Simple Graphs

Foundational graph-theoretic formalization of Hartnell's firefighter problem and the
Martínez-Pedroza–Prytuła fire-retainment property on arbitrary simple graphs (`SimpleGraph V`),
proved unconditionally under standard Lean axioms:

1. **Vertex boundaries (`PaperLib.SimpleGraph.outerVertexBoundary`,
   `PaperLib.SimpleGraph.vertexNeighborhoodBoundary`)**: outer vertex boundary and neighborhood
   boundary of a vertex subset `A : Set V`, with membership, emptiness, disjointness, and
   graph-isomorphism transport lemmas.
2. **Fire propagation and allowed strategies (`PaperLib.SimpleGraph.fireProtected`,
   `PaperLib.SimpleGraph.fireBurnt`, `PaperLib.SimpleGraph.fireTotalBurnt`,
   `PaperLib.SimpleGraph.fireNeverBurnt`, `PaperLib.SimpleGraph.IsAllowedStrategy`,
   `PaperLib.SimpleGraph.IsAllowedStrategyReal`)**: cumulative protection, inductive fire spread,
   cardinality/ball bounds, disjointness of burnt and protected vertices, boundary inclusions and
   evolution equations, and walk-blocking invariants
   (`PaperLib.SimpleGraph.walk_getVert_mem_fireProtected`,
   `PaperLib.SimpleGraph.walk_hits_fireProtected`).
3. **Ball growth, containment, retainment, and strong retainment
   (`PaperLib.SimpleGraph.ballGrowth`, `PaperLib.SimpleGraph.subsetBallGrowth`,
   `PaperLib.SimpleGraph.HasFireContainment`, `PaperLib.SimpleGraph.HasFireRetainment`,
   `PaperLib.SimpleGraph.HasStrongFireRetainment`, `PaperLib.SimpleGraph.HasPolynomialContainment`,
   `PaperLib.SimpleGraph.HasPolynomialRetainment`)**: basepoint and isomorphism invariance,
   sphere nonemptiness and linear growth lower bound on infinite connected locally finite graphs,
   affine characterization of growth dominance, implication from containment to strong and weak
   retainment, and exclusion of non-locally-finite graphs (`not_hasFireRetainment_top_nat`).

## Main declarations

* `PaperLib.SimpleGraph.outerVertexBoundary`, `PaperLib.SimpleGraph.vertexNeighborhoodBoundary`,
  `PaperLib.SimpleGraph.Iso.image_outerVertexBoundary`,
  `PaperLib.SimpleGraph.outerVertexBoundary_eq_vertexNeighborhoodBoundary_sdiff`,
  `PaperLib.SimpleGraph.vertexNeighborhoodBoundary_subset_union_outerVertexBoundary`.
* `PaperLib.SimpleGraph.fireProtected`, `PaperLib.SimpleGraph.fireBurnt`,
  `PaperLib.SimpleGraph.fireTotalBurnt`, `PaperLib.SimpleGraph.fireNeverBurnt`,
  `PaperLib.SimpleGraph.IsAllowedStrategy`, `PaperLib.SimpleGraph.IsAllowedStrategyReal`,
  `PaperLib.SimpleGraph.IsAllowedStrategy.disjoint_fireBurnt_fireProtected`,
  `PaperLib.SimpleGraph.IsAllowedStrategy.fireProtected_subset_fireNeverBurnt`,
  `PaperLib.SimpleGraph.IsAllowedStrategy.fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff`,
  `PaperLib.SimpleGraph.IsAllowedStrategy.fireBurnt_eq_union_vertexNeighborhoodBoundary_sdiff`,
  `PaperLib.SimpleGraph.outerVertexBoundary_fireBurnt_subset`,
  `PaperLib.SimpleGraph.vertexNeighborhoodBoundary_fireBurnt_subset`,
  `PaperLib.SimpleGraph.walk_getVert_mem_fireProtected`,
  `PaperLib.SimpleGraph.walk_getVert_mem_fireProtected_of_not_mem_fireTotalBurnt`,
  `PaperLib.SimpleGraph.walk_hits_fireProtected`.
* `PaperLib.SimpleGraph.ballGrowth`, `PaperLib.SimpleGraph.subsetBallGrowth`,
  `PaperLib.SimpleGraph.Connected.growthEquiv_ballGrowth`,
  `PaperLib.SimpleGraph.Connected.growthEquiv_subsetBallGrowth_iff`,
  `PaperLib.SimpleGraph.Iso.ballGrowth_eq`, `PaperLib.SimpleGraph.Iso.subsetBallGrowth_eq`,
  `PaperLib.SimpleGraph.Connected.exists_edist_eq`,
  `PaperLib.SimpleGraph.add_one_le_ballGrowth`,
  `PaperLib.SimpleGraph.growthLe_ballGrowth_iff_affine`,
  `PaperLib.SimpleGraph.growthEquiv_subsetBallGrowth_iff_growthLe`.
* `PaperLib.SimpleGraph.HasFireContainment`, `PaperLib.SimpleGraph.HasFireContainmentReal`,
  `PaperLib.SimpleGraph.HasFireRetainment`, `PaperLib.SimpleGraph.HasFireRetainmentReal`,
  `PaperLib.SimpleGraph.HasStrongFireRetainment`,
  `PaperLib.SimpleGraph.HasStrongFireRetainmentReal`,
  `PaperLib.SimpleGraph.HasPolynomialContainment`, `PaperLib.SimpleGraph.HasPolynomialRetainment`,
  `PaperLib.SimpleGraph.HasStrongFireRetainment.hasFireRetainment`,
  `PaperLib.SimpleGraph.HasFireContainment.hasStrongFireRetainment`,
  `PaperLib.SimpleGraph.HasFireContainment.hasFireRetainment`,
  `PaperLib.SimpleGraph.HasFireContainmentReal.hasFireRetainmentReal`,
  `PaperLib.SimpleGraph.HasPolynomialContainment.hasPolynomialRetainment`,
  `PaperLib.SimpleGraph.not_hasFireRetainment_top_nat`,
  `PaperLib.SimpleGraph.not_hasStrongFireRetainment_top_nat`.

## References

* A. Bonato and R. J. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical
  Library, Vol. 61, American Mathematical Society, Providence, RI, 2011. DOI: `10.1090/stml/061`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer-Verlag, Berlin, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
* S. Finbow, A. King, G. MacGillivray, and R. Rizzi, *The firefighter problem for graphs of maximum
  degree three*, Discrete Mathematics (2006). DOI: `10.1016/j.disc.2005.12.053`.
* M. Develin and S. G. Hartke, *Fire containment in grids of dimension three and higher*, Discrete
  Applied Mathematics (2007). DOI: `10.1016/j.dam.2007.06.002`.
* L. Cai and W. Wang, *The Surviving Rate of a Graph for the Firefighter Problem*, SIAM Journal on
  Discrete Mathematics (2009). DOI: `10.1137/070700395`.

## Tags

firefighter problem, fire containment, fire retainment, ball growth, simple graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex Boundaries -/

section VertexBoundaries

variable {V W : Type*}

/-- Outer vertex boundary `{x : V | x ∉ A ∧ ∃ y ∈ A, G.Adj y x}` of `A : Set V` in `G`. -/
@[expose] def outerVertexBoundary (G : SimpleGraph V) (A : Set V) : Set V :=
  {x : V | x ∉ A ∧ ∃ y ∈ A, G.Adj y x}

/-- Definitional unfolding of `PaperLib.SimpleGraph.outerVertexBoundary`. -/
theorem outerVertexBoundary_def (G : SimpleGraph V) (A : Set V) :
    outerVertexBoundary G A = {x : V | x ∉ A ∧ ∃ y ∈ A, G.Adj y x} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.outerVertexBoundary`. -/
@[grind =] theorem mem_outerVertexBoundary_iff {G : SimpleGraph V} {A : Set V} {x : V} :
    x ∈ outerVertexBoundary G A ↔ x ∉ A ∧ ∃ y ∈ A, G.Adj y x := Iff.rfl

/-- The outer vertex boundary of `∅` is empty. -/
@[simp] theorem outerVertexBoundary_empty (G : SimpleGraph V) :
    outerVertexBoundary G ∅ = ∅ := by
  ext x; simp [mem_outerVertexBoundary_iff]

/-- The outer vertex boundary of `Set.univ` is empty. -/
@[simp] theorem outerVertexBoundary_univ (G : SimpleGraph V) :
    outerVertexBoundary G Set.univ = ∅ := by
  ext x; simp [mem_outerVertexBoundary_iff]

/-- Every subset `A : Set V` is disjoint from its outer vertex boundary. -/
theorem disjoint_outerVertexBoundary (G : SimpleGraph V) (A : Set V) :
    Disjoint A (outerVertexBoundary G A) :=
  Set.disjoint_left.mpr fun _ hx hbd ↦ hbd.1 hx

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.outerVertexBoundary`. -/
theorem Iso.image_outerVertexBoundary {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (A : Set V) :
    e '' outerVertexBoundary G A = outerVertexBoundary G' (e '' A) := by
  ext w
  simp only [Set.mem_image, mem_outerVertexBoundary_iff]
  constructor
  · rintro ⟨x, ⟨hxA, y, hyA, hyx⟩, rfl⟩
    refine ⟨fun ⟨y', hy'A, he⟩ ↦ hxA (e.injective he ▸ hy'A),
      e y, ⟨y, hyA, rfl⟩, e.map_adj_iff.mpr hyx⟩
  · rintro ⟨hwA, y', ⟨y, hyA, rfl⟩, hyw⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hwA ⟨e.symm w, hmem, e.apply_symm_apply w⟩,
      y, hyA, ?_⟩, e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa only [RelIso.apply_symm_apply] using hyw)

/-- Vertex neighborhood boundary `{x : V | ∃ y ∈ A, G.Adj y x}` of `A : Set V` in `G`. -/
@[expose] def vertexNeighborhoodBoundary (G : SimpleGraph V) (A : Set V) : Set V :=
  {x : V | ∃ y ∈ A, G.Adj y x}

/-- Definitional unfolding of `PaperLib.SimpleGraph.vertexNeighborhoodBoundary`. -/
theorem vertexNeighborhoodBoundary_def (G : SimpleGraph V) (A : Set V) :
    vertexNeighborhoodBoundary G A = {x : V | ∃ y ∈ A, G.Adj y x} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.vertexNeighborhoodBoundary`. -/
@[grind =] theorem mem_vertexNeighborhoodBoundary_iff {G : SimpleGraph V} {A : Set V}
    {x : V} : x ∈ vertexNeighborhoodBoundary G A ↔ ∃ y ∈ A, G.Adj y x := Iff.rfl

/-- The vertex neighborhood boundary of `∅` is empty. -/
@[simp] theorem vertexNeighborhoodBoundary_empty (G : SimpleGraph V) :
    vertexNeighborhoodBoundary G ∅ = ∅ := by
  ext x; simp [mem_vertexNeighborhoodBoundary_iff]

/-- The outer vertex boundary is contained in the vertex neighborhood boundary. -/
theorem outerVertexBoundary_subset_vertexNeighborhoodBoundary (G : SimpleGraph V) (A : Set V) :
    outerVertexBoundary G A ⊆ vertexNeighborhoodBoundary G A :=
  fun _ hx ↦ hx.2

/-- The outer vertex boundary equals the neighborhood boundary minus `A`. -/
theorem outerVertexBoundary_eq_vertexNeighborhoodBoundary_sdiff (G : SimpleGraph V) (A : Set V) :
    outerVertexBoundary G A = vertexNeighborhoodBoundary G A \ A := by
  ext x
  simp only [mem_outerVertexBoundary_iff, mem_vertexNeighborhoodBoundary_iff, Set.mem_sdiff]
  tauto

/-- The vertex neighborhood boundary of `A` is contained in `A ∪ outerVertexBoundary G A`. -/
theorem vertexNeighborhoodBoundary_subset_union_outerVertexBoundary (G : SimpleGraph V)
    (A : Set V) :
    vertexNeighborhoodBoundary G A ⊆ A ∪ outerVertexBoundary G A := by
  intro x hx
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  · exact Or.inr ⟨hxA, hx⟩

end VertexBoundaries

/-! ### 2. Fire Propagation and Allowed Strategies -/

section FirePropagation

variable {V : Type*}

/-- Cumulative set of vertices protected during steps `1, ..., n` by strategy `W : ℕ → Finset V`.
-/
@[expose] def fireProtected (W : ℕ → Finset V) (n : ℕ) : Set V :=
  ⋃ k ∈ Finset.Icc 1 n, (W k : Set V)

/-- Definitional unfolding of `PaperLib.SimpleGraph.fireProtected`. -/
theorem fireProtected_def (W : ℕ → Finset V) (n : ℕ) :
    fireProtected W n = ⋃ k ∈ Finset.Icc 1 n, (W k : Set V) := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.fireProtected`. -/
@[grind =] theorem mem_fireProtected_iff {W : ℕ → Finset V} {n : ℕ} {x : V} :
    x ∈ fireProtected W n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ x ∈ W k := by
  simp [fireProtected_def, and_assoc]

/-- No vertices are protected by step `0`. -/
@[simp] theorem fireProtected_zero (W : ℕ → Finset V) : fireProtected W 0 = ∅ := by
  ext x; simp [mem_fireProtected_iff]

/-- Step recurrence `fireProtected W (n + 1) = fireProtected W n ∪ (W (n + 1) : Set V)`. -/
theorem fireProtected_succ (W : ℕ → Finset V) (n : ℕ) :
    fireProtected W (n + 1) = fireProtected W n ∪ (W (n + 1) : Set V) := by
  ext x
  simp only [mem_fireProtected_iff, Set.mem_union, Finset.mem_coe]
  refine ⟨fun ⟨k, hk1, hkn, hxk⟩ ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact Or.inl ⟨k, hk1, Nat.lt_succ_iff.mp hlt, hxk⟩
    · exact Or.inr hxk
  · rintro (⟨k, hk1, hkn, hxk⟩ | hx)
    · exact ⟨k, hk1, hkn.trans (Nat.le_succ n), hxk⟩
    · exact ⟨n + 1, Nat.le_add_left 1 n, le_rfl, hx⟩

/-- Monotonicity of `PaperLib.SimpleGraph.fireProtected` in the time step `n`. -/
theorem fireProtected_mono (W : ℕ → Finset V) {m n : ℕ} (hmn : m ≤ n) :
    fireProtected W m ⊆ fireProtected W n := fun _ hx ↦ by
  obtain ⟨k, hk1, hkm, hxk⟩ := mem_fireProtected_iff.mp hx
  exact mem_fireProtected_iff.mpr ⟨k, hk1, hkm.trans hmn, hxk⟩

/-- At any time `n`, `PaperLib.SimpleGraph.fireProtected W n` is finite. -/
theorem finite_fireProtected (W : ℕ → Finset V) (n : ℕ) : (fireProtected W n).Finite :=
  (Finset.Icc 1 n).finite_toSet.biUnion fun k _ ↦ (W k).finite_toSet

/-- Upper bound `(fireProtected W n).ncard ≤ ∑ k ∈ Finset.Icc 1 n, (W k).card`. -/
theorem ncard_fireProtected_le_sum (W : ℕ → Finset V) (n : ℕ) :
    (fireProtected W n).ncard ≤ ∑ k ∈ Finset.Icc 1 n, (W k).card := by
  classical
  have hcoe : fireProtected W n = (((Finset.Icc 1 n).biUnion W : Finset V) : Set V) := by
    ext x; simp [mem_fireProtected_iff, and_assoc]
  rw [hcoe, Set.ncard_coe_finset]
  exact Finset.card_biUnion_le

/-- Set of vertices on fire at time `n : ℕ` starting from `F₀ : Set V` under firefighter
strategy `W : ℕ → Finset V`. -/
@[expose] def fireBurnt (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) : ℕ → Set V
  | 0 => F₀
  | n + 1 =>
    fireBurnt G W F₀ n ∪
      (outerVertexBoundary G (fireBurnt G W F₀ n) \ fireProtected W (n + 1))

/-- At time `0`, the burnt set equals `F₀`. -/
@[simp] theorem fireBurnt_zero (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) :
    fireBurnt G W F₀ 0 = F₀ := rfl

/-- One-step fire propagation identity for `PaperLib.SimpleGraph.fireBurnt`. -/
theorem fireBurnt_succ (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) (n : ℕ) :
    fireBurnt G W F₀ (n + 1) =
      fireBurnt G W F₀ n ∪
        (outerVertexBoundary G (fireBurnt G W F₀ n) \ fireProtected W (n + 1)) := rfl

/-- Monotonicity of `PaperLib.SimpleGraph.fireBurnt` in time `n`. -/
theorem fireBurnt_mono (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) {m n : ℕ}
    (hmn : m ≤ n) : fireBurnt G W F₀ m ⊆ fireBurnt G W F₀ n := by
  have hstep : ∀ d : ℕ, fireBurnt G W F₀ m ⊆ fireBurnt G W F₀ (m + d) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      intro x hx
      rw [← Nat.add_assoc, fireBurnt_succ]
      exact Or.inl (ih hx)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact hstep d

/-- The initial fire `F₀` is contained in `fireBurnt G W F₀ n` for every `n : ℕ`. -/
theorem subset_fireBurnt (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) (n : ℕ) :
    F₀ ⊆ fireBurnt G W F₀ n :=
  fireBurnt_mono G W F₀ (Nat.zero_le n)

/-- On a locally finite graph `G`, `fireBurnt G W F₀ n` is finite whenever `F₀` is finite. -/
theorem finite_fireBurnt (G : SimpleGraph V) [G.LocallyFinite] (W : ℕ → Finset V) {F₀ : Set V}
    (hF₀ : F₀.Finite) (n : ℕ) : (fireBurnt G W F₀ n).Finite := by
  induction n with
  | zero => simpa using hF₀
  | succ n ih =>
    rw [fireBurnt_succ]
    have hbd_fin : (outerVertexBoundary G (fireBurnt G W F₀ n)).Finite := by
      have hsub : outerVertexBoundary G (fireBurnt G W F₀ n) ⊆
          ⋃ y ∈ fireBurnt G W F₀ n, G.neighborSet y := fun x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := hx.2
        exact Set.mem_biUnion hy hyx
      exact (ih.biUnion fun y _ ↦
        (by simpa [coe_neighborFinset] using
          (G.neighborFinset y).finite_toSet : (G.neighborSet y).Finite)).subset hsub
    exact ih.union hbd_fin.sdiff

/-- If `F₀ ⊆ G.vertexMetricBall r x₀`, then `fireBurnt G W F₀ n ⊆ G.vertexMetricBall (r + n) x₀`.
-/
theorem fireBurnt_subset_vertexMetricBall (G : SimpleGraph V) (W : ℕ → Finset V) {F₀ : Set V}
    {r : ℕ} {x₀ : V} (hF₀ : F₀ ⊆ G.vertexMetricBall r x₀) (n : ℕ) :
    fireBurnt G W F₀ n ⊆ G.vertexMetricBall (r + n) x₀ := by
  induction n with
  | zero => simpa using hF₀
  | succ n ih =>
    intro z hz
    rw [fireBurnt_succ] at hz
    rcases hz with hzn | ⟨⟨_, y, hy, hyz⟩, _⟩
    · have hy0 := mem_vertexMetricBall.mp (ih hzn)
      exact mem_vertexMetricBall.mpr (hy0.trans (Nat.cast_le.mpr (Nat.le_succ (r + n))))
    · have hy0 := mem_vertexMetricBall.mp (ih hy)
      have hzy : G.edist z y ≤ 1 := by rw [edist_eq_one_iff_adj.mpr hyz.symm]
      rw [mem_vertexMetricBall]
      calc G.edist z x₀ ≤ G.edist z y + G.edist y x₀ := G.edist_triangle
        _ ≤ 1 + ((r + n : ℕ) : ℕ∞) := add_le_add hzy hy0
        _ = ((r + (n + 1) : ℕ) : ℕ∞) := by push_cast; ring

/-- Set of vertices that ever catch fire: `⋃ n : ℕ, fireBurnt G W F₀ n`. -/
@[expose] def fireTotalBurnt (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) : Set V :=
  ⋃ n : ℕ, fireBurnt G W F₀ n

/-- Definitional unfolding of `PaperLib.SimpleGraph.fireTotalBurnt`. -/
theorem fireTotalBurnt_def (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) :
    fireTotalBurnt G W F₀ = ⋃ n : ℕ, fireBurnt G W F₀ n := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.fireTotalBurnt`. -/
@[grind =] theorem mem_fireTotalBurnt_iff {G : SimpleGraph V} {W : ℕ → Finset V}
    {F₀ : Set V} {x : V} : x ∈ fireTotalBurnt G W F₀ ↔ ∃ n : ℕ, x ∈ fireBurnt G W F₀ n :=
  Set.mem_iUnion

/-- Every time-`n` burnt set `fireBurnt G W F₀ n` is contained in `fireTotalBurnt G W F₀`. -/
theorem fireBurnt_subset_fireTotalBurnt (G : SimpleGraph V) (W : ℕ → Finset V)
    (F₀ : Set V) (n : ℕ) : fireBurnt G W F₀ n ⊆ fireTotalBurnt G W F₀ :=
  Set.subset_iUnion (fireBurnt G W F₀) n

/-- Set of vertices that never catch fire: `(fireTotalBurnt G W F₀)ᶜ`. -/
@[expose] def fireNeverBurnt (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) : Set V :=
  (fireTotalBurnt G W F₀)ᶜ

/-- Definitional unfolding of `PaperLib.SimpleGraph.fireNeverBurnt`. -/
theorem fireNeverBurnt_def (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) :
    fireNeverBurnt G W F₀ = (fireTotalBurnt G W F₀)ᶜ := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.fireNeverBurnt`. -/
@[grind =] theorem mem_fireNeverBurnt_iff {G : SimpleGraph V} {W : ℕ → Finset V}
    {F₀ : Set V} {x : V} : x ∈ fireNeverBurnt G W F₀ ↔ ∀ n : ℕ, x ∉ fireBurnt G W F₀ n := by
  simp [fireNeverBurnt_def, mem_fireTotalBurnt_iff]

/-- `fireNeverBurnt G W F₀` is contained in `(fireBurnt G W F₀ n)ᶜ` for every `n : ℕ`. -/
theorem fireNeverBurnt_subset_compl_fireBurnt (G : SimpleGraph V) (W : ℕ → Finset V)
    (F₀ : Set V) (n : ℕ) : fireNeverBurnt G W F₀ ⊆ (fireBurnt G W F₀ n)ᶜ :=
  fun _ hx hn ↦ (mem_fireNeverBurnt_iff.mp hx n) hn

/-- A strategy `W : ℕ → Finset V` is **`f`-allowed** (`f : ℕ → ℕ`) for initial fire `F₀` in `G`
if for every `n ≥ 1`, `(W n).card ≤ f n` and `W n` is disjoint from `fireBurnt G W F₀ (n - 1)`.
-/
@[expose] def IsAllowedStrategy (G : SimpleGraph V) (f : ℕ → ℕ) (F₀ : Set V) (W : ℕ → Finset V) :
    Prop :=
  (∀ n : ℕ, 1 ≤ n → (W n).card ≤ f n) ∧
    (∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1)))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsAllowedStrategy`. -/
theorem isAllowedStrategy_def (G : SimpleGraph V) (f : ℕ → ℕ) (F₀ : Set V) (W : ℕ → Finset V) :
    IsAllowedStrategy G f F₀ W =
      ((∀ n : ℕ, 1 ≤ n → (W n).card ≤ f n) ∧
        (∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1)))) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsAllowedStrategy`. -/
@[grind =] theorem isAllowedStrategy_iff {G : SimpleGraph V} {f : ℕ → ℕ} {F₀ : Set V}
    {W : ℕ → Finset V} :
    IsAllowedStrategy G f F₀ W ↔
      (∀ n : ℕ, 1 ≤ n → (W n).card ≤ f n) ∧
        (∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1))) := Iff.rfl

/-- Real-budget variant of `PaperLib.SimpleGraph.IsAllowedStrategy` for `f : ℕ → ℝ`. -/
@[expose] def IsAllowedStrategyReal (G : SimpleGraph V) (f : ℕ → ℝ) (F₀ : Set V)
    (W : ℕ → Finset V) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ((W n).card : ℝ) ≤ f n) ∧
    (∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1)))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsAllowedStrategyReal`. -/
theorem isAllowedStrategyReal_def (G : SimpleGraph V) (f : ℕ → ℝ) (F₀ : Set V)
    (W : ℕ → Finset V) :
    IsAllowedStrategyReal G f F₀ W =
      ((∀ n : ℕ, 1 ≤ n → ((W n).card : ℝ) ≤ f n) ∧
        (∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1)))) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsAllowedStrategyReal`. -/
@[grind =] theorem isAllowedStrategyReal_iff {G : SimpleGraph V} {f : ℕ → ℝ} {F₀ : Set V}
    {W : ℕ → Finset V} :
    IsAllowedStrategyReal G f F₀ W ↔
      (∀ n : ℕ, 1 ≤ n → ((W n).card : ℝ) ≤ f n) ∧
        (∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1))) := Iff.rfl

/-- Real-budget allowedness for `fun n ↦ (f n : ℝ)` coincides with
`PaperLib.SimpleGraph.IsAllowedStrategy`. -/
theorem isAllowedStrategyReal_natCast_iff {G : SimpleGraph V} {f : ℕ → ℕ} {F₀ : Set V}
    {W : ℕ → Finset V} :
    IsAllowedStrategyReal G (fun n ↦ (f n : ℝ)) F₀ W ↔ IsAllowedStrategy G f F₀ W := by
  simp [isAllowedStrategyReal_iff, isAllowedStrategy_iff]

/-- Monotonicity of `PaperLib.SimpleGraph.IsAllowedStrategy` in the budget `f`. -/
theorem IsAllowedStrategy.mono {G : SimpleGraph V} {f g : ℕ → ℕ} {F₀ : Set V} {W : ℕ → Finset V}
    (hW : IsAllowedStrategy G f F₀ W) (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    IsAllowedStrategy G g F₀ W :=
  ⟨fun n hn ↦ (hW.1 n hn).trans (hfg n hn), hW.2⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsAllowedStrategyReal` in the budget `f`. -/
theorem IsAllowedStrategyReal.mono {G : SimpleGraph V} {f g : ℕ → ℝ} {F₀ : Set V}
    {W : ℕ → Finset V} (hW : IsAllowedStrategyReal G f F₀ W)
    (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    IsAllowedStrategyReal G g F₀ W :=
  ⟨fun n hn ↦ (hW.1 n hn).trans (hfg n hn), hW.2⟩

private lemma disjoint_fireBurnt_fireProtected_aux {G : SimpleGraph V} {F₀ : Set V}
    {W : ℕ → Finset V} (hdisj : ∀ n : ℕ, 1 ≤ n → Disjoint (W n : Set V) (fireBurnt G W F₀ (n - 1)))
    (m n : ℕ) : Disjoint (fireBurnt G W F₀ m) (fireProtected W n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  obtain ⟨k, hk1, _, hxk⟩ := mem_fireProtected_iff.mp hxn
  have hnot_ge : ∀ j : ℕ, k ≤ j → x ∉ fireBurnt G W F₀ j := fun j hkj ↦ by
    have hstep : ∀ d : ℕ, x ∉ fireBurnt G W F₀ (k + d) := fun d ↦ by
      induction d with
      | zero =>
        rw [add_zero]
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        conv_rhs => rw [hk_eq, fireBurnt_succ]
        rintro (hx_prev | ⟨_, hx_prot⟩)
        · exact Set.disjoint_left.mp (hdisj k hk1) hxk hx_prev
        · exact hx_prot (mem_fireProtected_iff.mpr ⟨k, hk1, hk_eq ▸ le_rfl, hxk⟩)
      | succ d ih =>
        rw [← Nat.add_assoc, fireBurnt_succ]
        rintro (hx_prev | ⟨_, hx_prot⟩)
        · exact ih hx_prev
        · exact hx_prot (mem_fireProtected_iff.mpr ⟨k, hk1, by omega, hxk⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact hstep d
  rcases lt_or_ge m k with hlt | hle
  · have hm_le : m ≤ k - 1 := Nat.le_sub_one_of_lt hlt
    exact Set.disjoint_left.mp (hdisj k hk1) hxk (fireBurnt_mono G W F₀ hm_le hxm)
  · exact hnot_ge m hle hxm

/-- Under an allowed strategy `W`, `fireBurnt G W F₀ m` and `fireProtected W n` are disjoint for
all times `m, n : ℕ`. -/
theorem IsAllowedStrategy.disjoint_fireBurnt_fireProtected {G : SimpleGraph V} {f : ℕ → ℕ}
    {F₀ : Set V} {W : ℕ → Finset V} (hW : IsAllowedStrategy G f F₀ W) (m n : ℕ) :
    Disjoint (fireBurnt G W F₀ m) (fireProtected W n) :=
  disjoint_fireBurnt_fireProtected_aux hW.2 m n

/-- Under a real-budget allowed strategy `W`, `fireBurnt G W F₀ m` and `fireProtected W n` are
disjoint for all times `m, n : ℕ`. -/
theorem IsAllowedStrategyReal.disjoint_fireBurnt_fireProtected {G : SimpleGraph V} {f : ℕ → ℝ}
    {F₀ : Set V} {W : ℕ → Finset V} (hW : IsAllowedStrategyReal G f F₀ W) (m n : ℕ) :
    Disjoint (fireBurnt G W F₀ m) (fireProtected W n) :=
  disjoint_fireBurnt_fireProtected_aux hW.2 m n

/-- Under an allowed strategy `W`, every protected vertex belongs to `fireNeverBurnt G W F₀`. -/
theorem IsAllowedStrategy.fireProtected_subset_fireNeverBurnt {G : SimpleGraph V} {f : ℕ → ℕ}
    {F₀ : Set V} {W : ℕ → Finset V} (hW : IsAllowedStrategy G f F₀ W) (n : ℕ) :
    fireProtected W n ⊆ fireNeverBurnt G W F₀ := fun _ hx ↦
  mem_fireNeverBurnt_iff.mpr fun m hm ↦
    Set.disjoint_left.mp (hW.disjoint_fireBurnt_fireProtected m n) hm hx

/-- Under a real-budget allowed strategy `W`, every protected vertex belongs to
`fireNeverBurnt G W F₀`. -/
theorem IsAllowedStrategyReal.fireProtected_subset_fireNeverBurnt {G : SimpleGraph V} {f : ℕ → ℝ}
    {F₀ : Set V} {W : ℕ → Finset V} (hW : IsAllowedStrategyReal G f F₀ W) (n : ℕ) :
    fireProtected W n ⊆ fireNeverBurnt G W F₀ := fun _ hx ↦
  mem_fireNeverBurnt_iff.mpr fun m hm ↦
    Set.disjoint_left.mp (hW.disjoint_fireBurnt_fireProtected m n) hm hx

private lemma fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff_aux
    {G : SimpleGraph V} {F₀ : Set V} {W : ℕ → Finset V}
    (hdisj : ∀ m n : ℕ, Disjoint (fireBurnt G W F₀ m) (fireProtected W n)) (n : ℕ) :
    fireBurnt G W F₀ (n + 1) =
      (fireBurnt G W F₀ n ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ n)) \
        fireProtected W (n + 1) := by
  ext x
  simp only [fireBurnt_succ, Set.mem_union, Set.mem_sdiff, mem_outerVertexBoundary_iff,
    mem_vertexNeighborhoodBoundary_iff]
  constructor
  · rintro (hxn | ⟨⟨_, hbd⟩, hxp⟩)
    · exact ⟨Or.inl hxn, Set.disjoint_left.mp (hdisj n (n + 1)) hxn⟩
    · exact ⟨Or.inr hbd, hxp⟩
  · rintro ⟨(hxn | hbd), hxp⟩
    · exact Or.inl hxn
    · by_cases hx : x ∈ fireBurnt G W F₀ n
      · exact Or.inl hx
      · exact Or.inr ⟨⟨hx, hbd⟩, hxp⟩

/-- Under an allowed strategy `W`, the step-`(n + 1)` burnt set satisfies
`fireBurnt G W F₀ (n + 1) =
(fireBurnt G W F₀ n ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ n)) \ fireProtected W (n + 1)`.
-/
theorem IsAllowedStrategy.fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff
    {G : SimpleGraph V} {f : ℕ → ℕ} {F₀ : Set V} {W : ℕ → Finset V}
    (hW : IsAllowedStrategy G f F₀ W) (n : ℕ) :
    fireBurnt G W F₀ (n + 1) =
      (fireBurnt G W F₀ n ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ n)) \
        fireProtected W (n + 1) :=
  fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff_aux hW.disjoint_fireBurnt_fireProtected n

/-- Under an allowed strategy `W`, for every `n ≥ 1`,
`fireBurnt G W F₀ n =
(fireBurnt G W F₀ (n - 1) ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ (n - 1))) \
fireProtected W n`. -/
theorem IsAllowedStrategy.fireBurnt_eq_union_vertexNeighborhoodBoundary_sdiff
    {G : SimpleGraph V} {f : ℕ → ℕ} {F₀ : Set V} {W : ℕ → Finset V}
    (hW : IsAllowedStrategy G f F₀ W) {n : ℕ} (hn : 1 ≤ n) :
    fireBurnt G W F₀ n =
      (fireBurnt G W F₀ (n - 1) ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ (n - 1))) \
        fireProtected W n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    hW.fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff m

/-- Under a real-budget allowed strategy `W`, the step-`(n + 1)` burnt set satisfies
`fireBurnt G W F₀ (n + 1) =
(fireBurnt G W F₀ n ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ n)) \ fireProtected W (n + 1)`.
-/
theorem IsAllowedStrategyReal.fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff
    {G : SimpleGraph V} {f : ℕ → ℝ} {F₀ : Set V} {W : ℕ → Finset V}
    (hW : IsAllowedStrategyReal G f F₀ W) (n : ℕ) :
    fireBurnt G W F₀ (n + 1) =
      (fireBurnt G W F₀ n ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ n)) \
        fireProtected W (n + 1) :=
  fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff_aux hW.disjoint_fireBurnt_fireProtected n

/-- Under a real-budget allowed strategy `W`, for every `n ≥ 1`,
`fireBurnt G W F₀ n =
(fireBurnt G W F₀ (n - 1) ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ (n - 1))) \
fireProtected W n`. -/
theorem IsAllowedStrategyReal.fireBurnt_eq_union_vertexNeighborhoodBoundary_sdiff
    {G : SimpleGraph V} {f : ℕ → ℝ} {F₀ : Set V} {W : ℕ → Finset V}
    (hW : IsAllowedStrategyReal G f F₀ W) {n : ℕ} (hn : 1 ≤ n) :
    fireBurnt G W F₀ n =
      (fireBurnt G W F₀ (n - 1) ∪ vertexNeighborhoodBoundary G (fireBurnt G W F₀ (n - 1))) \
        fireProtected W n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    hW.fireBurnt_succ_eq_union_vertexNeighborhoodBoundary_sdiff m

/-- Outer vertex boundary inclusion: `outerVertexBoundary G (fireBurnt G W F₀ n)` is contained in
`(fireBurnt G W F₀ (n + 1) \ fireBurnt G W F₀ n) ∪ fireProtected W (n + 1)`. -/
theorem outerVertexBoundary_fireBurnt_subset (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V)
    (n : ℕ) :
    outerVertexBoundary G (fireBurnt G W F₀ n) ⊆
      (fireBurnt G W F₀ (n + 1) \ fireBurnt G W F₀ n) ∪ fireProtected W (n + 1) := by
  intro x hx
  by_cases hxp : x ∈ fireProtected W (n + 1)
  · exact Or.inr hxp
  · exact Or.inl ⟨by rw [fireBurnt_succ]; exact Or.inr ⟨hx, hxp⟩, hx.1⟩

/-- Vertex neighborhood boundary inclusion: `vertexNeighborhoodBoundary G (fireBurnt G W F₀ n)` is
contained in `fireBurnt G W F₀ (n + 1) ∪ fireProtected W (n + 1)`. -/
theorem vertexNeighborhoodBoundary_fireBurnt_subset (G : SimpleGraph V) (W : ℕ → Finset V)
    (F₀ : Set V) (n : ℕ) :
    vertexNeighborhoodBoundary G (fireBurnt G W F₀ n) ⊆
      fireBurnt G W F₀ (n + 1) ∪ fireProtected W (n + 1) := by
  intro x hx
  rcases vertexNeighborhoodBoundary_subset_union_outerVertexBoundary G _ hx with hxn | hbd
  · exact Or.inl (fireBurnt_mono G W F₀ (Nat.le_succ n) hxn)
  · rcases outerVertexBoundary_fireBurnt_subset G W F₀ n hbd with hdiff | hprot
    · exact Or.inl hdiff.1
    · exact Or.inr hprot

/-- Step-indexed walk-blocking invariant: if `u ∈ fireBurnt G W F₀ n`, `p : G.Walk u v`, and
`v ∉ fireBurnt G W F₀ (n + p.length)`, then some `1 ≤ j ≤ p.length` satisfies
`p.getVert j ∈ fireProtected W (n + j)`. -/
theorem walk_getVert_mem_fireProtected {G : SimpleGraph V} {W : ℕ → Finset V} {F₀ : Set V}
    {u v : V} {n : ℕ} (hu : u ∈ fireBurnt G W F₀ n) (p : G.Walk u v)
    (hv : v ∉ fireBurnt G W F₀ (n + p.length)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j ∈ fireProtected W (n + j) := by
  induction p generalizing n with
  | nil => exact (hv (by simpa using hu)).elim
  | @cons u w v hadj q ih =>
    have hlen : n + (Walk.cons hadj q).length = (n + 1) + q.length := by
      simp only [Walk.length_cons]; omega
    rw [hlen] at hv
    by_cases hw : w ∈ fireBurnt G W F₀ (n + 1)
    · obtain ⟨j, _, hjq, hjprot⟩ := ih hw hv
      refine ⟨j + 1, Nat.le_add_left 1 j, by simp only [Walk.length_cons]; omega, ?_⟩
      simpa only [Walk.getVert_cons_succ, show n + (j + 1) = (n + 1) + j by omega] using hjprot
    · have hw_not_n : w ∉ fireBurnt G W F₀ n :=
        fun hmem ↦ hw (fireBurnt_mono G W F₀ (Nat.le_succ n) hmem)
      have hw_bd : w ∈ outerVertexBoundary G (fireBurnt G W F₀ n) :=
        mem_outerVertexBoundary_iff.mpr ⟨hw_not_n, u, hu, hadj⟩
      have hw_prot : w ∈ fireProtected W (n + 1) := by
        by_contra hnot; exact hw (by rw [fireBurnt_succ]; exact Or.inr ⟨hw_bd, hnot⟩)
      refine ⟨1, le_rfl, by simp only [Walk.length_cons]; omega, ?_⟩
      simpa only [Walk.getVert_cons_succ, Walk.getVert_zero] using hw_prot

/-- Path-blocking lemma from time `0` against `fireTotalBurnt`: if `u ∈ F₀` and
`p : G.Walk u v` ends at `v ∉ fireTotalBurnt G W F₀`, then `1 ≤ p.length` and some `1 ≤ j ≤
p.length` satisfies `p.getVert j ∈ fireProtected W j`. -/
theorem walk_getVert_mem_fireProtected_of_not_mem_fireTotalBurnt {G : SimpleGraph V}
    {W : ℕ → Finset V} {F₀ : Set V} {u v : V} (hu : u ∈ F₀) (p : G.Walk u v)
    (hv : v ∉ fireTotalBurnt G W F₀) :
    1 ≤ p.length ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j ∈ fireProtected W j := by
  obtain ⟨j, hj1, hj, hprot⟩ := walk_getVert_mem_fireProtected (G := G) (W := W) (F₀ := F₀)
    (n := 0) (by simpa only [fireBurnt_zero] using hu) p
    fun h ↦ hv (fireBurnt_subset_fireTotalBurnt G W F₀ _ h)
  exact ⟨hj1.trans hj, j, hj1, hj, by simpa only [Nat.zero_add] using hprot⟩

/-- Walk-blocking invariant: if `u ∈ fireBurnt G W F₀ n` and `p : G.Walk u v` ends at
`v ∉ fireBurnt G W F₀ (n + p.length)`, then `p.support` meets `fireProtected W (n + p.length)`. -/
theorem walk_hits_fireProtected (G : SimpleGraph V) (W : ℕ → Finset V) (F₀ : Set V) {u v : V}
    {n : ℕ} (hu : u ∈ fireBurnt G W F₀ n) (p : G.Walk u v)
    (hv : v ∉ fireBurnt G W F₀ (n + p.length)) :
    ∃ z ∈ p.support, z ∈ fireProtected W (n + p.length) := by
  obtain ⟨j, _, hj, hprot⟩ := walk_getVert_mem_fireProtected hu p hv
  exact ⟨p.getVert j, p.getVert_mem_support j,
    fireProtected_mono W (Nat.add_le_add_left hj n) hprot⟩

end FirePropagation

/-! ### 3. Ball Growth, Containment, Retainment, and Strong Retainment -/

section BallGrowthAndFireProperties

variable {V W : Type*}

private lemma finite_vertexMetricBall_of_locallyFinite (G : SimpleGraph V) [G.LocallyFinite]
    (n : ℕ) (x : V) : (G.vertexMetricBall n x).Finite := by
  have heq : G.vertexMetricBall n x = {y : V | G.edist x y ≤ n} := by
    ext y; simp [mem_vertexMetricBall, G.edist_comm]
  rw [heq]; exact G.finite_edist_le x n

/-- Ball growth function `v_G(x₀, n) = |B_G(n, x₀)|` counting vertices within distance `n` of
`x₀ : V` in `G`. -/
@[expose] noncomputable def ballGrowth (G : SimpleGraph V) (x₀ : V) (n : ℕ) : ℕ :=
  (G.vertexMetricBall n x₀).ncard

/-- Definitional unfolding of `PaperLib.SimpleGraph.ballGrowth`. -/
theorem ballGrowth_def (G : SimpleGraph V) (x₀ : V) (n : ℕ) :
    ballGrowth G x₀ n = (G.vertexMetricBall n x₀).ncard := rfl

/-- At radius `0`, `PaperLib.SimpleGraph.ballGrowth` equals `1`. -/
@[simp] theorem ballGrowth_zero (G : SimpleGraph V) (x₀ : V) :
    ballGrowth G x₀ 0 = 1 := by
  simp [ballGrowth_def]

/-- Monotonicity of `PaperLib.SimpleGraph.ballGrowth` in the radius `n` for locally finite graphs.
-/
theorem ballGrowth_mono (G : SimpleGraph V) [G.LocallyFinite] (x₀ : V) :
    Monotone (ballGrowth G x₀) := fun _ _ hmn ↦
  Set.ncard_le_ncard (fun _ hy ↦ (mem_vertexMetricBall.mp hy).trans (Nat.cast_le.mpr hmn))
    (finite_vertexMetricBall_of_locallyFinite G _ x₀)

/-- Every closed ball has cardinality at least `1` in a locally finite graph. -/
theorem one_le_ballGrowth (G : SimpleGraph V) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    1 ≤ ballGrowth G x₀ n :=
  (Set.ncard_pos (finite_vertexMetricBall_of_locallyFinite G n x₀)).mpr
    (G.vertexMetricBall_nonempty n x₀)

/-- Subset ball growth function `|U ∩ B_G(n, x₀)|` for `U : Set V` centered at `x₀ : V`. -/
@[expose] noncomputable def subsetBallGrowth (G : SimpleGraph V) (U : Set V) (x₀ : V) (n : ℕ) :
    ℕ :=
  (U ∩ G.vertexMetricBall n x₀).ncard

/-- Definitional unfolding of `PaperLib.SimpleGraph.subsetBallGrowth`. -/
theorem subsetBallGrowth_def (G : SimpleGraph V) (U : Set V) (x₀ : V) (n : ℕ) :
    subsetBallGrowth G U x₀ n = (U ∩ G.vertexMetricBall n x₀).ncard := rfl

/-- On `Set.univ`, `PaperLib.SimpleGraph.subsetBallGrowth` coincides with
`PaperLib.SimpleGraph.ballGrowth`. -/
@[simp] theorem subsetBallGrowth_univ (G : SimpleGraph V) (x₀ : V) (n : ℕ) :
    subsetBallGrowth G Set.univ x₀ n = ballGrowth G x₀ n := by
  simp [subsetBallGrowth_def, ballGrowth_def]

/-- Monotonicity of `PaperLib.SimpleGraph.subsetBallGrowth` in the radius `n` for locally finite
graphs. -/
theorem subsetBallGrowth_mono (G : SimpleGraph V) [G.LocallyFinite] (U : Set V) (x₀ : V) :
    Monotone (subsetBallGrowth G U x₀) := fun _ _ hmn ↦
  Set.ncard_le_ncard
    (Set.inter_subset_inter_right U
      fun _ hy ↦ (mem_vertexMetricBall.mp hy).trans (Nat.cast_le.mpr hmn))
    ((finite_vertexMetricBall_of_locallyFinite G _ x₀).subset Set.inter_subset_right)

/-- Subset ball growth is bounded above by full ball growth in a locally finite graph. -/
theorem subsetBallGrowth_le_ballGrowth (G : SimpleGraph V) [G.LocallyFinite] (U : Set V)
    (x₀ : V) (n : ℕ) : subsetBallGrowth G U x₀ n ≤ ballGrowth G x₀ n :=
  Set.ncard_le_ncard Set.inter_subset_right (finite_vertexMetricBall_of_locallyFinite G n x₀)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.ballGrowth`. -/
theorem Iso.ballGrowth_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (x₀ : V)
    (n : ℕ) : ballGrowth G' (e x₀) n = ballGrowth G x₀ n :=
  e.ncard_vertexMetricBall_eq n x₀

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.subsetBallGrowth`. -/
theorem Iso.subsetBallGrowth_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (U : Set V) (x₀ : V) (n : ℕ) :
    subsetBallGrowth G' (e '' U) (e x₀) n = subsetBallGrowth G U x₀ n := by
  rw [subsetBallGrowth_def, subsetBallGrowth_def, ← e.image_vertexMetricBall n x₀,
    ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]

/-- Basepoint invariance of `PaperLib.SimpleGraph.subsetBallGrowth` up to `Group.GrowthEquiv` on
connected locally finite graphs. -/
theorem Connected.growthEquiv_subsetBallGrowth {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (U : Set V) (x₀ x₁ : V) :
    Group.GrowthEquiv (subsetBallGrowth G U x₀) (subsetBallGrowth G U x₁) := by
  have hle : ∀ a b : V, Group.GrowthLe (subsetBallGrowth G U a) (subsetBallGrowth G U b) := by
    intro a b
    let d : ℕ := G.dist a b
    refine Group.growthLe_iff.mpr ⟨d + 1, Nat.le_add_left 1 d, fun n hn ↦ ?_⟩
    have hsub : U ∩ G.vertexMetricBall n a ⊆ U ∩ G.vertexMetricBall ((d + 1) * n) b := by
      rintro y ⟨hyU, hyB⟩
      refine ⟨hyU, mem_vertexMetricBall.mpr ?_⟩
      have had : G.edist a b = d := (hconn a b).coe_dist_eq_edist.symm
      have hnd : n + d ≤ (d + 1) * n := by nlinarith
      calc G.edist y b ≤ G.edist y a + G.edist a b := G.edist_triangle
        _ ≤ (n : ℕ∞) + d := add_le_add (mem_vertexMetricBall.mp hyB) had.le
        _ = ((n + d : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (((d + 1) * n : ℕ) : ℕ∞) := Nat.cast_le.mpr hnd
    have hfin : (U ∩ G.vertexMetricBall ((d + 1) * n) b).Finite :=
      (finite_vertexMetricBall_of_locallyFinite G ((d + 1) * n) b).subset Set.inter_subset_right
    exact (Set.ncard_le_ncard hsub hfin).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
  exact Group.growthEquiv_iff.mpr ⟨hle x₀ x₁, hle x₁ x₀⟩

/-- Basepoint invariance of `PaperLib.SimpleGraph.ballGrowth` up to `Group.GrowthEquiv` on
connected locally finite graphs. -/
theorem Connected.growthEquiv_ballGrowth {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ x₁ : V) :
    Group.GrowthEquiv (ballGrowth G x₀) (ballGrowth G x₁) := by
  have hV := Connected.growthEquiv_subsetBallGrowth hconn Set.univ x₀ x₁
  simpa only [show subsetBallGrowth G Set.univ x₀ = ballGrowth G x₀ from
      funext (subsetBallGrowth_univ G x₀),
    show subsetBallGrowth G Set.univ x₁ = ballGrowth G x₁ from
      funext (subsetBallGrowth_univ G x₁)] using hV

/-- Basepoint invariance of `Group.GrowthEquiv (subsetBallGrowth G U x₀) (ballGrowth G x₀)` on
connected locally finite graphs. -/
theorem Connected.growthEquiv_subsetBallGrowth_iff {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (U : Set V) (x₀ x₁ : V) :
    Group.GrowthEquiv (subsetBallGrowth G U x₀) (ballGrowth G x₀) ↔
      Group.GrowthEquiv (subsetBallGrowth G U x₁) (ballGrowth G x₁) := by
  have hU := Connected.growthEquiv_subsetBallGrowth hconn U x₀ x₁
  have hV := Connected.growthEquiv_ballGrowth hconn x₀ x₁
  exact ⟨fun h ↦ (hU.symm.trans h).trans hV, fun h ↦ (hU.trans h).trans hV.symm⟩

/-- Equivalence `Group.GrowthEquiv (subsetBallGrowth G U x₀) (ballGrowth G x₀) ↔
Group.GrowthLe (ballGrowth G x₀) (subsetBallGrowth G U x₀)` on locally finite graphs. -/
theorem growthEquiv_subsetBallGrowth_iff_growthLe {G : SimpleGraph V} [G.LocallyFinite]
    (U : Set V) (x₀ : V) :
    Group.GrowthEquiv (subsetBallGrowth G U x₀) (ballGrowth G x₀) ↔
      Group.GrowthLe (ballGrowth G x₀) (subsetBallGrowth G U x₀) := by
  rw [Group.growthEquiv_iff]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨Group.GrowthLe.of_le fun n _ ↦ subsetBallGrowth_le_ballGrowth G U x₀ n, h⟩⟩

/-- Sphere nonemptiness: on an infinite connected locally finite graph `G`, for every `x₀ : V` and
`n : ℕ` there exists a vertex at extended distance `n` from `x₀`. -/
theorem Connected.exists_edist_eq [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ : V) (n : ℕ) : ∃ y : V, G.edist x₀ y = (n : ℕ∞) := by
  have hnot_sub : ¬ Set.univ ⊆ G.vertexMetricBall n x₀ := fun hsub ↦
    Set.infinite_univ ((finite_vertexMetricBall_of_locallyFinite G n x₀).subset hsub)
  obtain ⟨z, -, hz⟩ := Set.not_subset.mp hnot_sub
  have hz_gt : (n : ℕ∞) < G.edist x₀ z := by
    rw [mem_vertexMetricBall, G.edist_comm] at hz
    exact lt_of_not_ge hz
  obtain ⟨p, hp⟩ := (hconn x₀ z).exists_walk_length_eq_dist
  have hcoe : G.edist x₀ z = ((p.length : ℕ) : ℕ∞) := by
    rw [(hconn x₀ z).coe_dist_eq_edist.symm, hp]
  have hnd : n ≤ p.length := by
    rw [hcoe, Nat.cast_lt] at hz_gt
    exact hz_gt.le
  refine ⟨p.getVert n, le_antisymm ?_ ?_⟩
  · have htake : (p.take n).length = n := by rw [Walk.take_length, min_eq_left hnd]
    exact (p.take n).edist_le.trans_eq (congrArg Nat.cast htake)
  · have hdrop : G.edist (p.getVert n) z ≤ ((p.length - n : ℕ) : ℕ∞) := by
      simpa only [Walk.drop_length] using (p.drop n).edist_le
    have htri : ((p.length : ℕ) : ℕ∞) ≤ G.edist x₀ (p.getVert n) + ((p.length - n : ℕ) : ℕ∞) :=
      calc ((p.length : ℕ) : ℕ∞) = G.edist x₀ z := hcoe.symm
        _ ≤ G.edist x₀ (p.getVert n) + G.edist (p.getVert n) z := G.edist_triangle
        _ ≤ G.edist x₀ (p.getVert n) + ((p.length - n : ℕ) : ℕ∞) := add_le_add_right hdrop _
    generalize G.edist x₀ (p.getVert n) = e at htri ⊢
    cases e with
    | top => exact le_top
    | coe d =>
      rw [← Nat.cast_add] at htri
      rw [ENat.natCast_le_natCast] at htri ⊢
      omega

/-- Sphere nonemptiness in `G.dist`: on an infinite connected locally finite graph `G`, for every
`x₀ : V` and `n : ℕ` there exists a vertex `y : V` with `G.dist x₀ y = n`. -/
theorem Connected.exists_dist_eq [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ : V) (n : ℕ) : ∃ y : V, G.dist x₀ y = n := by
  obtain ⟨y, hy⟩ := Connected.exists_edist_eq hconn x₀ n
  rw [← (hconn x₀ y).coe_dist_eq_edist, ENat.natCast_inj] at hy
  exact ⟨y, hy⟩

/-- On an infinite connected locally finite graph `G`, `n + 1 ≤ ballGrowth G x₀ n` for every
`x₀ : V` and `n : ℕ`. -/
theorem add_one_le_ballGrowth [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ : V) (n : ℕ) : n + 1 ≤ ballGrowth G x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, hy⟩ := Connected.exists_edist_eq hconn x₀ (n + 1)
    have hsub : G.vertexMetricBall n x₀ ⊂ G.vertexMetricBall (n + 1) x₀ := by
      refine ⟨fun _ hz ↦ (mem_vertexMetricBall.mp hz).trans (Nat.cast_le.mpr (Nat.le_succ n)), ?_⟩
      intro hrev
      have hy_succ : y ∈ G.vertexMetricBall (n + 1) x₀ := by
        rw [mem_vertexMetricBall, G.edist_comm, hy]
      have hy_n := mem_vertexMetricBall.mp (hrev hy_succ)
      rw [G.edist_comm, hy, ENat.natCast_le_natCast] at hy_n
      omega
    have hlt : ballGrowth G x₀ n < ballGrowth G x₀ (n + 1) :=
      Set.ncard_lt_ncard hsub (finite_vertexMetricBall_of_locallyFinite G (n + 1) x₀)
    omega

/-- Affine-slack characterization of `Group.GrowthLe (ballGrowth G x₀) f` for monotone
`f : ℕ → ℕ` on an infinite connected locally finite graph. -/
theorem growthLe_ballGrowth_iff_affine [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ : V) {f : ℕ → ℕ} (hf : Monotone f) :
    Group.GrowthLe (ballGrowth G x₀) f ↔
      ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ballGrowth G x₀ n ≤ C * f (C * n + C) + C := by
  rw [Group.growthLe_iff]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n hn ↦ ((h n hn).trans
      (Nat.mul_le_mul_left C (hf (Nat.le_add_right _ C)))).trans (Nat.le_add_right _ C)⟩,
    fun ⟨C, hC, h⟩ ↦ ?_⟩
  have hbd : C + 1 ≤ C * f (C * C + C) + C :=
    (add_one_le_ballGrowth hconn x₀ C).trans (h C hC)
  have hf_pos : 1 ≤ f (C * C + C) := by
    by_contra! h0
    have hzero : f (C * C + C) = 0 := Nat.lt_one_iff.mp h0
    rw [hzero, Nat.mul_zero, Nat.zero_add] at hbd
    omega
  let K : ℕ := C * C + 2 * C
  have hK1 : 1 ≤ K := le_trans hC (by dsimp [K]; omega)
  refine ⟨K, hK1, fun n hn ↦ ?_⟩
  have hm1 : C * n + C ≤ K * n := by dsimp [K]; nlinarith
  have hm2 : C * C + C ≤ K * n := by dsimp [K]; nlinarith
  have hf_ge1 : 1 ≤ f (K * n) := hf_pos.trans (hf hm2)
  calc ballGrowth G x₀ n ≤ C * f (C * n + C) + C := h n hn
    _ ≤ C * f (K * n) + C * 1 := Nat.add_le_add (Nat.mul_le_mul_left C (hf hm1)) (by omega)
    _ ≤ C * f (K * n) + C * f (K * n) := Nat.add_le_add_left (Nat.mul_le_mul_left C hf_ge1) _
    _ = (2 * C) * f (K * n) := by ring
    _ ≤ K * f (K * n) := Nat.mul_le_mul_right _ (by dsimp [K]; nlinarith)

/-- A graph `G` has **`{f}`-fire containment** (`f : ℕ → ℕ`) if every finite initial fire `F₀`
admits an `f`-allowed strategy `W` whose total burnt set `fireTotalBurnt G W F₀` is finite. -/
@[expose] def HasFireContainment (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ F₀ : Set V, F₀.Finite →
    ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasFireContainment`. -/
theorem hasFireContainment_def (G : SimpleGraph V) (f : ℕ → ℕ) :
    HasFireContainment G f =
      (∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasFireContainment`. -/
@[grind =] theorem hasFireContainment_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    HasFireContainment G f ↔
      ∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite :=
  Iff.rfl

/-- Real-budget variant of `PaperLib.SimpleGraph.HasFireContainment` for `f : ℕ → ℝ`. -/
@[expose] def HasFireContainmentReal (G : SimpleGraph V) (f : ℕ → ℝ) : Prop :=
  ∀ F₀ : Set V, F₀.Finite →
    ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasFireContainmentReal`. -/
theorem hasFireContainmentReal_def (G : SimpleGraph V) (f : ℕ → ℝ) :
    HasFireContainmentReal G f =
      (∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.HasFireContainmentReal`. -/
@[grind =] theorem hasFireContainmentReal_iff {G : SimpleGraph V} {f : ℕ → ℝ} :
    HasFireContainmentReal G f ↔
      ∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧ (fireTotalBurnt G W F₀).Finite :=
  Iff.rfl

/-- Real-budget fire containment for `fun n ↦ (f n : ℝ)` coincides with
`PaperLib.SimpleGraph.HasFireContainment`. -/
theorem hasFireContainmentReal_natCast_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    HasFireContainmentReal G (fun n ↦ (f n : ℝ)) ↔ HasFireContainment G f := by
  simp only [hasFireContainmentReal_iff, hasFireContainment_iff,
    isAllowedStrategyReal_natCast_iff]

/-- Monotonicity of `PaperLib.SimpleGraph.HasFireContainment` in the budget `f`. -/
theorem HasFireContainment.mono {G : SimpleGraph V} {f g : ℕ → ℕ}
    (hf : HasFireContainment G f) (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    HasFireContainment G g := fun F₀ hF₀ ↦
  let ⟨W, hW, hfin⟩ := hf F₀ hF₀
  ⟨W, hW.mono hfg, hfin⟩

/-- Monotonicity of `PaperLib.SimpleGraph.HasFireContainmentReal` in the budget `f`. -/
theorem HasFireContainmentReal.mono {G : SimpleGraph V} {f g : ℕ → ℝ}
    (hf : HasFireContainmentReal G f) (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    HasFireContainmentReal G g := fun F₀ hF₀ ↦
  let ⟨W, hW, hfin⟩ := hf F₀ hF₀
  ⟨W, hW.mono hfg, hfin⟩

/-- A graph `G` has **`{f}`-fire retainment** (`f : ℕ → ℕ`) if `G` is locally finite and for
every finite initial fire `F₀` there is an `f`-allowed strategy `W` whose never-burnt set
`fireNeverBurnt G W F₀` has ball growth equivalent to `ballGrowth G` at every basepoint. -/
@[expose] def HasFireRetainment (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  Nonempty G.LocallyFinite ∧
    ∀ F₀ : Set V, F₀.Finite →
      ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
        ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
          (ballGrowth G x₀)

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasFireRetainment`. -/
theorem hasFireRetainment_def (G : SimpleGraph V) (f : ℕ → ℕ) :
    HasFireRetainment G f =
      (Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
            ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
              (ballGrowth G x₀)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasFireRetainment`. -/
@[grind =] theorem hasFireRetainment_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    HasFireRetainment G f ↔
      Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
            ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
              (ballGrowth G x₀) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.HasFireRetainment` assuming `[G.LocallyFinite]`. -/
theorem hasFireRetainment_iff_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    {f : ℕ → ℕ} :
    HasFireRetainment G f ↔
      ∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
          ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
            (ballGrowth G x₀) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨inferInstance⟩, h⟩⟩

/-- Fire retainment implies `Nonempty G.LocallyFinite`. -/
theorem HasFireRetainment.nonempty_locallyFinite {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : HasFireRetainment G f) : Nonempty G.LocallyFinite := h.1

/-- Real-budget variant of `PaperLib.SimpleGraph.HasFireRetainment` for `f : ℕ → ℝ`. -/
@[expose] def HasFireRetainmentReal (G : SimpleGraph V) (f : ℕ → ℝ) : Prop :=
  Nonempty G.LocallyFinite ∧
    ∀ F₀ : Set V, F₀.Finite →
      ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
        ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
          (ballGrowth G x₀)

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasFireRetainmentReal`. -/
theorem hasFireRetainmentReal_def (G : SimpleGraph V) (f : ℕ → ℝ) :
    HasFireRetainmentReal G f =
      (Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
            ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
              (ballGrowth G x₀)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasFireRetainmentReal`. -/
@[grind =] theorem hasFireRetainmentReal_iff {G : SimpleGraph V} {f : ℕ → ℝ} :
    HasFireRetainmentReal G f ↔
      Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
            ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
              (ballGrowth G x₀) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.HasFireRetainmentReal` assuming
`[G.LocallyFinite]`. -/
theorem hasFireRetainmentReal_iff_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    {f : ℕ → ℝ} :
    HasFireRetainmentReal G f ↔
      ∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
          ∀ x₀ : V, Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀)
            (ballGrowth G x₀) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨inferInstance⟩, h⟩⟩

/-- Real-budget fire retainment implies `Nonempty G.LocallyFinite`. -/
theorem HasFireRetainmentReal.nonempty_locallyFinite {G : SimpleGraph V} {f : ℕ → ℝ}
    (h : HasFireRetainmentReal G f) : Nonempty G.LocallyFinite := h.1

/-- Real-budget fire retainment for `fun n ↦ (f n : ℝ)` coincides with
`PaperLib.SimpleGraph.HasFireRetainment`. -/
theorem hasFireRetainmentReal_natCast_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    HasFireRetainmentReal G (fun n ↦ (f n : ℝ)) ↔ HasFireRetainment G f := by
  simp only [hasFireRetainmentReal_iff, hasFireRetainment_iff,
    isAllowedStrategyReal_natCast_iff]

/-- Monotonicity of `PaperLib.SimpleGraph.HasFireRetainment` in the budget `f`. -/
theorem HasFireRetainment.mono {G : SimpleGraph V} {f g : ℕ → ℕ}
    (hf : HasFireRetainment G f) (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    HasFireRetainment G g :=
  ⟨hf.1, fun F₀ hF₀ ↦ let ⟨W, hW, hgr⟩ := hf.2 F₀ hF₀; ⟨W, hW.mono hfg, hgr⟩⟩

/-- Monotonicity of `PaperLib.SimpleGraph.HasFireRetainmentReal` in the budget `f`. -/
theorem HasFireRetainmentReal.mono {G : SimpleGraph V} {f g : ℕ → ℝ}
    (hf : HasFireRetainmentReal G f) (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    HasFireRetainmentReal G g :=
  ⟨hf.1, fun F₀ hF₀ ↦ let ⟨W, hW, hgr⟩ := hf.2 F₀ hF₀; ⟨W, hW.mono hfg, hgr⟩⟩

/-- A graph `G` has **strong `{f}`-fire retainment** (`f : ℕ → ℕ`) if `G` is locally finite and
for every finite initial fire `F₀` there exists an `f`-allowed strategy `W` whose never-burnt set
retains a positive fraction `c > 0` of `ballGrowth G x₀ n` for all sufficiently large `n`. -/
@[expose] def HasStrongFireRetainment (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  Nonempty G.LocallyFinite ∧
    ∀ F₀ : Set V, F₀.Finite →
      ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
        ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c * (ballGrowth G x₀ n : ℝ) ≤ (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasStrongFireRetainment`. -/
theorem hasStrongFireRetainment_def (G : SimpleGraph V) (f : ℕ → ℕ) :
    HasStrongFireRetainment G f =
      (Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
            ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              c * (ballGrowth G x₀ n : ℝ) ≤
                (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasStrongFireRetainment`. -/
@[grind =] theorem hasStrongFireRetainment_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    HasStrongFireRetainment G f ↔
      Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
            ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              c * (ballGrowth G x₀ n : ℝ) ≤
                (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.HasStrongFireRetainment` assuming
`[G.LocallyFinite]`. -/
theorem hasStrongFireRetainment_iff_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    {f : ℕ → ℕ} :
    HasStrongFireRetainment G f ↔
      ∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategy G f F₀ W ∧
          ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            c * (ballGrowth G x₀ n : ℝ) ≤
              (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨inferInstance⟩, h⟩⟩

/-- Strong fire retainment implies `Nonempty G.LocallyFinite`. -/
theorem HasStrongFireRetainment.nonempty_locallyFinite {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : HasStrongFireRetainment G f) : Nonempty G.LocallyFinite := h.1

/-- Real-budget variant of `PaperLib.SimpleGraph.HasStrongFireRetainment` for `f : ℕ → ℝ`. -/
@[expose] def HasStrongFireRetainmentReal (G : SimpleGraph V) (f : ℕ → ℝ) : Prop :=
  Nonempty G.LocallyFinite ∧
    ∀ F₀ : Set V, F₀.Finite →
      ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
        ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c * (ballGrowth G x₀ n : ℝ) ≤ (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasStrongFireRetainmentReal`. -/
theorem hasStrongFireRetainmentReal_def (G : SimpleGraph V) (f : ℕ → ℝ) :
    HasStrongFireRetainmentReal G f =
      (Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
            ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              c * (ballGrowth G x₀ n : ℝ) ≤
                (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasStrongFireRetainmentReal`. -/
@[grind =] theorem hasStrongFireRetainmentReal_iff {G : SimpleGraph V} {f : ℕ → ℝ} :
    HasStrongFireRetainmentReal G f ↔
      Nonempty G.LocallyFinite ∧
        ∀ F₀ : Set V, F₀.Finite →
          ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
            ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              c * (ballGrowth G x₀ n : ℝ) ≤
                (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.HasStrongFireRetainmentReal` assuming
`[G.LocallyFinite]`. -/
theorem hasStrongFireRetainmentReal_iff_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    {f : ℕ → ℝ} :
    HasStrongFireRetainmentReal G f ↔
      ∀ F₀ : Set V, F₀.Finite →
        ∃ W : ℕ → Finset V, IsAllowedStrategyReal G f F₀ W ∧
          ∀ x₀ : V, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            c * (ballGrowth G x₀ n : ℝ) ≤
              (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨inferInstance⟩, h⟩⟩

/-- Real-budget strong fire retainment implies `Nonempty G.LocallyFinite`. -/
theorem HasStrongFireRetainmentReal.nonempty_locallyFinite {G : SimpleGraph V} {f : ℕ → ℝ}
    (h : HasStrongFireRetainmentReal G f) : Nonempty G.LocallyFinite := h.1

/-- Real-budget strong fire retainment for `fun n ↦ (f n : ℝ)` coincides with
`PaperLib.SimpleGraph.HasStrongFireRetainment`. -/
theorem hasStrongFireRetainmentReal_natCast_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    HasStrongFireRetainmentReal G (fun n ↦ (f n : ℝ)) ↔ HasStrongFireRetainment G f := by
  simp only [hasStrongFireRetainmentReal_iff, hasStrongFireRetainment_iff,
    isAllowedStrategyReal_natCast_iff]

private lemma growthEquiv_of_strong_retainment {G : SimpleGraph V} [G.LocallyFinite]
    {U : Set V} {x₀ : V} {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hfrac : ∀ n : ℕ, N ≤ n → c * (ballGrowth G x₀ n : ℝ) ≤ (subsetBallGrowth G U x₀ n : ℝ)) :
    Group.GrowthEquiv (subsetBallGrowth G U x₀) (ballGrowth G x₀) := by
  refine Group.growthEquiv_iff.mpr
    ⟨Group.GrowthLe.of_le fun n _ ↦ subsetBallGrowth_le_ballGrowth G U x₀ n, ?_⟩
  let K : ℕ := max ⌈1 / c⌉₊ (max N 1)
  have hK1 : 1 ≤ K := (le_max_right N 1).trans (le_max_right _ _)
  have hKN : N ≤ K := (le_max_left N 1).trans (le_max_right _ _)
  refine Group.growthLe_iff.mpr ⟨K, hK1, fun n hn ↦ ?_⟩
  have hKn_ge_N : N ≤ K * n := hKN.trans (Nat.le_mul_of_pos_right K hn)
  have hKn_ge_n : n ≤ K * n := Nat.le_mul_of_pos_left n hK1
  have hmono : (ballGrowth G x₀ n : ℝ) ≤ (ballGrowth G x₀ (K * n) : ℝ) := by
    exact_mod_cast ballGrowth_mono G x₀ hKn_ge_n
  have hcK : 1 / c ≤ (K : ℝ) := (Nat.le_ceil (1 / c)).trans (by exact_mod_cast le_max_left _ _)
  have hreal : (ballGrowth G x₀ n : ℝ) ≤ (K * subsetBallGrowth G U x₀ (K * n) : ℕ) := by
    push_cast
    calc (ballGrowth G x₀ n : ℝ) ≤ (ballGrowth G x₀ (K * n) : ℝ) := hmono
      _ = (1 / c) * (c * (ballGrowth G x₀ (K * n) : ℝ)) := by field_simp [hc.ne']
      _ ≤ (K : ℝ) * (subsetBallGrowth G U x₀ (K * n) : ℝ) :=
        mul_le_mul hcK (hfrac (K * n) hKn_ge_N) (by positivity) (by positivity)
  exact_mod_cast hreal

/-- Strong fire retainment implies fire retainment. -/
theorem HasStrongFireRetainment.hasFireRetainment {G : SimpleGraph V}
    {f : ℕ → ℕ} (h : HasStrongFireRetainment G f) : HasFireRetainment G f := by
  rcases h with ⟨⟨hloc⟩, hstr⟩
  refine ⟨⟨hloc⟩, fun F₀ hF₀ ↦ ?_⟩
  obtain ⟨W, hW, hfrac⟩ := hstr F₀ hF₀
  exact ⟨W, hW, fun x₀ ↦
    let ⟨_, hc, _, hf⟩ := hfrac x₀
    @growthEquiv_of_strong_retainment _ G hloc _ _ _ hc _ hf⟩

/-- Real-budget strong fire retainment implies real-budget fire retainment. -/
theorem HasStrongFireRetainmentReal.hasFireRetainmentReal {G : SimpleGraph V}
    {f : ℕ → ℝ} (h : HasStrongFireRetainmentReal G f) : HasFireRetainmentReal G f := by
  rcases h with ⟨⟨hloc⟩, hstr⟩
  refine ⟨⟨hloc⟩, fun F₀ hF₀ ↦ ?_⟩
  obtain ⟨W, hW, hfrac⟩ := hstr F₀ hF₀
  exact ⟨W, hW, fun x₀ ↦
    let ⟨_, hc, _, hf⟩ := hfrac x₀
    @growthEquiv_of_strong_retainment _ G hloc _ _ _ hc _ hf⟩

/-- A graph `G` has **polynomial fire containment of degree `d : ℝ`** if there exists `K ≥ 0`
such that `G` satisfies `{K * n ^ d}`-fire containment. -/
@[expose] def HasPolynomialContainment (G : SimpleGraph V) (d : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ HasFireContainmentReal G (fun n ↦ K * (n : ℝ) ^ d)

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasPolynomialContainment`. -/
theorem hasPolynomialContainment_def (G : SimpleGraph V) (d : ℝ) :
    HasPolynomialContainment G d =
      (∃ K : ℝ, 0 ≤ K ∧ HasFireContainmentReal G (fun n ↦ K * (n : ℝ) ^ d)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasPolynomialContainment`. -/
@[grind =] theorem hasPolynomialContainment_iff {G : SimpleGraph V} {d : ℝ} :
    HasPolynomialContainment G d ↔
      ∃ K : ℝ, 0 ≤ K ∧ HasFireContainmentReal G (fun n ↦ K * (n : ℝ) ^ d) := Iff.rfl

/-- A graph `G` has **polynomial fire retainment of degree `d : ℝ`** if there exists `K ≥ 0` such
that `G` satisfies `{K * n ^ d}`-fire retainment. -/
@[expose] def HasPolynomialRetainment (G : SimpleGraph V) (d : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ HasFireRetainmentReal G (fun n ↦ K * (n : ℝ) ^ d)

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasPolynomialRetainment`. -/
theorem hasPolynomialRetainment_def (G : SimpleGraph V) (d : ℝ) :
    HasPolynomialRetainment G d =
      (∃ K : ℝ, 0 ≤ K ∧ HasFireRetainmentReal G (fun n ↦ K * (n : ℝ) ^ d)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HasPolynomialRetainment`. -/
@[grind =] theorem hasPolynomialRetainment_iff {G : SimpleGraph V} {d : ℝ} :
    HasPolynomialRetainment G d ↔
      ∃ K : ℝ, 0 ≤ K ∧ HasFireRetainmentReal G (fun n ↦ K * (n : ℝ) ^ d) := Iff.rfl

/-- Polynomial fire retainment implies `Nonempty G.LocallyFinite`. -/
theorem HasPolynomialRetainment.nonempty_locallyFinite {G : SimpleGraph V} {d : ℝ}
    (h : HasPolynomialRetainment G d) : Nonempty G.LocallyFinite :=
  let ⟨_, _, hret⟩ := h
  hret.1

private lemma growthEquiv_fireNeverBurnt_of_finite [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {W : ℕ → Finset V} {F₀ : Set V}
    (hfin : (fireTotalBurnt G W F₀).Finite) (x₀ : V) :
    Group.GrowthEquiv (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀) (ballGrowth G x₀) := by
  refine Group.growthEquiv_iff.mpr
    ⟨Group.GrowthLe.of_le fun n _ ↦ subsetBallGrowth_le_ballGrowth G _ x₀ n, ?_⟩
  rw [growthLe_ballGrowth_iff_affine hconn x₀ (subsetBallGrowth_mono G _ x₀)]
  let C : ℕ := max (fireTotalBurnt G W F₀).ncard 1
  have hC1 : 1 ≤ C := le_max_right _ 1
  refine ⟨C, hC1, fun n _ ↦ ?_⟩
  have hcov : G.vertexMetricBall n x₀ ⊆
      (fireNeverBurnt G W F₀ ∩ G.vertexMetricBall n x₀) ∪ fireTotalBurnt G W F₀ := fun x hx ↦ by
    by_cases hxb : x ∈ fireTotalBurnt G W F₀
    · exact Or.inr hxb
    · exact Or.inl ⟨hxb, hx⟩
  have hfinU : (fireNeverBurnt G W F₀ ∩ G.vertexMetricBall n x₀).Finite :=
    (finite_vertexMetricBall_of_locallyFinite G n x₀).subset Set.inter_subset_right
  have hle : ballGrowth G x₀ n ≤ subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n +
      (fireTotalBurnt G W F₀).ncard :=
    (Set.ncard_le_ncard hcov (hfinU.union hfin)).trans (Set.ncard_union_le _ _)
  have hmono := subsetBallGrowth_mono G (fireNeverBurnt G W F₀) x₀
    (show n ≤ C * n + C by nlinarith)
  calc ballGrowth G x₀ n
      ≤ subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n + (fireTotalBurnt G W F₀).ncard := hle
    _ ≤ C * subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ (C * n + C) + C :=
      Nat.add_le_add (hmono.trans (Nat.le_mul_of_pos_left _ hC1)) (le_max_left _ 1)

private lemma strong_retainment_of_finite_fireTotalBurnt [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {W : ℕ → Finset V} {F₀ : Set V}
    (hfin : (fireTotalBurnt G W F₀).Finite) (x₀ : V) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (ballGrowth G x₀ n : ℝ) ≤ (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ) := by
  let M : ℕ := (fireTotalBurnt G W F₀).ncard
  refine ⟨1 / 2, by norm_num, 2 * M, fun n hn ↦ ?_⟩
  have hcov : G.vertexMetricBall n x₀ ⊆
      (fireNeverBurnt G W F₀ ∩ G.vertexMetricBall n x₀) ∪ fireTotalBurnt G W F₀ := fun x hx ↦ by
    by_cases hxb : x ∈ fireTotalBurnt G W F₀
    · exact Or.inr hxb
    · exact Or.inl ⟨hxb, hx⟩
  have hfinU : (fireNeverBurnt G W F₀ ∩ G.vertexMetricBall n x₀).Finite :=
    (finite_vertexMetricBall_of_locallyFinite G n x₀).subset Set.inter_subset_right
  have hle : ballGrowth G x₀ n ≤ subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n + M :=
    (Set.ncard_le_ncard hcov (hfinU.union hfin)).trans (Set.ncard_union_le _ _)
  have h2M : 2 * M ≤ ballGrowth G x₀ n :=
    hn.trans ((Nat.le_succ n).trans (add_one_le_ballGrowth hconn x₀ n))
  have hreal_le : (ballGrowth G x₀ n : ℝ) ≤
      (subsetBallGrowth G (fireNeverBurnt G W F₀) x₀ n : ℝ) + (M : ℝ) := by exact_mod_cast hle
  have hreal_2M : 2 * (M : ℝ) ≤ (ballGrowth G x₀ n : ℝ) := by exact_mod_cast h2M
  linarith

/-- On an infinite connected locally finite graph `G`, `{f}`-fire containment implies strong
`{f}`-fire retainment (with constant fraction `1 / 2`). -/
theorem HasFireContainment.hasStrongFireRetainment [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {f : ℕ → ℕ} (h : HasFireContainment G f) :
    HasStrongFireRetainment G f :=
  ⟨⟨inferInstance⟩, fun F₀ hF₀ ↦
    let ⟨W, hW, hfin⟩ := h F₀ hF₀
    ⟨W, hW, fun x₀ ↦ strong_retainment_of_finite_fireTotalBurnt hconn hfin x₀⟩⟩

/-- On an infinite connected locally finite graph `G`, real-budget `{f}`-fire containment implies
real-budget strong `{f}`-fire retainment (with constant fraction `1 / 2`). -/
theorem HasFireContainmentReal.hasStrongFireRetainmentReal [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {f : ℕ → ℝ} (h : HasFireContainmentReal G f) :
    HasStrongFireRetainmentReal G f :=
  ⟨⟨inferInstance⟩, fun F₀ hF₀ ↦
    let ⟨W, hW, hfin⟩ := h F₀ hF₀
    ⟨W, hW, fun x₀ ↦ strong_retainment_of_finite_fireTotalBurnt hconn hfin x₀⟩⟩

/-- On an infinite connected locally finite graph `G`, `{f}`-fire containment implies `{f}`-fire
retainment. -/
theorem HasFireContainment.hasFireRetainment [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {f : ℕ → ℕ} (h : HasFireContainment G f) :
    HasFireRetainment G f :=
  ⟨⟨inferInstance⟩, fun F₀ hF₀ ↦
    let ⟨W, hW, hfin⟩ := h F₀ hF₀
    ⟨W, hW, fun x₀ ↦ growthEquiv_fireNeverBurnt_of_finite hconn hfin x₀⟩⟩

/-- On an infinite connected locally finite graph `G`, real-budget `{f}`-fire containment implies
real-budget `{f}`-fire retainment. -/
theorem HasFireContainmentReal.hasFireRetainmentReal [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {f : ℕ → ℝ} (h : HasFireContainmentReal G f) :
    HasFireRetainmentReal G f :=
  ⟨⟨inferInstance⟩, fun F₀ hF₀ ↦
    let ⟨W, hW, hfin⟩ := h F₀ hF₀
    ⟨W, hW, fun x₀ ↦ growthEquiv_fireNeverBurnt_of_finite hconn hfin x₀⟩⟩

/-- On an infinite connected locally finite graph `G`, polynomial fire containment of degree `d`
implies polynomial fire retainment of degree `d`. -/
theorem HasPolynomialContainment.hasPolynomialRetainment [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {d : ℝ} (h : HasPolynomialContainment G d) :
    HasPolynomialRetainment G d :=
  let ⟨K, hK, hc⟩ := h
  ⟨K, hK, hc.hasFireRetainmentReal hconn⟩

private lemma not_locallyFinite_top_nat : ¬ Nonempty (⊤ : SimpleGraph ℕ).LocallyFinite := by
  rintro ⟨hloc⟩
  have hfin : ((⊤ : SimpleGraph ℕ).neighborSet 0).Finite :=
    @Set.toFinite _ _ (@Finite.of_fintype _ (hloc 0))
  have heq : (⊤ : SimpleGraph ℕ).neighborSet 0 = ({0} : Set ℕ)ᶜ := by
    ext x
    simp
  exact ((Set.finite_singleton 0).infinite_compl) (heq ▸ hfin)

/-- The infinite complete graph `⊤ : SimpleGraph ℕ` is not locally finite and therefore fails
`{f}`-fire retainment for every budget `f : ℕ → ℕ`. -/
theorem not_hasFireRetainment_top_nat (f : ℕ → ℕ) :
    ¬ HasFireRetainment (⊤ : SimpleGraph ℕ) f := fun h ↦
  not_locallyFinite_top_nat h.1

/-- The infinite complete graph `⊤ : SimpleGraph ℕ` is not locally finite and therefore fails
strong `{f}`-fire retainment for every budget `f : ℕ → ℕ`. -/
theorem not_hasStrongFireRetainment_top_nat (f : ℕ → ℕ) :
    ¬ HasStrongFireRetainment (⊤ : SimpleGraph ℕ) f := fun h ↦
  not_locallyFinite_top_nat h.1

end BallGrowthAndFireProperties

end PaperLib.SimpleGraph
