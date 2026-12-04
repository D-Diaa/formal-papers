module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClassesCore1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2JoinCore1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Tactic

@[expose] public section

/-!
# Prisms, Proper Wheels, Line-Graph Strips, and 3-Path Configurations in Berge Graphs

This module formalizes the core structural configurations used in the decomposition theory of
Berge graphs:

1. **Holes and 3-path configurations**: induced cycles (`IsHole`), thetas (`IsTheta`), pyramids
   (`IsPyramid`), prisms (`IsPrism`), and long prisms (`IsLongPrism`).
2. **Odd-hole exclusion**: every Berge graph is pyramid-free (`IsBerge.not_isPyramid`), and every
   prism or theta in a Berge graph has all three path lengths of the same parity
   (`IsBerge.prism_same_parity`, `IsBerge.theta_same_parity`).
3. **Line graphs of bipartite graphs and strips**: `IsLineGraphOfBipartite`, claw-freeness of
   line graphs (`isClawFree_lineGraph`), and line-graph strip decompositions (`IsLineGraphStrip`)
   yielding 2-joins (`isTwoJoin_of_isLineGraphStrip`).
4. **Wheels and proper wheels**: `IsWheel`, `IsProperWheel`, `IsWheelSector`, hole parity
   (`IsBerge.wheel_even_hole`), forbidden odd sectors (`IsBerge.not_isWheelSector_of_odd`), and
   star-cutset / skew-partition triggers for spanning proper wheels
   (`isStarCutset_of_isProperWheel_spanning`, `isSkewPartition_of_isProperWheel_spanning`).
5. **Concrete finite graph witnesses**: the 6-vertex prism `K₃ □ K₂` (realized as `L(K_{2,3})`),
   the theta graph `K_{2,3}`, the universal wheel `W₄`, and a 7-vertex Berge proper wheel admitting
   a balanced skew partition.
-/

namespace PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.PrismsWheels

open SimpleGraph
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join

universe u

variable {V : Type u}

/-! ### Section 1: Holes and 3-Path Configurations -/

/-- An induced cycle (hole) of length `n ≥ 4` in `G`, parameterized by `f : Fin n → V`. -/
def IsHole (G : SimpleGraph V) (n : ℕ) (f : Fin n → V) : Prop :=
  4 ≤ n ∧ Function.Injective f ∧ ∀ i j : Fin n, G.Adj (f i) (f j) ↔ (cycleGraph n).Adj i j

/-- An odd hole of length `n ≥ 5` witnesses `HasOddHole G`. -/
lemma IsHole.hasOddHole {G : SimpleGraph V} {n : ℕ} {f : Fin n → V}
    (hf : IsHole G n f) (hodd : Odd n) (hn : 5 ≤ n) : HasOddHole G := by
  exact ⟨n, hodd, hn, ⟨⟨⟨f, hf.2.1⟩, fun {i j} => hf.2.2 i j⟩⟩⟩

/-- A theta configuration in `G`: three induced paths of lengths `k₁, k₂, k₃ ≥ 2` sharing two
nonadjacent endpoints `u, v`, with pairwise disjoint and anticomplete interiors. -/
def IsTheta (G : SimpleGraph V) (k₁ k₂ k₃ : ℕ)
    (f₁ : Fin (k₁ + 1) → V) (f₂ : Fin (k₂ + 1) → V) (f₃ : Fin (k₃ + 1) → V) : Prop :=
  2 ≤ k₁ ∧ 2 ≤ k₂ ∧ 2 ≤ k₃ ∧
  IsInducedPath G k₁ f₁ ∧ IsInducedPath G k₂ f₂ ∧ IsInducedPath G k₃ f₃ ∧
  f₁ 0 = f₂ 0 ∧ f₂ 0 = f₃ 0 ∧
  f₁ ⟨k₁, by omega⟩ = f₂ ⟨k₂, by omega⟩ ∧
  f₂ ⟨k₂, by omega⟩ = f₃ ⟨k₃, by omega⟩ ∧
  ¬ G.Adj (f₁ 0) (f₁ ⟨k₁, by omega⟩) ∧
  (∀ i : Fin (k₁ + 1), ∀ j : Fin (k₂ + 1), 0 < i.val → i.val < k₁ → 0 < j.val → j.val < k₂ →
    f₁ i ≠ f₂ j ∧ ¬ G.Adj (f₁ i) (f₂ j)) ∧
  (∀ i : Fin (k₁ + 1), ∀ j : Fin (k₃ + 1), 0 < i.val → i.val < k₁ → 0 < j.val → j.val < k₃ →
    f₁ i ≠ f₃ j ∧ ¬ G.Adj (f₁ i) (f₃ j)) ∧
  (∀ i : Fin (k₂ + 1), ∀ j : Fin (k₃ + 1), 0 < i.val → i.val < k₂ → 0 < j.val → j.val < k₃ →
    f₂ i ≠ f₃ j ∧ ¬ G.Adj (f₂ i) (f₃ j))

/-- A pyramid configuration in `G`: three induced paths of lengths `k₁, k₂, k₃ ≥ 1` (at most one
of length `1`) sharing a common apex `a = fᵢ 0` whose opposite endpoints form a triangle, with no
other shared vertices or edges between distinct paths. -/
def IsPyramid (G : SimpleGraph V) (k₁ k₂ k₃ : ℕ)
    (f₁ : Fin (k₁ + 1) → V) (f₂ : Fin (k₂ + 1) → V) (f₃ : Fin (k₃ + 1) → V) : Prop :=
  1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ k₃ ∧
  3 ≤ k₁ + k₂ ∧ 3 ≤ k₁ + k₃ ∧ 3 ≤ k₂ + k₃ ∧
  IsInducedPath G k₁ f₁ ∧ IsInducedPath G k₂ f₂ ∧ IsInducedPath G k₃ f₃ ∧
  f₁ 0 = f₂ 0 ∧ f₂ 0 = f₃ 0 ∧
  G.Adj (f₁ ⟨k₁, by omega⟩) (f₂ ⟨k₂, by omega⟩) ∧
  G.Adj (f₁ ⟨k₁, by omega⟩) (f₃ ⟨k₃, by omega⟩) ∧
  G.Adj (f₂ ⟨k₂, by omega⟩) (f₃ ⟨k₃, by omega⟩) ∧
  (∀ i : Fin (k₁ + 1), ∀ j : Fin (k₂ + 1), 0 < i.val → 0 < j.val →
    f₁ i ≠ f₂ j ∧ (G.Adj (f₁ i) (f₂ j) → i.val = k₁ ∧ j.val = k₂)) ∧
  (∀ i : Fin (k₁ + 1), ∀ j : Fin (k₃ + 1), 0 < i.val → 0 < j.val →
    f₁ i ≠ f₃ j ∧ (G.Adj (f₁ i) (f₃ j) → i.val = k₁ ∧ j.val = k₃)) ∧
  (∀ i : Fin (k₂ + 1), ∀ j : Fin (k₃ + 1), 0 < i.val → 0 < j.val →
    f₂ i ≠ f₃ j ∧ (G.Adj (f₂ i) (f₃ j) → i.val = k₂ ∧ j.val = k₃))

/-- A prism configuration in `G`: three vertex-disjoint induced paths of lengths `k₁, k₂, k₃ ≥ 1`
joining two disjoint triangles `{f₁ 0, f₂ 0, f₃ 0}` and `{f₁ k₁, f₂ k₂, f₃ k₃}`, with no other
edges between distinct paths. -/
def IsPrism (G : SimpleGraph V) (k₁ k₂ k₃ : ℕ)
    (f₁ : Fin (k₁ + 1) → V) (f₂ : Fin (k₂ + 1) → V) (f₃ : Fin (k₃ + 1) → V) : Prop :=
  1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ k₃ ∧
  IsInducedPath G k₁ f₁ ∧ IsInducedPath G k₂ f₂ ∧ IsInducedPath G k₃ f₃ ∧
  G.Adj (f₁ 0) (f₂ 0) ∧ G.Adj (f₁ 0) (f₃ 0) ∧ G.Adj (f₂ 0) (f₃ 0) ∧
  G.Adj (f₁ ⟨k₁, by omega⟩) (f₂ ⟨k₂, by omega⟩) ∧
  G.Adj (f₁ ⟨k₁, by omega⟩) (f₃ ⟨k₃, by omega⟩) ∧
  G.Adj (f₂ ⟨k₂, by omega⟩) (f₃ ⟨k₃, by omega⟩) ∧
  (∀ i : Fin (k₁ + 1), ∀ j : Fin (k₂ + 1),
    f₁ i ≠ f₂ j ∧ (G.Adj (f₁ i) (f₂ j) → (i.val = 0 ∧ j.val = 0) ∨ (i.val = k₁ ∧ j.val = k₂))) ∧
  (∀ i : Fin (k₁ + 1), ∀ j : Fin (k₃ + 1),
    f₁ i ≠ f₃ j ∧ (G.Adj (f₁ i) (f₃ j) → (i.val = 0 ∧ j.val = 0) ∨ (i.val = k₁ ∧ j.val = k₃))) ∧
  (∀ i : Fin (k₂ + 1), ∀ j : Fin (k₃ + 1),
    f₂ i ≠ f₃ j ∧ (G.Adj (f₂ i) (f₃ j) → (i.val = 0 ∧ j.val = 0) ∨ (i.val = k₂ ∧ j.val = k₃)))

/-- A long prism is a prism in which at least one rung has length at least `2`. -/
def IsLongPrism (G : SimpleGraph V) (k₁ k₂ k₃ : ℕ)
    (f₁ : Fin (k₁ + 1) → V) (f₂ : Fin (k₂ + 1) → V) (f₃ : Fin (k₃ + 1) → V) : Prop :=
  IsPrism G k₁ k₂ k₃ f₁ f₂ f₃ ∧ (2 ≤ k₁ ∨ 2 ≤ k₂ ∨ 2 ≤ k₃)

/-- A graph contains a 3-path configuration if it contains a theta, pyramid, or prism. -/
def IsThreePathConfig (G : SimpleGraph V) : Prop :=
  (∃ k₁ k₂ k₃ f₁ f₂ f₃, IsTheta G k₁ k₂ k₃ f₁ f₂ f₃) ∨
  (∃ k₁ k₂ k₃ f₁ f₂ f₃, IsPyramid G k₁ k₂ k₃ f₁ f₂ f₃) ∨
  (∃ k₁ k₂ k₃ f₁ f₂ f₃, IsPrism G k₁ k₂ k₃ f₁ f₂ f₃)

/-! ### Section 2: Odd-Hole Exclusion for 3-Path Configurations in Berge Graphs -/

/-- Gluing two vertex-disjoint induced paths connected only at their start endpoints and at their
end endpoints yields a hole of length `k₁ + k₂ + 2`. -/
lemma isHole_of_two_disjoint_inducedPaths {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {f₁ : Fin (k₁ + 1) → V} {f₂ : Fin (k₂ + 1) → V}
    (hf₁ : IsInducedPath G k₁ f₁) (hf₂ : IsInducedPath G k₂ f₂)
    (h0 : G.Adj (f₁ 0) (f₂ 0))
    (hend : G.Adj (f₁ ⟨k₁, by omega⟩) (f₂ ⟨k₂, by omega⟩))
    (hcross : ∀ i : Fin (k₁ + 1), ∀ j : Fin (k₂ + 1),
      f₁ i ≠ f₂ j ∧ (G.Adj (f₁ i) (f₂ j) → (i.val = 0 ∧ j.val = 0) ∨ (i.val = k₁ ∧ j.val = k₂))) :
    ∃ g : Fin (k₁ + k₂ + 2) → V, IsHole G (k₁ + k₂ + 2) g := by
  rcases hf₁ with ⟨hf₁_inj, hf₁_adj⟩
  rcases hf₂ with ⟨hf₂_inj, hf₂_adj⟩
  have hcyc : ∀ (n : ℕ), 4 ≤ n → ∀ i j : Fin n,
      (cycleGraph n).Adj i j ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = 0) := by
    intro n hn i j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h1 : (1 : Fin (m + 3)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hmod : ∀ x : ℕ, x < 2 * (m + 3) → (x % (m + 3) = 1 ↔ x = 1 ∨ x = m + 4) := by
      intro x hx
      by_cases hlt : x < m + 3
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [cycleGraph, Fin.ext_iff, Fin.val_sub, h1]
    rw [hmod _ (by omega), hmod _ (by omega)]
    omega
  let g : Fin (k₁ + k₂ + 2) → V := fun i =>
    if h : i.val ≤ k₁ then f₁ ⟨i.val, by omega⟩
    else f₂ ⟨k₁ + k₂ + 1 - i.val, by omega⟩
  refine ⟨g, by omega, ?_, ?_⟩
  · intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · have h := hf₁_inj hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · exact False.elim ((hcross ⟨i.val, by omega⟩ ⟨k₁ + k₂ + 1 - j.val, by omega⟩).1 hij)
    · exact False.elim ((hcross ⟨j.val, by omega⟩ ⟨k₁ + k₂ + 1 - i.val, by omega⟩).1 hij.symm)
    · have h := hf₂_inj hij
      have hv : k₁ + k₂ + 1 - i.val = k₁ + k₂ + 1 - j.val := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
  · intro i j
    rw [hcyc _ (by omega)]
    dsimp only [g]
    split_ifs with hi hj hj
    · rw [hf₁_adj]
      simp only []
      omega
    · constructor
      · intro hadj
        have h := (hcross ⟨i.val, by omega⟩ ⟨k₁ + k₂ + 1 - j.val, by omega⟩).2 hadj
        simp only [] at h
        omega
      · intro h
        rcases h with h | h | ⟨hi0, hjend⟩ | ⟨hiend, hj0⟩
        · have hik : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hjk : (⟨k₁ + k₂ + 1 - j.val, by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hik, hjk]
          exact hend
        · omega
        · have hi0' : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = 0 :=
            Fin.ext (by change i.val = 0; omega)
          have hj0' : (⟨k₁ + k₂ + 1 - j.val, by omega⟩ : Fin (k₂ + 1)) = 0 :=
            Fin.ext (by change k₁ + k₂ + 1 - j.val = 0; omega)
          rw [hi0', hj0']
          exact h0
        · omega
    · constructor
      · intro hadj
        have h := (hcross ⟨j.val, by omega⟩ ⟨k₁ + k₂ + 1 - i.val, by omega⟩).2 hadj.symm
        simp only [] at h
        omega
      · intro h
        rcases h with h | h | ⟨hi0, hjend⟩ | ⟨hiend, hj0⟩
        · omega
        · have hjk : (⟨j.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hik : (⟨k₁ + k₂ + 1 - i.val, by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hik, hjk]
          exact hend.symm
        · omega
        · have hj0' : (⟨j.val, by omega⟩ : Fin (k₁ + 1)) = 0 :=
            Fin.ext (by change j.val = 0; omega)
          have hi0' : (⟨k₁ + k₂ + 1 - i.val, by omega⟩ : Fin (k₂ + 1)) = 0 :=
            Fin.ext (by change k₁ + k₂ + 1 - i.val = 0; omega)
          rw [hi0', hj0']
          exact h0.symm
    · rw [hf₂_adj]
      simp only []
      omega

/-- Gluing two induced paths sharing their start vertex and connected only by an edge between
their opposite endpoints yields a hole of length `k₁ + k₂ + 1`. -/
lemma isHole_of_two_shared_start_inducedPaths {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hsum : 3 ≤ k₁ + k₂)
    {f₁ : Fin (k₁ + 1) → V} {f₂ : Fin (k₂ + 1) → V}
    (hf₁ : IsInducedPath G k₁ f₁) (hf₂ : IsInducedPath G k₂ f₂)
    (h0 : f₁ 0 = f₂ 0)
    (hend : G.Adj (f₁ ⟨k₁, by omega⟩) (f₂ ⟨k₂, by omega⟩))
    (hcross : ∀ i : Fin (k₁ + 1), ∀ j : Fin (k₂ + 1), 0 < i.val → 0 < j.val →
      f₁ i ≠ f₂ j ∧ (G.Adj (f₁ i) (f₂ j) → i.val = k₁ ∧ j.val = k₂)) :
    ∃ g : Fin (k₁ + k₂ + 1) → V, IsHole G (k₁ + k₂ + 1) g := by
  rcases hf₁ with ⟨hf₁_inj, hf₁_adj⟩
  rcases hf₂ with ⟨hf₂_inj, hf₂_adj⟩
  let g : Fin (k₁ + k₂ + 1) → V := fun i =>
    if h : i.val ≤ k₁ then f₁ ⟨i.val, by omega⟩
    else f₂ ⟨k₁ + k₂ + 1 - i.val, by omega⟩
  have hsub : ∀ a b : Fin (k₁ + k₂ + 1), (a - b).val = 1 ↔
      a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = k₁ + k₂) := by
    intro a b
    rw [Fin.sub_def]
    dsimp only
    by_cases h : b.val ≤ a.val
    · have h1 : k₁ + k₂ + 1 - b.val + a.val = (k₁ + k₂ + 1) + (a.val - b.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hcyc : ∀ i j : Fin (k₁ + k₂ + 1), (cycleGraph (k₁ + k₂ + 1)).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = k₁ + k₂) ∨ (j.val = 0 ∧ i.val = k₁ + k₂) := by
    intro i j
    rw [cycleGraph_adj', hsub, hsub]
    omega
  have hmix_ne : ∀ (i j : Fin (k₁ + k₂ + 1)), i.val ≤ k₁ → ¬ j.val ≤ k₁ → g i ≠ g j := by
    intro i j hi hj hij
    simp only [g, hi, hj, ↓reduceDIte] at hij
    by_cases hi0 : i.val = 0
    · have h1 : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = 0 := Fin.ext hi0
      rw [h1, h0] at hij
      have h2 := congrArg Fin.val (hf₂_inj hij)
      simp at h2
      omega
    · exact (hcross ⟨i.val, by omega⟩ ⟨k₁ + k₂ + 1 - j.val, by omega⟩
        (by dsimp; omega) (by dsimp; omega)).1 hij
  have hmix_adj : ∀ (i j : Fin (k₁ + k₂ + 1)), i.val ≤ k₁ → ¬ j.val ≤ k₁ →
      (G.Adj (g i) (g j) ↔ (cycleGraph (k₁ + k₂ + 1)).Adj i j) := by
    intro i j hi hj
    rw [hcyc]
    simp only [g, hi, hj, ↓reduceDIte]
    by_cases hi0 : i.val = 0
    · have h1 : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = 0 := Fin.ext hi0
      rw [h1, h0, hf₂_adj]
      simp only [Fin.val_zero]
      omega
    · constructor
      · intro hadj
        have := (hcross ⟨i.val, by omega⟩ ⟨k₁ + k₂ + 1 - j.val, by omega⟩
          (by dsimp; omega) (by dsimp; omega)).2 hadj
        dsimp at this
        omega
      · intro h
        have hi_eq : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj_eq : (⟨k₁ + k₂ + 1 - j.val, by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq, hj_eq]
        exact hend
  refine ⟨g, by omega, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val ≤ k₁ <;> by_cases hj : j.val ≤ k₁
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (hf₁_inj hij))
    · exact absurd hij (hmix_ne i j hi hj)
    · exact absurd hij.symm (hmix_ne j i hj hi)
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hf₂_inj hij)
      simp at hval
      exact Fin.ext (by omega)
  · intro i j
    by_cases hi : i.val ≤ k₁ <;> by_cases hj : j.val ≤ k₁
    · rw [hcyc]
      simp only [g, hi, hj, ↓reduceDIte, hf₁_adj]
      omega
    · exact hmix_adj i j hi hj
    · rw [G.adj_comm, (cycleGraph _).adj_comm]
      exact hmix_adj j i hj hi
    · rw [hcyc]
      simp only [g, hi, hj, ↓reduceDIte, hf₂_adj]
      omega

/-- Gluing two induced paths of lengths `≥ 2` sharing both nonadjacent endpoints, with disjoint
anticomplete interiors, yields a hole of length `k₁ + k₂`. -/
lemma isHole_of_two_shared_ends_inducedPaths {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {f₁ : Fin (k₁ + 1) → V} {f₂ : Fin (k₂ + 1) → V}
    (hf₁ : IsInducedPath G k₁ f₁) (hf₂ : IsInducedPath G k₂ f₂)
    (h0 : f₁ 0 = f₂ 0)
    (hend : f₁ ⟨k₁, by omega⟩ = f₂ ⟨k₂, by omega⟩)
    (_hnonadj : ¬ G.Adj (f₁ 0) (f₁ ⟨k₁, by omega⟩))
    (hcross : ∀ i : Fin (k₁ + 1), ∀ j : Fin (k₂ + 1),
      0 < i.val → i.val < k₁ → 0 < j.val → j.val < k₂ →
      f₁ i ≠ f₂ j ∧ ¬ G.Adj (f₁ i) (f₂ j)) :
    ∃ g : Fin (k₁ + k₂) → V, IsHole G (k₁ + k₂) g := by
  let g : Fin (k₁ + k₂) → V := fun i =>
    if h : i.val ≤ k₁ then f₁ ⟨i.val, by omega⟩
    else f₂ ⟨k₁ + k₂ - i.val, by omega⟩
  have hne_cross : ∀ (i j : Fin (k₁ + k₂)), i.val ≤ k₁ → k₁ < j.val → g i ≠ g j := by
    intro i j hi hj
    simp only [g, hi, ↓reduceDIte, show ¬ j.val ≤ k₁ by omega]
    by_cases hi0 : i.val = 0
    · intro heq
      have heq' : f₂ 0 = f₂ ⟨k₁ + k₂ - j.val, by omega⟩ := by
        rw [← h0]
        convert heq using 2
        exact Fin.ext (by simp [hi0])
      have hval := congrArg Fin.val (hf₂.1 heq')
      simp at hval
      omega
    · by_cases hik : i.val = k₁
      · intro heq
        have heq' : f₂ ⟨k₂, by omega⟩ = f₂ ⟨k₁ + k₂ - j.val, by omega⟩ := by
          rw [← hend]
          convert heq using 2
          exact Fin.ext (by simp [hik])
        have hval := congrArg Fin.val (hf₂.1 heq')
        simp at hval
        omega
      · exact (hcross ⟨i.val, by omega⟩ ⟨k₁ + k₂ - j.val, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).1
  have hsub_one : ∀ (n : ℕ) (hn : 2 ≤ n) (a b : Fin n),
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (b.val = n - 1 ∧ a.val = 0) := by
    intro n hn a b
    rw [Fin.val_sub]
    by_cases hb0 : b.val = 0
    · simp only [hb0, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
      omega
    · by_cases hab : a.val < b.val
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod : (n - b.val + a.val) % n = a.val - b.val := by
          have : n - b.val + a.val = (a.val - b.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        omega
  have hcyc : ∀ (i j : Fin (k₁ + k₂)),
      (cycleGraph (k₁ + k₂)).Adj i j ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = k₁ + k₂ - 1) ∨ (j.val = 0 ∧ i.val = k₁ + k₂ - 1) := by
    intro i j
    rw [cycleGraph_adj', hsub_one _ (by omega), hsub_one _ (by omega)]
    tauto
  have hadj_cross : ∀ (i j : Fin (k₁ + k₂)), i.val ≤ k₁ → k₁ < j.val →
      (G.Adj (g i) (g j) ↔ (cycleGraph (k₁ + k₂)).Adj i j) := by
    intro i j hi hj
    rw [hcyc]
    simp only [g, hi, ↓reduceDIte, show ¬ j.val ≤ k₁ by omega]
    by_cases hi0 : i.val = 0
    · have hf1i : f₁ ⟨i.val, by omega⟩ = f₂ 0 := by
        rw [← h0]
        congr 1
        exact Fin.ext (by simp [hi0])
      rw [hf1i, hf₂.2]
      simp only [Fin.val_zero]
      omega
    · by_cases hik : i.val = k₁
      · have hf1i : f₁ ⟨i.val, by omega⟩ = f₂ ⟨k₂, by omega⟩ := by
          rw [← hend]
          congr 1
          exact Fin.ext (by simp [hik])
        rw [hf1i, hf₂.2]
        simp only
        omega
      · have hna := (hcross ⟨i.val, by omega⟩ ⟨k₁ + k₂ - j.val, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).2
        constructor
        · intro h; exact absurd h hna
        · intro h; omega
  refine ⟨g, by omega, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val ≤ k₁ <;> by_cases hj : j.val ≤ k₁
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hf₁.1 hij)
      simp only at hval
      exact Fin.ext hval
    · exact absurd hij (hne_cross i j hi (by omega))
    · exact absurd hij.symm (hne_cross j i hj (by omega))
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hf₂.1 hij)
      simp at hval
      exact Fin.ext (by omega)
  · intro i j
    by_cases hi : i.val ≤ k₁ <;> by_cases hj : j.val ≤ k₁
    · rw [hcyc]
      simp only [g, hi, hj, ↓reduceDIte]
      rw [hf₁.2]
      simp only
      omega
    · exact hadj_cross i j hi (by omega)
    · rw [G.adj_comm, (cycleGraph (k₁ + k₂)).adj_comm]
      exact hadj_cross j i hj (by omega)
    · rw [hcyc]
      simp only [g, hi, hj, ↓reduceDIte]
      rw [hf₂.2]
      simp only
      omega

/-- No Berge graph contains a pyramid: among three path lengths, two share the same parity and
produce an odd hole of length `kᵢ + kⱼ + 1 ≥ 5`. -/
theorem IsBerge.not_isPyramid {G : SimpleGraph V} (hG : IsBerge G)
    {k₁ k₂ k₃ : ℕ} {f₁ : Fin (k₁ + 1) → V} {f₂ : Fin (k₂ + 1) → V} {f₃ : Fin (k₃ + 1) → V} :
    ¬ IsPyramid G k₁ k₂ k₃ f₁ f₂ f₃ := by
  rintro ⟨hk₁, hk₂, hk₃, h12, h13, h23, hf₁, hf₂, hf₃, h012, h023,
    he12, he13, he23, hc12, hc13, hc23⟩
  have hpar : k₁ % 2 = k₂ % 2 ∨ k₁ % 2 = k₃ % 2 ∨ k₂ % 2 = k₃ % 2 := by omega
  rcases hpar with h | h | h
  · obtain ⟨g, hg⟩ := isHole_of_two_shared_start_inducedPaths hk₁ hk₂ h12 hf₁ hf₂ h012 he12 hc12
    exact hG.1 (hg.hasOddHole ⟨(k₁ + k₂) / 2, by omega⟩ (by omega))
  · obtain ⟨g, hg⟩ :=
      isHole_of_two_shared_start_inducedPaths hk₁ hk₃ h13 hf₁ hf₃ (h012.trans h023) he13 hc13
    exact hG.1 (hg.hasOddHole ⟨(k₁ + k₃) / 2, by omega⟩ (by omega))
  · obtain ⟨g, hg⟩ := isHole_of_two_shared_start_inducedPaths hk₂ hk₃ h23 hf₂ hf₃ h023 he23 hc23
    exact hG.1 (hg.hasOddHole ⟨(k₂ + k₃) / 2, by omega⟩ (by omega))

/-- In any Berge graph, all three rungs of a prism have the same parity. -/
theorem IsBerge.prism_same_parity {G : SimpleGraph V} (hG : IsBerge G)
    {k₁ k₂ k₃ : ℕ} {f₁ : Fin (k₁ + 1) → V} {f₂ : Fin (k₂ + 1) → V} {f₃ : Fin (k₃ + 1) → V}
    (hP : IsPrism G k₁ k₂ k₃ f₁ f₂ f₃) :
    k₁ % 2 = k₂ % 2 ∧ k₂ % 2 = k₃ % 2 := by
  rcases hP with ⟨hk₁, hk₂, hk₃, hf₁, hf₂, hf₃, h012, h013, h023, he12, he13, he23, hc12, hc13,
      hc23⟩
  constructor
  · by_contra hne
    obtain ⟨g, hg⟩ := isHole_of_two_disjoint_inducedPaths hk₁ hk₂ hf₁ hf₂ h012 he12 hc12
    exact hG.1 (hg.hasOddHole (Nat.odd_iff.mpr (by omega)) (by omega))
  · by_contra hne
    obtain ⟨g, hg⟩ := isHole_of_two_disjoint_inducedPaths hk₂ hk₃ hf₂ hf₃ h023 he23 hc23
    exact hG.1 (hg.hasOddHole (Nat.odd_iff.mpr (by omega)) (by omega))

/-- In any Berge graph, all three paths of a theta have the same parity. -/
theorem IsBerge.theta_same_parity {G : SimpleGraph V} (hG : IsBerge G)
    {k₁ k₂ k₃ : ℕ} {f₁ : Fin (k₁ + 1) → V} {f₂ : Fin (k₂ + 1) → V} {f₃ : Fin (k₃ + 1) → V}
    (hT : IsTheta G k₁ k₂ k₃ f₁ f₂ f₃) :
    k₁ % 2 = k₂ % 2 ∧ k₂ % 2 = k₃ % 2 := by
  rcases hT with ⟨hk₁, hk₂, hk₃, hf₁, hf₂, hf₃, h012, h023, he12, he23, hnonadj, hc12, _, hc23⟩
  constructor
  · by_contra hne
    obtain ⟨g, hg⟩ :=
      isHole_of_two_shared_ends_inducedPaths hk₁ hk₂ hf₁ hf₂ h012 he12 hnonadj hc12
    exact hG.1 (hg.hasOddHole ⟨(k₁ + k₂) / 2, by omega⟩ (by omega))
  · by_contra hne
    have hnonadj₂ : ¬ G.Adj (f₂ 0) (f₂ ⟨k₂, by omega⟩) := by
      rwa [← h012, ← he12]
    obtain ⟨g, hg⟩ :=
      isHole_of_two_shared_ends_inducedPaths hk₂ hk₃ hf₂ hf₃ h023 he23 hnonadj₂ hc23
    exact hG.1 (hg.hasOddHole ⟨(k₂ + k₃) / 2, by omega⟩ (by omega))

/-! ### Section 3: Line Graphs of Bipartite Graphs, Claw-Freeness, and Line-Graph Strips -/

/-- A graph `G` is a line graph of a bipartite graph if it is isomorphic to `H.lineGraph` for some
bipartite graph `H`. -/
def IsLineGraphOfBipartite (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (H : SimpleGraph W), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph)

/-- Every line graph of a bipartite graph is Berge. -/
theorem isBerge_of_isLineGraphOfBipartite {G : SimpleGraph V}
    (hG : IsLineGraphOfBipartite G) : IsBerge G := by
  rcases hG with ⟨W, H, hH, ⟨e⟩⟩
  exact (BasicClasses.Iso.isBerge_iff e).2 (isBerge_lineGraph_of_isBipartite hH)

/-- A graph is claw-free if it contains no induced `K_{1,3}`. -/
def IsClawFree (G : SimpleGraph V) : Prop :=
  ∀ c x y z : V, G.Adj c x → G.Adj c y → G.Adj c z →
    x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

/-- Every line graph is claw-free. -/
theorem isClawFree_lineGraph {W : Type u} (H : SimpleGraph W) : IsClawFree H.lineGraph := by
  intro c x y z hcx hcy hcz hxy hyz hxz
  simp only [SimpleGraph.lineGraph_adj_iff_exists] at hcx hcy hcz ⊢
  rcases c with ⟨c, hc⟩
  induction c using Sym2.ind with
  | _ u v =>
    rcases hcx with ⟨_, wx, hwx_c, hwx_x⟩
    rcases hcy with ⟨_, wy, hwy_c, hwy_y⟩
    rcases hcz with ⟨_, wz, hwz_c, hwz_z⟩
    simp only [Sym2.mem_iff] at hwx_c hwy_c hwz_c
    rcases hwx_c with rfl | rfl <;> rcases hwy_c with rfl | rfl <;> rcases hwz_c with rfl | rfl
    · exact Or.inl ⟨hxy, _, hwx_x, hwy_y⟩
    · exact Or.inl ⟨hxy, _, hwx_x, hwy_y⟩
    · exact Or.inr (Or.inr ⟨hxz, _, hwx_x, hwz_z⟩)
    · exact Or.inr (Or.inl ⟨hyz, _, hwy_y, hwz_z⟩)
    · exact Or.inr (Or.inl ⟨hyz, _, hwy_y, hwz_z⟩)
    · exact Or.inr (Or.inr ⟨hxz, _, hwx_x, hwz_z⟩)
    · exact Or.inl ⟨hxy, _, hwx_x, hwy_y⟩
    · exact Or.inl ⟨hxy, _, hwx_x, hwy_y⟩

/-- Every line graph of a bipartite graph is claw-free. -/
theorem isClawFree_of_isLineGraphOfBipartite {G : SimpleGraph V}
    (hG : IsLineGraphOfBipartite G) : IsClawFree G := by
  rcases hG with ⟨W, H, -, ⟨e⟩⟩
  intro c x y z hcx hcy hcz hxy hyz hxz
  have h := isClawFree_lineGraph H (e c) (e x) (e y) (e z)
    (e.map_rel_iff.2 hcx) (e.map_rel_iff.2 hcy) (e.map_rel_iff.2 hcz)
    (e.injective.ne hxy) (e.injective.ne hyz) (e.injective.ne hxz)
  simpa only [e.map_rel_iff] using h

/-- A line-graph strip decomposition of `G` is a 2-join `(V₁, V₂, A₁, B₁, A₂, B₂)` whose four
attachment sets `A₁, B₁, A₂, B₂` are cliques. -/
def IsLineGraphStrip (G : SimpleGraph V) (V₁ V₂ A₁ B₁ A₂ B₂ : Set V) : Prop :=
  IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂ ∧
  G.IsClique A₁ ∧ G.IsClique B₁ ∧ G.IsClique A₂ ∧ G.IsClique B₂

/-- Every line-graph strip decomposition yields a 2-join. -/
theorem isTwoJoin_of_isLineGraphStrip {G : SimpleGraph V} {V₁ V₂ A₁ B₁ A₂ B₂ : Set V}
    (hS : IsLineGraphStrip G V₁ V₂ A₁ B₁ A₂ B₂) : IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂ :=
  hS.1

/-! ### Section 4: Wheels, Proper Wheels, Parity, and Skew-Partition Triggers -/

/-- A wheel `(n, f, c)` in `G` consists of a hole `f : Fin n → V` and a hub vertex `c ∉ range f`
adjacent to at least three vertices of the hole. -/
def IsWheel (G : SimpleGraph V) (n : ℕ) (f : Fin n → V) (c : V) : Prop :=
  IsHole G n f ∧ c ∉ Set.range f ∧
  ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    G.Adj c (f i) ∧ G.Adj c (f j) ∧ G.Adj c (f k)

/-- A proper wheel is a wheel `(n, f, c)` whose hub's non-neighbors on the hole split into two
nonempty disjoint sets `A₁, A₂` with no edges of the hole between them (equivalently, the wheel
has at least two long sectors). -/
def IsProperWheel (G : SimpleGraph V) (n : ℕ) (f : Fin n → V) (c : V) : Prop :=
  IsWheel G n f c ∧
  ∃ A₁ A₂ : Set (Fin n),
    A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧
    (∀ i : Fin n, ¬ G.Adj c (f i) ↔ i ∈ A₁ ∪ A₂) ∧
    (∀ i ∈ A₁, ∀ j ∈ A₂, ¬ (cycleGraph n).Adj i j)

/-- A wheel sector of length `k` for a hub vertex `c`: an induced path `p` of length `k` whose
endpoints are adjacent to `c` and whose interior vertices are anticomplete to `c`. -/
def IsWheelSector (G : SimpleGraph V) (k : ℕ) (p : Fin (k + 1) → V) (c : V) : Prop :=
  IsInducedPath G k p ∧
  G.Adj c (p 0) ∧ G.Adj c (p ⟨k, by omega⟩) ∧
  ∀ i : Fin (k + 1), 0 < i.val → i.val < k → ¬ G.Adj c (p i)

/-- In a Berge graph, the hole of every wheel has even length. -/
theorem IsBerge.wheel_even_hole {G : SimpleGraph V} (hG : IsBerge G)
    {n : ℕ} {f : Fin n → V} {c : V} (hW : IsWheel G n f c) : Even n := by
  by_contra hne
  have hodd : Odd n := Nat.not_even_iff_odd.mp hne
  have hn5 : 5 ≤ n := by
    have hn4 : 4 ≤ n := hW.1.1
    rcases hodd with ⟨k, rfl⟩
    omega
  exact hG.1 (hW.1.hasOddHole hodd hn5)

/-- In a Berge graph, no wheel sector of length `k ≥ 3` can have odd length. -/
theorem IsBerge.not_isWheelSector_of_odd {G : SimpleGraph V} (hG : IsBerge G)
    {k : ℕ} {p : Fin (k + 1) → V} {c : V} :
    Odd k → 3 ≤ k → ¬ IsWheelSector G k p c := by
  rintro hodd hk ⟨hp, h0, hend, hint⟩
  obtain ⟨i, hi0, hik, hadj⟩ :=
    SkewPartition2Join.IsBerge.exists_interior_adj_of_odd_inducedPath hG k hodd hk p hp c h0 hend
  exact hint i hi0 hik hadj

/-- In a graph spanned by a proper wheel, the closed neighborhood of the hub is a star cutset. -/
theorem isStarCutset_of_isProperWheel_spanning {G : SimpleGraph V}
    {n : ℕ} {f : Fin n → V} {c : V}
    (hW : IsProperWheel G n f c) (hspan : Set.range f ∪ {c} = Set.univ) :
    IsStarCutset G ({c} ∪ G.neighborSet c) := by
  rcases hW with ⟨⟨⟨_, hinj, hadj⟩, hc_not_range, _⟩, A₁, A₂, hA₁, hA₂, hdisj, hnonadj, hnoedge⟩
  have hstar : ∃ v ∈ ({c} ∪ G.neighborSet c : Set V),
      ∀ u ∈ ({c} ∪ G.neighborSet c : Set V), u ≠ v → G.Adj v u := by
    refine ⟨c, Or.inl rfl, ?_⟩
    intro u hu huc
    rcases hu with rfl | hu
    · exact absurd rfl huc
    · exact hu
  have hunion : f '' A₁ ∪ f '' A₂ = ({c} ∪ G.neighborSet c)ᶜ := by
    rw [← Set.image_union]
    ext v
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      mem_neighborSet, not_or]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, (hnonadj i).2 hi⟩
      intro hfc
      exact hc_not_range ⟨i, hfc⟩
    · rintro ⟨hvc, hna⟩
      have hv : v ∈ Set.range f ∪ {c} := by
        rw [hspan]
        trivial
      rcases hv with ⟨i, rfl⟩ | rfl
      · exact ⟨i, (hnonadj i).1 hna, rfl⟩
      · exact absurd rfl hvc
  have hanti : IsAnticomplete G (f '' A₁) (f '' A₂) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
    exact hnoedge i hi j hj ((hadj i j).1 h)
  exact ⟨hstar, f '' A₁, f '' A₂, hA₁.image f, hA₂.image f,
    Set.disjoint_image_of_injective hinj hdisj, by rw [hunion], hanti⟩

/-- In a graph spanned by a proper wheel, the closed neighborhood of the hub yields a skew
partition. -/
theorem isSkewPartition_of_isProperWheel_spanning {G : SimpleGraph V}
    {n : ℕ} {f : Fin n → V} {c : V}
    (hW : IsProperWheel G n f c) (hspan : Set.range f ∪ {c} = Set.univ) :
    IsSkewPartition G ({c} ∪ G.neighborSet c)ᶜ ({c} ∪ G.neighborSet c) := by
  refine isSkewPartition_of_isStarCutset _ (isStarCutset_of_isProperWheel_spanning hW hspan) ?_
  rcases hW.1.2.2 with ⟨i, _, _, _, _, _, hci, _, _⟩
  exact ⟨c, Or.inl rfl, f i, Or.inr hci, hci.ne⟩

/-- No finite minimum imperfect graph is spanned by a proper wheel. -/
theorem IsMinimumImperfect.not_isProperWheel_spanning [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) {n : ℕ} {f : Fin n → V} {c : V}
    (hW : IsProperWheel G n f c) (hspan : Set.range f ∪ {c} = Set.univ) : False :=
  hG.not_isStarCutset ({c} ∪ G.neighborSet c)
    (isStarCutset_of_isProperWheel_spanning hW hspan)

/-! ### Section 5: Concrete Finite Graph Witnesses -/

/-- The 6-vertex prism graph `K₃ □ K₂`: two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the
matching `0-3`, `1-4`, `2-5`. -/
def prismGraph6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    u.val + 3 = v.val ∨ v.val + 3 = u.val
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | h | h <;> omega⟩

/-- The complete bipartite graph `K_{2,3}` on `Fin 5` with parts `{0, 1}` and `{2, 3, 4}`. -/
def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- The 5-vertex universal wheel `W₄`: `C₄` on `{0, 1, 2, 3}` with universal hub `4`. -/
def wheelGraph4 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val = 4 ∧ v.val < 4) ∨ (v.val = 4 ∧ u.val < 4) ∨
    (u.val < 4 ∧ v.val < 4 ∧
      ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))
  symm := ⟨by
    intro u v h
    rcases h with h | h | ⟨hu, hv, h1 | h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hv, hu, Or.inr h1⟩)
    · exact Or.inr (Or.inr ⟨hv, hu, Or.inl h2⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hu, _, h1 | h2⟩ <;> omega⟩

/-- A 7-vertex proper wheel on `C₆`: cycle `0-1-2-3-4-5-0` with hub `6` adjacent to `{0, 1, 3, 4}`,
leaving non-neighbors `{2}` and `{5}` separated on the hole. -/
def properWheelGraph6 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val = 6 ∧ (v.val = 0 ∨ v.val = 1 ∨ v.val = 3 ∨ v.val = 4)) ∨
    (v.val = 6 ∧ (u.val = 0 ∨ u.val = 1 ∨ u.val = 3 ∨ u.val = 4)) ∨
    (u.val < 6 ∧ v.val < 6 ∧
      ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val))
  symm := ⟨by
    intro u v h
    rcases h with h | h | ⟨hu, hv, h1 | h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hv, hu, Or.inr h1⟩)
    · exact Or.inr (Or.inr ⟨hv, hu, Or.inl h2⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hu, _, h1 | h2⟩ <;> omega⟩

/-- `prismGraph6` contains a prism configuration (of rung lengths `1, 1, 1`). -/
theorem prismGraph6_isPrism :
    ∃ f₁ f₂ f₃ : Fin 2 → Fin 6, IsPrism prismGraph6 1 1 1 f₁ f₂ f₃ := by
  refine ⟨fun i => if i = 0 then 0 else 3, fun i => if i = 0 then 1 else 4,
    fun i => if i = 0 then 2 else 5, ?_⟩
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | refine ⟨by intro a b; fin_cases a <;> fin_cases b <;> simp,
        by intro i j; fin_cases i <;> fin_cases j <;> simp [prismGraph6]⟩
    | simp [prismGraph6]

/-- `k23Graph` contains a theta configuration (of path lengths `2, 2, 2`). -/
theorem k23Graph_isTheta :
    ∃ f₁ f₂ f₃ : Fin 3 → Fin 5, IsTheta k23Graph 2 2 2 f₁ f₂ f₃ := by
  refine ⟨![0, 2, 1], ![0, 3, 1], ![0, 4, 1], ?_⟩
  refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [k23Graph] <;> decide
  · refine ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [k23Graph] <;> decide
  · refine ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [k23Graph] <;> decide
  · dsimp [k23Graph]; decide
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp [k23Graph] <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp [k23Graph] <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp [k23Graph] <;> decide

/-- `k23Graph` is bipartite (2-colorable). -/
theorem k23Graph_isBipartite : k23Graph.IsBipartite := by
  refine ⟨Coloring.mk (fun u : Fin 5 => if u.val < 2 then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ↓reduceIte, Nat.not_lt.mpr h2]
    decide
  · simp only [h2, ↓reduceIte, Nat.not_lt.mpr h1]
    decide

/-- `k23Graph` is Berge. -/
theorem k23Graph_isBerge : IsBerge k23Graph :=
  isBerge_of_colorable_two k23Graph_isBipartite

/-- The 6-vertex prism `K₃ □ K₂` is isomorphic to the line graph of `K_{2,3}`. -/
theorem prismGraph6_iso_lineGraph_k23 : Nonempty (prismGraph6 ≃g k23Graph.lineGraph) := by
  let f : Fin 6 → k23Graph.edgeSet
    | 0 => ⟨s(0, 2), by simp [k23Graph]⟩
    | 1 => ⟨s(0, 3), by simp [k23Graph]⟩
    | 2 => ⟨s(0, 4), by simp [k23Graph]⟩
    | 3 => ⟨s(1, 2), by simp [k23Graph]⟩
    | 4 => ⟨s(1, 3), by simp [k23Graph]⟩
    | 5 => ⟨s(1, 4), by simp [k23Graph]⟩
  let g : Sym2 (Fin 5) → Fin 6 :=
    Sym2.lift ⟨fun a b =>
      if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 0
      else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then 1
      else if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then 2
      else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 3
      else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 4
      else 5, by
        intro a b
        fin_cases a <;> fin_cases b <;> rfl⟩
  refine ⟨{
    toFun := f
    invFun := fun e => g e.1
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun ⟨e, he⟩ => by
      apply Subtype.ext
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        fin_cases a <;> fin_cases b <;> simp_all [k23Graph, f, g, Sym2.eq_swap]
    map_rel_iff' := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, SimpleGraph.lineGraph, prismGraph6, Set.Nonempty]
  }⟩

/-- The 6-vertex prism `K₃ □ K₂` is a line graph of a bipartite graph. -/
theorem prismGraph6_isLineGraphOfBipartite : IsLineGraphOfBipartite prismGraph6 :=
  ⟨Fin 5, k23Graph, k23Graph_isBipartite, prismGraph6_iso_lineGraph_k23⟩

/-- The 6-vertex prism `K₃ □ K₂` is Berge. -/
theorem prismGraph6_isBerge : IsBerge prismGraph6 :=
  isBerge_of_isLineGraphOfBipartite prismGraph6_isLineGraphOfBipartite

/-- `wheelGraph4` contains a wheel configuration on `C₄`. -/
theorem wheelGraph4_isWheel :
    ∃ f : Fin 4 → Fin 5, IsWheel wheelGraph4 4 f 4 := by
  refine ⟨Fin.castLE (by omega), ⟨by omega, ?_, ?_⟩, ?_,
    ⟨0, 1, 2, by decide, by decide, by decide,
      by simp [wheelGraph4], by simp [wheelGraph4], by simp [wheelGraph4]⟩⟩
  · intro i j h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i j
    simp only [wheelGraph4, Fin.isValue, cycleGraph, Nat.reduceAdd]
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    simp at hval
    omega

/-- `properWheelGraph6` is a proper wheel on `C₆` with hub `6`. -/
theorem properWheelGraph6_isProperWheel :
    ∃ f : Fin 6 → Fin 7, IsProperWheel properWheelGraph6 6 f 6 := by
  refine ⟨Fin.castLE (by omega), ⟨⟨⟨by omega, Fin.castLE_injective _, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · intro i j
    dsimp [properWheelGraph6]
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨i, hi⟩
    have := congr_arg Fin.val hi
    dsimp at this
    omega
  · refine ⟨0, 1, 3, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
      · dsimp [properWheelGraph6]
        omega
  · refine ⟨{2}, {5}, ⟨2, rfl⟩, ⟨5, rfl⟩, Set.disjoint_singleton.2 (by decide), ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [properWheelGraph6]
    · rintro i rfl j rfl
      decide

/-- `properWheelGraph6` admits a balanced skew partition `(A, B)` with `A = {2, 5}` and
`B = {0, 1, 3, 4, 6}`. -/
theorem properWheelGraph6_has_balancedSkewPartition :
    ∃ A B : Set (Fin 7), IsBalancedSkewPartition properWheelGraph6 A B := by
  rcases properWheelGraph6_isProperWheel with ⟨f, hW⟩
  have hspan : Set.range f ∪ {6} = Set.univ := by
    have hcard : (Finset.image f Finset.univ ∪ {6}).card = Fintype.card (Fin 7) := by
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ hW.1.1.2.1]
        simp
      · rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨i, -, hi⟩
        exact hW.1.2.1 ⟨i, hi⟩
    have huniv : Finset.image f Finset.univ ∪ {6} = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    ext x
    have hx : x ∈ Finset.image f Finset.univ ∪ {6} := by
      rw [huniv]
      exact Finset.mem_univ x
    simpa using hx
  let B : Set (Fin 7) := {6} ∪ properWheelGraph6.neighborSet 6
  let A : Set (Fin 7) := Bᶜ
  have hskew : IsSkewPartition properWheelGraph6 A B :=
    isSkewPartition_of_isProperWheel_spanning hW hspan
  have hA : A = {2, 5} := by
    ext x
    simp only [A, B, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      SimpleGraph.mem_neighborSet, Set.mem_insert_iff, properWheelGraph6]
    fin_cases x <;> simp
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ properWheelGraph6.Adj u v := by
    intro u hu v hv
    rw [hA] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [properWheelGraph6]
  refine ⟨A, B, hskew, ?_, ?_⟩
  · intro k hk p hp _ _ hint
    by_cases hk2 : k = 2
    · subst hk2
      exact ⟨1, rfl⟩
    · exfalso
      have hk3 : 3 ≤ k := by omega
      have h1A : p ⟨1, by omega⟩ ∈ A := hint ⟨1, by omega⟩ (by simp) (by simp; omega)
      have h2A : p ⟨2, by omega⟩ ∈ A := hint ⟨2, by omega⟩ (by simp) (by simp; omega)
      have hadj : properWheelGraph6.Adj (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) :=
        (hp.2 ⟨1, by omega⟩ ⟨2, by omega⟩).2 (by simp)
      exact hA_indep _ h1A _ h2A hadj
  · intro k hk p hp h0 hend _
    exfalso
    have hne : p 0 ≠ p ⟨k, by omega⟩ := by
      intro heq
      have := hp.1 heq
      simp [Fin.ext_iff] at this
      omega
    have hnotadj : ¬ properWheelGraph6ᶜ.Adj (p 0) (p ⟨k, by omega⟩) := by
      rw [hp.2 0 ⟨k, by omega⟩]
      simp
      omega
    exact hnotadj ⟨hne, hA_indep _ h0 _ hend⟩

end PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.PrismsWheels
