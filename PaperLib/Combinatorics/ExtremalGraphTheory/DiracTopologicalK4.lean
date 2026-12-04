/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Dirac's `TK₄` Theorem

We prove Dirac's theorem (1952) that every finite simple graph `G` with minimum degree at least `3`
contains a subdivision of `K₄` (i.e. `IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G`). As
immediate corollaries via Whitney's inequality (`SimpleGraph.vertexConnectivity_le_edgeConnectivity`
and `SimpleGraph.edgeConnectivity_le_minDegree`), every finite `3`-vertex-connected simple graph
(and equivalently every finite simple graph with `(3 : ℕ∞) ≤ G.vertexConnectivity`) also contains a
topological `K₄`. All results are proved under standard Lean axioms.

The proof uses Pósa's path-rotation method: among all longest paths `v₀, v₁, …, vₖ` in `G`, choose
one minimizing the smallest index `b > 1` with `v₀ ~ v_b`. Because `δ(G) ≥ 3`, `v₀` also has a
neighbor `v_c` with `b < c ≤ k`. Rotating the initial prefix `[0, b)` yields another longest path
starting at `v_{b - 1}`, whose largest neighbor index `m` satisfies `b < m ≤ k` by minimality of
`b`. Setting `d = min c m`, the four vertices `v₀, v_{b - 1}, v_b, v_d` and six internally
disjoint paths along the path and chords form a topological minor model of `K₄` in `G`.

## Main results

- `PaperLib.SimpleGraph.isTopologicalMinor_completeGraph_fin4_of_three_le_minDegree`: Dirac's
  theorem (`3 ≤ G.minDegree → IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G`).
- `PaperLib.SimpleGraph.isTopologicalMinor_completeGraph_fin4_of_isVertexConnected_three`:
  `G.IsVertexConnected 3 → IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G`.
- `PaperLib.SimpleGraph.isTopologicalMinor_completeGraph_fin4_of_three_le_vertexConnectivity`:
  `(3 : ℕ∞) ≤ G.vertexConnectivity → IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G`.

## References

* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952), 85–92.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, doi:10.1007/978-3-662-70107-2.

## Tags

topological minor, subdivision, Dirac theorem, Posa rotation, minimum degree, vertex connectivity
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Indexed simple paths and Pósa rotation -/

private structure KPath {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  v : ℕ → V
  inj : Set.InjOn v (Set.Iic k)
  adj : ∀ i, i < k → G.Adj (v i) (v (i + 1))

private lemma KPath.inj_of_le {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hEq : p.v i = p.v j) : i = j :=
  p.inj hi hj hEq

private def KPath.walkUp {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) : G.Walk (p.v a) (p.v b) :=
  if h : a = b then
    h ▸ Walk.nil
  else
    Walk.cons (p.adj a (by omega)) (p.walkUp (a + 1) b (by omega) hb)
termination_by b - a

private lemma KPath.mem_support_walkUp {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) (u : V) :
    u ∈ (p.walkUp a b hab hb).support ↔ ∃ x, a ≤ x ∧ x ≤ b ∧ u = p.v x := by
  fun_induction p.walkUp a b hab hb with
  | case1 =>
    constructor
    · intro hu
      exact ⟨b, le_rfl, le_rfl, by simpa using hu⟩
    · rintro ⟨x, hax, hxb, rfl⟩
      obtain rfl : x = b := by omega
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  | case2 a hab _ ih =>
    rw [Walk.support_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hax, hxb, rfl⟩)
      · exact ⟨_, le_rfl, hab, rfl⟩
      · exact ⟨x, by omega, hxb, rfl⟩
    · rintro ⟨x, hax, hxb, rfl⟩
      rcases eq_or_lt_of_le hax with rfl | _
      · exact Or.inl rfl
      · exact Or.inr ⟨x, by omega, hxb, rfl⟩

private lemma KPath.walkUp_isPath {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) : (p.walkUp a b hab hb).IsPath := by
  fun_induction p.walkUp a b hab hb with
  | case1 => exact Walk.IsPath.nil
  | case2 a _ _ ih =>
    refine ih.cons ?_
    rw [KPath.mem_support_walkUp]
    rintro ⟨x, hax, hxb, hEq⟩
    have : a = x := p.inj_of_le (by omega) (by omega) hEq
    omega

private def KPath.consWalkDown {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k)
    (r a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) (hadj : G.Adj (p.v r) (p.v b)) :
    G.Walk (p.v r) (p.v a) :=
  Walk.cons hadj (p.walkUp a b hab hb).reverse

private lemma KPath.mem_support_consWalkDown {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p : KPath G k) (r a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) (hadj : G.Adj (p.v r) (p.v b))
    (u : V) :
    u ∈ (p.consWalkDown r a b hab hb hadj).support ↔
      u = p.v r ∨ ∃ x, a ≤ x ∧ x ≤ b ∧ u = p.v x := by
  simp [KPath.consWalkDown, p.mem_support_walkUp a b hab hb]

private lemma KPath.consWalkDown_isPath {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k)
    (r a b : ℕ) (hra : r < a) (hab : a ≤ b) (hb : b ≤ k) (hadj : G.Adj (p.v r) (p.v b)) :
    (p.consWalkDown r a b hab hb hadj).IsPath := by
  refine (p.walkUp_isPath a b hab hb).reverse.cons ?_
  rw [Walk.support_reverse, List.mem_reverse, KPath.mem_support_walkUp]
  rintro ⟨x, hax, hxb, hEq⟩
  have : r = x := p.inj_of_le (by omega) (by omega) hEq
  omega

private lemma isTopologicalMinor_completeGraph_of_lt {V : Type*} {G : SimpleGraph V}
    {f : Fin 4 → V} (hf_inj : Function.Injective f)
    (P_lt : ∀ i j : Fin 4, i < j → G.Walk (f i) (f j))
    (hPath_lt : ∀ i j (h : i < j), (P_lt i j h).IsPath)
    (hAvoid_lt : ∀ i j (h : i < j) (w : Fin 4), f w ∈ (P_lt i j h).support → w = i ∨ w = j)
    (hDisj_lt : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂), (i₁, j₁) ≠ (i₂, j₂) →
      ∀ v, v ∈ (P_lt i₁ j₁ h₁).support → v ∈ (P_lt i₂ j₂ h₂).support →
        (v = f i₁ ∨ v = f j₁) ∧ (v = f i₂ ∨ v = f j₂)) :
    IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G := by
  let P : ∀ ⦃i j : Fin 4⦄, (⊤ : SimpleGraph (Fin 4)).Adj i j → G.Walk (f i) (f j) :=
    fun i j h ↦
      if hlt : i < j then P_lt i j hlt
      else (P_lt j i (lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm)).reverse
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
  · intro i j _
    dsimp only [P]
    split_ifs with hlt
    · exact hPath_lt i j hlt
    · exact (hPath_lt j i _).reverse
  · intro i j _ w hw
    dsimp only [P] at hw
    split_ifs at hw with hlt
    · exact hAvoid_lt i j hlt w hw
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (hAvoid_lt j i _ w hw).symm
  · intro i₁ j₁ i₂ j₂ _ _ hne z hz₁ hz₂
    dsimp only [P] at hz₁ hz₂
    split_ifs at hz₁ hz₂ with hlt₁ hlt₂ hlt₂
    · exact hDisj_lt i₁ j₁ hlt₁ i₂ j₂ hlt₂
        (fun heq ↦ hne (by cases heq; rfl)) z hz₁ hz₂
    · rw [Walk.support_reverse, List.mem_reverse] at hz₂
      have hd := hDisj_lt i₁ j₁ hlt₁ j₂ i₂ _
        (fun heq ↦ hne (by cases heq; exact Sym2.eq_swap)) z hz₁ hz₂
      exact ⟨hd.1, hd.2.symm⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hz₁
      have hd := hDisj_lt j₁ i₁ _ i₂ j₂ hlt₂
        (fun heq ↦ hne (by cases heq; exact Sym2.eq_swap)) z hz₁ hz₂
      exact ⟨hd.1.symm, hd.2⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hz₁ hz₂
      have hd := hDisj_lt j₁ i₁ _ j₂ i₂ _
        (fun heq ↦ hne (by cases heq; rfl)) z hz₁ hz₂
      exact ⟨hd.1.symm, hd.2.symm⟩

private lemma KPath.isTopologicalMinor_completeGraph_fin4_of_chords {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (p : KPath G k) {b c m : ℕ}
    (hb : 1 < b) (hbc : b < c) (hc : c ≤ k) (hbm : b < m) (hm : m ≤ k)
    (hadjb : G.Adj (p.v 0) (p.v b)) (hadjc : G.Adj (p.v 0) (p.v c))
    (hadjm : G.Adj (p.v (b - 1)) (p.v m)) :
    IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G := by
  -- Step 1: Choose the four branch vertices v₀, v_{b-1}, v_b, v_d and verify injectivity.
  let d := min c m
  let fIdx : Fin 4 → ℕ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => b - 1
    | ⟨2, _⟩ => b
    | ⟨3, _⟩ => d
  have hfIdx_le : ∀ i : Fin 4, fIdx i ≤ k := by
    intro i; fin_cases i <;> simp only [fIdx, d] <;> omega
  let f : Fin 4 → V := fun i ↦ p.v (fIdx i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hEq : fIdx i = fIdx j := p.inj_of_le (hfIdx_le i) (hfIdx_le j) hij
    fin_cases i <;> fin_cases j <;> simp only [fIdx, d] at hEq <;> first | rfl | omega
  -- Step 2: Construct the six paths and prove each is a simple path.
  let P_lt : ∀ i j : Fin 4, i < j → G.Walk (f i) (f j)
    | ⟨0, _⟩, ⟨1, _⟩, _ => p.walkUp 0 (b - 1) (by omega) (by omega)
    | ⟨0, _⟩, ⟨2, _⟩, _ => p.consWalkDown 0 b b (by omega) (by omega) hadjb
    | ⟨0, _⟩, ⟨3, _⟩, _ => p.consWalkDown 0 d c (by omega) (by omega) hadjc
    | ⟨1, _⟩, ⟨2, _⟩, _ => p.walkUp (b - 1) b (by omega) (by omega)
    | ⟨1, _⟩, ⟨3, _⟩, _ => p.consWalkDown (b - 1) d m (by omega) (by omega) hadjm
    | ⟨2, _⟩, ⟨3, _⟩, _ => p.walkUp b d (by omega) (by omega)
    | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h
    | ⟨2, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h
    | ⟨3, _⟩, _, h => absurd h (by simp only [Fin.lt_def]; omega)
  have hPath_lt : ∀ i j (h : i < j), (P_lt i j h).IsPath := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd h (by decide)
      | exact p.walkUp_isPath _ _ (by omega) (by omega)
      | exact p.consWalkDown_isPath _ _ _ (by omega) (by omega) (by omega) _
  -- Step 3: Characterize vertex membership in each path's support by index intervals.
  let suppIdx : Fin 4 → Fin 4 → ℕ → Prop
    | ⟨0, _⟩, ⟨1, _⟩, x => 0 ≤ x ∧ x ≤ b - 1
    | ⟨0, _⟩, ⟨2, _⟩, x => x = 0 ∨ (b ≤ x ∧ x ≤ b)
    | ⟨0, _⟩, ⟨3, _⟩, x => x = 0 ∨ (d ≤ x ∧ x ≤ c)
    | ⟨1, _⟩, ⟨2, _⟩, x => b - 1 ≤ x ∧ x ≤ b
    | ⟨1, _⟩, ⟨3, _⟩, x => x = b - 1 ∨ (d ≤ x ∧ x ≤ m)
    | ⟨2, _⟩, ⟨3, _⟩, x => b ≤ x ∧ x ≤ d
    | _, _, _ => False
  have hSupp_lt : ∀ i j (h : i < j) (v : V),
      v ∈ (P_lt i j h).support → ∃ x ≤ k, suppIdx i j x ∧ v = p.v x := by
    intro i j h v hv
    fin_cases i <;> fin_cases j
    all_goals try exact absurd h (by decide)
    all_goals dsimp only [P_lt] at hv
    all_goals simp only [suppIdx]
    · rw [p.mem_support_walkUp] at hv
      obtain ⟨x, h1, h2, rfl⟩ := hv
      exact ⟨x, by omega, ⟨h1, h2⟩, rfl⟩
    · rw [p.mem_support_consWalkDown] at hv
      rcases hv with rfl | ⟨x, h1, h2, rfl⟩
      · exact ⟨0, by omega, Or.inl rfl, rfl⟩
      · exact ⟨x, by omega, Or.inr ⟨h1, h2⟩, rfl⟩
    · rw [p.mem_support_consWalkDown] at hv
      rcases hv with rfl | ⟨x, h1, h2, rfl⟩
      · exact ⟨0, by omega, Or.inl rfl, rfl⟩
      · exact ⟨x, by omega, Or.inr ⟨h1, h2⟩, rfl⟩
    · rw [p.mem_support_walkUp] at hv
      obtain ⟨x, h1, h2, rfl⟩ := hv
      exact ⟨x, by omega, ⟨h1, h2⟩, rfl⟩
    · rw [p.mem_support_consWalkDown] at hv
      rcases hv with rfl | ⟨x, h1, h2, rfl⟩
      · exact ⟨b - 1, by omega, Or.inl rfl, rfl⟩
      · exact ⟨x, by omega, Or.inr ⟨h1, h2⟩, rfl⟩
    · rw [p.mem_support_walkUp] at hv
      obtain ⟨x, h1, h2, rfl⟩ := hv
      exact ⟨x, by omega, ⟨h1, h2⟩, rfl⟩
  -- Step 4: Verify internal avoidance of branch vertices and classify interior indices.
  have hAvoid_lt : ∀ i j (h : i < j) (w : Fin 4),
      f w ∈ (P_lt i j h).support → w = i ∨ w = j := by
    intro i j h w hw
    obtain ⟨x, hxk, hs, hEq⟩ := hSupp_lt i j h (f w) hw
    have hx : fIdx w = x := p.inj_of_le (hfIdx_le w) hxk hEq
    subst hx
    fin_cases i <;> fin_cases j
    all_goals try exact absurd h (by decide)
    all_goals
      fin_cases w
      all_goals simp only [suppIdx, fIdx, d] at hs
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | omega
  have hInt_lt : ∀ i j (h : i < j) (x : ℕ), suppIdx i j x → x ≠ fIdx i → x ≠ fIdx j →
      (i = 0 ∧ j = 1 ∧ 0 < x ∧ x < b - 1) ∨
      (i = 2 ∧ j = 3 ∧ b < x ∧ x < d) ∨
      (i = 0 ∧ j = 3 ∧ m < x ∧ x ≤ c) ∨
      (i = 1 ∧ j = 3 ∧ c < x ∧ x ≤ m) := by
    intro i j h x hs hxi hxj
    fin_cases i <;> fin_cases j
    all_goals try exact absurd h (by decide)
    all_goals simp only [suppIdx, fIdx, d] at hs hxi hxj
    · exact Or.inl ⟨rfl, rfl, by omega, by omega⟩
    · omega
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩))
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
  -- Step 5: Deduce pairwise internal disjointness and assemble the TK₄ model.
  have hEnd_of_mem : ∀ {a₁ b₁ a₂ b₂ : Fin 4} (_ : a₁ < b₁) (hab₂ : a₂ < b₂) {z : V},
      (z = f a₁ ∨ z = f b₁) → z ∈ (P_lt a₂ b₂ hab₂).support → z = f a₂ ∨ z = f b₂ := by
    rintro a₁ b₁ a₂ b₂ _ hab₂ z (rfl | rfl) hz <;>
      exact (hAvoid_lt a₂ b₂ hab₂ _ hz).imp (congrArg f) (congrArg f)
  have hDisj_lt : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂), (i₁, j₁) ≠ (i₂, j₂) →
      ∀ v, v ∈ (P_lt i₁ j₁ h₁).support → v ∈ (P_lt i₂ j₂ h₂).support →
        (v = f i₁ ∨ v = f j₁) ∧ (v = f i₂ ∨ v = f j₂) := by
    intro i₁ j₁ h₁ i₂ j₂ h₂ hne v hv₁ hv₂
    obtain ⟨x₁, hx₁k, hs₁, rfl⟩ := hSupp_lt i₁ j₁ h₁ v hv₁
    obtain ⟨x₂, hx₂k, hs₂, hEq⟩ := hSupp_lt i₂ j₂ h₂ (p.v x₁) hv₂
    obtain rfl : x₁ = x₂ := p.inj_of_le hx₁k hx₂k hEq
    by_cases hE₁ : p.v x₁ = f i₁ ∨ p.v x₁ = f j₁
    · exact ⟨hE₁, hEnd_of_mem h₁ h₂ hE₁ hv₂⟩
    · by_cases hE₂ : p.v x₁ = f i₂ ∨ p.v x₁ = f j₂
      · exact ⟨hEnd_of_mem h₂ h₁ hE₂ hv₁, hE₂⟩
      · exfalso
        have hi₁ := hInt_lt i₁ j₁ h₁ x₁ hs₁
          (fun h ↦ hE₁ (Or.inl (congrArg p.v h))) (fun h ↦ hE₁ (Or.inr (congrArg p.v h)))
        have hi₂ := hInt_lt i₂ j₂ h₂ x₁ hs₂
          (fun h ↦ hE₂ (Or.inl (congrArg p.v h))) (fun h ↦ hE₂ (Or.inr (congrArg p.v h)))
        rcases hi₁ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
          ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
        rcases hi₂ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
          ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
        first | exact hne rfl | (simp only [d] at *; omega)
  exact isTopologicalMinor_completeGraph_of_lt hf_inj P_lt hPath_lt hAvoid_lt hDisj_lt

private lemma KPath.card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (p : KPath G k) :
    k < Fintype.card V := by
  have hcard : (Finset.Iic k).card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card_of_injOn p.v (fun _ _ ↦ Finset.mem_univ _)
      (by simpa [Set.InjOn] using p.inj)
  simp only [Nat.card_Iic, Finset.card_univ] at hcard
  omega

private def KPath.prepend {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k) (u : V)
    (hadj : G.Adj u (p.v 0)) (hnotmem : ∀ j ≤ k, p.v j ≠ u) : KPath G (k + 1) where
  v i := if i = 0 then u else p.v (i - 1)
  inj := by
    intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [hi0, hj0, ↓reduceIte] at hij
      exact absurd hij.symm (hnotmem (j - 1) (by omega))
    · simp only [hi0, hj0, ↓reduceIte] at hij
      exact absurd hij (hnotmem (i - 1) (by omega))
    · simp only [hi0, hj0, ↓reduceIte] at hij
      have : i - 1 = j - 1 := p.inj_of_le (by omega) (by omega) hij
      omega
  adj := by
    intro i hi
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, zero_add, one_ne_zero, tsub_self, hadj]
    · have hne0 : i + 1 ≠ 0 := by omega
      simp only [hi0, hne0, ↓reduceIte]
      have heq : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [heq]
      exact p.adj (i - 1) (by omega)

private def KPath.rotate {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : KPath G k) (b : ℕ)
    (hbk : b ≤ k) (hadjb : G.Adj (p.v 0) (p.v b)) : KPath G k where
  v i := if i < b then p.v (b - 1 - i) else p.v i
  inj := by
    let σ : ℕ → ℕ := fun i ↦ if i < b then b - 1 - i else i
    have hσ_inv : Function.Involutive σ := fun i ↦ by
      dsimp [σ]; split_ifs <;> omega
    intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    have hi' : σ i ≤ k := by dsimp [σ]; split_ifs <;> omega
    have hj' : σ j ≤ k := by dsimp [σ]; split_ifs <;> omega
    have heq : p.v (σ i) = p.v (σ j) := by
      dsimp [σ]
      by_cases hi1 : i < b <;> by_cases hj1 : j < b <;>
        simp only [hi1, hj1, ↓reduceIte] at hij ⊢ <;> exact hij
    exact hσ_inv.injective (p.inj hi' hj' heq)
  adj := by
    intro i hi
    by_cases h1 : i + 1 < b
    · have h0 : i < b := by omega
      simp only [h0, h1, ↓reduceIte]
      have heq : b - 1 - i = (b - 1 - (i + 1)) + 1 := by omega
      rw [heq]
      exact (p.adj (b - 1 - (i + 1)) (by omega)).symm
    · by_cases h2 : i < b
      · have heq : i + 1 = b := by omega
        have hz : b - 1 - i = 0 := by omega
        simp only [h2, heq, hz, lt_self_iff_false, ↓reduceIte]
        exact hadjb
      · simp only [h2, h1, ↓reduceIte]
        exact p.adj i hi

/-! ### Dirac's `TK₄` theorem -/

/-- **Dirac's `TK₄` theorem**: every finite simple graph with minimum degree at least `3` contains
a subdivision of `K₄` (`IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G`). -/
theorem isTopologicalMinor_completeGraph_fin4_of_three_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : 3 ≤ G.minDegree) :
    IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G := by
  classical
  -- Step 1: Select a maximum-length path index `k`.
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact absurd (G.minDegree_of_subsingleton ▸ hdeg) (by omega)
  let K : Set ℕ := {n : ℕ | Nonempty (KPath G n)}
  have hK_ne : K.Nonempty :=
    let ⟨v₀⟩ := hne
    ⟨0, ⟨⟨fun _ ↦ v₀, by
      simp only [Set.InjOn, Set.mem_Iic, nonpos_iff_eq_zero, forall_const, forall_eq, imp_self],
      by omega⟩⟩⟩
  have hK_bdd : BddAbove K := ⟨Fintype.card V, fun _ ⟨p⟩ ↦ le_of_lt p.card_le⟩
  let k := sSup K
  have hk_mem : k ∈ K := Nat.sSup_mem hK_ne hK_bdd
  have hk_max : ∀ q : KPath G (k + 1), False := fun q ↦
    not_le.2 (Nat.lt_succ_self k) (le_csSup hK_bdd ⟨q⟩)
  -- Step 2: Bound the high-index neighbors of `p.v 0` on any longest path `p`.
  let nbrs (p : KPath G k) : Finset ℕ :=
    (Finset.Iic k).filter fun j ↦ G.Adj (p.v 0) (p.v j)
  let highNbrs (p : KPath G k) : Finset ℕ := (nbrs p).erase 1
  have hhigh_card : ∀ p : KPath G k, 1 < (highNbrs p).card := by
    intro p
    have hsub : G.neighborFinset (p.v 0) ⊆ (nbrs p).image p.v := by
      intro u hu
      rw [mem_neighborFinset] at hu
      have hex : ∃ j ≤ k, p.v j = u := by
        by_contra hcon
        push Not at hcon
        exact hk_max (p.prepend u hu.symm hcon)
      obtain ⟨j, hjk, rfl⟩ := hex
      exact Finset.mem_image_of_mem p.v
        (by simp only [Finset.mem_filter, Finset.mem_Iic, hjk, hu, and_self, nbrs])
    have hcard3 : 3 ≤ (nbrs p).card := by
      have hdeg_v₀ : 3 ≤ (G.neighborFinset (p.v 0)).card :=
        hdeg.trans (G.minDegree_le_degree (p.v 0))
      have hcard_sub : (G.neighborFinset (p.v 0)).card ≤ ((nbrs p).image p.v).card :=
        Finset.card_le_card hsub
      exact (hdeg_v₀.trans hcard_sub).trans Finset.card_image_le
    have hcard_erase : (nbrs p).card - 1 ≤ (highNbrs p).card := Finset.pred_card_le_card_erase
    omega
  have hhigh_ne : ∀ p : KPath G k, (highNbrs p).Nonempty :=
    fun p ↦ Finset.card_pos.mp (by have := hhigh_card p; omega)
  let bOf (p : KPath G k) : ℕ := (highNbrs p).min' (hhigh_ne p)
  let cOf (p : KPath G k) : ℕ := (highNbrs p).max' (hhigh_ne p)
  have hmem_high : ∀ (p : KPath G k) (j : ℕ),
      j ∈ highNbrs p → 1 < j ∧ j ≤ k ∧ G.Adj (p.v 0) (p.v j) := by
    intro p j hj
    have hne1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    have hj' : j ∈ nbrs p := (Finset.mem_erase.mp hj).2
    simp only [nbrs, Finset.mem_filter, Finset.mem_Iic] at hj'
    have hj0 : j ≠ 0 := fun h0 ↦ G.loopless.irrefl (p.v 0) (h0 ▸ hj'.2)
    exact ⟨by omega, hj'.1, hj'.2⟩
  have hbOf_lt_cOf : ∀ p : KPath G k, bOf p < cOf p := by
    intro p
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (hhigh_card p)
    have hb_le_x : bOf p ≤ x := Finset.min'_le _ _ hx
    have hx_le_c : x ≤ cOf p := Finset.le_max' _ _ hx
    have hb_le_y : bOf p ≤ y := Finset.min'_le _ _ hy
    have hy_le_c : y ≤ cOf p := Finset.le_max' _ _ hy
    omega
  -- Step 3: Choose a longest path minimizing `b = bOf p` and apply Pósa rotation.
  obtain ⟨p₀⟩ := hk_mem
  have hex_b : ∃ b₀ : ℕ, ∃ p : KPath G k, bOf p = b₀ := ⟨bOf p₀, p₀, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex_b
  have hmin : ∀ p' : KPath G k, bOf p ≤ bOf p' :=
    fun p' ↦ hp ▸ Nat.find_min' hex_b ⟨p', rfl⟩
  let b := bOf p
  let c := cOf p
  obtain ⟨hb, hbk, hadjb⟩ := hmem_high p b (Finset.min'_mem _ _)
  obtain ⟨_, hck, hadjc⟩ := hmem_high p c (Finset.max'_mem _ _)
  have hbc : b < c := hbOf_lt_cOf p
  let rot := p.rotate b hbk hadjb
  let m := cOf rot
  have hbm : b < m := lt_of_le_of_lt (hmin rot) (hbOf_lt_cOf rot)
  obtain ⟨_, hmk, hadjm_rot⟩ := hmem_high rot m (Finset.max'_mem _ _)
  -- Step 4: Combine chords `b`, `c`, and `m` into a topological `K₄`.
  have hrot0 : rot.v 0 = p.v (b - 1) := by
    dsimp [rot, KPath.rotate]
    simp only [show 0 < b by omega, ↓reduceIte]
  have hrotm : rot.v m = p.v m := by
    dsimp [rot, KPath.rotate]
    simp only [show ¬(m < b) by omega, ↓reduceIte]
  rw [hrot0, hrotm] at hadjm_rot
  exact p.isTopologicalMinor_completeGraph_fin4_of_chords hb hbc hck hbm hmk hadjb hadjc hadjm_rot

/-- Every finite `3`-vertex-connected simple graph contains a topological `K₄`
(`IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G`). -/
theorem isTopologicalMinor_completeGraph_fin4_of_isVertexConnected_three {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.IsVertexConnected 3) :
    IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G := by
  classical
  cases nonempty_fintype V
  have hcard : 4 ≤ Fintype.card V := by
    have hcard4 := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at hcard4
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : 3 ≤ G.minDegree := by
    exact_mod_cast hconn.isEdgeConnected.le_minDegree
  exact isTopologicalMinor_completeGraph_fin4_of_three_le_minDegree G hdeg

/-- Every finite simple graph with vertex connectivity `κ(G) ≥ 3` contains a topological `K₄`. -/
theorem isTopologicalMinor_completeGraph_fin4_of_three_le_vertexConnectivity {V : Type*} [Finite V]
    (G : SimpleGraph V) (hκ : (3 : ℕ∞) ≤ G.vertexConnectivity) :
    IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [G.vertexConnectivity_of_isEmpty] at hκ
    norm_num at hκ
  have hconn3 : G.IsVertexConnected 3 := (isVertexConnected_iff_le_vertexConnectivity 3).mpr hκ
  exact isTopologicalMinor_completeGraph_fin4_of_isVertexConnected_three G hconn3

section Examples

example : IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 5)) :=
  isTopologicalMinor_completeGraph_fin4_of_three_le_minDegree (⊤ : SimpleGraph (Fin 5))
    (by decide)

example : IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 5)) :=
  isTopologicalMinor_completeGraph_fin4_of_isVertexConnected_three _
    (isVertexConnected_top_iff.mpr (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      decide))

example : IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 5)) :=
  isTopologicalMinor_completeGraph_fin4_of_three_le_vertexConnectivity _ (by
    rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide)

end Examples

end PaperLib.SimpleGraph
