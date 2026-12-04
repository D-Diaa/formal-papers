module

public import PaperLib.Combinatorics.ImpartialGame.Wythoff
public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.NumberTheory.Beatty.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fraenkel's Generalized Two-Heap Impartial Game $\mathrm{NIM}(a, 1)$

This module develops the combinatorial game theory of Fraenkel's generalized two-heap impartial
game $\mathrm{NIM}(a, 1)$ (A. S. Fraenkel, *Canad. Math. Bull.* **12** (1969), 501–509;
*Theoret. Comput. Sci.* **199** (1998), 49–60) on `Digraph.fraenkelNim a : Digraph (ℕ × ℕ)` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Game digraph**: bounded-ratio two-heap move set `Digraph.fraenkelTwoHeapMoves`, game digraph
   `Digraph.fraenkelNim`, specialization to Wythoff's game at $a = 1$, transposition automorphism
   `Digraph.fraenkelNimSwapIso`, strictly decreasing token-sum potential, reverse well-foundedness,
   out-local finiteness, and unique terminal sink `(0, 0)`.
2. **Complementary partitions & Berge kernels**: `Digraph.IsFraenkelComplementary`, symmetric
   cold-pair set `Digraph.fraenkelPairSet`, internal stability, external domination, and
   characterizations of `Digraph.IsPPosition`, `Digraph.grundy = 0`, and `Digraph.toPGame ≈ 0`.
3. **Canonical mex construction**: recursive sequences `Digraph.fraenkelNimLower` and
   `Digraph.fraenkelNimUpper`, complementarity, specialization to `wythoffLower`/`wythoffUpper` at
   $a = 1$, canonical P-position theorem (`Digraph.isPPosition_fraenkelNim_iff`), and concrete
   positive/negative witnesses at $a = 2$.
-/

public section

open Function Relation Set

namespace Digraph

/-! ### 1. Two-heap move sets and the Fraenkel Nim game digraph -/

/-- Two-heap moves in Fraenkel's game $\mathrm{NIM}(a, 1)$: removing positive token counts
`t ≥ 1` and `u ≥ 1` from the two heaps subject to `t ≤ a * u` and `u ≤ a * t`. -/
def fraenkelTwoHeapMoves (a : ℕ) (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | ∃ t u : ℕ, 1 ≤ t ∧ 1 ≤ u ∧ q.1 + t = p.1 ∧ q.2 + u = p.2 ∧ t ≤ a * u ∧ u ≤ a * t}

/-- Definitional unfolding of `Digraph.fraenkelTwoHeapMoves`. -/
lemma fraenkelTwoHeapMoves_def (a : ℕ) (p : ℕ × ℕ) :
    fraenkelTwoHeapMoves a p =
      {q | ∃ t u : ℕ, 1 ≤ t ∧ 1 ≤ u ∧ q.1 + t = p.1 ∧ q.2 + u = p.2 ∧
        t ≤ a * u ∧ u ≤ a * t} := by rfl

/-- Membership characterization for `Digraph.fraenkelTwoHeapMoves`. -/
@[simp, grind =]
theorem mem_fraenkelTwoHeapMoves_iff {a : ℕ} {p q : ℕ × ℕ} :
    q ∈ fraenkelTwoHeapMoves a p ↔
      ∃ t u : ℕ, 1 ≤ t ∧ 1 ≤ u ∧ q.1 + t = p.1 ∧ q.2 + u = p.2 ∧
        t ≤ a * u ∧ u ≤ a * t := .rfl

/-- At `a = 1`, `Digraph.fraenkelTwoHeapMoves 1 p` coincides with `Digraph.wythoffDiagMoves p`. -/
theorem fraenkelTwoHeapMoves_one_eq_wythoffDiagMoves (p : ℕ × ℕ) :
    fraenkelTwoHeapMoves 1 p = wythoffDiagMoves p := by
  ext q
  simp only [mem_fraenkelTwoHeapMoves_iff, mem_wythoffDiagMoves_iff, one_mul]
  exact ⟨fun ⟨t, u, ht, _, h1, h2, htu, hut⟩ ↦ ⟨t, ht, h1, le_antisymm htu hut ▸ h2⟩,
    fun ⟨t, ht, h1, h2⟩ ↦ ⟨t, t, ht, ht, h1, h2, le_rfl, le_rfl⟩⟩

/-- The game digraph of Fraenkel's generalized two-heap impartial game $\mathrm{NIM}(a, 1)$ on
`ℕ × ℕ`. -/
def fraenkelNim (a : ℕ) : Digraph (ℕ × ℕ) :=
  ⟨fun p q ↦ q ∈ wythoffHorizMoves p ∨ q ∈ wythoffVertMoves p ∨ q ∈ fraenkelTwoHeapMoves a p⟩

/-- Definitional unfolding of `Digraph.fraenkelNim`. -/
lemma fraenkelNim_def (a : ℕ) :
    fraenkelNim a =
      ⟨fun p q ↦ q ∈ wythoffHorizMoves p ∨ q ∈ wythoffVertMoves p ∨
        q ∈ fraenkelTwoHeapMoves a p⟩ := by rfl

/-- Adjacency characterization for `Digraph.fraenkelNim`. -/
@[simp, grind =]
theorem fraenkelNim_adj_iff {a : ℕ} {p q : ℕ × ℕ} :
    (fraenkelNim a).Adj p q ↔
      q ∈ wythoffHorizMoves p ∨ q ∈ wythoffVertMoves p ∨ q ∈ fraenkelTwoHeapMoves a p := .rfl

/-- At `a = 1`, `Digraph.fraenkelNim 1` equals Wythoff's game digraph `Digraph.wythoff`. -/
theorem fraenkelNim_one_eq_wythoff : fraenkelNim 1 = wythoff := by
  ext p q
  simp only [fraenkelNim_adj_iff, wythoff_adj_iff, fraenkelTwoHeapMoves_one_eq_wythoffDiagMoves]

private lemma fraenkelNim_adj_swap {a : ℕ} {p q : ℕ × ℕ} (h : (fraenkelNim a).Adj p q) :
    (fraenkelNim a).Adj p.swap q.swap := by
  rcases fraenkelNim_adj_iff.mp h with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH
    exact fraenkelNim_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨h2, h1⟩)))
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV
    exact fraenkelNim_adj_iff.mpr (.inl (mem_wythoffHorizMoves_iff.mpr ⟨h2, h1⟩))
  · obtain ⟨t, u, ht, hu, h1, h2, htu, hut⟩ := mem_fraenkelTwoHeapMoves_iff.mp hD
    exact fraenkelNim_adj_iff.mpr
      (.inr (.inr (mem_fraenkelTwoHeapMoves_iff.mpr ⟨u, t, hu, ht, h2, h1, hut, htu⟩)))

/-- Coordinate transposition `(x, y) ↦ (y, x)` as an automorphism of `Digraph.fraenkelNim a`. -/
def fraenkelNimSwapIso (a : ℕ) : (fraenkelNim a).Iso (fraenkelNim a) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' := ⟨fraenkelNim_adj_swap, fraenkelNim_adj_swap⟩

/-- Evaluation of `Digraph.fraenkelNimSwapIso a` on a pair `p`. -/
@[simp]
theorem fraenkelNimSwapIso_apply (a : ℕ) (p : ℕ × ℕ) : fraenkelNimSwapIso a p = p.swap := by rfl

/-- Evaluation of `(Digraph.fraenkelNimSwapIso a).symm` on a pair `p`. -/
@[simp]
theorem fraenkelNimSwapIso_symm_apply (a : ℕ) (p : ℕ × ℕ) :
    (fraenkelNimSwapIso a).symm p = p.swap := by rfl

/-- Every legal move in `Digraph.fraenkelNim a` strictly decreases `p.1 + p.2`. -/
theorem add_lt_add_of_fraenkelNim_adj {a : ℕ} {p q : ℕ × ℕ} (h : (fraenkelNim a).Adj p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases fraenkelNim_adj_iff.mp h with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH; omega
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV; omega
  · obtain ⟨t, u, ht, hu, h1, h2, _, _⟩ := mem_fraenkelTwoHeapMoves_iff.mp hD; omega

/-- The reverse move relation of `Digraph.fraenkelNim a` is well-founded. -/
theorem fraenkelNim_wellFounded_flip (a : ℕ) : WellFounded (flip (fraenkelNim a).Adj) :=
  wellFounded_flip_of_measure (f := fun p ↦ p.1 + p.2) add_lt_add_of_fraenkelNim_adj

/-- `Digraph.fraenkelNim a` is out-locally finite. -/
theorem fraenkelNim_isOutLocallyFinite (a : ℕ) : (fraenkelNim a).IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]
  intro p
  refine ((Set.finite_le_nat p.1).prod (Set.finite_le_nat p.2)).subset fun q hq ↦ ?_
  change q.1 ≤ p.1 ∧ q.2 ≤ p.2
  rcases fraenkelNim_adj_iff.mp (mem_outNeighborSet_iff.mp hq) with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH; exact ⟨h1.le, h2.le⟩
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV; exact ⟨h1.le, h2.le⟩
  · obtain ⟨t, u, _, _, h1, h2, _, _⟩ := mem_fraenkelTwoHeapMoves_iff.mp hD
    exact ⟨by omega, by omega⟩

/-- `(0, 0)` is the unique terminal sink of `Digraph.fraenkelNim a`. -/
@[simp]
theorem isSink_fraenkelNim_iff {a : ℕ} {p : ℕ × ℕ} : (fraenkelNim a).IsSink p ↔ p = (0, 0) := by
  rw [isSink_iff]
  refine ⟨fun h ↦ Prod.ext ?_ ?_, fun hp q hq ↦ ?_⟩
  · by_contra h1
    exact h (0, p.2)
      (fraenkelNim_adj_iff.mpr (.inl (mem_wythoffHorizMoves_iff.mpr ⟨Nat.pos_of_ne_zero h1, rfl⟩)))
  · by_contra h2
    exact h (p.1, 0) (fraenkelNim_adj_iff.mpr
      (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨rfl, Nat.pos_of_ne_zero h2⟩))))
  · subst hp
    have := add_lt_add_of_fraenkelNim_adj hq
    omega

/-! ### 2. Complementary partitions and Berge kernel theorems -/

/-- Complementarity predicate for Fraenkel's game $\mathrm{NIM}(a, 1)$: two sequences
`A, B : ℕ → ℕ` are strictly increasing on `Set.Ici 1`, partition `Set.Ici 1`, and satisfy
`B n = a * A n + n` for all `n ≥ 1`. -/
def IsFraenkelComplementary (a : ℕ) (A B : ℕ → ℕ) : Prop :=
  (∀ m n : ℕ, 1 ≤ m → m < n → A m < A n) ∧
  (∀ m n : ℕ, 1 ≤ m → m < n → B m < B n) ∧
  (∀ n : ℕ, 1 ≤ n → 1 ≤ A n) ∧
  (∀ n : ℕ, 1 ≤ n → 1 ≤ B n) ∧
  Disjoint (A '' Set.Ici 1) (B '' Set.Ici 1) ∧
  (A '' Set.Ici 1 ∪ B '' Set.Ici 1 = Set.Ici 1) ∧
  (∀ n : ℕ, 1 ≤ n → B n = a * A n + n)

/-- Definitional unfolding of `Digraph.IsFraenkelComplementary`. -/
lemma isFraenkelComplementary_def (a : ℕ) (A B : ℕ → ℕ) :
    IsFraenkelComplementary a A B =
      ((∀ m n : ℕ, 1 ≤ m → m < n → A m < A n) ∧
        (∀ m n : ℕ, 1 ≤ m → m < n → B m < B n) ∧
        (∀ n : ℕ, 1 ≤ n → 1 ≤ A n) ∧
        (∀ n : ℕ, 1 ≤ n → 1 ≤ B n) ∧
        Disjoint (A '' Set.Ici 1) (B '' Set.Ici 1) ∧
        (A '' Set.Ici 1 ∪ B '' Set.Ici 1 = Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → B n = a * A n + n)) := by rfl

/-- Logical equivalence unfolding `Digraph.IsFraenkelComplementary`. -/
theorem isFraenkelComplementary_iff {a : ℕ} {A B : ℕ → ℕ} :
    IsFraenkelComplementary a A B ↔
      (∀ m n : ℕ, 1 ≤ m → m < n → A m < A n) ∧
      (∀ m n : ℕ, 1 ≤ m → m < n → B m < B n) ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ A n) ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ B n) ∧
      Disjoint (A '' Set.Ici 1) (B '' Set.Ici 1) ∧
      (A '' Set.Ici 1 ∪ B '' Set.Ici 1 = Set.Ici 1) ∧
      (∀ n : ℕ, 1 ≤ n → B n = a * A n + n) := .rfl

/-- Symmetric cold-pair set `{(0, 0)} ∪ {(A n, B n), (B n, A n) | n ≥ 1}`. -/
def fraenkelPairSet (A B : ℕ → ℕ) : Set (ℕ × ℕ) :=
  insert (0, 0) {p | ∃ n : ℕ, 1 ≤ n ∧ (p = (A n, B n) ∨ p = (B n, A n))}

/-- Definitional unfolding of `Digraph.fraenkelPairSet`. -/
lemma fraenkelPairSet_def (A B : ℕ → ℕ) :
    fraenkelPairSet A B =
      insert (0, 0) {p | ∃ n : ℕ, 1 ≤ n ∧ (p = (A n, B n) ∨ p = (B n, A n))} := by rfl

/-- Membership characterization for `Digraph.fraenkelPairSet`. -/
@[simp]
theorem mem_fraenkelPairSet_iff {A B : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ fraenkelPairSet A B ↔
      p = (0, 0) ∨ ∃ n : ℕ, 1 ≤ n ∧ (p = (A n, B n) ∨ p = (B n, A n)) := .rfl

private lemma swap_mem_fraenkelPairSet {A B : ℕ → ℕ} {p : ℕ × ℕ} (hp : p ∈ fraenkelPairSet A B) :
    p.swap ∈ fraenkelPairSet A B := by
  rcases mem_fraenkelPairSet_iff.mp hp with rfl | ⟨n, hn, rfl | rfl⟩
  · exact mem_fraenkelPairSet_iff.mpr (.inl rfl)
  · exact mem_fraenkelPairSet_iff.mpr (.inr ⟨n, hn, .inr rfl⟩)
  · exact mem_fraenkelPairSet_iff.mpr (.inr ⟨n, hn, .inl rfl⟩)

/-- `Digraph.fraenkelPairSet A B` is invariant under coordinate transposition. -/
theorem swap_mem_fraenkelPairSet_iff {A B : ℕ → ℕ} {p : ℕ × ℕ} :
    p.swap ∈ fraenkelPairSet A B ↔ p ∈ fraenkelPairSet A B :=
  ⟨swap_mem_fraenkelPairSet, swap_mem_fraenkelPairSet⟩

private lemma inj_of_strictMono_ici_one {f : ℕ → ℕ}
    (hf : ∀ m n : ℕ, 1 ≤ m → m < n → f m < f n) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (heq : f m = f n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd heq (hf m n hm hlt).ne
  · rfl
  · exact absurd heq.symm (hf n m hn hgt).ne

private lemma fraenkelPairSet_internal_stability_ordered {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {n : ℕ} (hn : 1 ≤ n) {q : ℕ × ℕ}
    (hadj : (fraenkelNim a).Adj (A n, B n) q) : q ∉ fraenkelPairSet A B := by
  obtain ⟨hA_mono, hB_mono, hA_pos, hB_pos, hdisj, _, hB_eq⟩ := hAB
  have hAn_pos := hA_pos n hn
  have hBn_pos := hB_pos n hn
  have hBn := hB_eq n hn
  intro hq
  rcases fraenkelNim_adj_iff.mp hadj with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH
    rcases mem_fraenkelPairSet_iff.mp hq with rfl | ⟨m, hm, rfl | rfl⟩
    · dsimp only at h2; omega
    · dsimp only at h1 h2; exact lt_irrefl _ (inj_of_strictMono_ici_one hB_mono hm hn h2 ▸ h1)
    · dsimp only at h2; exact Set.disjoint_left.mp hdisj ⟨m, hm, h2⟩ ⟨n, hn, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV
    rcases mem_fraenkelPairSet_iff.mp hq with rfl | ⟨m, hm, rfl | rfl⟩
    · dsimp only at h1; omega
    · dsimp only at h1 h2; exact lt_irrefl _ (inj_of_strictMono_ici_one hA_mono hm hn h1 ▸ h2)
    · dsimp only at h1; exact Set.disjoint_left.mp hdisj ⟨n, hn, rfl⟩ ⟨m, hm, h1⟩
  · obtain ⟨t, u, ht, hu, h1, h2, _, hut⟩ := mem_fraenkelTwoHeapMoves_iff.mp hD
    rcases mem_fraenkelPairSet_iff.mp hq with rfl | ⟨m, hm, rfl | rfl⟩
    · dsimp only at h1 h2
      have ht_eq : t = A n := by omega
      have hu_eq : u = B n := by omega
      rw [hu_eq, hBn, ht_eq] at hut; omega
    · dsimp only at h1 h2
      have hAm_lt : A m < A n := by omega
      have hmn : m < n := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hnm
        · exact lt_irrefl _ hAm_lt
        · exact (hA_mono n m hn hnm).not_gt hAm_lt
      have hBm := hB_eq m hm
      have hmul : a * A n = a * A m + a * t := by rw [← h1]; ring
      nlinarith
    · dsimp only at h1 h2
      have hBm := hB_eq m hm
      have hm1 : 1 ≤ m := hm
      have hle_An : A m + t + 1 ≤ A n := by rw [← h1]; nlinarith
      have hmul : a * (A m + t + 1) ≤ a * A n := Nat.mul_le_mul_left a hle_An
      have hmul_expand : a * (A m + t + 1) = a * A m + a * t + a := by ring
      nlinarith

/-- **Internal stability of `Digraph.fraenkelPairSet A B`**: no legal move in
`Digraph.fraenkelNim a` connects two positions in `fraenkelPairSet A B`. -/
theorem fraenkelPairSet_internal_stability {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {p q : ℕ × ℕ}
    (hp : p ∈ fraenkelPairSet A B) (hadj : (fraenkelNim a).Adj p q) :
    q ∉ fraenkelPairSet A B := by
  rcases mem_fraenkelPairSet_iff.mp hp with rfl | ⟨n, hn, rfl | rfl⟩
  · exact (isSink_fraenkelNim_iff.mpr rfl q hadj).elim
  · exact fraenkelPairSet_internal_stability_ordered ha hAB hn hadj
  · intro hq
    exact fraenkelPairSet_internal_stability_ordered ha hAB hn
      (fraenkelNim_adj_swap hadj) (swap_mem_fraenkelPairSet hq)

private lemma mul_sub_one_add {a x : ℕ} (ha : 1 ≤ a) : a * x = (a - 1) * x + x := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  ring

private lemma fraenkelPairSet_domination_lower_lt {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {n y : ℕ} (hn : 1 ≤ n) (hle : A n ≤ y) (hlt : y < B n) :
    ∃ q : ℕ × ℕ, (fraenkelNim a).Adj (A n, y) q ∧ q ∈ fraenkelPairSet A B := by
  obtain ⟨hA_mono, _, hA_pos, _, _, _, hB_eq⟩ := hAB
  let A₀ : ℕ → ℕ := fun k ↦ if k = 0 then 0 else A k
  let B₀ : ℕ → ℕ := fun k ↦ if k = 0 then 0 else B k
  let D : ℕ → ℕ := fun k ↦ B₀ k - A₀ k
  have hD_pos : ∀ k : ℕ, 1 ≤ k → D k = (a - 1) * A k + k := fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    have hBk := hB_eq k hk
    have hmul := mul_sub_one_add (x := A k) ha
    dsimp only [D, A₀, B₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    omega
  set d := y - A n
  have hd_lt_Dn : d < D n := by
    rw [hD_pos n hn]
    have hBn := hB_eq n hn; have hmul := mul_sub_one_add (x := A n) ha; omega
  let S : Finset ℕ := (Finset.range n).filter (fun k ↦ D k ≤ d)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by change 0 ≤ d; omega⟩
  set m := S.max' ⟨0, h0S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hmn : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
  have hDm_le : D m ≤ d := (Finset.mem_filter.mp hmS).2
  have hd_lt_Dm1 : d < D (m + 1) := by
    rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with hm1n | hm1n
    · rwa [hm1n]
    · by_contra hle_d; push Not at hle_d
      have := Finset.le_max' S (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1n, hle_d⟩)
      omega
  have hA₀_lt : A₀ m < A n := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · have := hA_pos n hn
      dsimp only [A₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)]; omega
    · dsimp only [A₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact hA_mono m n hm hmn
  have hB₀_eq : B₀ m = A₀ m + D m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · have hA0 : A₀ m = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)
      have hB0 : B₀ m = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)
      have hD0 : D m = B₀ m - A₀ m := rfl; omega
    · have hBm := hB_eq m hm; have hmul := mul_sub_one_add (x := A m) ha
      dsimp only [B₀, A₀, D]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; omega
  let t := A n - A₀ m
  let u := y - B₀ m
  have hAm1_le : A (m + 1) ≤ A n := by
    rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with hm1n | hm1n
    · rw [hm1n]
    · exact (hA_mono (m + 1) n (by omega) hm1n).le
  have hd_bound : d ≤ (a - 1) * A n + m := by
    have := hD_pos (m + 1) (by omega)
    have := Nat.mul_le_mul_left (a - 1) hAm1_le; omega
  have hDm_plus : D m + (a - 1) * t = (a - 1) * A n + m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · have hD0 : D m = 0 := by rw [hm0]; rfl
      have hA0 : A₀ m = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)
      rw [hD0, hm0, zero_add, add_zero]; dsimp only [t]; rw [hA0, Nat.sub_zero]
    · rw [hD_pos m hm]
      have hA₀m : A₀ m = A m := ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
      have ht_eq : A m + t = A n := by omega
      calc (a - 1) * A m + m + (a - 1) * t = (a - 1) * (A m + t) + m := by ring
        _ = (a - 1) * A n + m := by rw [ht_eq]
  have htau : t ≤ a * u := by have := Nat.mul_le_mul_right u ha; omega
  have huat : u ≤ a * t := by have := mul_sub_one_add (x := t) ha; omega
  refine ⟨(A₀ m, B₀ m),
    fraenkelNim_adj_iff.mpr (.inr (.inr (mem_fraenkelTwoHeapMoves_iff.mpr
      ⟨t, u, by omega, by omega, by omega, by omega, htau, huat⟩))), ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · dsimp only [A₀, B₀]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)]
    exact mem_fraenkelPairSet_iff.mpr (.inl rfl)
  · dsimp only [A₀, B₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    exact mem_fraenkelPairSet_iff.mpr (.inr ⟨m, hm, .inl rfl⟩)

private lemma fraenkelPairSet_external_domination_of_le {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {p : ℕ × ℕ} (hle : p.1 ≤ p.2)
    (hp : p ∉ fraenkelPairSet A B) :
    ∃ q : ℕ × ℕ, (fraenkelNim a).Adj p q ∧ q ∈ fraenkelPairSet A B := by
  have hunion := hAB.2.2.2.2.2.1
  have hB_eq := hAB.2.2.2.2.2.2
  rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
  · have hp2 : 0 < p.2 := by
      by_contra h0; exact hp (mem_fraenkelPairSet_iff.mpr (.inl (Prod.ext hp1 (by omega))))
    exact ⟨(0, 0),
      fraenkelNim_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨hp1.symm, hp2⟩))),
      mem_fraenkelPairSet_iff.mpr (.inl rfl)⟩
  · have hmem : p.1 ∈ A '' Set.Ici 1 ∪ B '' Set.Ici 1 := by rw [hunion]; exact hp1
    rcases hmem with ⟨n, hn, hAn⟩ | ⟨m, hm, hBm⟩
    · rcases lt_trichotomy p.2 (B n) with hlt | heq | hgt
      · rw [show p = (A n, p.2) from Prod.ext hAn.symm rfl]
        exact fraenkelPairSet_domination_lower_lt ha hAB hn (hAn ▸ hle) hlt
      · exact absurd (mem_fraenkelPairSet_iff.mpr (.inr ⟨n, hn, .inl (Prod.ext hAn.symm heq)⟩)) hp
      · exact ⟨(A n, B n),
          fraenkelNim_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨hAn, hgt⟩))),
          mem_fraenkelPairSet_iff.mpr (.inr ⟨n, hn, .inl rfl⟩)⟩
    · have hBm_eq := hB_eq m hm; have hm1 : 1 ≤ m := hm
      exact ⟨(B m, A m),
        fraenkelNim_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨hBm, by nlinarith⟩))),
        mem_fraenkelPairSet_iff.mpr (.inr ⟨m, hm, .inr rfl⟩)⟩

/-- **External domination of `Digraph.fraenkelPairSet A B`**: every position outside
`fraenkelPairSet A B` admits a legal move in `Digraph.fraenkelNim a` into `fraenkelPairSet A B`. -/
theorem fraenkelPairSet_external_domination {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {p : ℕ × ℕ} (hp : p ∉ fraenkelPairSet A B) :
    ∃ q : ℕ × ℕ, (fraenkelNim a).Adj p q ∧ q ∈ fraenkelPairSet A B := by
  rcases le_total p.1 p.2 with hle | hge
  · exact fraenkelPairSet_external_domination_of_le ha hAB hle hp
  · have hswap : p.swap ∉ fraenkelPairSet A B := fun h ↦ hp (swap_mem_fraenkelPairSet h)
    obtain ⟨q, hadj, hq⟩ := fraenkelPairSet_external_domination_of_le ha hAB hge hswap
    exact ⟨q.swap, fraenkelNim_adj_swap hadj, swap_mem_fraenkelPairSet hq⟩

/-- **Berge kernel P-position theorem for complementary sequences**: for any `1 ≤ a` and
Fraenkel-complementary `(A, B)`, `p` is a P-position of `fraenkelNim a` iff
`p ∈ fraenkelPairSet A B`. -/
theorem isPPosition_fraenkelNim_iff_of_complementary {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {p : ℕ × ℕ} :
    (fraenkelNim a).IsPPosition (fraenkelNim_wellFounded_flip a) p ↔ p ∈ fraenkelPairSet A B :=
  isPPosition_iff_of_kernel (fraenkelNim_wellFounded_flip a)
    (fun _ _ hp hadj ↦ fraenkelPairSet_internal_stability ha hAB hp hadj)
    (fun _ hp ↦ fraenkelPairSet_external_domination ha hAB hp) p

/-- Grundy value zero characterization of `Digraph.fraenkelNim a` from a complementary pair. -/
theorem grundy_fraenkelNim_eq_zero_iff_of_complementary {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {p : ℕ × ℕ} :
    (fraenkelNim a).grundy (fraenkelNim_wellFounded_flip a)
        (fraenkelNim_isOutLocallyFinite a) p = 0 ↔
      p ∈ fraenkelPairSet A B :=
  grundy_eq_zero_iff_isPPosition.trans (isPPosition_fraenkelNim_iff_of_complementary ha hAB)

/-- Conway pre-game zero-equivalence characterization of `Digraph.fraenkelNim a` from a
complementary pair. -/
theorem toPGame_fraenkelNim_equiv_zero_iff_of_complementary {a : ℕ} {A B : ℕ → ℕ} (ha : 1 ≤ a)
    (hAB : IsFraenkelComplementary a A B) {p : ℕ × ℕ} :
    ((fraenkelNim a).toPGame (fraenkelNim_wellFounded_flip a) p).Equiv 0 ↔
      p ∈ fraenkelPairSet A B :=
  (toPGame_equiv_zero_iff_isPPosition (fraenkelNim_wellFounded_flip a) p).trans
    (isPPosition_fraenkelNim_iff_of_complementary ha hAB)

/-! ### 3. Canonical mex construction and P-position theorem -/

/-- Canonical lower Fraenkel sequence `A_a : ℕ → ℕ`, defined recursively by `A_a 0 = 0` and
`A_a (m + 1) = mex₁ ({0} ∪ {A_a k | 1 ≤ k ≤ m} ∪ {a * A_a k + k | 1 ≤ k ≤ m})`. -/
noncomputable def fraenkelNimLower (a : ℕ) : ℕ → ℕ :=
  wellFounded_lt.fix fun n f ↦
    match n with
    | 0 => 0
    | m + 1 =>
      let prevLower := (Finset.Icc 1 m).attach.image fun k ↦
        f k.1 (Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2)
      let prevUpper := (Finset.Icc 1 m).attach.image fun k ↦
        a * f k.1 (Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2) + k.1
      Nat.mexGap 1 (insert 0 (prevLower ∪ prevUpper))

/-- Canonical upper Fraenkel sequence `B_a : ℕ → ℕ`, with `B_a 0 = 0` and
`B_a n = a * A_a n + n` for `n ≥ 1`. -/
noncomputable def fraenkelNimUpper (a n : ℕ) : ℕ :=
  if n = 0 then 0 else a * fraenkelNimLower a n + n

/-- At `n = 0`, `fraenkelNimLower a 0 = 0`. -/
@[simp]
theorem fraenkelNimLower_zero (a : ℕ) : fraenkelNimLower a 0 = 0 := by
  rw [fraenkelNimLower, WellFounded.fix_eq]

/-- At `n = 0`, `fraenkelNimUpper a 0 = 0`. -/
@[simp]
theorem fraenkelNimUpper_zero (a : ℕ) : fraenkelNimUpper a 0 = 0 := by simp [fraenkelNimUpper]

/-- Shift identity `fraenkelNimUpper a n = a * fraenkelNimLower a n + n` for all `a, n : ℕ`. -/
theorem fraenkelNimUpper_eq_add (a n : ℕ) :
    fraenkelNimUpper a n = a * fraenkelNimLower a n + n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [fraenkelNimUpper, hn.ne']

/-- Recursive mex step equation for `Digraph.fraenkelNimLower` over `Finset.Icc 1 m`. -/
theorem fraenkelNimLower_succ (a m : ℕ) :
    fraenkelNimLower a (m + 1) =
      Nat.mexGap 1
        (insert 0
          ((Finset.Icc 1 m).image (fraenkelNimLower a) ∪
            (Finset.Icc 1 m).image (fraenkelNimUpper a))) := by
  conv_lhs => rw [fraenkelNimLower, WellFounded.fix_eq]
  change Nat.mexGap 1
    (insert 0
      (((Finset.Icc 1 m).attach.image fun k ↦ fraenkelNimLower a k.1) ∪
        ((Finset.Icc 1 m).attach.image fun k ↦ a * fraenkelNimLower a k.1 + k.1))) = _
  congr 2; ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    fraenkelNimUpper_eq_add]
  exact or_congr ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩⟩
    ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩⟩

/-- Equivalent recursive mex step equation for `Digraph.fraenkelNimLower` over
`Finset.range (m + 1)`. -/
theorem fraenkelNimLower_succ_eq_mex_range (a m : ℕ) :
    fraenkelNimLower a (m + 1) =
      Nat.mexGap 1
        ((Finset.range (m + 1)).image (fraenkelNimLower a) ∪
          (Finset.range (m + 1)).image (fraenkelNimUpper a)) := by
  rw [fraenkelNimLower_succ]; congr 1; ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_range]
  constructor
  · rintro (rfl | ⟨k, ⟨_, hkm⟩, rfl⟩ | ⟨k, ⟨_, hkm⟩, rfl⟩)
    · exact .inl ⟨0, Nat.succ_pos m, fraenkelNimLower_zero a⟩
    · exact .inl ⟨k, Nat.lt_succ_of_le hkm, rfl⟩
    · exact .inr ⟨k, Nat.lt_succ_of_le hkm, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact .inl (fraenkelNimLower_zero a)
      · exact .inr (.inl ⟨k, ⟨hk0, Nat.le_of_lt_succ hk⟩, rfl⟩)
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact .inl (fraenkelNimUpper_zero a)
      · exact .inr (.inr ⟨k, ⟨hk0, Nat.le_of_lt_succ hk⟩, rfl⟩)

private lemma fraenkelNimLower_pos (a : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fraenkelNimLower a n := by
  rcases n with _ | m
  · omega
  · rw [fraenkelNimLower_succ]
    set S := insert 0 ((Finset.Icc 1 m).image (fraenkelNimLower a) ∪
      (Finset.Icc 1 m).image (fraenkelNimUpper a))
    have hne0 : Nat.mexGap 1 S ≠ 0 :=
      fun h0 ↦ Nat.mexGap_one_notMem S (h0 ▸ Finset.mem_insert_self 0 _)
    omega

private lemma fraenkelNimLower_strictMono_ici_one (a : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    fraenkelNimLower a m < fraenkelNimLower a n := by
  rcases n with _ | k
  · omega
  · have hle : fraenkelNimLower a m ≤ fraenkelNimLower a (k + 1) := by
      rcases m with _ | m'
      · omega
      · rw [fraenkelNimLower_succ, fraenkelNimLower_succ]
        refine Nat.mexGap_mono (Finset.insert_subset_insert 0 (Finset.union_subset_union ?_ ?_))
        · exact Finset.image_subset_image (Finset.Icc_subset_Icc_right (by omega))
        · exact Finset.image_subset_image (Finset.Icc_subset_Icc_right (by omega))
    have hne : fraenkelNimLower a m ≠ fraenkelNimLower a (k + 1) := by
      rw [fraenkelNimLower_succ]; intro heq
      apply Nat.mexGap_one_notMem
        (insert 0 ((Finset.Icc 1 k).image (fraenkelNimLower a) ∪
          (Finset.Icc 1 k).image (fraenkelNimUpper a)))
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm, by omega⟩)))
    omega

private lemma le_fraenkelNimLower (a n : ℕ) : n ≤ fraenkelNimLower a n := by
  refine Nat.strongRecOn n fun k ih ↦ ?_
  rcases k with _ | m
  · exact Nat.zero_le _
  · rcases m with _ | m'
    · exact fraenkelNimLower_pos a le_rfl
    · have hlt : fraenkelNimLower a (m' + 1) < fraenkelNimLower a (m' + 2) :=
        fraenkelNimLower_strictMono_ici_one a (Nat.succ_pos m') (Nat.lt_succ_self (m' + 1))
      have hle := ih (m' + 1) (Nat.lt_succ_self (m' + 1))
      change m' + 2 ≤ fraenkelNimLower a (m' + 2)
      omega

/-- **Fraenkel's complementarity theorem**: for every `a ≥ 1`, `fraenkelNimLower a` and
`fraenkelNimUpper a` satisfy `Digraph.IsFraenkelComplementary`. -/
theorem isFraenkelComplementary_fraenkelNimLower_upper {a : ℕ} (ha : 1 ≤ a) :
    IsFraenkelComplementary a (fraenkelNimLower a) (fraenkelNimUpper a) := by
  refine ⟨fun m n hm hmn ↦ fraenkelNimLower_strictMono_ici_one a hm hmn, ?_,
    fun n hn ↦ fraenkelNimLower_pos a hn, ?_, ?_, ?_, fun n _ ↦ fraenkelNimUpper_eq_add a n⟩
  · intro m n hm hmn
    have hlt := fraenkelNimLower_strictMono_ici_one a hm hmn
    rw [fraenkelNimUpper_eq_add, fraenkelNimUpper_eq_add]; nlinarith
  · intro n hn
    have hAn := fraenkelNimLower_pos a hn
    rw [fraenkelNimUpper_eq_add]; nlinarith
  · rw [Set.disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ ⟨m, hm, hBm⟩
    have hm1 : 1 ≤ m := hm
    have hAm_pos := fraenkelNimLower_pos a hm1
    have hAm_lt_An : fraenkelNimLower a m < fraenkelNimLower a n := by
      rw [← hBm, fraenkelNimUpper_eq_add]; nlinarith
    have hmn : m < n := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hnm
      · exact lt_irrefl _ hAm_lt_An
      · exact (fraenkelNimLower_strictMono_ici_one a hn hnm).not_gt hAm_lt_An
    rcases n with _ | k
    · omega
    · have hsucc := fraenkelNimLower_succ a k
      apply Nat.mexGap_one_notMem
        (insert 0 ((Finset.Icc 1 k).image (fraenkelNimLower a) ∪
          (Finset.Icc 1 k).image (fraenkelNimUpper a)))
      rw [← hsucc, ← hBm]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)))
  · ext x; simp only [Set.mem_union, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact fraenkelNimLower_pos a hn
      · have hAn := fraenkelNimLower_pos a hn; rw [fraenkelNimUpper_eq_add]; nlinarith
    · intro hx
      have hx_lt : x < fraenkelNimLower a (x + 1) :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (le_fraenkelNimLower a (x + 1))
      rw [fraenkelNimLower_succ] at hx_lt
      have hmem := Nat.mem_of_lt_mexGap_one hx_lt
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hmem
      rcases hmem with rfl | ⟨n, ⟨hn, _⟩, rfl⟩ | ⟨n, ⟨hn, _⟩, rfl⟩
      · omega
      · exact .inl ⟨n, hn, rfl⟩
      · exact .inr ⟨n, hn, rfl⟩

/-- At `a = 1`, `Digraph.fraenkelNimLower 1` coincides with `Digraph.wythoffLower`. -/
theorem fraenkelNimLower_one_eq_wythoffLower (n : ℕ) :
    fraenkelNimLower 1 n = wythoffLower n := by
  refine Nat.strongRecOn n fun k ih ↦ ?_
  rcases k with _ | m
  · rw [fraenkelNimLower_zero, wythoffLower_zero]
  · rw [fraenkelNimLower_succ_eq_mex_range, wythoffLower_eq_fraenkelAlpha,
      Beatty.natSeq_fraenkelAlpha_eq_mex le_rfl (m + 1)]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, fraenkelNimUpper_eq_add,
      Beatty.natSeq_fraenkelBeta, one_mul]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact .inl ⟨j, hj, by rw [← wythoffLower_eq_fraenkelAlpha, ← ih j hj]⟩
      · exact .inr ⟨j, hj, by rw [← wythoffLower_eq_fraenkelAlpha, ← ih j hj]⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact .inl ⟨j, hj, by rw [ih j hj, wythoffLower_eq_fraenkelAlpha]⟩
      · exact .inr ⟨j, hj, by rw [ih j hj, wythoffLower_eq_fraenkelAlpha]⟩

/-- At `a = 1`, `Digraph.fraenkelNimUpper 1` coincides with `Digraph.wythoffUpper`. -/
theorem fraenkelNimUpper_one_eq_wythoffUpper (n : ℕ) :
    fraenkelNimUpper 1 n = wythoffUpper n := by
  rw [fraenkelNimUpper_eq_add, fraenkelNimLower_one_eq_wythoffLower, wythoffUpper_eq_add, one_mul]

/-- The canonical cold-pair set of Fraenkel's game $\mathrm{NIM}(a, 1)$. -/
noncomputable def fraenkelNimPairs (a : ℕ) : Set (ℕ × ℕ) :=
  fraenkelPairSet (fraenkelNimLower a) (fraenkelNimUpper a)

/-- Definitional unfolding of `Digraph.fraenkelNimPairs`. -/
lemma fraenkelNimPairs_def (a : ℕ) :
    fraenkelNimPairs a = fraenkelPairSet (fraenkelNimLower a) (fraenkelNimUpper a) := by rfl

/-- Membership characterization for `Digraph.fraenkelNimPairs`. -/
@[simp]
theorem mem_fraenkelNimPairs_iff {a : ℕ} {p : ℕ × ℕ} :
    p ∈ fraenkelNimPairs a ↔
      p = (0, 0) ∨
        ∃ n : ℕ, 1 ≤ n ∧
          (p = (fraenkelNimLower a n, fraenkelNimUpper a n) ∨
            p = (fraenkelNimUpper a n, fraenkelNimLower a n)) := .rfl

/-- At `a = 1`, `Digraph.fraenkelNimPairs 1` coincides with `Digraph.wythoffPairs`. -/
theorem fraenkelNimPairs_one_eq_wythoffPairs : fraenkelNimPairs 1 = wythoffPairs := by
  ext p
  simp only [mem_fraenkelNimPairs_iff, mem_wythoffPairs_iff,
    fraenkelNimLower_one_eq_wythoffLower, fraenkelNimUpper_one_eq_wythoffUpper]
  constructor
  · rintro (rfl | ⟨n, _, hp⟩)
    · exact ⟨0, .inl (Prod.ext wythoffLower_zero.symm wythoffUpper_zero.symm)⟩
    · exact ⟨n, hp⟩
  · rintro ⟨n, hp⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [wythoffLower_zero, wythoffUpper_zero] at hp
      rcases hp with rfl | rfl <;> exact .inl rfl
    · exact .inr ⟨n, hn, hp⟩

/-- **Fraenkel's P-position theorem**: for `a ≥ 1`, `p` is a P-position of `fraenkelNim a` iff
`p ∈ fraenkelNimPairs a`. -/
theorem isPPosition_fraenkelNim_iff {a : ℕ} (ha : 1 ≤ a) {p : ℕ × ℕ} :
    (fraenkelNim a).IsPPosition (fraenkelNim_wellFounded_flip a) p ↔ p ∈ fraenkelNimPairs a :=
  isPPosition_fraenkelNim_iff_of_complementary ha
    (isFraenkelComplementary_fraenkelNimLower_upper ha)

/-- For `a ≥ 1`, `p` has Grundy value `0` in `fraenkelNim a` iff `p ∈ fraenkelNimPairs a`. -/
theorem grundy_fraenkelNim_eq_zero_iff {a : ℕ} (ha : 1 ≤ a) {p : ℕ × ℕ} :
    (fraenkelNim a).grundy (fraenkelNim_wellFounded_flip a)
        (fraenkelNim_isOutLocallyFinite a) p = 0 ↔
      p ∈ fraenkelNimPairs a :=
  grundy_fraenkelNim_eq_zero_iff_of_complementary ha
    (isFraenkelComplementary_fraenkelNimLower_upper ha)

/-- For `a ≥ 1`, the Conway pre-game of `p` in `fraenkelNim a` is equivalent to `0` iff
`p ∈ fraenkelNimPairs a`. -/
theorem toPGame_fraenkelNim_equiv_zero_iff {a : ℕ} (ha : 1 ≤ a) {p : ℕ × ℕ} :
    ((fraenkelNim a).toPGame (fraenkelNim_wellFounded_flip a) p).Equiv 0 ↔
      p ∈ fraenkelNimPairs a :=
  toPGame_fraenkelNim_equiv_zero_iff_of_complementary ha
    (isFraenkelComplementary_fraenkelNimLower_upper ha)

/-! ### 4. Concrete witnesses for $a = 2$ -/

/-- Initial values of `Digraph.fraenkelNimLower 2` for `n = 0, 1, 2, 3`. -/
theorem fraenkelNimLower_two_values :
    fraenkelNimLower 2 0 = 0 ∧ fraenkelNimLower 2 1 = 1 ∧
      fraenkelNimLower 2 2 = 2 ∧ fraenkelNimLower 2 3 = 4 := by
  have h1 : fraenkelNimLower 2 1 = 1 := by
    rw [fraenkelNimLower_succ]
    refine Nat.mexGap_one_eq_iff.mpr ⟨by simp, fun k hk ↦ by interval_cases k; simp⟩
  have h2 : fraenkelNimLower 2 2 = 2 := by
    rw [fraenkelNimLower_succ]
    refine Nat.mexGap_one_eq_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
    · simp only [Finset.Icc_self, Finset.image_singleton, Finset.singleton_union,
        Finset.mem_insert, Finset.mem_singleton, h1, fraenkelNimUpper_eq_add]; omega
    · interval_cases k
      · simp
      · simp [h1]
  have h3 : fraenkelNimLower 2 3 = 4 := by
    rw [fraenkelNimLower_succ, show Finset.Icc 1 2 = {1, 2} from rfl]
    refine Nat.mexGap_one_eq_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
    · simp only [Finset.image_insert, Finset.image_singleton, h1, h2, fraenkelNimUpper_eq_add,
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; omega
    · interval_cases k
      · simp
      · simp [h1]
      · simp [h2]
      · simp only [Finset.image_insert, Finset.image_singleton, h1, h2, fraenkelNimUpper_eq_add,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; decide
  exact ⟨fraenkelNimLower_zero 2, h1, h2, h3⟩

/-- Initial values of `Digraph.fraenkelNimUpper 2` for `n = 0, 1, 2, 3`. -/
theorem fraenkelNimUpper_two_values :
    fraenkelNimUpper 2 0 = 0 ∧ fraenkelNimUpper 2 1 = 3 ∧
      fraenkelNimUpper 2 2 = 6 ∧ fraenkelNimUpper 2 3 = 11 := by
  obtain ⟨h0, h1, h2, h3⟩ := fraenkelNimLower_two_values
  simp only [fraenkelNimUpper_eq_add, h0, h1, h2, h3]; decide

/-- Concrete positive and negative P-position witnesses for $\mathrm{NIM}(2, 1)$:
`(1, 3)`, `(2, 6)`, and `(4, 11)` are P-positions, whereas `(4, 10)` is not. -/
theorem fraenkelNim_two_witness :
    (fraenkelNim 2).IsPPosition (fraenkelNim_wellFounded_flip 2) (1, 3) ∧
      (fraenkelNim 2).IsPPosition (fraenkelNim_wellFounded_flip 2) (2, 6) ∧
      (fraenkelNim 2).IsPPosition (fraenkelNim_wellFounded_flip 2) (4, 11) ∧
      ¬ (fraenkelNim 2).IsPPosition (fraenkelNim_wellFounded_flip 2) (4, 10) := by
  obtain ⟨_, ha1, ha2, ha3⟩ := fraenkelNimLower_two_values
  obtain ⟨_, hb1, hb2, hb3⟩ := fraenkelNimUpper_two_values
  have hp13 : (1, 3) ∈ fraenkelNimPairs 2 :=
    mem_fraenkelNimPairs_iff.mpr (.inr ⟨1, le_rfl, .inl (Prod.ext ha1.symm hb1.symm)⟩)
  have hp26 : (2, 6) ∈ fraenkelNimPairs 2 :=
    mem_fraenkelNimPairs_iff.mpr (.inr ⟨2, by decide, .inl (Prod.ext ha2.symm hb2.symm)⟩)
  have hp411 : (4, 11) ∈ fraenkelNimPairs 2 :=
    mem_fraenkelNimPairs_iff.mpr (.inr ⟨3, by decide, .inl (Prod.ext ha3.symm hb3.symm)⟩)
  have hadj : (fraenkelNim 2).Adj (4, 10) (2, 6) :=
    fraenkelNim_adj_iff.mpr (.inr (.inr (mem_fraenkelTwoHeapMoves_iff.mpr
      ⟨2, 4, by decide, by decide, rfl, rfl, by decide, by decide⟩)))
  have hnot410 : (4, 10) ∉ fraenkelNimPairs 2 := fun h410 ↦
    fraenkelPairSet_internal_stability (by decide)
      (isFraenkelComplementary_fraenkelNimLower_upper (by decide)) h410 hadj hp26
  refine ⟨(isPPosition_fraenkelNim_iff (by decide)).mpr hp13,
    (isPPosition_fraenkelNim_iff (by decide)).mpr hp26,
    (isPPosition_fraenkelNim_iff (by decide)).mpr hp411,
    fun h ↦ hnot410 ((isPPosition_fraenkelNim_iff (by decide)).mp h)⟩

end Digraph
