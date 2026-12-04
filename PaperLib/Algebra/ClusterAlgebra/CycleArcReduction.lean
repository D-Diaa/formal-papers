module

public import PaperLib.Algebra.ClusterAlgebra.CycleArcZip
import PaperLib.Algebra.ClusterAlgebra.CycleArcPhases

/-!
# Cycle-Arc Tail Reduction for Skew-Symmetric Exchange Matrices

This module proves the uniform cycle-arc tail reduction lemma (`cycle_arc_tail_reduce`) for
skew-symmetric, mutation-`1`-bounded exchange matrices. Given a cyclically oriented cycle
`c₀ -> c₁ -> c₂ -> c₃ -> ... -> c_{L-1} -> c₀` (`L ≥ 3`) with a pure path tail
`c₀ - t₀ - ... - t_{s-1}` (`s ≥ 0`) at `c₀` and degree-`2` vertices `c₃, ..., c_{L-1}` (while
`c₁` and `c₂` may carry arbitrary external attachments), mutating along
`[c₀, c_{L-1}, ..., c₃, t₀, ..., t_{s-1}]` (after orienting the tail away from `c₀`):
1. cancels the edge `c₁ - c₂`, strictly decreasing the total edge count by `1`,
2. decreases `deg(c₁)` by `1` (replacing the two neighbors `c₀, c₂` of `c₁` with the single
   neighbor `if L = 3 then c₀ else c₃`), and
3. preserves connectedness and acyclicity of `G \ {c₁}` when `G \ {c₁}` is a tree.

## References

- S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*,
  Invent. Math. 154 (2003), no. 1, 63–121, Section 9 (Proposition 9.3).
-/

public section

namespace PaperLib.ClusterAlgebra

open scoped Matrix

private lemma skew_symm_arc {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private def arcU {K : Type*} {L : ℕ} (hL : 3 ≤ L) (c : Fin L → K) : K :=
  if h : 3 < L then c ⟨3, h⟩ else c ⟨0, by omega⟩

private def arcS {K : Type*} {L s : ℕ} (hL : 3 ≤ L) (c : Fin L → K) (t : Fin s → K) : Set K :=
  {x | x = c ⟨0, by omega⟩ ∨ (∃ i : Fin L, 3 ≤ i.val ∧ x = c i) ∨ x ∈ Set.range t}

private def arcOldT {K : Type*} [DecidableEq K] {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (t : Fin s → K) : Finset (Sym2 K) :=
  ((Finset.univ : Finset (Fin (L - 2))).image fun i ↦
    s(c ⟨i.val + 2, by omega⟩, c ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩)) ∪
  ((Finset.univ : Finset (Fin s)).image fun i ↦
    s((if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else c ⟨0, by omega⟩), t i))

private def arcNewT {K : Type*} [DecidableEq K] {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (t : Fin s → K) : Finset (Sym2 K) :=
  ((Finset.univ : Finset (Fin (L - 3))).image fun i ↦
    s(c ⟨i.val + 3, by omega⟩, if h : i.val + 4 < L then c ⟨i.val + 4, h⟩ else c ⟨0, by omega⟩)) ∪
  ((Finset.univ : Finset (Fin (s + 1))).image fun i ↦
    s((if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else arcU hL c),
      (if hi : i.val < s then t ⟨i.val, hi⟩ else c ⟨2, by omega⟩)))

private lemma arcOldT_card {K : Type*} [DecidableEq K] {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j) :
    (arcOldT hL c t).card = (L - 2) + s := by
  unfold arcOldT
  have h1 : ((Finset.univ : Finset (Fin (L - 2))).image fun i ↦
      s(c ⟨i.val + 2, by omega⟩, c ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩)).card = L - 2 := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (hc_inj h1); ext; dsimp at this; omega
      · have h1v := congrArg Fin.val (hc_inj h1)
        have h2v := congrArg Fin.val (hc_inj h2)
        dsimp only at h1v h2v
        by_cases ha : a.val + 3 < L <;> by_cases hb : b.val + 3 < L
        · rw [Nat.mod_eq_of_lt hb] at h1v; rw [Nat.mod_eq_of_lt ha] at h2v; omega
        · rw [show b.val + 3 = L by omega, Nat.mod_self] at h1v; omega
        · rw [show a.val + 3 = L by omega, Nat.mod_self] at h2v; omega
        · ext; omega)]
    simp
  have h2 : ((Finset.univ : Finset (Fin s)).image fun i ↦
      s((if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else c ⟨0, by omega⟩), t i)).card = s := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact ht_inj h2
      · split_ifs at h1 h2 with ha hb
        · have h1v := congrArg Fin.val (ht_inj h1)
          have h2v := congrArg Fin.val (ht_inj h2)
          dsimp only at h1v h2v; omega
        · exact absurd h2.symm (hdisj _ _)
        · exact absurd h1 (hdisj _ _)
        · exact absurd h1 (hdisj _ _))]
    simp
  have hdisj' : Disjoint
      ((Finset.univ : Finset (Fin (L - 2))).image fun i ↦
        s(c ⟨i.val + 2, by omega⟩, c ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩))
      ((Finset.univ : Finset (Fin s)).image fun i ↦
        s((if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else c ⟨0, by omega⟩), t i)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨b, _, hb⟩
    rw [Sym2.eq_iff] at hb
    rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hdisj _ _ h2.symm
  rw [Finset.card_union_of_disjoint hdisj', h1, h2]

private lemma arcNewT_card {K : Type*} [DecidableEq K] {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j) :
    (arcNewT hL c t).card = (L - 2) + s := by
  unfold arcNewT
  have hu_ne_c2 : arcU hL c ≠ c ⟨2, by omega⟩ := by
    unfold arcU
    split_ifs <;> exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hu_ne_t : ∀ j : Fin s, arcU hL c ≠ t j := fun j ↦ by
    unfold arcU; split_ifs <;> exact hdisj _ j
  have h1 : ((Finset.univ : Finset (Fin (L - 3))).image fun i ↦
      s(c ⟨i.val + 3, by omega⟩,
        if h : i.val + 4 < L then c ⟨i.val + 4, h⟩ else c ⟨0, by omega⟩)).card = L - 3 := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (hc_inj h1); ext; dsimp at this; omega
      · have haL : a.val < L - 3 := a.isLt
        have hbL : b.val < L - 3 := b.isLt
        split_ifs at h1 h2 with ha hb <;>
        · have h1v := congrArg Fin.val (hc_inj h1)
          have h2v := congrArg Fin.val (hc_inj h2)
          dsimp only at h1v h2v; omega)]
    simp
  have h2 : ((Finset.univ : Finset (Fin (s + 1))).image fun i ↦
      s((if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else arcU hL c),
        (if hi : i.val < s then t ⟨i.val, hi⟩ else c ⟨2, by omega⟩))).card = s + 1 := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      rw [Sym2.eq_iff] at hab
      have hlr : ∀ (p q : Fin (s + 1)),
          (if h : 0 < p.val then t ⟨p.val - 1, by omega⟩ else arcU hL c) =
            (if hi : q.val < s then t ⟨q.val, hi⟩ else c ⟨2, by omega⟩) →
          0 < p.val ∧ q.val < s ∧ p.val - 1 = q.val := by
        intro p q h
        split_ifs at h with hp hq
        · have hv := congrArg Fin.val (ht_inj h); dsimp only at hv; exact ⟨hp, hq, hv⟩
        · exact absurd h.symm (hdisj _ _)
        · exact absurd h (hu_ne_t _)
        · exact absurd h hu_ne_c2
      rcases hab with ⟨_, h2⟩ | ⟨h1, h2⟩
      · split_ifs at h2 with ha hb
        · have := congrArg Fin.val (ht_inj h2); ext; dsimp at this; exact this
        · exact absurd h2.symm (hdisj _ _)
        · exact absurd h2 (hdisj _ _)
        · ext; omega
      · have hA := hlr a b h1
        have hB := hlr b a h2.symm
        omega)]
    simp
  have hdisj' : Disjoint
      ((Finset.univ : Finset (Fin (L - 3))).image fun i ↦
        s(c ⟨i.val + 3, by omega⟩,
          if h : i.val + 4 < L then c ⟨i.val + 4, h⟩ else c ⟨0, by omega⟩))
      ((Finset.univ : Finset (Fin (s + 1))).image fun i ↦
        s((if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else arcU hL c),
          (if hi : i.val < s then t ⟨i.val, hi⟩ else c ⟨2, by omega⟩))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨b, _, hb⟩
    have h_ne : ∀ i : Fin L, i.val ≠ 2 →
        c i ≠ (if hi : b.val < s then t ⟨b.val, hi⟩ else c ⟨2, by omega⟩) := by
      intro i hi
      split_ifs
      · exact hdisj i _
      · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
    rw [Sym2.eq_iff] at hb
    rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩
    · by_cases ha4 : a.val + 4 < L
      · simp only [ha4, ↓reduceDIte] at h2
        exact h_ne ⟨a.val + 4, ha4⟩ (by dsimp; omega) h2.symm
      · simp only [ha4, ↓reduceDIte] at h2
        exact h_ne ⟨0, by omega⟩ (by dsimp; omega) h2.symm
    · exact h_ne ⟨a.val + 3, by omega⟩ (by dsimp; omega) h2.symm
  rw [Finset.card_union_of_disjoint hdisj', h1, h2]; omega

private lemma arcOldT_no_c1_and_touch {K : Type*} [DecidableEq K] {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c) (t : Fin s → K)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j) {a b : K}
    (hm : s(a, b) ∈ arcOldT hL c t) :
    (a ≠ c ⟨1, by omega⟩ ∧ b ≠ c ⟨1, by omega⟩) ∧ (a ∈ arcS hL c t ∨ b ∈ arcS hL c t) := by
  have hc01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  unfold arcOldT at hm
  rcases Finset.mem_union.mp hm with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    have hiL : i.val < L - 2 := i.isLt
    have hne1 : c ⟨i.val + 2, by omega⟩ ≠ c ⟨1, by omega⟩ :=
      hc_inj.ne (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
    have hne2 : c ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩ ≠ c ⟨1, by omega⟩ :=
      hc_inj.ne (by
        intro e; have := congrArg Fin.val e; dsimp only at this
        by_cases hlt : i.val + 3 < L
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [show i.val + 3 = L by omega, Nat.mod_self] at this; omega)
    have h2S : c ⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩ ∈ arcS hL c t := by
      by_cases hlt : i.val + 3 < L
      · right; left; refine ⟨⟨(i.val + 3) % L, Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
        dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega
      · left; congr 1; ext; dsimp; rw [show i.val + 3 = L by omega, Nat.mod_self]
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨hne1, hne2⟩, Or.inr h2S⟩
    · exact ⟨⟨hne2, hne1⟩, Or.inl h2S⟩
  · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
    have hne1 : (if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else c ⟨0, by omega⟩) ≠
        c ⟨1, by omega⟩ := by
      split_ifs
      · exact (hdisj _ _).symm
      · exact hc01
    have hne2 : t i ≠ c ⟨1, by omega⟩ := (hdisj _ _).symm
    have h2S : t i ∈ arcS hL c t := Or.inr (Or.inr ⟨i, rfl⟩)
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨hne1, hne2⟩, Or.inr h2S⟩
    · exact ⟨⟨hne2, hne1⟩, Or.inl h2S⟩

private lemma arcNewT_no_c1_and_touch {K : Type*} [DecidableEq K] {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c) (t : Fin s → K)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j) {a b : K}
    (hm : s(a, b) ∈ arcNewT hL c t) :
    (a ≠ c ⟨1, by omega⟩ ∧ b ≠ c ⟨1, by omega⟩) ∧ (a ∈ arcS hL c t ∨ b ∈ arcS hL c t) := by
  have hc01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc21 : c ⟨2, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hu1 : arcU hL c ≠ c ⟨1, by omega⟩ := by
    unfold arcU; split_ifs
    · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
    · exact hc01
  unfold arcNewT at hm
  rcases Finset.mem_union.mp hm with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    have hiL : i.val < L - 3 := i.isLt
    have hne1 : c ⟨i.val + 3, by omega⟩ ≠ c ⟨1, by omega⟩ :=
      hc_inj.ne (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
    have hne2 : (if h : i.val + 4 < L then c ⟨i.val + 4, h⟩ else c ⟨0, by omega⟩) ≠
        c ⟨1, by omega⟩ := by
      split_ifs
      · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
      · exact hc01
    have h1S : c ⟨i.val + 3, by omega⟩ ∈ arcS hL c t :=
      Or.inr (Or.inl ⟨⟨i.val + 3, by omega⟩, by dsimp; omega, rfl⟩)
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨hne1, hne2⟩, Or.inl h1S⟩
    · exact ⟨⟨hne2, hne1⟩, Or.inr h1S⟩
  · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
    have his : i.val < s + 1 := i.isLt
    have hne1 : (if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else arcU hL c) ≠
        c ⟨1, by omega⟩ := by
      split_ifs
      · exact (hdisj _ _).symm
      · exact hu1
    have hne2 : (if hi' : i.val < s then t ⟨i.val, hi'⟩ else c ⟨2, by omega⟩) ≠
        c ⟨1, by omega⟩ := by
      split_ifs
      · exact (hdisj _ _).symm
      · exact hc21
    have h1S : (if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else arcU hL c) ∈ arcS hL c t := by
      split_ifs
      · exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, rfl⟩)
      · unfold arcU; split_ifs with h3L
        · exact Or.inr (Or.inl ⟨⟨3, h3L⟩, by dsimp; omega, rfl⟩)
        · exact Or.inl rfl
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨hne1, hne2⟩, Or.inl h1S⟩
    · exact ⟨⟨hne2, hne1⟩, Or.inr h1S⟩

private lemma arcS_adj_iff_B₀ {K : Type*} {B₀ : Matrix K K ℤ}
    {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hc0_adj : ∀ x : K, B₀ (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B₀ (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B₀ (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩)
    {x : K} (hx : x ∈ arcS hL c t) (y : K) :
    B₀ x y ≠ 0 ↔
      (x = c ⟨0, by omega⟩ ∧
        (y = c ⟨1, by omega⟩ ∨ y = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, y = t ⟨0, hs⟩)) ∨
      (∃ i : Fin L, 3 ≤ i.val ∧ x = c i ∧
        (y = c ⟨i.val - 1, by omega⟩ ∨ y = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∨
      (∃ i : Fin s, x = t i ∧
        ((if h : 0 < i.val then y = t ⟨i.val - 1, by omega⟩ else y = c ⟨0, by omega⟩) ∨
         ∃ hi : i.val + 1 < s, y = t ⟨i.val + 1, hi⟩)) := by
  rcases hx with rfl | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
  · rw [hc0_adj y]
    have h1' : ¬∃ j : Fin L, 3 ≤ j.val ∧ c ⟨0, by omega⟩ = c j ∧
        (y = c ⟨j.val - 1, by omega⟩ ∨ y = c ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      rintro ⟨j, hj, heq, _⟩; have := congrArg Fin.val (hc_inj heq); dsimp only at this; omega
    have h2' : ¬∃ j : Fin s, c ⟨0, by omega⟩ = t j ∧
        ((if h : 0 < j.val then y = t ⟨j.val - 1, by omega⟩ else y = c ⟨0, by omega⟩) ∨
         ∃ hi : j.val + 1 < s, y = t ⟨j.val + 1, hi⟩) := by
      rintro ⟨j, heq, _⟩; exact hdisj _ _ heq
    simp only [true_and, h1', h2', or_false]
  · rw [hcarc_adj i hi y]
    have h0' : c i ≠ c ⟨0, by omega⟩ :=
      hc_inj.ne (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
    have h2' : ¬∃ j : Fin s, c i = t j ∧
        ((if h : 0 < j.val then y = t ⟨j.val - 1, by omega⟩ else y = c ⟨0, by omega⟩) ∨
         ∃ hi : j.val + 1 < s, y = t ⟨j.val + 1, hi⟩) := by
      rintro ⟨j, heq, _⟩; exact hdisj _ _ heq
    simp only [h0', false_and, false_or, h2', or_false]
    exact ⟨fun h ↦ ⟨i, hi, rfl, h⟩, fun ⟨j, _, heq, h⟩ ↦ by cases hc_inj heq; exact h⟩
  · rw [ht_adj i y]
    have h0' : t i ≠ c ⟨0, by omega⟩ := (hdisj _ _).symm
    have h1' : ¬∃ j : Fin L, 3 ≤ j.val ∧ t i = c j ∧
        (y = c ⟨j.val - 1, by omega⟩ ∨ y = c ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      rintro ⟨j, _, heq, _⟩; exact hdisj _ _ heq.symm
    simp only [h0', false_and, h1', false_or]
    exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨j, heq, h⟩ ↦ by cases ht_inj heq; exact h⟩

private lemma arcOldT_adj_iff {K : Type*} [DecidableEq K] {B₀ : Matrix K K ℤ}
    (hSk₀ : B₀ᵀ = -B₀) {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hc0_adj : ∀ x : K, B₀ (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B₀ (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B₀ (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩)
    {x y : K} (hxy : x ∈ arcS hL c t ∨ y ∈ arcS hL c t)
    (hxc1 : x ≠ c ⟨1, by omega⟩) (hyc1 : y ≠ c ⟨1, by omega⟩) :
    (TauCeti.diagramGraph B₀).Adj x y ↔ s(x, y) ∈ arcOldT hL c t := by
  have hdir : ∀ x ∈ arcS hL c t, ∀ y, y ≠ c ⟨1, by omega⟩ →
      ((TauCeti.diagramGraph B₀).Adj x y ↔ s(x, y) ∈ arcOldT hL c t) := by
    intro x hx y hyc1
    rw [diagramGraph_adj_iff_ne_zero hSk₀,
      arcS_adj_iff_B₀ hL c hc_inj t ht_inj hdisj hc0_adj hcarc_adj ht_adj hx y]
    unfold arcOldT
    constructor
    · rintro (⟨rfl, rfl | rfl | ⟨hs, rfl⟩⟩ | ⟨i, hi, rfl, rfl | rfl⟩ | ⟨i, rfl, h1 | ⟨hi, rfl⟩⟩)
      · exact absurd rfl hyc1
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨L - 3, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]; congr 1
        · congr 1; ext; dsimp; rw [show L - 3 + 3 = L by omega, Nat.mod_self]
        · congr 1; ext; dsimp; omega
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨⟨0, hs⟩, Finset.mem_univ _, ?_⟩
        simp
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨i.val - 3, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]; congr 1
        · congr 1; ext; dsimp; rw [show i.val - 3 + 3 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        · congr 1; ext; dsimp; omega
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨i.val - 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; rw [show i.val - 2 + 3 = i.val + 1 by omega]
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]; split_ifs at h1 ⊢ <;> rw [h1]
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨⟨i.val + 1, hi⟩, Finset.mem_univ _, ?_⟩
        simp only [show 0 < i.val + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
        have haL : a.val < L - 2 := a.isLt
        rw [Sym2.eq_iff] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases ha0 : a.val = 0
          · exfalso; rcases hx with h | ⟨j, hj, h⟩ | ⟨j, h⟩
            · have := congrArg Fin.val (hc_inj h); dsimp only at this; omega
            · have := congrArg Fin.val (hc_inj h); dsimp only at this; omega
            · exact hdisj _ _ h.symm
          · exact Or.inr (Or.inl ⟨⟨a.val + 2, by omega⟩, by dsimp; omega, rfl, Or.inr rfl⟩)
        · by_cases hal : a.val + 3 = L
          · left; refine ⟨?_, Or.inr (Or.inl ?_)⟩
            · congr 1; ext; dsimp; rw [hal, Nat.mod_self]
            · congr 1; ext; dsimp; omega
          · right; left
            refine ⟨⟨(a.val + 3) % L, Nat.mod_lt _ (by omega)⟩, ?_, rfl, Or.inl ?_⟩
            · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · congr 1; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rcases Finset.mem_image.mp h2 with ⟨a, _, ha⟩
        have has : a.val < s := a.isLt
        rw [Sym2.eq_iff] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · split_ifs with ha0
          · right; right; refine ⟨⟨a.val - 1, by omega⟩, rfl, Or.inr ⟨by dsimp; omega, ?_⟩⟩
            congr 1; ext; dsimp; omega
          · left; refine ⟨rfl, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
            congr 1; ext; dsimp; omega
        · right; right; exact ⟨a, rfl, Or.inl (by split_ifs <;> rfl)⟩
  rcases hxy with hx | hy
  · exact hdir x hx y hyc1
  · rw [SimpleGraph.adj_comm, Sym2.eq_swap]; exact hdir y hy x hxc1

private lemma arcNewT_adj_iff {K : Type*} [DecidableEq K] {B' : Matrix K K ℤ}
    (hSk' : B'ᵀ = -B') {L s : ℕ} (hL : 3 ≤ L) (c : Fin L → K) (t : Fin s → K)
    (h_uadj : ∀ x : K, B' (arcU hL c) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨
      x = (if hs : 0 < s then t ⟨0, hs⟩ else c ⟨2, by omega⟩) ∨
      ∃ h : 3 < L, x = (if h4 : 4 < L then c ⟨4, h4⟩ else c ⟨0, by omega⟩))
    (h_carc' : ∀ i : Fin L, 4 ≤ i.val → ∀ x : K, B' (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨
      x = (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c ⟨0, by omega⟩))
    (h_c0adj' : ∀ hL4 : 3 < L, ∀ x : K,
      B' (c ⟨0, by omega⟩) x ≠ 0 ↔ x = c ⟨L - 1, by omega⟩)
    (h_tadj' : ∀ i : Fin s, ∀ x : K, B' (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = arcU hL c) ∨
      (if hi : i.val + 1 < s then x = t ⟨i.val + 1, hi⟩ else x = c ⟨2, by omega⟩))
    {x y : K} (hxy : x ∈ arcS hL c t ∨ y ∈ arcS hL c t)
    (hxc1 : x ≠ c ⟨1, by omega⟩) (hyc1 : y ≠ c ⟨1, by omega⟩) :
    (TauCeti.diagramGraph B').Adj x y ↔ s(x, y) ∈ arcNewT hL c t := by
  have hdir : ∀ x ∈ arcS hL c t, ∀ y, y ≠ c ⟨1, by omega⟩ →
      ((TauCeti.diagramGraph B').Adj x y ↔ s(x, y) ∈ arcNewT hL c t) := by
    intro x hx y hyc1
    rw [diagramGraph_adj_iff_ne_zero hSk']
    unfold arcNewT
    constructor
    · intro hne
      rcases hx with rfl | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
      · by_cases h3L : 3 < L
        · rw [h_c0adj' h3L y] at hne; subst hne
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨⟨L - 4, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]; simp only [show ¬(L - 4 + 4 < L) by omega, ↓reduceDIte]
          congr 1; congr 1; ext; dsimp; omega
        · have hu0 : arcU hL c = c ⟨0, by omega⟩ := by simp [arcU, h3L]
          rw [← hu0, h_uadj y] at hne
          rcases hne with rfl | rfl | ⟨h, _⟩
          · exact absurd rfl hyc1
          · apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos s⟩, Finset.mem_univ _, ?_⟩
            dsimp only; rw [dite_eq_right (fun h ↦ absurd h (Nat.lt_irrefl 0)), hu0]
          · exact absurd h h3L
      · by_cases hi3 : i.val = 3
        · have h3L : 3 < L := by have := i.isLt; omega
          have hiu : c i = arcU hL c := by
            simp only [arcU, h3L, ↓reduceDIte]; congr 1; ext; dsimp; exact hi3
          rw [hiu, h_uadj y] at hne
          rcases hne with rfl | rfl | ⟨_, rfl⟩
          · exact absurd rfl hyc1
          · apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos s⟩, Finset.mem_univ _, ?_⟩
            dsimp only; rw [dite_eq_right (fun h ↦ absurd h (Nat.lt_irrefl 0)), hiu]
          · apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only; rw [hiu]; simp only [arcU, h3L, ↓reduceDIte, Nat.zero_add]
        · have hiL : i.val < L := i.isLt
          rw [h_carc' i (by omega) y] at hne
          rcases hne with rfl | rfl
          · apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨⟨i.val - 4, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [Sym2.eq_swap]; simp only [show i.val - 4 + 4 < L by omega, ↓reduceDIte]
            congr 1 <;> (congr 1; ext; dsimp; omega)
          · apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨⟨i.val - 3, by omega⟩, Finset.mem_univ _, ?_⟩
            have h1' : c ⟨i.val - 3 + 3, by omega⟩ = c i := by congr 1; ext; dsimp; omega
            dsimp only; rw [h1']; congr 1
            by_cases hlt : i.val + 1 < L
            · simp only [hlt, show i.val - 3 + 4 < L by omega, ↓reduceDIte]
              congr 1; ext; dsimp; omega
            · simp only [hlt, show ¬(i.val - 3 + 4 < L) by omega, ↓reduceDIte]
      · have his : i.val < s := i.isLt
        rw [h_tadj' i y] at hne
        rcases hne with h1 | h2
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]; dsimp only; simp only [his, ↓reduceDIte]
          by_cases hi0 : 0 < i.val <;> simp only [hi0, ↓reduceDIte] at h1 ⊢ <;> rw [h1]
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only; simp only [show 0 < i.val + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
          by_cases hi1 : i.val + 1 < s <;> simp only [hi1, ↓reduceDIte] at h2 ⊢ <;> rw [h2]
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
        have haL : a.val < L - 3 := a.isLt
        have h3L : 3 < L := by omega
        rw [Sym2.eq_iff] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases ha0 : a.val = 0
          · have hiu : c ⟨a.val + 3, by omega⟩ = arcU hL c := by
              simp only [arcU, h3L, ↓reduceDIte]; congr 1; ext; dsimp; omega
            rw [hiu, h_uadj]; right; right; refine ⟨h3L, ?_⟩
            by_cases h4 : 4 < L
            · simp only [h4, show a.val + 4 < L by omega, ↓reduceDIte]
              congr 1; ext; dsimp; omega
            · simp only [h4, show ¬(a.val + 4 < L) by omega, ↓reduceDIte]
          · rw [h_carc' ⟨a.val + 3, by omega⟩ (by dsimp; omega)]; right; rfl
        · split_ifs with ha4
          · rw [h_carc' ⟨a.val + 4, ha4⟩ (by dsimp; omega)]; left; rfl
          · rw [h_c0adj' h3L]; congr 1; ext; dsimp; omega
      · rcases Finset.mem_image.mp h2 with ⟨a, _, ha⟩
        have has : a.val < s + 1 := a.isLt
        rw [Sym2.eq_iff] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · split_ifs with ha0 has'
          · rw [h_tadj' ⟨a.val - 1, by omega⟩]; right
            simp only [show a.val - 1 + 1 < s by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          · rw [h_tadj' ⟨a.val - 1, by omega⟩]; right
            simp only [show ¬(a.val - 1 + 1 < s) by omega, ↓reduceDIte]
          · rw [h_uadj]; right; left
            simp only [show 0 < s by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
          · rw [h_uadj]; right; left
            simp only [show ¬(0 < s) by omega, ↓reduceDIte]
        · split_ifs with has' ha0
          · rw [h_tadj' ⟨a.val, has'⟩]; left; simp only [ha0, ↓reduceDIte]
          · rw [h_tadj' ⟨a.val, has'⟩]; left; simp only [ha0, ↓reduceDIte]
          · rw [skew_symm_arc hSk', neg_ne_zero, h_tadj' ⟨a.val - 1, by omega⟩]
            right; simp only [show ¬(a.val - 1 + 1 < s) by omega, ↓reduceDIte]
          · rw [skew_symm_arc hSk', neg_ne_zero, h_uadj]
            right; left; simp only [show ¬(0 < s) by omega, ↓reduceDIte]
  rcases hxy with hx | hy
  · exact hdir x hx y hyc1
  · rw [SimpleGraph.adj_comm, Sym2.eq_swap]; exact hdir y hy x hxc1

private lemma cycle_arc_edge_drop_of_adj {K : Type*} [Fintype K] [DecidableEq K]
    {B₀ B' : Matrix K K ℤ} (hSk₀ : B₀ᵀ = -B₀) (hSk' : B'ᵀ = -B')
    {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hB₀_cyc : ∀ i : Fin L, B₀ (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1)
    (hc0_adj : ∀ x : K, B₀ (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B₀ (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B₀ (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩)
    (h_out : ∀ x y : K, x ∉ arcS hL c t → y ∉ arcS hL c t →
      ¬(x = c ⟨1, by omega⟩ ∧ y = c ⟨2, by omega⟩) →
      ¬(x = c ⟨2, by omega⟩ ∧ y = c ⟨1, by omega⟩) → B' x y = B₀ x y)
    (h_c1adj : ∀ x : K, B' (c ⟨1, by omega⟩) x ≠ 0 ↔
      (B₀ (c ⟨1, by omega⟩) x ≠ 0 ∧ x ≠ c ⟨0, by omega⟩ ∧ x ≠ c ⟨2, by omega⟩) ∨
      x = arcU hL c)
    (h_uadj : ∀ x : K, B' (arcU hL c) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨
      x = (if hs : 0 < s then t ⟨0, hs⟩ else c ⟨2, by omega⟩) ∨
      ∃ h : 3 < L, x = (if h4 : 4 < L then c ⟨4, h4⟩ else c ⟨0, by omega⟩))
    (h_carc' : ∀ i : Fin L, 4 ≤ i.val → ∀ x : K, B' (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨
      x = (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c ⟨0, by omega⟩))
    (h_c0adj' : ∀ hL4 : 3 < L, ∀ x : K,
      B' (c ⟨0, by omega⟩) x ≠ 0 ↔ x = c ⟨L - 1, by omega⟩)
    (h_tadj' : ∀ i : Fin s, ∀ x : K, B' (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = arcU hL c) ∨
      (if hi : i.val + 1 < s then x = t ⟨i.val + 1, hi⟩ else x = c ⟨2, by omega⟩)) :
    (TauCeti.diagramGraph B').edgeFinset.card + 1 =
      (TauCeti.diagramGraph B₀).edgeFinset.card := by
  have hc12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc1_not_S : c ⟨1, by omega⟩ ∉ arcS hL c t := by
    rintro (h | ⟨i, hi, h⟩ | ⟨j, h⟩)
    · exact hc01.symm h
    · have := congrArg Fin.val (hc_inj h); dsimp only at this; omega
    · exact hdisj ⟨1, by omega⟩ j h.symm
  have hB₀_c0_c1 : B₀ (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) = 1 := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < L)] using hB₀_cyc ⟨0, by omega⟩
  have hB₀_c1_c2 : B₀ (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) = 1 := by
    simpa [Nat.mod_eq_of_lt (by omega : 2 < L)] using hB₀_cyc ⟨1, by omega⟩
  have hS_c1c2_eq : ∀ x y : K,
      x ∉ arcS hL c t → y ∉ arcS hL c t →
      ¬(x = c ⟨1, by omega⟩ ∧ y = c ⟨2, by omega⟩) →
      ¬(x = c ⟨2, by omega⟩ ∧ y = c ⟨1, by omega⟩) →
      ((TauCeti.diagramGraph B').Adj x y ↔ (TauCeti.diagramGraph B₀).Adj x y) := by
    intro x y hx hy h12 h21
    rw [diagramGraph_adj_iff_ne_zero hSk', diagramGraph_adj_iff_ne_zero hSk₀,
      h_out x y hx hy h12 h21]
  have h_old_iff : ∀ {x y : K}, (x ∈ arcS hL c t ∨ y ∈ arcS hL c t) →
      x ≠ c ⟨1, by omega⟩ → y ≠ c ⟨1, by omega⟩ →
      ((TauCeti.diagramGraph B₀).Adj x y ↔ s(x, y) ∈ arcOldT hL c t) :=
    fun hxy hx1 hy1 ↦
      arcOldT_adj_iff hSk₀ hL c hc_inj t ht_inj hdisj hc0_adj hcarc_adj ht_adj hxy hx1 hy1
  have h_new_iff : ∀ {x y : K}, (x ∈ arcS hL c t ∨ y ∈ arcS hL c t) →
      x ≠ c ⟨1, by omega⟩ → y ≠ c ⟨1, by omega⟩ →
      ((TauCeti.diagramGraph B').Adj x y ↔ s(x, y) ∈ arcNewT hL c t) :=
    fun hxy hx1 hy1 ↦
      arcNewT_adj_iff hSk' hL c t h_uadj h_carc' h_c0adj' h_tadj' hxy hx1 hy1
  let F_base : Finset (Sym2 K) :=
    (TauCeti.diagramGraph B₀).edgeFinset.filter fun e ↦
      e ≠ s(c ⟨1, by omega⟩, c ⟨2, by omega⟩) ∧
      e ≠ s(c ⟨1, by omega⟩, c ⟨0, by omega⟩) ∧ e ∉ arcOldT hL c t
  have h_old_eq : (TauCeti.diagramGraph B₀).edgeFinset =
      insert s(c ⟨1, by omega⟩, c ⟨2, by omega⟩)
        (insert s(c ⟨1, by omega⟩, c ⟨0, by omega⟩) (arcOldT hL c t ∪ F_base)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [F_base, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset]
      constructor
      · intro hadj
        by_cases h1 : s(x, y) = s(c ⟨1, by omega⟩, c ⟨2, by omega⟩)
        · exact Or.inl h1
        · by_cases h2 : s(x, y) = s(c ⟨1, by omega⟩, c ⟨0, by omega⟩)
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : s(x, y) ∈ arcOldT hL c t
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨hadj, h1, h2, h3⟩))
      · rintro (h12 | h10 | hT | ⟨hadj, _⟩)
        · rw [Sym2.eq_iff] at h12
          rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (diagramGraph_adj_iff_ne_zero hSk₀).mpr (by rw [hB₀_c1_c2]; decide)
          · exact ((diagramGraph_adj_iff_ne_zero hSk₀).mpr (by rw [hB₀_c1_c2]; decide)).symm
        · rw [Sym2.eq_iff] at h10
          rcases h10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (diagramGraph_adj_iff_ne_zero hSk₀).mpr (by
              rw [skew_symm_arc hSk₀, hB₀_c0_c1]; decide)
          · exact (diagramGraph_adj_iff_ne_zero hSk₀).mpr (by rw [hB₀_c0_c1]; decide)
        · have ⟨⟨hx1, hy1⟩, hS⟩ := arcOldT_no_c1_and_touch hL c hc_inj t hdisj hT
          exact (h_old_iff hS hx1 hy1).mpr hT
        · exact hadj
  have hF_not_S : ∀ a b, (TauCeti.diagramGraph B₀).Adj a b →
      s(a, b) ≠ s(c ⟨1, by omega⟩, c ⟨0, by omega⟩) → s(a, b) ∉ arcOldT hL c t →
      a ∉ arcS hL c t := by
    intro a b hadj h10 hnotT hS
    by_cases ha1 : a = c ⟨1, by omega⟩
    · exact hc1_not_S (ha1 ▸ hS)
    · by_cases hb1 : b = c ⟨1, by omega⟩
      · subst hb1
        have hne : B₀ a (c ⟨1, by omega⟩) ≠ 0 := (diagramGraph_adj_iff_ne_zero hSk₀).mp hadj
        rcases (arcS_adj_iff_B₀ hL c hc_inj t ht_inj hdisj hc0_adj hcarc_adj ht_adj hS _).mp hne
          with ⟨rfl, _⟩ | ⟨i, hi, rfl, h | h⟩ | ⟨i, rfl, h | ⟨_, h⟩⟩
        · exact h10 Sym2.eq_swap
        · have := congrArg Fin.val (hc_inj h); dsimp only at this; omega
        · have := congrArg Fin.val (hc_inj h); dsimp only at this
          by_cases hlt : i.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [show i.val + 1 = L by omega, Nat.mod_self] at this; omega
        · split_ifs at h
          · exact hdisj _ _ h
          · exact hc01.symm h
        · exact hdisj _ _ h
      · exact hnotT ((h_old_iff (Or.inl hS) ha1 hb1).mp hadj)
  have h_new_eq : (TauCeti.diagramGraph B').edgeFinset =
      insert s(c ⟨1, by omega⟩, arcU hL c) (arcNewT hL c t ∪ F_base) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [F_base, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset]
      constructor
      · intro hadj
        by_cases hxc1 : x = c ⟨1, by omega⟩
        · subst hxc1
          rcases (h_c1adj y).mp ((diagramGraph_adj_iff_ne_zero hSk').mp hadj) with
            ⟨hB₀, hy0, hy2⟩ | rfl
          · right; right
            refine ⟨(diagramGraph_adj_iff_ne_zero hSk₀).mpr hB₀, ?_, ?_, ?_⟩
            · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hy2 h2
              · exact hc12 h1
            · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hy0 h2
              · exact hc01.symm h1
            · intro hm; exact (arcOldT_no_c1_and_touch hL c hc_inj t hdisj hm).1.1 rfl
          · exact Or.inl rfl
        · by_cases hyc1 : y = c ⟨1, by omega⟩
          · subst hyc1
            rcases (h_c1adj x).mp ((diagramGraph_adj_iff_ne_zero hSk').mp hadj.symm) with
              ⟨hB₀, hx0, hx2⟩ | rfl
            · right; right
              refine ⟨((diagramGraph_adj_iff_ne_zero hSk₀).mpr hB₀).symm, ?_, ?_, ?_⟩
              · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxc1 h1
                · exact hx2 h1
              · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxc1 h1
                · exact hx0 h1
              · intro hm; exact (arcOldT_no_c1_and_touch hL c hc_inj t hdisj hm).1.2 rfl
            · exact Or.inl Sym2.eq_swap
          · by_cases hxyS : x ∈ arcS hL c t ∨ y ∈ arcS hL c t
            · exact Or.inr (Or.inl ((h_new_iff hxyS hxc1 hyc1).mp hadj))
            · push Not at hxyS
              have hB₀ : (TauCeti.diagramGraph B₀).Adj x y :=
                (hS_c1c2_eq x y hxyS.1 hxyS.2 (fun h ↦ hxc1 h.1) (fun h ↦ hyc1 h.2)).mp hadj
              right; right
              refine ⟨hB₀, ?_, ?_, ?_⟩
              · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hxc1 h1
                · exact hyc1 h2
              · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hxc1 h1
                · exact hyc1 h2
              · intro hm
                rcases (arcOldT_no_c1_and_touch hL c hc_inj t hdisj hm).2 with h | h
                · exact hxyS.1 h
                · exact hxyS.2 h
      · rintro (hu_eq' | hT | ⟨hadj, h12, h10, hnotT⟩)
        · rw [Sym2.eq_iff] at hu_eq'
          rcases hu_eq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (diagramGraph_adj_iff_ne_zero hSk').mpr ((h_c1adj _).mpr (Or.inr rfl))
          · exact ((diagramGraph_adj_iff_ne_zero hSk').mpr ((h_c1adj _).mpr (Or.inr rfl))).symm
        · have ⟨⟨hxc1, hyc1⟩, hS⟩ := arcNewT_no_c1_and_touch hL c hc_inj t hdisj hT
          exact (h_new_iff hS hxc1 hyc1).mpr hT
        · have hxS := hF_not_S x y hadj h10 hnotT
          have hyS := hF_not_S y x hadj.symm (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
          exact (hS_c1c2_eq x y hxS hyS (fun h ↦ h12 (by rw [h.1, h.2]))
            (fun h ↦ h12 (by rw [h.1, h.2, Sym2.eq_swap]))).mpr hadj
  have hF_disj_old : Disjoint (arcOldT hL c t) F_base := by
    rw [Finset.disjoint_left]; intro e he hf; exact (Finset.mem_filter.mp hf).2.2.2 he
  have hF_disj_new : Disjoint (arcNewT hL c t) F_base := by
    rw [Finset.disjoint_left]; intro e he hf
    induction e using Sym2.ind with
    | _ x y =>
      have ⟨hadj, _, _, hnotT⟩ := Finset.mem_filter.mp hf
      have ⟨⟨hx1, hy1⟩, hS⟩ := arcNewT_no_c1_and_touch hL c hc_inj t hdisj he
      exact hnotT ((h_old_iff hS hx1 hy1).mp (SimpleGraph.mem_edgeFinset.mp hadj))
  have hc1c0_not_mem : s(c ⟨1, by omega⟩, c ⟨0, by omega⟩) ∉ arcOldT hL c t ∪ F_base := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact (arcOldT_no_c1_and_touch hL c hc_inj t hdisj h1).1.1 rfl
    · exact (Finset.mem_filter.mp h2).2.2.1 rfl
  have hc1c2_not_mem : s(c ⟨1, by omega⟩, c ⟨2, by omega⟩) ∉
      insert s(c ⟨1, by omega⟩, c ⟨0, by omega⟩) (arcOldT hL c t ∪ F_base) := by
    intro h; rcases Finset.mem_insert.mp h with h0 | h1
    · rw [Sym2.eq_iff] at h0; rcases h0 with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hc02.symm h2'
      · exact hc01.symm h1'
    · rcases Finset.mem_union.mp h1 with h2 | h3
      · exact (arcOldT_no_c1_and_touch hL c hc_inj t hdisj h2).1.1 rfl
      · exact (Finset.mem_filter.mp h3).2.1 rfl
  have hc1u_not_mem : s(c ⟨1, by omega⟩, arcU hL c) ∉ arcNewT hL c t ∪ F_base := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact (arcNewT_no_c1_and_touch hL c hc_inj t hdisj h1).1.1 rfl
    · have ⟨hadj, _, h10, _⟩ := Finset.mem_filter.mp h2
      by_cases h3L : 3 < L
      · have hu3 : arcU hL c = c ⟨3, h3L⟩ := by simp [arcU, h3L]
        rw [hu3] at hadj
        have hne : B₀ (c ⟨3, h3L⟩) (c ⟨1, by omega⟩) ≠ 0 :=
          (diagramGraph_adj_iff_ne_zero hSk₀).mp (SimpleGraph.mem_edgeFinset.mp hadj).symm
        rcases (hcarc_adj ⟨3, h3L⟩ (by dsimp; omega) (c ⟨1, by omega⟩)).mp hne with h' | h'
        · have := congrArg Fin.val (hc_inj h'); dsimp only at this; omega
        · have := congrArg Fin.val (hc_inj h'); dsimp only at this
          by_cases hlt : 4 < L
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [show (3 + 1) % L = 0 by rw [show 3 + 1 = L by omega, Nat.mod_self]] at this
            omega
      · have hu0 : arcU hL c = c ⟨0, by omega⟩ := by simp [arcU, h3L]
        exact h10 (by rw [hu0])
  rw [h_old_eq, h_new_eq,
    Finset.card_insert_of_notMem hc1c2_not_mem,
    Finset.card_insert_of_notMem hc1c0_not_mem,
    Finset.card_insert_of_notMem hc1u_not_mem,
    Finset.card_union_of_disjoint hF_disj_old,
    Finset.card_union_of_disjoint hF_disj_new,
    arcOldT_card hL c hc_inj t ht_inj hdisj,
    arcNewT_card hL c hc_inj t ht_inj hdisj]

private lemma induce_edge_decomp {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (v : K) :
    (G.induce {x : K | x ≠ v}).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  let E_inc := G.edgeFinset.filter (fun e ↦ v ∈ e)
  let E_non := G.edgeFinset.filter (fun e ↦ v ∉ e)
  have hsplit : E_non.card + E_inc.card = G.edgeFinset.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ v ∈ e)
  have h_inc_eq : E_inc.card = G.degree v := by
    rw [SimpleGraph.degree]
    symm
    refine Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_
    · intro u hu
      have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left v u⟩
    · intro u₁ _ u₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp he
        have hadj' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hadj
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr hadj', rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr hadj'.symm, Sym2.eq_swap⟩
  have h_non_eq : (G.induce {x : K | x ≠ v}).edgeFinset.card = E_non.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp he
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by
          simp [Sym2.mem_iff, a.2.symm, b.2.symm]⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hnot⟩ := Finset.mem_filter.mp he
        have hadj' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hadj
        have hab : v ≠ a ∧ v ≠ b := by simpa [Sym2.mem_iff, not_or] using hnot
        refine ⟨s(⟨a, hab.1.symm⟩, ⟨b, hab.2.symm⟩), SimpleGraph.mem_edgeFinset.mpr hadj', rfl⟩
  rw [h_non_eq, ← h_inc_eq, hsplit]

private lemma cycle_arc_deg_drop {K : Type*} [Fintype K] [DecidableEq K]
    {B₀ B' : Matrix K K ℤ} (hSk₀ : B₀ᵀ = -B₀) (hSk' : B'ᵀ = -B')
    {L : ℕ} (hL : 3 ≤ L) (c : Fin L → K) (hc_inj : Function.Injective c)
    (hB₀_cyc : ∀ i : Fin L, B₀ (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B₀ (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (h_c1adj : ∀ x : K, B' (c ⟨1, by omega⟩) x ≠ 0 ↔
      (B₀ (c ⟨1, by omega⟩) x ≠ 0 ∧ x ≠ c ⟨0, by omega⟩ ∧ x ≠ c ⟨2, by omega⟩) ∨
      x = arcU hL c) :
    (TauCeti.diagramGraph B').degree (c ⟨1, by omega⟩) + 1 =
      (TauCeti.diagramGraph B₀).degree (c ⟨1, by omega⟩) := by
  have hc02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hB₀_c0_c1 : B₀ (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) = 1 := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < L)] using hB₀_cyc ⟨0, by omega⟩
  have hB₀_c1_c2 : B₀ (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) = 1 := by
    simpa [Nat.mod_eq_of_lt (by omega : 2 < L)] using hB₀_cyc ⟨1, by omega⟩
  let N₀ := (TauCeti.diagramGraph B₀).neighborFinset (c ⟨1, by omega⟩)
  let N' := (TauCeti.diagramGraph B').neighborFinset (c ⟨1, by omega⟩)
  change N'.card + 1 = N₀.card
  have hc0_in : c ⟨0, by omega⟩ ∈ N₀ := (SimpleGraph.mem_neighborFinset _ _ _).mpr
    ((diagramGraph_adj_iff_ne_zero hSk₀).mpr (by rw [skew_symm_arc hSk₀, hB₀_c0_c1]; decide))
  have hc2_in : c ⟨2, by omega⟩ ∈ N₀ := (SimpleGraph.mem_neighborFinset _ _ _).mpr
    ((diagramGraph_adj_iff_ne_zero hSk₀).mpr (by rw [hB₀_c1_c2]; decide))
  have hN'_eq : N' = insert (arcU hL c) ((N₀.erase (c ⟨0, by omega⟩)).erase (c ⟨2, by omega⟩)) := by
    ext x
    simp only [N', N₀, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      diagramGraph_adj_iff_ne_zero hSk', diagramGraph_adj_iff_ne_zero hSk₀]
    rw [h_c1adj x]
    tauto
  have hu_not_in : arcU hL c ∉ (N₀.erase (c ⟨0, by omega⟩)).erase (c ⟨2, by omega⟩) := by
    intro hm
    have h1' := Finset.mem_erase.mp hm
    have h2' := Finset.mem_erase.mp h1'.2
    by_cases h3L : 3 < L
    · have hu3 : arcU hL c = c ⟨3, h3L⟩ := by simp [arcU, h3L]
      rw [hu3] at h2'
      have hne : B₀ (c ⟨3, h3L⟩) (c ⟨1, by omega⟩) ≠ 0 :=
        (diagramGraph_adj_iff_ne_zero hSk₀).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp h2'.2).symm
      rcases (hcarc_adj ⟨3, h3L⟩ (by dsimp; omega) (c ⟨1, by omega⟩)).mp hne with h' | h'
      · have := congrArg Fin.val (hc_inj h'); dsimp only at this; omega
      · have := congrArg Fin.val (hc_inj h'); dsimp only at this
        by_cases hlt : 4 < L
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [show (3 + 1) % L = 0 by rw [show 3 + 1 = L by omega, Nat.mod_self]] at this; omega
    · exact h2'.1 (by simp [arcU, h3L])
  rw [hN'_eq, Finset.card_insert_of_notMem hu_not_in,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc02.symm, hc2_in⟩),
    Finset.card_erase_of_mem hc0_in]
  have hge2 : 2 ≤ N₀.card := by
    have hsub : ({c ⟨0, by omega⟩, c ⟨2, by omega⟩} : Finset K) ⊆ N₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hc02] at this; exact this
  omega

private lemma cycle_arc_tree_conn {K : Type*} {B₀ B' : Matrix K K ℤ}
    (hSk₀ : B₀ᵀ = -B₀) (hSk' : B'ᵀ = -B')
    {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hc0_adj : ∀ x : K, B₀ (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B₀ (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B₀ (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩)
    (h_out : ∀ x y : K, x ∉ arcS hL c t → y ∉ arcS hL c t →
      ¬(x = c ⟨1, by omega⟩ ∧ y = c ⟨2, by omega⟩) →
      ¬(x = c ⟨2, by omega⟩ ∧ y = c ⟨1, by omega⟩) → B' x y = B₀ x y)
    (h_uadj : ∀ x : K, B' (arcU hL c) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨
      x = (if hs : 0 < s then t ⟨0, hs⟩ else c ⟨2, by omega⟩) ∨
      ∃ h : 3 < L, x = (if h4 : 4 < L then c ⟨4, h4⟩ else c ⟨0, by omega⟩))
    (h_carc' : ∀ i : Fin L, 4 ≤ i.val → ∀ x : K, B' (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨
      x = (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c ⟨0, by omega⟩))
    (h_c0adj' : ∀ hL4 : 3 < L, ∀ x : K,
      B' (c ⟨0, by omega⟩) x ≠ 0 ↔ x = c ⟨L - 1, by omega⟩)
    (h_tadj' : ∀ i : Fin s, ∀ x : K, B' (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = arcU hL c) ∨
      (if hi : i.val + 1 < s then x = t ⟨i.val + 1, hi⟩ else x = c ⟨2, by omega⟩))
    (hConn₀ : ((TauCeti.diagramGraph B₀).induce {x : K | x ≠ c ⟨1, by omega⟩}).Connected) :
    ((TauCeti.diagramGraph B').induce {x : K | x ≠ c ⟨1, by omega⟩}).Connected := by
  let V := {x : K | x ≠ c ⟨1, by omega⟩}
  let G'_T := (TauCeti.diagramGraph B').induce V
  have hc12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hu_ne_c1 : arcU hL c ≠ c ⟨1, by omega⟩ := by
    unfold arcU; split_ifs
    · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
    · exact hc01
  have hS_reach : ∀ x : V, x.val ∈ arcS hL c t → G'_T.Reachable x ⟨c ⟨2, by omega⟩, hc12.symm⟩ := by
    have h_t_reach : ∀ k : ℕ, (hk : k ≤ s) →
        G'_T.Reachable
          ⟨if h : k < s then t ⟨k, h⟩ else c ⟨2, by omega⟩, by
            split_ifs
            · exact (hdisj _ _).symm
            · exact hc12.symm⟩
          ⟨c ⟨2, by omega⟩, hc12.symm⟩ := by
      intro k hk
      induction hn : s - k generalizing k with
      | zero =>
        have hks : k = s := by omega
        subst hks; simp only [Nat.lt_irrefl, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        have hks : k < s := by omega
        simp only [hks, ↓reduceDIte]
        have hstep : G'_T.Adj ⟨t ⟨k, hks⟩, (hdisj _ _).symm⟩
            ⟨if h : k + 1 < s then t ⟨k + 1, h⟩ else c ⟨2, by omega⟩, by
              split_ifs
              · exact (hdisj _ _).symm
              · exact hc12.symm⟩ := by
          change (TauCeti.diagramGraph B').Adj (t ⟨k, hks⟩)
            (if h : k + 1 < s then t ⟨k + 1, h⟩ else c ⟨2, by omega⟩)
          rw [diagramGraph_adj_iff_ne_zero hSk', h_tadj' ⟨k, hks⟩]; right
          dsimp only; split_ifs <;> rfl
        exact hstep.reachable.trans (ih (k + 1) (by omega) (by omega))
    have hu_reach : G'_T.Reachable ⟨arcU hL c, hu_ne_c1⟩ ⟨c ⟨2, by omega⟩, hc12.symm⟩ := by
      have hstep : G'_T.Adj ⟨arcU hL c, hu_ne_c1⟩
          ⟨if h : 0 < s then t ⟨0, h⟩ else c ⟨2, by omega⟩, by
            split_ifs
            · exact (hdisj _ _).symm
            · exact hc12.symm⟩ := by
        change (TauCeti.diagramGraph B').Adj (arcU hL c)
          (if h : 0 < s then t ⟨0, h⟩ else c ⟨2, by omega⟩)
        rw [diagramGraph_adj_iff_ne_zero hSk', h_uadj]; right; left; rfl
      exact hstep.reachable.trans (h_t_reach 0 (Nat.zero_le s))
    have hcarc_reach : ∀ k : ℕ, (hk : 3 ≤ k) → (hkL : k < L) →
        G'_T.Reachable
          ⟨c ⟨k, hkL⟩,
            hc_inj.ne (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)⟩
          ⟨c ⟨2, by omega⟩, hc12.symm⟩ := by
      intro k hk hkL
      induction hn : k - 3 generalizing k with
      | zero =>
        have hk3 : k = 3 := by omega
        subst hk3
        have : (⟨c ⟨3, hkL⟩, hc_inj.ne (by
            intro e; have := congrArg Fin.val e; dsimp only at this; omega)⟩ : V) =
            ⟨arcU hL c, hu_ne_c1⟩ := by ext; simp [arcU, hkL]
        rw [this]; exact hu_reach
      | succ d ih =>
        have hk4 : 4 ≤ k := by omega
        have hstep : G'_T.Adj
            ⟨c ⟨k, hkL⟩, hc_inj.ne (by
              intro e; have := congrArg Fin.val e; dsimp only at this; omega)⟩
            ⟨c ⟨k - 1, by omega⟩, hc_inj.ne (by
              intro e; have := congrArg Fin.val e; dsimp only at this; omega)⟩ := by
          change (TauCeti.diagramGraph B').Adj (c ⟨k, hkL⟩) (c ⟨k - 1, by omega⟩)
          rw [diagramGraph_adj_iff_ne_zero hSk', h_carc' ⟨k, hkL⟩ hk4]; left; rfl
        exact hstep.reachable.trans (ih (k - 1) (by omega) (by omega) (by omega))
    intro ⟨x, hx1⟩ hxS
    rcases hxS with rfl | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
    · by_cases h3L : 3 < L
      · have hstep : G'_T.Adj ⟨c ⟨0, by omega⟩, hx1⟩
            ⟨c ⟨L - 1, by omega⟩, hc_inj.ne (by
              intro e; have := congrArg Fin.val e; dsimp only at this; omega)⟩ := by
          change (TauCeti.diagramGraph B').Adj (c ⟨0, by omega⟩) (c ⟨L - 1, by omega⟩)
          rw [diagramGraph_adj_iff_ne_zero hSk', h_c0adj' h3L]
        exact hstep.reachable.trans (hcarc_reach (L - 1) (by omega) (by omega))
      · have : (⟨c ⟨0, by omega⟩, hx1⟩ : V) = ⟨arcU hL c, hu_ne_c1⟩ := by ext; simp [arcU, h3L]
        rw [this]; exact hu_reach
    · exact hcarc_reach i.val hi i.isLt
    · have h := h_t_reach i.val (by omega)
      simpa [i.isLt] using h
  let target : V := ⟨c ⟨2, by omega⟩, hc12.symm⟩
  have hwalk : ∀ {u w : V},
      ((TauCeti.diagramGraph B₀).induce V).Walk u w → w = target → G'_T.Reachable u target := by
    intro u w p hw
    induction p with
    | nil => subst hw; exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj p' ih =>
      by_cases hxS : x.val ∈ arcS hL c t
      · exact hS_reach x hxS
      · by_cases hyS : y.val ∈ arcS hL c t
        · have hx_c2 : x.val = c ⟨2, by omega⟩ := by
            have hne : B₀ y.val x.val ≠ 0 := (diagramGraph_adj_iff_ne_zero hSk₀).mp hadj.symm
            rcases (arcS_adj_iff_B₀ hL c hc_inj t ht_inj hdisj hc0_adj hcarc_adj ht_adj hyS _).mp
                hne
              with ⟨_, hx | hx | ⟨hs, hx⟩⟩ | ⟨i, hi, _, hx | hx⟩ | ⟨i, _, h1 | ⟨hi, hx⟩⟩
            · exact absurd hx x.2
            · by_cases h3L : 3 < L
              · exact absurd (Or.inr (Or.inl ⟨⟨L - 1, by omega⟩, by dsimp; omega, hx⟩)) hxS
              · rw [hx]; congr 1; ext; dsimp; omega
            · exact absurd (Or.inr (Or.inr ⟨⟨0, hs⟩, hx.symm⟩)) hxS
            · by_cases hi3 : i.val = 3
              · rw [hx]; congr 1; ext; dsimp; omega
              · exact absurd (Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, hx⟩)) hxS
            · by_cases hil : i.val + 1 = L
              · have hmod : (i.val + 1) % L = 0 := by rw [hil, Nat.mod_self]
                exact absurd (Or.inl (hx.trans (by congr 1; ext; dsimp; exact hmod))) hxS
              · exact absurd (Or.inr (Or.inl ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, by
                  dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega, hx⟩)) hxS
            · split_ifs at h1
              · exact absurd (Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, h1.symm⟩)) hxS
              · exact absurd (Or.inl h1) hxS
            · exact absurd (Or.inr (Or.inr ⟨⟨i.val + 1, hi⟩, hx.symm⟩)) hxS
          have : x = target := Subtype.ext hx_c2
          rw [this]
        · have hadj' : G'_T.Adj x y := by
            change (TauCeti.diagramGraph B').Adj x.val y.val
            rw [diagramGraph_adj_iff_ne_zero hSk',
              h_out x.val y.val hxS hyS (fun h ↦ x.2 h.1) (fun h ↦ y.2 h.2),
              ← diagramGraph_adj_iff_ne_zero hSk₀]
            exact hadj
          exact hadj'.reachable.trans (ih hw)
  have hall : ∀ v : V, G'_T.Reachable v target := fun v ↦ by
    obtain ⟨p⟩ := hConn₀ v target
    exact hwalk p rfl
  exact @SimpleGraph.Connected.mk _ G'_T (fun a b ↦ (hall a).trans (hall b).symm) ⟨target⟩

/-- **Cycle-Arc Tail Reduction**: Given a skew-symmetric, mutation-`1`-bounded matrix `B`
containing a cyclically oriented cycle `c 0 -> c 1 -> ... -> c (L - 1) -> c 0` (`3 ≤ L`)
with a pure path tail `t 0, ..., t (s - 1)` attached at `c 0` (`s ≥ 0`), such that `c 3, ...,
c (L - 1)` have degree `2` and `c 0` is only adjacent to `c 1`, `c (L - 1)`, and (if `s ≥ 1`)
`t 0`, there is a mutation word `w` such that `B' = matMutWord B w` has one fewer edge,
replaces `{c 0, c 2}` in `N(c 1)` by `if 3 < L then c 3 else c 0`, and preserves the tree
property of `(diagramGraph B).induce {x | x ≠ c 1}`. -/
theorem cycle_arc_tail_reduce {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hcyc : ∀ i : Fin L, B (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1)
    (ht0 : ∀ hs : 0 < s, B (c ⟨0, by omega⟩) (t ⟨0, hs⟩) ≠ 0)
    (htstep : ∀ i : Fin s, ∀ hi : i.val + 1 < s, B (t i) (t ⟨i.val + 1, hi⟩) ≠ 0)
    (hc0_adj : ∀ x : K, B (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩) :
    ∃ w : List K,
      let B' := matMutWord B w
      (TauCeti.diagramGraph B').edgeFinset.card + 1 =
        (TauCeti.diagramGraph B).edgeFinset.card ∧
      (∀ x : K, B' (c ⟨1, by omega⟩) x ≠ 0 ↔
        (B (c ⟨1, by omega⟩) x ≠ 0 ∧ x ≠ c ⟨0, by omega⟩ ∧ x ≠ c ⟨2, by omega⟩) ∨
        x = (if h : 3 < L then c ⟨3, h⟩ else c ⟨0, by omega⟩)) ∧
      (((TauCeti.diagramGraph B).induce {x : K | x ≠ c ⟨1, by omega⟩}).IsTree →
        ((TauCeti.diagramGraph B').induce {x : K | x ≠ c ⟨1, by omega⟩}).IsTree) := by
  obtain ⟨w₀, w_main, hG₀, hB₀_cyc, _, _, h_out, _, h_c1adj,
      h_uadj, h_carc', h_c0adj', h_tadj'⟩ :=
    cycle_arc_tail_phases hSkew h1b hL c hc_inj t ht_inj hdisj hcyc ht0 htstep
      hc0_adj hcarc_adj ht_adj
  let B₀ := matMutWord B w₀
  have hSk₀ : B₀ᵀ = -B₀ := matMutWord_skew hSkew w₀
  have hB₀_adj_iff : ∀ u v : K, B₀ u v ≠ 0 ↔ B u v ≠ 0 := fun u v ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₀, ← diagramGraph_adj_iff_ne_zero hSkew, hG₀]
  have hc0_adj₀ : ∀ x : K, B₀ (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩ :=
    fun x ↦ (hB₀_adj_iff _ _).trans (hc0_adj x)
  have hcarc_adj₀ : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B₀ (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
    fun i hi x ↦ (hB₀_adj_iff _ _).trans (hcarc_adj i hi x)
  have ht_adj₀ : ∀ i : Fin s, ∀ x : K, B₀ (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩ :=
    fun i x ↦ (hB₀_adj_iff _ _).trans (ht_adj i x)
  refine ⟨w₀ ++ w_main, ?_⟩
  dsimp only
  rw [matMutWord_append]
  let B' := matMutWord B₀ w_main
  have hSk' : B'ᵀ = -B' := matMutWord_skew hSk₀ w_main
  have h_edge_card₀ : (TauCeti.diagramGraph B').edgeFinset.card + 1 =
      (TauCeti.diagramGraph B₀).edgeFinset.card :=
    cycle_arc_edge_drop_of_adj hSk₀ hSk' hL c hc_inj t ht_inj hdisj hB₀_cyc
      hc0_adj₀ hcarc_adj₀ ht_adj₀ h_out h_c1adj h_uadj h_carc' h_c0adj' h_tadj'
  have hcard₀ : (TauCeti.diagramGraph B₀).edgeFinset.card =
      (TauCeti.diagramGraph B).edgeFinset.card := by
    have hEq : (TauCeti.diagramGraph B₀).edgeFinset = (TauCeti.diagramGraph B).edgeFinset := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      exact Eq.to_iff (congrArg (fun G : SimpleGraph K ↦ e ∈ G.edgeSet) hG₀)
    rw [hEq]
  refine ⟨h_edge_card₀.trans hcard₀, fun x ↦ by rw [h_c1adj x, hB₀_adj_iff], fun hTree ↦ ?_⟩
  have hTree₀ : ((TauCeti.diagramGraph B₀).induce {x : K | x ≠ c ⟨1, by omega⟩}).IsTree := by
    have hEq : TauCeti.diagramGraph B₀ = TauCeti.diagramGraph B := hG₀
    rwa [hEq]
  have hConn' := cycle_arc_tree_conn hSk₀ hSk' hL c hc_inj t ht_inj hdisj
    hc0_adj₀ hcarc_adj₀ ht_adj₀ h_out h_uadj h_carc' h_c0adj' h_tadj' hTree₀.connected
  have hdeg := cycle_arc_deg_drop hSk₀ hSk' hL c hc_inj hB₀_cyc hcarc_adj₀ h_c1adj
  have hd₀ := induce_edge_decomp (TauCeti.diagramGraph B₀) (c ⟨1, by omega⟩)
  have hd' := induce_edge_decomp (TauCeti.diagramGraph B') (c ⟨1, by omega⟩)
  have hT0_card := hTree₀.card_edgeFinset
  have hc12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ :=
    hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hpos : 0 < Fintype.card {x : K | x ≠ c ⟨1, by omega⟩} :=
    Fintype.card_pos_iff.mpr ⟨⟨c ⟨2, by omega⟩, hc12.symm⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have hE_eq : Fintype.card
      ((TauCeti.diagramGraph B').induce {x : K | x ≠ c ⟨1, by omega⟩}).edgeSet =
      ((TauCeti.diagramGraph B').induce {x : K | x ≠ c ⟨1, by omega⟩}).edgeFinset.card :=
    (Set.toFinset_card _).symm
  refine ⟨hConn', ?_⟩
  change Fintype.card ((TauCeti.diagramGraph B').induce {x : K | x ≠ c ⟨1, by omega⟩}).edgeSet + 1 =
    Fintype.card {x : K | x ≠ c ⟨1, by omega⟩}
  rw [hE_eq]
  omega

end PaperLib.ClusterAlgebra
