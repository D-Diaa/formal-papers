module

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import PaperLib.Combinatorics.Grid.Polyomino

/-!
# T-Tetromino Tilings on the Planar Square Grid

This module develops the canonical theory of T-tetrominoes and mixed T-tetromino–monomino tilings
on the planar square grid $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations
- `Combinatorics.Grid.gridGraphZ2_iso_classify`: dihedral-and-translation classification of all
  graph automorphisms `gridGraphZ2 ≃g gridGraphZ2`.
- `Combinatorics.Grid.tTetromino`, `Combinatorics.Grid.IsTTetromino`,
  `Combinatorics.Grid.tUp`, `Combinatorics.Grid.tDown`, `Combinatorics.Grid.tRight`,
  `Combinatorics.Grid.tLeft`, `Combinatorics.Grid.isTTetromino_iff_orientations`: the canonical
  T-tetromino, congruence under `gridGraphZ2` automorphisms, and the four axis-aligned
  orientations.
- `Combinatorics.Grid.checkerboardWeight`,
  `Combinatorics.Grid.IsTTetromino.sum_checkerboardWeight_eq`,
  `Combinatorics.Grid.sum_checkerboardWeight_rectBoard_even_left`: checkerboard parity invariants
  of T-tetrominoes and even-width rectangular boards.
- `Finpartition.IsTTetrominoTiling`, `Finpartition.IsTTetrominoMonominoTiling`,
  `Finpartition.tTetrominoParts`, `Finpartition.monominoParts`,
  `Finpartition.tTetrominoCount`, `Finpartition.monominoPartCount`,
  `Finpartition.mapGridIso`, `Finpartition.disjUnion`, `Finpartition.ofPairwiseDisjointParts`,
  `Finpartition.IsTTetrominoTiling.even_tTetrominoCount_of_sum_checkerboardWeight_eq_zero`,
  `Finpartition.not_isTTetrominoTiling_rectBoard_two_mul_odd`,
  `Finpartition.exists_isTTetrominoTiling_rectBoard_four`: T-tetromino and monomino tilings of
  finite lattice regions, transport under grid automorphisms, disjoint-union composition,
  checkerboard parity obstructions, width-$1$ impossibility, and small-board bounds.
- `Combinatorics.Grid.ZhanDeficientRectHypothesis`: the external deficient-rectangle theorem of
  Zhan (2012, Theorem 2) formulated as a named `Prop` hypothesis, together with its equivalence
  for $W, H \ge 2$.
-/

public section

open Finset

namespace Combinatorics.Grid

section GridAutomorphisms

private lemma fst_ne_or_snd_ne_of_ne {a b : ℤ × ℤ} (h : a ≠ b) : a.1 ≠ b.1 ∨ a.2 ≠ b.2 :=
  not_and_or.mp fun ⟨h1, h2⟩ ↦ h (Prod.ext h1 h2)

private lemma adj_zero_cases {u : ℤ × ℤ} (h : gridGraphZ2.Adj (0, 0) u) :
    u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) := by
  rw [gridGraphZ2_adj] at h
  dsimp only at h
  rcases (by omega :
      (u.1 = 1 ∧ u.2 = 0) ∨ (u.1 = -1 ∧ u.2 = 0) ∨
      (u.1 = 0 ∧ u.2 = 1) ∨ (u.1 = 0 ∧ u.2 = -1)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Or.inl (Prod.ext h1 h2))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))

private lemma sum_ne_zero_of_common_adj {u v w : ℤ × ℤ}
    (hu0 : gridGraphZ2.Adj (0, 0) u)
    (huw : gridGraphZ2.Adj u w) (hvw : gridGraphZ2.Adj v w) (hw0 : w ≠ (0, 0)) :
    u.1 + v.1 ≠ 0 ∨ u.2 + v.2 ≠ 0 := by
  have hw_ne := fst_ne_or_snd_ne_of_ne hw0
  rw [gridGraphZ2_adj] at hu0 huw hvw
  dsimp only at hu0 huw hvw hw_ne
  by_contra h
  rw [not_or, not_ne_iff, not_ne_iff] at h
  omega

private lemma eq_of_gridGraphZ2_iso_fix_unit (g : gridGraphZ2 ≃g gridGraphZ2)
    (hg0 : g (0, 0) = (0, 0)) (hg1 : g (1, 0) = (1, 0)) (hg2 : g (0, 1) = (0, 1)) :
    g (1, 1) = (1, 1) ∧ g (2, 0) = (2, 0) ∧ g (1, -1) = (1, -1) ∧
      g (0, -1) = (0, -1) ∧ g (-1, 0) = (-1, 0) := by
  have hadj11 : gridGraphZ2.Adj (1, 0) (g (1, 1)) :=
    hg1 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj21 : gridGraphZ2.Adj (0, 1) (g (1, 1)) :=
    hg2 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hne11 : (g (1, 1)).1 ≠ 0 ∨ (g (1, 1)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (0, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg0.symm)
      simp at h'
  rw [gridGraphZ2_adj] at hadj11 hadj21; dsimp only at hadj11 hadj21
  have hg11 : g (1, 1) = (1, 1) := by ext <;> omega
  have hadj20 : gridGraphZ2.Adj (1, 0) (g (2, 0)) :=
    hg1 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj_w1 : gridGraphZ2.Adj (1, 1) (g (2, 1)) :=
    hg11 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj_w2 : gridGraphZ2.Adj (g (2, 0)) (g (2, 1)) :=
    g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hne20_0 : (g (2, 0)).1 ≠ 0 ∨ (g (2, 0)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (0, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg0.symm)
      simp at h'
  have hne20_11 : (g (2, 0)).1 ≠ 1 ∨ (g (2, 0)).2 ≠ 1 :=
    fst_ne_or_snd_ne_of_ne (b := (1, 1)) fun h ↦ by
      have h' := g.injective (h.trans hg11.symm)
      simp at h'
  have hne_w : (g (2, 1)).1 ≠ 1 ∨ (g (2, 1)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (1, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg1.symm)
      simp at h'
  rw [gridGraphZ2_adj] at hadj20 hadj_w1 hadj_w2; dsimp only at hadj20 hadj_w1 hadj_w2
  have hg20 : g (2, 0) = (2, 0) := by ext <;> omega
  have hadj1m1 : gridGraphZ2.Adj (1, 0) (g (1, -1)) :=
    hg1 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hne1m1_0 : (g (1, -1)).1 ≠ 0 ∨ (g (1, -1)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (0, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg0.symm)
      simp at h'
  have hne1m1_11 : (g (1, -1)).1 ≠ 1 ∨ (g (1, -1)).2 ≠ 1 :=
    fst_ne_or_snd_ne_of_ne (b := (1, 1)) fun h ↦ by
      have h' := g.injective (h.trans hg11.symm)
      simp at h'
  have hne1m1_20 : (g (1, -1)).1 ≠ 2 ∨ (g (1, -1)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (2, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg20.symm)
      simp at h'
  rw [gridGraphZ2_adj] at hadj1m1; dsimp only at hadj1m1
  have hg1m1 : g (1, -1) = (1, -1) := by ext <;> omega
  have hadj0m1 : gridGraphZ2.Adj (0, 0) (g (0, -1)) :=
    hg0 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj0m1' : gridGraphZ2.Adj (1, -1) (g (0, -1)) :=
    hg1m1 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hne0m1_10 : (g (0, -1)).1 ≠ 1 ∨ (g (0, -1)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (1, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg1.symm)
      simp at h'
  rw [gridGraphZ2_adj] at hadj0m1 hadj0m1'; dsimp only at hadj0m1 hadj0m1'
  have hg0m1 : g (0, -1) = (0, -1) := by ext <;> omega
  have hadjm10 : gridGraphZ2.Adj (0, 0) (g (-1, 0)) :=
    hg0 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hnem10_1 : (g (-1, 0)).1 ≠ 1 ∨ (g (-1, 0)).2 ≠ 0 :=
    fst_ne_or_snd_ne_of_ne (b := (1, 0)) fun h ↦ by
      have h' := g.injective (h.trans hg1.symm)
      simp at h'
  have hnem10_2 : (g (-1, 0)).1 ≠ 0 ∨ (g (-1, 0)).2 ≠ 1 :=
    fst_ne_or_snd_ne_of_ne (b := (0, 1)) fun h ↦ by
      have h' := g.injective (h.trans hg2.symm)
      simp at h'
  have hnem10_3 : (g (-1, 0)).1 ≠ 0 ∨ (g (-1, 0)).2 ≠ -1 :=
    fst_ne_or_snd_ne_of_ne (b := (0, -1)) fun h ↦ by
      have h' := g.injective (h.trans hg0m1.symm)
      simp at h'
  rw [gridGraphZ2_adj] at hadjm10; dsimp only at hadjm10
  have hgm10 : g (-1, 0) = (-1, 0) := by ext <;> omega
  exact ⟨hg11, hg20, hg1m1, hg0m1, hgm10⟩

private lemma eq_of_gridGraphZ2_iso_fix_basis {f : gridGraphZ2 ≃g gridGraphZ2}
    (hf0 : f (0, 0) = (0, 0)) (hf1 : f (1, 0) = (1, 0)) (hf2 : f (0, 1) = (0, 1)) :
    ∀ v : ℤ × ℤ, f v = v := by
  let P (x y : ℤ) : Prop :=
    f (x, y) = (x, y) ∧ f (x + 1, y) = (x + 1, y) ∧ f (x, y + 1) = (x, y + 1)
  have hP00 : P 0 0 := ⟨hf0, hf1, hf2⟩
  have shift_eval : ∀ (x y dx dy : ℤ) (g : gridGraphZ2 ≃g gridGraphZ2),
      g = ((gridTranslateIso (x, y)).trans f).trans (gridTranslateIso (-(x, y))) →
      g (dx, dy) = (dx, dy) → f (x + dx, y + dy) = (x + dx, y + dy) := by
    intro x y dx dy g hg hgd
    subst hg
    have h' : f ((dx, dy) + (x, y)) + (-x, -y) = (dx, dy) := by simpa using hgd
    have hp : (dx, dy) + (x, y) = (x + dx, y + dy) := by ext <;> dsimp <;> ring
    rw [hp] at h'
    have hf1' := congrArg Prod.fst h'
    have hf2' := congrArg Prod.snd h'
    dsimp at hf1' hf2'
    ext <;> omega
  have hstep : ∀ x y : ℤ, P x y →
      P (x + 1) y ∧ P (x - 1) y ∧ P x (y + 1) ∧ P x (y - 1) := by
    intro x y ⟨hxy, hx1y, hxy1⟩
    let g : gridGraphZ2 ≃g gridGraphZ2 :=
      ((gridTranslateIso (x, y)).trans f).trans (gridTranslateIso (-(x, y)))
    have hg0 : g (0, 0) = (0, 0) := by
      ext <;> simp [g, hxy]
    have hg1 : g (1, 0) = (1, 0) := by
      have hp : (1, 0) + (x, y) = (x + 1, y) := by ext <;> dsimp <;> ring
      ext <;> simp [g, hp, hx1y]
    have hg2 : g (0, 1) = (0, 1) := by
      have hp : (0, 1) + (x, y) = (x, y + 1) := by ext <;> dsimp <;> ring
      ext <;> simp [g, hp, hxy1]
    obtain ⟨hg11, hg20, hg1m1, hg0m1, hgm10⟩ := eq_of_gridGraphZ2_iso_fix_unit g hg0 hg1 hg2
    let gs : gridGraphZ2 ≃g gridGraphZ2 := (gridSwapIso.trans g).trans gridSwapIso
    have hgs0 : gs (0, 0) = (0, 0) := by simp [gs, hg0]
    have hgs1 : gs (1, 0) = (1, 0) := by simp [gs, hg2]
    have hgs2 : gs (0, 1) = (0, 1) := by simp [gs, hg1]
    obtain ⟨_, hgs20, hgs1m1, _, _⟩ := eq_of_gridGraphZ2_iso_fix_unit gs hgs0 hgs1 hgs2
    have hg02 : g (0, 2) = (0, 2) := by
      have h : (g (0, 2)).swap = (2, 0) := hgs20
      ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    have hgm11 : g (-1, 1) = (-1, 1) := by
      have h : (g (-1, 1)).swap = (1, -1) := hgs1m1
      ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    have h11 : f (x + 1, y + 1) = (x + 1, y + 1) := shift_eval x y 1 1 g rfl hg11
    have h20 : f (x + 2, y) = (x + 2, y) := by simpa using shift_eval x y 2 0 g rfl hg20
    have hm10 : f (x - 1, y) = (x - 1, y) := by
      simpa [sub_eq_add_neg] using shift_eval x y (-1) 0 g rfl hgm10
    have h0m1 : f (x, y - 1) = (x, y - 1) := by
      simpa [sub_eq_add_neg] using shift_eval x y 0 (-1) g rfl hg0m1
    have h1m1 : f (x + 1, y - 1) = (x + 1, y - 1) := by
      simpa [sub_eq_add_neg] using shift_eval x y 1 (-1) g rfl hg1m1
    have h02 : f (x, y + 2) = (x, y + 2) := by
      simpa using shift_eval x y 0 2 g rfl hg02
    have hm11 : f (x - 1, y + 1) = (x - 1, y + 1) := by
      simpa [sub_eq_add_neg] using shift_eval x y (-1) 1 g rfl hgm11
    refine ⟨⟨hx1y, ?_, h11⟩, ⟨hm10, ?_, hm11⟩, ⟨hxy1, h11, ?_⟩, ⟨h0m1, h1m1, ?_⟩⟩
    · rw [show x + 1 + 1 = x + 2 by ring]; exact h20
    · rw [show x - 1 + 1 = x by ring]; exact hxy
    · rw [show y + 1 + 1 = y + 2 by ring]; exact h02
    · rw [show y - 1 + 1 = y by ring]; exact hxy
  have hPx0 : ∀ x : ℤ, P x 0 := by
    intro x
    induction x using Int.induction_on with
    | zero => exact hP00
    | succ k ih => exact (hstep k 0 ih).1
    | pred k ih => exact (hstep (-k) 0 ih).2.1
  have hPxy : ∀ x y : ℤ, P x y := by
    intro x y
    induction y using Int.induction_on with
    | zero => exact hPx0 x
    | succ k ih => exact (hstep x k ih).2.2.1
    | pred k ih => exact (hstep x (-k) ih).2.2.2
  intro ⟨x, y⟩
  exact (hPxy x y).1

private lemma gridGraphZ2_iso_classify_zero (g : gridGraphZ2 ≃g gridGraphZ2)
    (hg0 : g (0, 0) = (0, 0)) :
    ∃ s₁ s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ((∀ v : ℤ × ℤ, g v = (s₁ * v.1, s₂ * v.2)) ∨
        (∀ v : ℤ × ℤ, g v = (s₁ * v.2, s₂ * v.1))) := by
  have hadj1 : gridGraphZ2.Adj (0, 0) (g (1, 0)) :=
    hg0 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj2 : gridGraphZ2.Adj (0, 0) (g (0, 1)) :=
    hg0 ▸ g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj11_1 : gridGraphZ2.Adj (g (1, 0)) (g (1, 1)) :=
    g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj11_2 : gridGraphZ2.Adj (g (0, 1)) (g (1, 1)) :=
    g.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hne11 : g (1, 1) ≠ (0, 0) := fun h ↦ by
    have h' := g.injective (h.trans hg0.symm)
    simp at h'
  have hne12 : g (1, 0) ≠ g (0, 1) := fun h ↦ by
    have h' := g.injective h
    simp at h'
  have hsum_ne : (g (1, 0)).1 + (g (0, 1)).1 ≠ 0 ∨ (g (1, 0)).2 + (g (0, 1)).2 ≠ 0 :=
    sum_ne_zero_of_common_adj hadj1 hadj11_1 hadj11_2 hne11
  have finish : ∀ d : gridGraphZ2 ≃g gridGraphZ2,
      d (0, 0) = (0, 0) → d (g (1, 0)) = (1, 0) → d (g (0, 1)) = (0, 1) →
      ∀ v : ℤ × ℤ, g v = d.symm v := by
    intro d hd0 hd1 hd2 v
    have hfix := eq_of_gridGraphZ2_iso_fix_basis (f := g.trans d)
      (by simp [hg0, hd0]) (by simp [hd1]) (by simp [hd2]) v
    have := congrArg d.symm hfix
    simpa using this
  have hg1_cases := adj_zero_cases hadj1
  have hg2_cases := adj_zero_cases hadj2
  rcases hg1_cases with h1 | h1 | h1 | h1 <;> rcases hg2_cases with h2 | h2 | h2 | h2
  all_goals try (exfalso; simp only [h1, h2] at hne12 hsum_ne; revert hne12 hsum_ne; decide)
  · have h := finish SimpleGraph.Iso.refl rfl (by simp [h1]) (by simp [h2])
    exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inl fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish gridReflectYIso (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inl fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish gridReflectXIso (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inl fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish (gridReflectXIso.trans gridReflectYIso) (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inl fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish gridSwapIso (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inr fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish gridRotate90Iso.symm (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inr fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish gridRotate90Iso (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inr fun v ↦ by ext <;> simp [h v]⟩
  · have h := finish ((gridReflectXIso.trans gridReflectYIso).trans gridSwapIso)
      (by simp) (by simp [h1]) (by simp [h2])
    exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inr fun v ↦ by ext <;> simp [h v]⟩

/-- Classification of graph automorphisms of `Combinatorics.Grid.gridGraphZ2`: every automorphism
`e : gridGraphZ2 ≃g gridGraphZ2` is a translation composed with an axis-signed dihedral
symmetry of $\mathbb{Z}^2$. -/
theorem gridGraphZ2_iso_classify (e : gridGraphZ2 ≃g gridGraphZ2) :
    ∃ (t : ℤ × ℤ) (s₁ s₂ : ℤ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ((∀ v : ℤ × ℤ, e v = (t.1 + s₁ * v.1, t.2 + s₂ * v.2)) ∨
        (∀ v : ℤ × ℤ, e v = (t.1 + s₁ * v.2, t.2 + s₂ * v.1))) := by
  let t : ℤ × ℤ := e (0, 0)
  have hg0 : (e.trans (gridTranslateIso (-t))) (0, 0) = (0, 0) := by ext <;> simp [t]
  obtain ⟨s₁, s₂, hs₁, hs₂, hg⟩ :=
    gridGraphZ2_iso_classify_zero (e.trans (gridTranslateIso (-t))) hg0
  have he : ∀ v : ℤ × ℤ, e v = (e.trans (gridTranslateIso (-t))) v + t := fun v ↦ by
    change e v = e v + (-t) + t
    ext <;> simp
  rcases hg with hg | hg
  · refine ⟨t, s₁, s₂, hs₁, hs₂, Or.inl fun v ↦ ?_⟩
    rw [he v, hg v]; ext <;> simp <;> ring
  · refine ⟨t, s₁, s₂, hs₁, hs₂, Or.inr fun v ↦ ?_⟩
    rw [he v, hg v]; ext <;> simp <;> ring

end GridAutomorphisms

section TTetrominoDef

/-- The canonical base T-tetromino $\{(0, 0), (1, 0), (2, 0), (1, 1)\} \subseteq \mathbb{Z}^2$. -/
def tTetromino : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (1, 1)}

/-- Definitional unfolding of `Combinatorics.Grid.tTetromino`. -/
lemma tTetromino_def : tTetromino = {(0, 0), (1, 0), (2, 0), (1, 1)} := by rfl

/-- Membership characterization for `Combinatorics.Grid.tTetromino`. -/
@[simp, grind =]
lemma mem_tTetromino {p : ℤ × ℤ} :
    p ∈ tTetromino ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (2, 0) ∨ p = (1, 1) := by
  simp only [tTetromino_def, Finset.mem_insert, Finset.mem_singleton]

/-- Upward-pointing T-tetromino anchored at its bounding-box minimum $(x, y)$. -/
def tUp (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y), (x + 1, y), (x + 2, y), (x + 1, y + 1)}

/-- Downward-pointing T-tetromino anchored at its bounding-box minimum $(x, y)$. -/
def tDown (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y + 1), (x + 1, y + 1), (x + 2, y + 1), (x + 1, y)}

/-- Rightward-pointing T-tetromino anchored at its bounding-box minimum $(x, y)$. -/
def tRight (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y), (x, y + 1), (x, y + 2), (x + 1, y + 1)}

/-- Leftward-pointing T-tetromino anchored at its bounding-box minimum $(x, y)$. -/
def tLeft (x y : ℤ) : Finset (ℤ × ℤ) := {(x + 1, y), (x + 1, y + 1), (x + 1, y + 2), (x, y + 1)}

/-- Definitional unfolding of `Combinatorics.Grid.tUp`. -/
lemma tUp_def (x y : ℤ) :
    tUp x y = {(x, y), (x + 1, y), (x + 2, y), (x + 1, y + 1)} := by rfl

/-- Definitional unfolding of `Combinatorics.Grid.tDown`. -/
lemma tDown_def (x y : ℤ) :
    tDown x y = {(x, y + 1), (x + 1, y + 1), (x + 2, y + 1), (x + 1, y)} := by rfl

/-- Definitional unfolding of `Combinatorics.Grid.tRight`. -/
lemma tRight_def (x y : ℤ) :
    tRight x y = {(x, y), (x, y + 1), (x, y + 2), (x + 1, y + 1)} := by rfl

/-- Definitional unfolding of `Combinatorics.Grid.tLeft`. -/
lemma tLeft_def (x y : ℤ) :
    tLeft x y = {(x + 1, y), (x + 1, y + 1), (x + 1, y + 2), (x, y + 1)} := by rfl

@[simp, grind =] lemma mem_tUp {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ tUp x y ↔ p = (x, y) ∨ p = (x + 1, y) ∨ p = (x + 2, y) ∨ p = (x + 1, y + 1) := by
  simp only [tUp_def, Finset.mem_insert, Finset.mem_singleton]

@[simp, grind =] lemma mem_tDown {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ tDown x y ↔ p = (x, y + 1) ∨ p = (x + 1, y + 1) ∨ p = (x + 2, y + 1) ∨ p = (x + 1, y) := by
  simp only [tDown_def, Finset.mem_insert, Finset.mem_singleton]

@[simp, grind =] lemma mem_tRight {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ tRight x y ↔ p = (x, y) ∨ p = (x, y + 1) ∨ p = (x, y + 2) ∨ p = (x + 1, y + 1) := by
  simp only [tRight_def, Finset.mem_insert, Finset.mem_singleton]

@[simp, grind =] lemma mem_tLeft {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ tLeft x y ↔ p = (x + 1, y) ∨ p = (x + 1, y + 1) ∨ p = (x + 1, y + 2) ∨ p = (x, y + 1) := by
  simp only [tLeft_def, Finset.mem_insert, Finset.mem_singleton]

/-- A finite set of lattice cells $T \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *T-tetromino*
if it is congruent to `Combinatorics.Grid.tTetromino` under an automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
def IsTTetromino (T : Finset (ℤ × ℤ)) : Prop :=
  ∃ e : gridGraphZ2 ≃g gridGraphZ2, T = tTetromino.map e.toEquiv.toEmbedding

/-- Definitional unfolding of `Combinatorics.Grid.IsTTetromino`. -/
lemma isTTetromino_def (T : Finset (ℤ × ℤ)) :
    IsTTetromino T =
      ∃ e : gridGraphZ2 ≃g gridGraphZ2, T = tTetromino.map e.toEquiv.toEmbedding := by rfl

private lemma map_gridIso_four (e : gridGraphZ2 ≃g gridGraphZ2) {a b c d a' b' c' d' : ℤ × ℤ}
    (ha : e a = a') (hb : e b = b') (hc : e c = c') (hd : e d = d') :
    ({a, b, c, d} : Finset (ℤ × ℤ)).map e.toEquiv.toEmbedding = {a', b', c', d'} := by
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
  change (∃ q, (q = a ∨ q = b ∨ q = c ∨ q = d) ∧ e q = p) ↔ _
  constructor
  · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, ha⟩
    · exact ⟨b, Or.inr (Or.inl rfl), hb⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), hc⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), hd⟩

private lemma pair_swap4 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, b, a, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The canonical base `Combinatorics.Grid.tTetromino` is a T-tetromino. -/
@[simp]
lemma isTTetromino_tTetromino : IsTTetromino tTetromino :=
  ⟨SimpleGraph.Iso.refl, by
    ext p
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    change p ∈ tTetromino ↔ ∃ a ∈ tTetromino, a = p
    exact ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩⟩

/-- Every upward-pointing `Combinatorics.Grid.tUp` tile is a T-tetromino. -/
@[simp]
lemma isTTetromino_tUp (x y : ℤ) : IsTTetromino (tUp x y) := by
  refine ⟨gridTranslateIso (x, y), ?_⟩
  rw [tTetromino_def, tUp_def]
  exact (map_gridIso_four _ (by ext <;> simp) (by ext <;> simp [add_comm])
    (by ext <;> simp [add_comm]) (by ext <;> simp [add_comm])).symm

/-- Every downward-pointing `Combinatorics.Grid.tDown` tile is a T-tetromino. -/
@[simp]
lemma isTTetromino_tDown (x y : ℤ) : IsTTetromino (tDown x y) := by
  refine ⟨gridReflectYIso.trans (gridTranslateIso (x, y + 1)), ?_⟩
  rw [tTetromino_def, tDown_def]
  exact (map_gridIso_four _ (by ext <;> simp) (by ext <;> simp [add_comm])
    (by ext <;> simp [add_comm]) (by ext <;> simp; ring)).symm

/-- Every rightward-pointing `Combinatorics.Grid.tRight` tile is a T-tetromino. -/
@[simp]
lemma isTTetromino_tRight (x y : ℤ) : IsTTetromino (tRight x y) := by
  refine ⟨gridSwapIso.trans (gridTranslateIso (x, y)), ?_⟩
  rw [tTetromino_def, tRight_def]
  exact (map_gridIso_four _ (by ext <;> simp) (by ext <;> simp [add_comm])
    (by ext <;> simp [add_comm]) (by ext <;> simp [add_comm])).symm

/-- Every leftward-pointing `Combinatorics.Grid.tLeft` tile is a T-tetromino. -/
@[simp]
lemma isTTetromino_tLeft (x y : ℤ) : IsTTetromino (tLeft x y) := by
  refine ⟨gridRotate90Iso.trans (gridTranslateIso (x + 1, y)), ?_⟩
  rw [tTetromino_def, tLeft_def]
  exact (map_gridIso_four _ (by ext <;> simp) (by ext <;> simp [add_comm])
    (by ext <;> simp [add_comm]) (by ext <;> simp; ring)).symm

/-- Four-orientation characterization of `Combinatorics.Grid.IsTTetromino`: a finite lattice set
$T$ is a T-tetromino if and only if it equals `tUp x y`, `tDown x y`, `tRight x y`, or `tLeft x y`
for some anchor $(x, y) \in \mathbb{Z} \times \mathbb{Z}$. -/
theorem isTTetromino_iff_orientations {T : Finset (ℤ × ℤ)} :
    IsTTetromino T ↔
      ∃ x y : ℤ, T = tUp x y ∨ T = tDown x y ∨ T = tRight x y ∨ T = tLeft x y := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨t, s₁, s₂, hs₁, hs₂, he⟩ := gridGraphZ2_iso_classify e
    rw [tTetromino_def]
    rcases he with he | he <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · refine ⟨t.1, t.2, Or.inl ?_⟩
      rw [tUp_def]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1, t.2 - 1, Or.inr (Or.inl ?_)⟩
      rw [tDown_def]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1 - 2, t.2, Or.inl ?_⟩
      rw [tUp_def, pair_swap4]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1 - 2, t.2 - 1, Or.inr (Or.inl ?_)⟩
      rw [tDown_def, pair_swap4]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1, t.2, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [tRight_def]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1, t.2 - 2, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [tRight_def, pair_swap4]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1 - 1, t.2, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [tLeft_def]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
    · refine ⟨t.1 - 1, t.2 - 2, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [tLeft_def, pair_swap4]
      exact map_gridIso_four e
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
        (by rw [he]; ext <;> ring) (by rw [he]; ext <;> ring)
  · rintro ⟨x, y, rfl | rfl | rfl | rfl⟩
    · exact isTTetromino_tUp x y
    · exact isTTetromino_tDown x y
    · exact isTTetromino_tRight x y
    · exact isTTetromino_tLeft x y

/-- Automorphisms of `Combinatorics.Grid.gridGraphZ2` preserve `Combinatorics.Grid.IsTTetromino`. -/
@[simp, grind =]
lemma isTTetromino_map_iff (e : gridGraphZ2 ≃g gridGraphZ2) (T : Finset (ℤ × ℤ)) :
    IsTTetromino (T.map e.toEquiv.toEmbedding) ↔ IsTTetromino T := by
  constructor
  · rintro ⟨f, h⟩
    refine ⟨f.trans e.symm, ?_⟩
    have hmap : (T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = T := by
      ext p
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      change (∃ a, (∃ b ∈ T, e b = a) ∧ e.symm a = p) ↔ p ∈ T
      exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hap⟩ ↦ by simpa [← hba, ← hap] using hb,
        fun hp ↦ ⟨e p, ⟨p, hp, rfl⟩, e.symm_apply_apply p⟩⟩
    rw [← hmap, h, Finset.map_map]
    congr 1
  · rintro ⟨f, rfl⟩
    exact ⟨f.trans e, by rw [Finset.map_map]; congr 1⟩

/-- Every T-tetromino has cardinality $4$. -/
lemma IsTTetromino.card_eq_four {T : Finset (ℤ × ℤ)} (hT : IsTTetromino T) : T.card = 4 := by
  rcases hT with ⟨e, rfl⟩
  rw [Finset.card_map, tTetromino_def]
  decide

/-- Every T-tetromino is nonempty. -/
lemma IsTTetromino.nonempty {T : Finset (ℤ × ℤ)} (hT : IsTTetromino T) : T.Nonempty :=
  Finset.card_pos.mp (by rw [hT.card_eq_four]; omega)

/-- The canonical base `Combinatorics.Grid.tTetromino` is a $4$-omino. -/
lemma isNOmino_tTetromino : IsNOmino 4 tTetromino := by
  have hpoly : IsPolyomino tTetromino := by
    have heq : tTetromino =
        insert (2, 0) (insert (1, 1) (insert (1, 0) {(0, 0)})) := by
      ext p; simp only [mem_tTetromino, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]
    have h1 : IsPolyomino (insert (1, 0) {(0, 0)}) :=
      (isPolyomino_singleton (0, 0)).insert_of_adj (Finset.mem_singleton_self _)
        (by rw [gridGraphZ2_adj]; decide)
    have h2 : IsPolyomino (insert (1, 1) (insert (1, 0) {(0, 0)})) :=
      h1.insert_of_adj (Finset.mem_insert_self _ _) (by rw [gridGraphZ2_adj]; decide)
    exact h2.insert_of_adj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [gridGraphZ2_adj]; decide)
  exact ⟨hpoly, by rw [tTetromino_def]; decide⟩

/-- Every T-tetromino is a $4$-omino (and in particular a connected polyomino). -/
lemma IsTTetromino.isNOmino {T : Finset (ℤ × ℤ)} (hT : IsTTetromino T) : IsNOmino 4 T := by
  rcases hT with ⟨e, rfl⟩
  exact (isNOmino_map_iff e 4 tTetromino).mpr isNOmino_tTetromino

/-- Every T-tetromino is a connected polyomino. -/
lemma IsTTetromino.isPolyomino {T : Finset (ℤ × ℤ)} (hT : IsTTetromino T) : IsPolyomino T :=
  hT.isNOmino.isPolyomino

/-- The L-tetromino $\{(0, 0), (1, 0), (2, 0), (0, 1)\}$ is not a T-tetromino. -/
theorem not_isTTetromino_l :
    ¬ IsTTetromino ({(0, 0), (1, 0), (2, 0), (0, 1)} : Finset (ℤ × ℤ)) := by
  rw [isTTetromino_iff_orientations]
  rintro ⟨x, y, h | h | h | h⟩
  · have hm : ((0 : ℤ), (0 : ℤ)) ∈ tUp x y ∧ ((2 : ℤ), (0 : ℤ)) ∈ tUp x y ∧
        ((0 : ℤ), (1 : ℤ)) ∈ tUp x y := by
      rw [← h]; decide
    simp only [mem_tUp, Prod.mk.injEq] at hm; omega
  · have hm : ((0 : ℤ), (0 : ℤ)) ∈ tDown x y ∧ ((2 : ℤ), (0 : ℤ)) ∈ tDown x y ∧
        ((0 : ℤ), (1 : ℤ)) ∈ tDown x y := by
      rw [← h]; decide
    simp only [mem_tDown, Prod.mk.injEq] at hm; omega
  · have hm : ((0 : ℤ), (0 : ℤ)) ∈ tRight x y ∧ ((2 : ℤ), (0 : ℤ)) ∈ tRight x y := by
      rw [← h]; decide
    simp only [mem_tRight, Prod.mk.injEq] at hm; omega
  · have hm : ((0 : ℤ), (0 : ℤ)) ∈ tLeft x y ∧ ((2 : ℤ), (0 : ℤ)) ∈ tLeft x y := by
      rw [← h]; decide
    simp only [mem_tLeft, Prod.mk.injEq] at hm; omega

/-- Every $1$-omino is a singleton lattice cell $\{p\}$. -/
lemma isNOmino_one_iff_singleton {M : Finset (ℤ × ℤ)} :
    IsNOmino 1 M ↔ ∃ p : ℤ × ℤ, M = {p} := by
  constructor
  · intro hM
    exact Finset.card_eq_one.mp hM.card_eq
  · rintro ⟨p, rfl⟩
    exact isNOmino_singleton p

end TTetrominoDef

section CheckerboardWeight

/-- Signed checkerboard parity weight on $\mathbb{Z} \times \mathbb{Z}$, assigning $+1$ when
$x + y$ is even and $-1$ when $x + y$ is odd. -/
def checkerboardWeight (p : ℤ × ℤ) : ℤ :=
  if Even (p.1 + p.2) then 1 else -1

/-- Definitional unfolding of `Combinatorics.Grid.checkerboardWeight`. -/
lemma checkerboardWeight_def (p : ℤ × ℤ) :
    checkerboardWeight p = if Even (p.1 + p.2) then 1 else -1 := by rfl

/-- Step-shift identity for `Combinatorics.Grid.checkerboardWeight`. -/
@[simp, grind =]
lemma checkerboardWeight_add_one_fst (x y : ℤ) :
    checkerboardWeight (x + 1, y) = -checkerboardWeight (x, y) := by
  simp only [checkerboardWeight_def]
  have hev : Even (x + 1 + y) ↔ ¬ Even (x + y) := by
    rw [show x + 1 + y = x + y + 1 by ring, Int.even_add_one]
  split_ifs with h1 h2 <;> simp_all

/-- Step-shift identity for `Combinatorics.Grid.checkerboardWeight` in the second coordinate. -/
@[simp, grind =]
lemma checkerboardWeight_add_one_snd (x y : ℤ) :
    checkerboardWeight (x, y + 1) = -checkerboardWeight (x, y) := by
  simp only [checkerboardWeight_def]
  have hev : Even (x + (y + 1)) ↔ ¬ Even (x + y) := by
    rw [show x + (y + 1) = x + y + 1 by ring, Int.even_add_one]
  split_ifs with h1 h2 <;> simp_all

/-- Translation identity for `Combinatorics.Grid.checkerboardWeight`. -/
lemma checkerboardWeight_add (a b : ℤ × ℤ) :
    checkerboardWeight (a + b) = checkerboardWeight a * checkerboardWeight b := by
  simp only [checkerboardWeight_def, Prod.fst_add, Prod.snd_add]
  have hev : Even (a.1 + b.1 + (a.2 + b.2)) ↔ (Even (a.1 + a.2) ↔ Even (b.1 + b.2)) := by
    rw [show a.1 + b.1 + (a.2 + b.2) = (a.1 + a.2) + (b.1 + b.2) by ring, Int.even_add]
  split_ifs with h1 h2 h3 <;> simp_all

private lemma sum_four_eq {α : Type*} [DecidableEq α] (f : α → ℤ) {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ p ∈ ({a, b, c, d} : Finset α), f p = f a + f b + f c + f d := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

/-- Every T-tetromino has signed checkerboard sum equal to $+2$ or $-2$. -/
theorem IsTTetromino.sum_checkerboardWeight_eq {T : Finset (ℤ × ℤ)} (hT : IsTTetromino T) :
    ∑ p ∈ T, checkerboardWeight p = 2 ∨ ∑ p ∈ T, checkerboardWeight p = -2 := by
  have hpm : ∀ p : ℤ × ℤ, checkerboardWeight p = 1 ∨ checkerboardWeight p = -1 := fun p ↦ by
    rw [checkerboardWeight_def]; split_ifs <;> omega
  rcases isTTetromino_iff_orientations.mp hT with ⟨x, y, rfl | rfl | rfl | rfl⟩
  · rw [tUp_def, sum_four_eq checkerboardWeight]
    · have h2 : checkerboardWeight (x + 2, y) = checkerboardWeight (x, y) := by
        rw [show x + 2 = (x + 1) + 1 by ring, checkerboardWeight_add_one_fst,
          checkerboardWeight_add_one_fst, neg_neg]
      rw [checkerboardWeight_add_one_fst, checkerboardWeight_add_one_snd,
        checkerboardWeight_add_one_fst, h2]
      rcases hpm (x, y) with h | h <;> simp [h]
    all_goals simp only [ne_eq, Prod.mk.injEq]; omega
  · rw [tDown_def, sum_four_eq checkerboardWeight]
    · have h2 : checkerboardWeight (x + 2, y + 1) = checkerboardWeight (x, y + 1) := by
        rw [show x + 2 = (x + 1) + 1 by ring, checkerboardWeight_add_one_fst,
          checkerboardWeight_add_one_fst, neg_neg]
      rw [checkerboardWeight_add_one_snd, checkerboardWeight_add_one_fst, h2,
        checkerboardWeight_add_one_fst, checkerboardWeight_add_one_snd]
      rcases hpm (x, y) with h | h <;> simp [h]
    all_goals simp only [ne_eq, Prod.mk.injEq]; omega
  · rw [tRight_def, sum_four_eq checkerboardWeight]
    · have h2 : checkerboardWeight (x, y + 2) = checkerboardWeight (x, y) := by
        rw [show y + 2 = (y + 1) + 1 by ring, checkerboardWeight_add_one_snd,
          checkerboardWeight_add_one_snd, neg_neg]
      rw [checkerboardWeight_add_one_snd, h2, checkerboardWeight_add_one_fst,
        checkerboardWeight_add_one_snd]
      rcases hpm (x, y) with h | h <;> simp [h]
    all_goals simp only [ne_eq, Prod.mk.injEq]; omega
  · rw [tLeft_def, sum_four_eq checkerboardWeight]
    · have h2 : checkerboardWeight (x + 1, y + 2) = checkerboardWeight (x + 1, y) := by
        rw [show y + 2 = (y + 1) + 1 by ring, checkerboardWeight_add_one_snd,
          checkerboardWeight_add_one_snd, neg_neg]
      rw [checkerboardWeight_add_one_snd, h2, checkerboardWeight_add_one_fst,
        checkerboardWeight_add_one_snd]
      rcases hpm (x, y) with h | h <;> simp [h]
    all_goals simp only [ne_eq, Prod.mk.injEq]; omega

/-- On any rectangular board `rectBoard W H` of even width $W = 2k$, the signed checkerboard
parity sum vanishes. -/
theorem sum_checkerboardWeight_rectBoard_even_left (k H : ℕ) :
    ∑ p ∈ rectBoard (2 * k) H, checkerboardWeight p = 0 := by
  rw [rectBoard_def, rectCells_def, zero_add, zero_add, Finset.sum_product, Finset.sum_comm]
  have hsum : ∀ m : ℕ, ∀ y : ℤ,
      ∑ i ∈ Finset.Ico (0 : ℤ) ((2 * m : ℕ) : ℤ), checkerboardWeight (i, y) = 0 := by
    intro m y
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico (0 : ℤ) (((2 * (m + 1) : ℕ) : ℤ)) =
          Finset.Ico (0 : ℤ) ((2 * m : ℕ) : ℤ) ∪
            {((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ) + 1} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico (0 : ℤ) ((2 * m : ℕ) : ℤ))
          {((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ) + 1} := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        omega
      rw [hsplit, Finset.sum_union hdisj, ih, zero_add,
        Finset.sum_pair (by omega), checkerboardWeight_add_one_fst]
      ring
  exact Finset.sum_eq_zero fun y _ ↦ hsum k y

end CheckerboardWeight

section RectangleBounds

/-- Every T-tetromino occupies at least two distinct $x$-coordinates and at least two distinct
$y$-coordinates. -/
lemma IsTTetromino.exists_lt_coords {T : Finset (ℤ × ℤ)} (hT : IsTTetromino T) :
    (∃ a ∈ T, ∃ b ∈ T, a.1 < b.1) ∧ (∃ c ∈ T, ∃ d ∈ T, c.2 < d.2) := by
  rcases isTTetromino_iff_orientations.mp hT with ⟨x, y, rfl | rfl | rfl | rfl⟩
  · exact ⟨⟨(x, y), by simp, (x + 1, y), by simp, by dsimp; omega⟩,
      ⟨(x, y), by simp, (x + 1, y + 1), by simp, by dsimp; omega⟩⟩
  · exact ⟨⟨(x, y + 1), by simp, (x + 1, y + 1), by simp, by dsimp; omega⟩,
      ⟨(x + 1, y), by simp, (x, y + 1), by simp, by dsimp; omega⟩⟩
  · exact ⟨⟨(x, y), by simp, (x + 1, y + 1), by simp, by dsimp; omega⟩,
      ⟨(x, y), by simp, (x, y + 1), by simp, by dsimp; omega⟩⟩
  · exact ⟨⟨(x, y + 1), by simp, (x + 1, y), by simp, by dsimp; omega⟩,
      ⟨(x + 1, y), by simp, (x + 1, y + 1), by simp, by dsimp; omega⟩⟩

/-- Any rectangular board `rectBoard W H` containing a T-tetromino satisfies $W \ge 2$ and
$H \ge 2$. -/
lemma IsTTetromino.two_le_of_subset_rectBoard {T : Finset (ℤ × ℤ)} {W H : ℕ}
    (hT : IsTTetromino T) (hsub : T ⊆ rectBoard W H) : 2 ≤ W ∧ 2 ≤ H := by
  obtain ⟨⟨a, ha, b, hb, hx⟩, ⟨c, hc, d, hd, hy⟩⟩ := hT.exists_lt_coords
  have ha' := mem_rectBoard.mp (hsub ha)
  have hb' := mem_rectBoard.mp (hsub hb)
  have hc' := mem_rectBoard.mp (hsub hc)
  have hd' := mem_rectBoard.mp (hsub hd)
  omega

/-- Every T-tetromino contained in the $3 \times 3$ board `rectBoard 3 3` contains the center
cell $(1, 1)$. -/
lemma IsTTetromino.mem_one_one_of_subset_rectBoard_three {T : Finset (ℤ × ℤ)}
    (hT : IsTTetromino T) (hsub : T ⊆ rectBoard 3 3) : ((1 : ℤ), (1 : ℤ)) ∈ T := by
  rcases isTTetromino_iff_orientations.mp hT with ⟨x, y, rfl | rfl | rfl | rfl⟩
  · have h0 := mem_rectBoard.mp (hsub (by simp : (x, y) ∈ tUp x y))
    have h2 := mem_rectBoard.mp (hsub (by simp : (x + 2, y) ∈ tUp x y))
    have h3 := mem_rectBoard.mp (hsub (by simp : (x + 1, y + 1) ∈ tUp x y))
    have hx : x = 0 := by omega
    subst hx
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp
  · have h0 := mem_rectBoard.mp (hsub (by simp : (x, y + 1) ∈ tDown x y))
    have h2 := mem_rectBoard.mp (hsub (by simp : (x + 2, y + 1) ∈ tDown x y))
    have h3 := mem_rectBoard.mp (hsub (by simp : (x + 1, y) ∈ tDown x y))
    have hx : x = 0 := by omega
    subst hx
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp
  · have h0 := mem_rectBoard.mp (hsub (by simp : (x, y) ∈ tRight x y))
    have h2 := mem_rectBoard.mp (hsub (by simp : (x, y + 2) ∈ tRight x y))
    have h3 := mem_rectBoard.mp (hsub (by simp : (x + 1, y + 1) ∈ tRight x y))
    have hy : y = 0 := by omega
    subst hy
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp
  · have h0 := mem_rectBoard.mp (hsub (by simp : (x + 1, y) ∈ tLeft x y))
    have h2 := mem_rectBoard.mp (hsub (by simp : (x + 1, y + 2) ∈ tLeft x y))
    have h3 := mem_rectBoard.mp (hsub (by simp : (x, y + 1) ∈ tLeft x y))
    have hy : y = 0 := by omega
    subst hy
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp

end RectangleBounds

end Combinatorics.Grid

namespace Finpartition

open Combinatorics.Grid

section TTetrominoTilings

/-- A finite partition `P` of a lattice region `R ⊆ ℤ × ℤ` is a *T-tetromino tiling* if every
part of `P` is congruent to `Combinatorics.Grid.tTetromino`. -/
def IsTTetrominoTiling {R : Finset (ℤ × ℤ)} (P : Finpartition R) : Prop :=
  ∀ T ∈ P.parts, IsTTetromino T

/-- Definitional unfolding of `Finpartition.IsTTetrominoTiling`. -/
lemma isTTetrominoTiling_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.IsTTetrominoTiling = ∀ T ∈ P.parts, IsTTetromino T := by rfl

/-- Logical characterization of `Finpartition.IsTTetrominoTiling`. -/
lemma isTTetrominoTiling_iff {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    P.IsTTetrominoTiling ↔ ∀ T ∈ P.parts, IsTTetromino T := by rfl

/-- A finite partition `P` of a lattice region `R ⊆ ℤ × ℤ` is a *mixed T-tetromino and monomino
tiling* if every part is either a T-tetromino or a monomino (`1`-omino). -/
def IsTTetrominoMonominoTiling {R : Finset (ℤ × ℤ)} (P : Finpartition R) : Prop :=
  ∀ part ∈ P.parts, IsTTetromino part ∨ IsNOmino 1 part

/-- Definitional unfolding of `Finpartition.IsTTetrominoMonominoTiling`. -/
lemma isTTetrominoMonominoTiling_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.IsTTetrominoMonominoTiling =
      ∀ part ∈ P.parts, IsTTetromino part ∨ IsNOmino 1 part := by rfl

/-- Logical characterization of `Finpartition.IsTTetrominoMonominoTiling`. -/
lemma isTTetrominoMonominoTiling_iff {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    P.IsTTetrominoMonominoTiling ↔ ∀ part ∈ P.parts, IsTTetromino part ∨ IsNOmino 1 part := by
  rfl

/-- Every pure T-tetromino tiling is a mixed T-tetromino and monomino tiling. -/
lemma IsTTetrominoTiling.isTTetrominoMonominoTiling {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : P.IsTTetrominoTiling) : P.IsTTetrominoMonominoTiling :=
  fun T hT ↦ Or.inl (hP T hT)

/-- The `Finset` of T-tetromino parts in a lattice `Finpartition`. -/
noncomputable def tTetrominoParts {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    Finset (Finset (ℤ × ℤ)) :=
  @Finset.filter _ IsTTetromino (Classical.decPred _) P.parts

/-- Definitional unfolding of `Finpartition.tTetrominoParts`. -/
lemma tTetrominoParts_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.tTetrominoParts = @Finset.filter _ IsTTetromino (Classical.decPred _) P.parts := by rfl

/-- Membership characterization for `Finpartition.tTetrominoParts`. -/
@[simp, grind =]
lemma mem_tTetrominoParts {R : Finset (ℤ × ℤ)} {P : Finpartition R} {T : Finset (ℤ × ℤ)} :
    T ∈ P.tTetrominoParts ↔ T ∈ P.parts ∧ IsTTetromino T := by
  simp only [tTetrominoParts_def, Finset.mem_filter]

/-- The `Finset` of monomino (`1`-omino) parts in a lattice `Finpartition`. -/
noncomputable def monominoParts {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    Finset (Finset (ℤ × ℤ)) :=
  @Finset.filter _ (IsNOmino 1) (Classical.decPred _) P.parts

/-- Definitional unfolding of `Finpartition.monominoParts`. -/
lemma monominoParts_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.monominoParts = @Finset.filter _ (IsNOmino 1) (Classical.decPred _) P.parts := by rfl

/-- Membership characterization for `Finpartition.monominoParts`. -/
@[simp, grind =]
lemma mem_monominoParts {R : Finset (ℤ × ℤ)} {P : Finpartition R} {M : Finset (ℤ × ℤ)} :
    M ∈ P.monominoParts ↔ M ∈ P.parts ∧ IsNOmino 1 M := by
  simp only [monominoParts_def, Finset.mem_filter]

/-- The number of T-tetrominoes in a lattice `Finpartition`. -/
noncomputable def tTetrominoCount {R : Finset (ℤ × ℤ)} (P : Finpartition R) : ℕ :=
  P.tTetrominoParts.card

/-- Definitional unfolding of `Finpartition.tTetrominoCount`. -/
lemma tTetrominoCount_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.tTetrominoCount = P.tTetrominoParts.card := by rfl

/-- The number of monominos in a lattice `Finpartition`. -/
noncomputable def monominoPartCount {R : Finset (ℤ × ℤ)} (P : Finpartition R) : ℕ :=
  P.monominoParts.card

/-- Definitional unfolding of `Finpartition.monominoPartCount`. -/
lemma monominoPartCount_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.monominoPartCount = P.monominoParts.card := by rfl

/-- T-tetromino parts and monomino parts of any `Finpartition` are disjoint (since $4 \ne 1$). -/
lemma disjoint_tTetrominoParts_monominoParts {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    Disjoint P.tTetrominoParts P.monominoParts := by
  rw [Finset.disjoint_left]
  intro A hA1 hA2
  have hc4 := (mem_tTetrominoParts.mp hA1).2.card_eq_four
  have hc1 := (mem_monominoParts.mp hA2).2.card_eq
  omega

/-- For any mixed T-tetromino and monomino tiling, `P.parts` is the union of
`P.tTetrominoParts` and `P.monominoParts`. -/
lemma IsTTetrominoMonominoTiling.parts_eq_union {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : P.IsTTetrominoMonominoTiling) :
    P.parts = P.tTetrominoParts ∪ P.monominoParts := by
  ext A
  simp only [Finset.mem_union, mem_tTetrominoParts, mem_monominoParts]
  constructor
  · intro hA
    rcases hP A hA with hT | hM
    · exact Or.inl ⟨hA, hT⟩
    · exact Or.inr ⟨hA, hM⟩
  · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA

/-- Area balance identity for any mixed T-tetromino and monomino tiling: four times the number
of T-tetrominoes plus the number of monominos equals the cardinality of the tiled region. -/
theorem IsTTetrominoMonominoTiling.four_mul_tTetrominoCount_add_monominoPartCount
    {R : Finset (ℤ × ℤ)} {P : Finpartition R} (hP : P.IsTTetrominoMonominoTiling) :
    4 * P.tTetrominoCount + P.monominoPartCount = R.card := by
  have hsum := P.sum_card_parts
  rw [hP.parts_eq_union, Finset.sum_union (disjoint_tTetrominoParts_monominoParts P)] at hsum
  have hT : ∑ T ∈ P.tTetrominoParts, T.card = 4 * P.tTetrominoCount := by
    rw [Finset.sum_congr rfl fun T hT ↦ (mem_tTetrominoParts.mp hT).2.card_eq_four,
      Finset.sum_const, smul_eq_mul, mul_comm, tTetrominoCount_def]
  have hM : ∑ M ∈ P.monominoParts, M.card = P.monominoPartCount := by
    rw [Finset.sum_congr rfl fun M hM ↦ (mem_monominoParts.mp hM).2.card_eq,
      Finset.sum_const, smul_eq_mul, mul_one, monominoPartCount_def]
  rw [hT, hM] at hsum
  exact hsum

/-- A pure T-tetromino tiling contains zero monominos. -/
@[simp, grind =]
lemma IsTTetrominoTiling.monominoPartCount_eq_zero {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : P.IsTTetrominoTiling) : P.monominoPartCount = 0 := by
  have h4 := hP.isTTetrominoMonominoTiling.four_mul_tTetrominoCount_add_monominoPartCount
  have hT_sub : P.tTetrominoParts = P.parts := by
    ext A; simp only [mem_tTetrominoParts]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hP A h⟩⟩
  have hsum := P.sum_card_parts
  rw [Finset.sum_congr rfl fun T hT ↦ (hP T hT).card_eq_four, Finset.sum_const,
    smul_eq_mul, mul_comm] at hsum
  rw [tTetrominoCount_def, hT_sub] at h4
  omega

/-- For a pure T-tetromino tiling, four times the T-tetromino count equals the region
cardinality. -/
lemma IsTTetrominoTiling.four_mul_tTetrominoCount {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : P.IsTTetrominoTiling) : 4 * P.tTetrominoCount = R.card := by
  have h4 := hP.isTTetrominoMonominoTiling.four_mul_tTetrominoCount_add_monominoPartCount
  rw [hP.monominoPartCount_eq_zero, add_zero] at h4
  exact h4

/-- A mixed T-tetromino and monomino tiling with zero monominos is a pure T-tetromino tiling. -/
lemma IsTTetrominoMonominoTiling.isTTetrominoTiling_of_monominoPartCount_eq_zero
    {R : Finset (ℤ × ℤ)} {P : Finpartition R} (hP : P.IsTTetrominoMonominoTiling)
    (hm : P.monominoPartCount = 0) : P.IsTTetrominoTiling := by
  intro A hA
  rcases hP A hA with hT | hM
  · exact hT
  · rw [monominoPartCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hm
    exact False.elim (hm A (mem_monominoParts.mpr ⟨hA, hM⟩))

/-- The discrete partition `(⊥ : Finpartition R)` is a mixed T-tetromino and monomino tiling
using zero T-tetrominoes and `R.card` monominos. -/
lemma isTTetrominoMonominoTiling_bot (R : Finset (ℤ × ℤ)) :
    (⊥ : Finpartition R).IsTTetrominoMonominoTiling := by
  intro A hA
  rw [mem_bot_iff] at hA
  rcases hA with ⟨p, _, rfl⟩
  exact Or.inr (isNOmino_singleton p)

/-- The discrete partition `(⊥ : Finpartition R)` contains zero T-tetrominoes. -/
@[simp, grind =]
lemma tTetrominoCount_bot (R : Finset (ℤ × ℤ)) :
    (⊥ : Finpartition R).tTetrominoCount = 0 := by
  rw [tTetrominoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hAbot, hAT⟩ := mem_tTetrominoParts.mp hA
  rw [mem_bot_iff] at hAbot
  rcases hAbot with ⟨p, _, rfl⟩
  have hc := hAT.card_eq_four
  simp at hc

/-- The discrete partition `(⊥ : Finpartition R)` contains `R.card` monominos. -/
@[simp, grind =]
lemma monominoPartCount_bot (R : Finset (ℤ × ℤ)) :
    (⊥ : Finpartition R).monominoPartCount = R.card := by
  have h4 := (isTTetrominoMonominoTiling_bot R).four_mul_tTetrominoCount_add_monominoPartCount
  rw [tTetrominoCount_bot, mul_zero, zero_add] at h4
  exact h4

/-- Transport a lattice `Finpartition R` along a grid graph automorphism
`e : gridGraphZ2 ≃g gridGraphZ2`. -/
def mapGridIso (e : gridGraphZ2 ≃g gridGraphZ2) {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    Finpartition (R.map e.toEquiv.toEmbedding) where
  parts := P.parts.image (Finset.map e.toEquiv.toEmbedding)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨B₀, hB₀, rfl⟩
    change Disjoint (A₀.map e.toEquiv.toEmbedding) (B₀.map e.toEquiv.toEmbedding)
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_map.mp hpA
    obtain ⟨b, hb, hb_eq⟩ := Finset.mem_map.mp hpB
    have hab : a = b := e.toEquiv.injective (ha_eq.trans hb_eq.symm)
    have hpart : A₀ = B₀ := P.eq_of_mem_parts hA₀ hB₀ ha (hab ▸ hb)
    exact hAB (by rw [hpart])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext p
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨B, hB, hpB⟩
      rcases Finset.mem_image.mp hB with ⟨A₀, hA₀, rfl⟩
      rcases Finset.mem_map.mp hpB with ⟨q, hq, rfl⟩
      exact Finset.mem_map.mpr ⟨q, P.subset hA₀ hq, rfl⟩
    · intro hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases P.exists_mem hq with ⟨A₀, hA₀, hqA₀⟩
      exact ⟨A₀.map e.toEquiv.toEmbedding, Finset.mem_image_of_mem _ hA₀,
        Finset.mem_map.mpr ⟨q, hqA₀, rfl⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨A₀, hA₀, hE⟩
    exact (P.nonempty_of_mem_parts hA₀).map.ne_empty hE

/-- The parts of `Finpartition.mapGridIso e P` are the images of the parts of `P` under `e`. -/
@[simp, grind =]
lemma parts_mapGridIso (e : gridGraphZ2 ≃g gridGraphZ2) {R : Finset (ℤ × ℤ)}
    (P : Finpartition R) :
    (P.mapGridIso e).parts = P.parts.image (Finset.map e.toEquiv.toEmbedding) := by rfl

/-- `Finpartition.mapGridIso` preserves `Finpartition.IsTTetrominoTiling`. -/
@[simp, grind =]
lemma isTTetrominoTiling_mapGridIso_iff (e : gridGraphZ2 ≃g gridGraphZ2) {R : Finset (ℤ × ℤ)}
    {P : Finpartition R} :
    (P.mapGridIso e).IsTTetrominoTiling ↔ P.IsTTetrominoTiling := by
  simp only [isTTetrominoTiling_iff, parts_mapGridIso, Finset.mem_image]
  constructor
  · intro h T hT
    exact (isTTetromino_map_iff e T).mp (h _ ⟨T, hT, rfl⟩)
  · rintro h _ ⟨T, hT, rfl⟩
    exact (isTTetromino_map_iff e T).mpr (h T hT)

/-- `Finpartition.mapGridIso` preserves `Finpartition.IsTTetrominoMonominoTiling`. -/
@[simp, grind =]
lemma isTTetrominoMonominoTiling_mapGridIso_iff (e : gridGraphZ2 ≃g gridGraphZ2)
    {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    (P.mapGridIso e).IsTTetrominoMonominoTiling ↔ P.IsTTetrominoMonominoTiling := by
  simp only [isTTetrominoMonominoTiling_iff, parts_mapGridIso, Finset.mem_image]
  constructor
  · intro h A hA
    simpa only [isTTetromino_map_iff, isNOmino_map_iff] using h _ ⟨A, hA, rfl⟩
  · rintro h _ ⟨A, hA, rfl⟩
    simpa only [isTTetromino_map_iff, isNOmino_map_iff] using h A hA

/-- `Finpartition.mapGridIso` preserves the T-tetromino count. -/
@[simp, grind =]
lemma tTetrominoCount_mapGridIso (e : gridGraphZ2 ≃g gridGraphZ2) {R : Finset (ℤ × ℤ)}
    (P : Finpartition R) :
    (P.mapGridIso e).tTetrominoCount = P.tTetrominoCount := by
  simp only [tTetrominoCount_def]
  symm
  refine Finset.card_bij (fun A _ ↦ A.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAP, hAT⟩ := mem_tTetrominoParts.mp hA
    exact mem_tTetrominoParts.mpr
      ⟨by rw [parts_mapGridIso]; exact Finset.mem_image_of_mem _ hAP,
        (isTTetromino_map_iff e A).mpr hAT⟩
  · intro A₁ _ A₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro B hB
    obtain ⟨hBP, hBT⟩ := mem_tTetrominoParts.mp hB
    rw [parts_mapGridIso] at hBP
    rcases Finset.mem_image.mp hBP with ⟨A, hAP, rfl⟩
    exact ⟨A, mem_tTetrominoParts.mpr ⟨hAP, (isTTetromino_map_iff e A).mp hBT⟩, rfl⟩

/-- `Finpartition.mapGridIso` preserves the monomino count. -/
@[simp, grind =]
lemma monominoPartCount_mapGridIso (e : gridGraphZ2 ≃g gridGraphZ2) {R : Finset (ℤ × ℤ)}
    (P : Finpartition R) :
    (P.mapGridIso e).monominoPartCount = P.monominoPartCount := by
  simp only [monominoPartCount_def]
  symm
  refine Finset.card_bij (fun A _ ↦ A.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAP, hAM⟩ := mem_monominoParts.mp hA
    exact mem_monominoParts.mpr
      ⟨by rw [parts_mapGridIso]; exact Finset.mem_image_of_mem _ hAP,
        (isNOmino_map_iff e 1 A).mpr hAM⟩
  · intro A₁ _ A₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro B hB
    obtain ⟨hBP, hBM⟩ := mem_monominoParts.mp hB
    rw [parts_mapGridIso] at hBP
    rcases Finset.mem_image.mp hBP with ⟨A, hAP, rfl⟩
    exact ⟨A, mem_monominoParts.mpr ⟨hAP, (isNOmino_map_iff e 1 A).mp hBM⟩, rfl⟩

/-- Disjoint union of two `Finpartition`s of disjoint lattice regions `R₁` and `R₂`. -/
def disjUnion {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    (P₁ : Finpartition R₁) (P₂ : Finpartition R₂) : Finpartition (R₁ ∪ R₂) where
  parts := P₁.parts ∪ P₂.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    change Disjoint A B
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with hA₁ | hA₂ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hB) with hB₁ | hB₂
    · exact P₁.supIndep.pairwiseDisjoint hA₁ hB₁ hAB
    · exact hdisj.mono (P₁.subset hA₁) (P₂.subset hB₂)
    · exact (hdisj.mono (P₁.subset hB₁) (P₂.subset hA₂)).symm
    · exact P₂.supIndep.pairwiseDisjoint hA₂ hB₂ hAB
  sup_parts := by
    rw [Finset.sup_union, P₁.sup_parts, P₂.sup_parts]
  bot_notMem := by
    rw [Finset.mem_union, not_or]
    exact ⟨P₁.bot_notMem, P₂.bot_notMem⟩

/-- The parts of `Finpartition.disjUnion hdisj P₁ P₂` are `P₁.parts ∪ P₂.parts`. -/
@[simp, grind =]
lemma parts_disjUnion {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    (P₁ : Finpartition R₁) (P₂ : Finpartition R₂) :
    (P₁.disjUnion hdisj P₂).parts = P₁.parts ∪ P₂.parts := by rfl

/-- `Finpartition.disjUnion` is a pure T-tetromino tiling iff both factors are. -/
@[simp, grind =]
lemma isTTetrominoTiling_disjUnion_iff {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    {P₁ : Finpartition R₁} {P₂ : Finpartition R₂} :
    (P₁.disjUnion hdisj P₂).IsTTetrominoTiling ↔
      P₁.IsTTetrominoTiling ∧ P₂.IsTTetrominoTiling := by
  simp only [isTTetrominoTiling_iff, parts_disjUnion, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun A hA ↦ h A (Or.inr hA)⟩,
    fun ⟨h1, h2⟩ A hA ↦ hA.elim (h1 A) (h2 A)⟩

/-- `Finpartition.disjUnion` is a mixed T-tetromino and monomino tiling iff both factors are. -/
@[simp, grind =]
lemma isTTetrominoMonominoTiling_disjUnion_iff {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    {P₁ : Finpartition R₁} {P₂ : Finpartition R₂} :
    (P₁.disjUnion hdisj P₂).IsTTetrominoMonominoTiling ↔
      P₁.IsTTetrominoMonominoTiling ∧ P₂.IsTTetrominoMonominoTiling := by
  simp only [isTTetrominoMonominoTiling_iff, parts_disjUnion, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun A hA ↦ h A (Or.inr hA)⟩,
    fun ⟨h1, h2⟩ A hA ↦ hA.elim (h1 A) (h2 A)⟩

/-- The parts of `Finpartition`s on disjoint regions are themselves disjoint. -/
lemma disjoint_parts_of_disjoint {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    (P₁ : Finpartition R₁) (P₂ : Finpartition R₂) : Disjoint P₁.parts P₂.parts := by
  rw [Finset.disjoint_left]
  intro A hA1 hA2
  obtain ⟨p, hp⟩ := P₁.nonempty_of_mem_parts hA1
  exact Finset.disjoint_left.mp hdisj (P₁.subset hA1 hp) (P₂.subset hA2 hp)

/-- T-tetromino count is additive under `Finpartition.disjUnion`. -/
@[simp, grind =]
lemma tTetrominoCount_disjUnion {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    (P₁ : Finpartition R₁) (P₂ : Finpartition R₂) :
    (P₁.disjUnion hdisj P₂).tTetrominoCount = P₁.tTetrominoCount + P₂.tTetrominoCount := by
  classical
  have hd : Disjoint P₁.tTetrominoParts P₂.tTetrominoParts :=
    (disjoint_parts_of_disjoint hdisj P₁ P₂).mono
      (fun _ h ↦ (mem_tTetrominoParts.mp h).1) (fun _ h ↦ (mem_tTetrominoParts.mp h).1)
  have hu : (P₁.disjUnion hdisj P₂).tTetrominoParts = P₁.tTetrominoParts ∪ P₂.tTetrominoParts := by
    ext A; simp only [mem_tTetrominoParts, parts_disjUnion, Finset.mem_union]; tauto
  rw [tTetrominoCount_def, tTetrominoCount_def, tTetrominoCount_def, hu]
  exact Finset.card_union_of_disjoint hd

/-- Monomino count is additive under `Finpartition.disjUnion`. -/
@[simp, grind =]
lemma monominoPartCount_disjUnion {R₁ R₂ : Finset (ℤ × ℤ)} (hdisj : Disjoint R₁ R₂)
    (P₁ : Finpartition R₁) (P₂ : Finpartition R₂) :
    (P₁.disjUnion hdisj P₂).monominoPartCount = P₁.monominoPartCount + P₂.monominoPartCount := by
  classical
  have hd : Disjoint P₁.monominoParts P₂.monominoParts :=
    (disjoint_parts_of_disjoint hdisj P₁ P₂).mono
      (fun _ h ↦ (mem_monominoParts.mp h).1) (fun _ h ↦ (mem_monominoParts.mp h).1)
  have hu : (P₁.disjUnion hdisj P₂).monominoParts = P₁.monominoParts ∪ P₂.monominoParts := by
    ext A; simp only [mem_monominoParts, parts_disjUnion, Finset.mem_union]; tauto
  rw [monominoPartCount_def, monominoPartCount_def, monominoPartCount_def, hu]
  exact Finset.card_union_of_disjoint hd

end TTetrominoTilings

section StripAndSmallBoards

/-- No `1 × H` board contains a T-tetromino, so any mixed tiling uses zero T-tetrominoes. -/
lemma tTetrominoCount_eq_zero_rectBoard_one_left (H : ℕ) (P : Finpartition (rectBoard 1 H)) :
    P.tTetrominoCount = 0 := by
  rw [tTetrominoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  obtain ⟨hTP, hTT⟩ := mem_tTetrominoParts.mp hT
  have h2 := (hTT.two_le_of_subset_rectBoard (P.subset hTP)).1
  omega

/-- No `W × 1` board contains a T-tetromino, so any mixed tiling uses zero T-tetrominoes. -/
lemma tTetrominoCount_eq_zero_rectBoard_one_right (W : ℕ) (P : Finpartition (rectBoard W 1)) :
    P.tTetrominoCount = 0 := by
  rw [tTetrominoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  obtain ⟨hTP, hTT⟩ := mem_tTetrominoParts.mp hT
  have h2 := (hTT.two_le_of_subset_rectBoard (P.subset hTP)).2
  omega

/-- Any mixed T-tetromino and monomino tiling of a `1 × H` board uses `H` monominos. -/
lemma monominoPartCount_eq_of_rectBoard_one_left {H : ℕ} {P : Finpartition (rectBoard 1 H)}
    (hP : P.IsTTetrominoMonominoTiling) : P.monominoPartCount = H := by
  have h4 := hP.four_mul_tTetrominoCount_add_monominoPartCount
  rw [tTetrominoCount_eq_zero_rectBoard_one_left H P, mul_zero, zero_add, card_rectBoard,
    one_mul] at h4
  exact h4

/-- Any mixed T-tetromino and monomino tiling of a `W × 1` board uses `W` monominos. -/
lemma monominoPartCount_eq_of_rectBoard_one_right {W : ℕ} {P : Finpartition (rectBoard W 1)}
    (hP : P.IsTTetrominoMonominoTiling) : P.monominoPartCount = W := by
  have h4 := hP.four_mul_tTetrominoCount_add_monominoPartCount
  rw [tTetrominoCount_eq_zero_rectBoard_one_right W P, mul_zero, zero_add, card_rectBoard,
    mul_one] at h4
  exact h4

/-- Unconditional $3 \times 3$ bound: every T-tetromino inside `rectBoard 3 3` covers $(1, 1)$, so
at most one T-tetromino can fit and at least $5$ monominos are required. -/
theorem five_le_monominoPartCount_rectBoard_three {P : Finpartition (rectBoard 3 3)}
    (hP : P.IsTTetrominoMonominoTiling) : 5 ≤ P.monominoPartCount := by
  have hle : P.tTetrominoCount ≤ 1 := by
    rw [tTetrominoCount_def, Finset.card_le_one]
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨hT₁P, hT₁T⟩ := mem_tTetrominoParts.mp hT₁
    obtain ⟨hT₂P, hT₂T⟩ := mem_tTetrominoParts.mp hT₂
    exact P.eq_of_mem_parts hT₁P hT₂P
      (hT₁T.mem_one_one_of_subset_rectBoard_three (P.subset hT₁P))
      (hT₂T.mem_one_one_of_subset_rectBoard_three (P.subset hT₂P))
  have h4 := hP.four_mul_tTetrominoCount_add_monominoPartCount
  rw [card_rectBoard] at h4
  omega

/-- No $2 \times 2$ square can be tiled solely by T-tetrominoes (in fact, every mixed tiling uses
$4$ monominos). -/
theorem not_isTTetrominoTiling_rectBoard_two (P : Finpartition (rectBoard 2 2)) :
    ¬ P.IsTTetrominoTiling := by
  intro hP
  have h4 := hP.four_mul_tTetrominoCount
  rw [card_rectBoard] at h4
  have hT : P.tTetrominoCount = 1 := by omega
  obtain ⟨T, hTmem⟩ := Finset.card_pos.mp (by rw [← tTetrominoCount_def, hT]; omega)
  obtain ⟨hTP, hTT⟩ := mem_tTetrominoParts.mp hTmem
  rcases isTTetromino_iff_orientations.mp hTT with ⟨x, y, rfl | rfl | rfl | rfl⟩
  · have h0 := mem_rectBoard.mp (P.subset hTP (by simp : (x, y) ∈ tUp x y))
    have h2 := mem_rectBoard.mp (P.subset hTP (by simp : (x + 2, y) ∈ tUp x y))
    omega
  · have h0 := mem_rectBoard.mp (P.subset hTP (by simp : (x, y + 1) ∈ tDown x y))
    have h2 := mem_rectBoard.mp (P.subset hTP (by simp : (x + 2, y + 1) ∈ tDown x y))
    omega
  · have h0 := mem_rectBoard.mp (P.subset hTP (by simp : (x, y) ∈ tRight x y))
    have h2 := mem_rectBoard.mp (P.subset hTP (by simp : (x, y + 2) ∈ tRight x y))
    omega
  · have h0 := mem_rectBoard.mp (P.subset hTP (by simp : (x + 1, y) ∈ tLeft x y))
    have h2 := mem_rectBoard.mp (P.subset hTP (by simp : (x + 1, y + 2) ∈ tLeft x y))
    omega

/-- Construct a `Finpartition` from a `Finset` of pairwise disjoint nonempty lattice subsets whose
union equals `R`. -/
def ofPairwiseDisjointParts {R : Finset (ℤ × ℤ)} (parts : Finset (Finset (ℤ × ℤ)))
    (hdisj : (parts : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id)
    (hne : ∀ p ∈ parts, p.Nonempty) (hunion : parts.biUnion id = R) : Finpartition R where
  parts := parts
  supIndep := hdisj.supIndep
  sup_parts := (Finset.sup_eq_biUnion parts id).trans hunion
  bot_notMem h := (hne ∅ h).ne_empty rfl

/-- Parts of `Finpartition.ofPairwiseDisjointParts` equal the input `Finset`. -/
@[simp, grind =]
lemma parts_ofPairwiseDisjointParts {R : Finset (ℤ × ℤ)} (parts : Finset (Finset (ℤ × ℤ)))
    (hdisj : (parts : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id)
    (hne : ∀ p ∈ parts, p.Nonempty) (hunion : parts.biUnion id = R) :
    (ofPairwiseDisjointParts parts hdisj hne hunion).parts = parts := by rfl

/-- Checkerboard parity obstruction: any pure T-tetromino tiling of a region with zero signed
checkerboard sum uses an even number of T-tetrominoes. -/
theorem IsTTetrominoTiling.even_tTetrominoCount_of_sum_checkerboardWeight_eq_zero
    {R : Finset (ℤ × ℤ)} {P : Finpartition R} (hP : P.IsTTetrominoTiling)
    (hsum : ∑ p ∈ R, checkerboardWeight p = 0) : Even P.tTetrominoCount := by
  have hbi : P.parts.biUnion id = R := P.biUnion_parts
  have hpart_sum : ∑ T ∈ P.parts, ∑ p ∈ T, checkerboardWeight p = 0 := by
    simpa [id_eq] using
      (Finset.sum_biUnion (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep)).symm.trans
        (by rw [hbi, hsum])
  have hmod : ∀ T ∈ P.parts, ∃ k : ℤ, ∑ p ∈ T, checkerboardWeight p = 4 * k + 2 := by
    intro T hT
    rcases (hP T hT).sum_checkerboardWeight_eq with h2 | h2
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  choose k hk using hmod
  have hk_sum : ∑ T ∈ P.parts, ∑ p ∈ T, checkerboardWeight p =
      ∑ T ∈ P.parts.attach, (4 * k T.1 T.2 + 2) := by
    rw [← Finset.sum_attach P.parts fun T ↦ ∑ p ∈ T, checkerboardWeight p]
    exact Finset.sum_congr rfl fun T _ ↦ hk T.1 T.2
  rw [hk_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    ← Finset.mul_sum] at hpart_sum
  have hT_card : P.tTetrominoCount = P.parts.card := by
    rw [tTetrominoCount_def]
    congr 1
    ext T
    exact ⟨fun h ↦ (mem_tTetrominoParts.mp h).1, fun h ↦ mem_tTetrominoParts.mpr ⟨h, hP T h⟩⟩
  rw [hT_card]
  have heven : 2 ∣ P.parts.card := by
    have hz : ((P.parts.card : ℤ)) = -2 * (∑ T ∈ P.parts.attach, k T.1 T.2) := by omega
    refine ⟨(-∑ T ∈ P.parts.attach, k T.1 T.2).toNat, ?_⟩
    omega
  exact even_iff_two_dvd.mpr heven

/-- Checkerboard parity obstruction on `(2k) × (2H)` boards: when both `k` and `H` are odd, no
pure T-tetromino tiling of `rectBoard (2 * k) (2 * H)` exists. -/
theorem not_isTTetrominoTiling_rectBoard_two_mul_odd {k H : ℕ} (hk : Odd k) (hH : Odd H)
    (P : Finpartition (rectBoard (2 * k) (2 * H))) : ¬ P.IsTTetrominoTiling := by
  intro hP
  have heven := hP.even_tTetrominoCount_of_sum_checkerboardWeight_eq_zero
    (sum_checkerboardWeight_rectBoard_even_left k (2 * H))
  have h4 := hP.four_mul_tTetrominoCount
  rw [card_rectBoard] at h4
  have hcount : P.tTetrominoCount = k * H := by nlinarith
  have hodd : Odd (k * H) := hk.mul hH
  rw [hcount] at heven
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- Non-degenerate positive witness: the $4 \times 4$ square board admits a pure T-tetromino
tiling using four T-tetrominoes. -/
theorem exists_isTTetrominoTiling_rectBoard_four :
    ∃ P : Finpartition (rectBoard 4 4), P.IsTTetrominoTiling := by
  let parts : Finset (Finset (ℤ × ℤ)) := {tUp 0 0, tLeft 2 0, tDown 1 2, tRight 0 1}
  have hdisj : (parts : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
    intro a ha b hb hab
    change Disjoint a b
    have hcheck : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q := by decide
    exact hcheck a ha b hb hab
  have hne : ∀ p ∈ parts, p.Nonempty := by decide
  have hunion : parts.biUnion id = rectBoard 4 4 := by decide
  refine ⟨ofPairwiseDisjointParts parts hdisj hne hunion, fun T hT ↦ ?_⟩
  rw [parts_ofPairwiseDisjointParts] at hT
  simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> simp

end StripAndSmallBoards

end Finpartition

namespace Combinatorics.Grid

section ZhanHypothesis

/-- Unrefereed manuscript hypothesis (Shuxin Zhan, "Tiling a deficient rectangle with
T-tetrominos", 2012, Theorem 2): no nontrivial $W \times H$ integer rectangle ($W \cdot H > 1$)
admits a mixed T-tetromino and monomino tiling with exactly one monomino. -/
def ZhanDeficientRectHypothesis : Prop :=
  ∀ W H : ℕ, 1 < W * H →
    ∀ P : Finpartition (rectBoard W H), P.IsTTetrominoMonominoTiling → P.monominoPartCount ≠ 1

/-- Definitional unfolding of `Combinatorics.Grid.ZhanDeficientRectHypothesis`. -/
lemma zhanDeficientRectHypothesis_def :
    ZhanDeficientRectHypothesis =
      (∀ W H : ℕ, 1 < W * H →
        ∀ P : Finpartition (rectBoard W H), P.IsTTetrominoMonominoTiling →
          P.monominoPartCount ≠ 1) := by rfl

/-- Logical characterization of `Combinatorics.Grid.ZhanDeficientRectHypothesis`. -/
@[simp, grind =]
lemma zhanDeficientRectHypothesis_iff :
    ZhanDeficientRectHypothesis ↔
      ∀ W H : ℕ, 1 < W * H →
        ∀ P : Finpartition (rectBoard W H), P.IsTTetrominoMonominoTiling →
          P.monominoPartCount ≠ 1 := by rfl

/-- `Combinatorics.Grid.ZhanDeficientRectHypothesis` is equivalent to restricting to dimensions
$W \ge 2$ and $H \ge 2$, since width-$1$ and height-$1$ strips admit no T-tetrominoes. -/
theorem zhanDeficientRectHypothesis_iff_two_le :
    ZhanDeficientRectHypothesis ↔
      ∀ W H : ℕ, 2 ≤ W → 2 ≤ H →
        ∀ P : Finpartition (rectBoard W H), P.IsTTetrominoMonominoTiling →
          P.monominoPartCount ≠ 1 := by
  constructor
  · intro h W H hW hH P hP
    exact h W H (by nlinarith) P hP
  · intro h W H hWH P hP
    have hWpos : 0 < W := Nat.pos_of_ne_zero fun hw ↦ by simp [hw] at hWH
    have hHpos : 0 < H := Nat.pos_of_ne_zero fun hh ↦ by simp [hh] at hWH
    by_cases hW2 : 2 ≤ W
    · by_cases hH2 : 2 ≤ H
      · exact h W H hW2 hH2 P hP
      · have hH1 : H = 1 := by omega
        subst hH1
        rw [Finpartition.monominoPartCount_eq_of_rectBoard_one_right hP]
        nlinarith
    · have hW1 : W = 1 := by omega
      subst hW1
      rw [Finpartition.monominoPartCount_eq_of_rectBoard_one_left hP]
      nlinarith

/-- Sharpness witness for the $W \cdot H > 1$ guard in
`Combinatorics.Grid.ZhanDeficientRectHypothesis`: the $1 \times 1$ square admits a tiling with
zero T-tetrominoes and $1$ monomino. -/
theorem monominoPartCount_bot_rectBoard_one_one :
    (⊥ : Finpartition (rectBoard 1 1)).IsTTetrominoMonominoTiling ∧
      (⊥ : Finpartition (rectBoard 1 1)).monominoPartCount = 1 :=
  ⟨Finpartition.isTTetrominoMonominoTiling_bot _, by simp⟩

end ZhanHypothesis

end Combinatorics.Grid
