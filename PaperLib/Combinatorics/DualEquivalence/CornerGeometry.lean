/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.Graph
public import TauCeti.Combinatorics.Young.Addable

/-!
# Corner Geometry and Local Embeddings for Dual Equivalence Graphs

Young diagram outer-corner / addable-corner interleaving, monotone outer-corner sign
characterization, standard Young tableau cell-position helpers, local dual equivalence graph
lemmas (Axiom 4(a) double-edge forcing and Axiom 4(b) 3-color sign-flip equivalence), and local
tableau embeddings on degree-restricted components.

## Main declarations

- **Young diagram corner geometry**: `DualEquivalence.exists_corner_between_addables`,
  `DualEquivalence.exists_unique_addable_of_monotone_corner_sign`,
  `DualEquivalence.exists_corner_strictly_between_corners`.
- **Tableau cell-position and extension helpers**: `DualEquivalence.sytBetween`,
  `DualEquivalence.sytEquivOfEq`, `DualEquivalence.cellOf`.
- **Local dual equivalence graph lemmas**: `DualEquivalence.restrictComponent_connected`,
  `DualEquivalence.double_edge_of_flip_pred`, `DualEquivalence.double_edge_of_flip_succ`,
  `DualEquivalence.threeColor_flip_iff`.
- **Local component embeddings**: `DualEquivalence.LocalEmbed`,
  `DualEquivalence.localEmbedOfComponent`.
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

/-! ### Young diagram outer-corner and addable-corner geometry -/

section CornerGeometry

/-- Between any row `r₁` and an addable cell `b₂` of a Young diagram `ν` with `r₁ < b₂.1`,
there exists an outer corner `c` of `ν` with `r₁ ≤ c.1 < b₂.1`. -/
theorem exists_corner_between_addables {ν : YoungDiagram} {r₁ : ℕ} {b₂ : ℕ × ℕ}
    (hb₂ : YoungDiagram.IsAddable ν b₂) (hrow : r₁ < b₂.1) :
    ∃ c : ℕ × ℕ, YoungDiagram.IsCorner ν c ∧ r₁ ≤ c.1 ∧ c.1 < b₂.1 := by
  have hb₂_row := (YoungDiagram.isAddable_iff_rowLen (μ := ν)).mp hb₂
  have hlt_r₁ : ν.rowLen b₂.1 < ν.rowLen r₁ := by
    have hprev : ν.rowLen b₂.1 < ν.rowLen (b₂.1 - 1) := by
      have := hb₂_row.2 (b₂.1 - 1) (by omega); omega
    exact hprev.trans_le (ν.rowLen_anti r₁ (b₂.1 - 1) (by omega))
  let R : Finset ℕ :=
    (Finset.range b₂.1).filter fun r ↦ r₁ ≤ r ∧ ν.rowLen b₂.1 < ν.rowLen r
  have hR : R.Nonempty :=
    ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrow, le_rfl, hlt_r₁⟩⟩
  obtain ⟨r, hrR, hrmax⟩ := R.exists_max_image id hR
  obtain ⟨hr_lt, hbr, hrl⟩ := Finset.mem_filter.mp hrR
  rw [Finset.mem_range] at hr_lt
  refine ⟨(r, ν.rowLen r - 1), (YoungDiagram.isCorner_def ν _).mpr ⟨?_, ?_, ?_⟩,
    hbr, hr_lt⟩
  · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  · intro hmem; have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; dsimp only at this; omega
  · intro hmem; have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem; dsimp only at hlt
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hsucc | hsucc
    · have := hrmax (r + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc, by omega, by omega⟩)
      dsimp at this; omega
    · rw [show r + 1 = b₂.1 by omega] at hlt; omega

/-- **Monotone outer-corner sign characterization**: on a Young diagram `μ`, a monotone sign
function `ε` on the outer corners of `μ` (`c₁.1 < c₂.1 → ε c₁ = -1 → ε c₂ = -1`) is
determined by a unique addable cell `b` of `μ` via `ε c = 1 ↔ c.1 < b.1`. -/
theorem exists_unique_addable_of_monotone_corner_sign {μ : YoungDiagram}
    (ε : {c : ℕ × ℕ // YoungDiagram.IsCorner μ c} → ℤˣ)
    (hmono : ∀ c₁ c₂, c₁.1.1 < c₂.1.1 → ε c₁ = -1 → ε c₂ = -1) :
    ∃! b : ℕ × ℕ, YoungDiagram.IsAddable μ b ∧
      ∀ c (hc : YoungDiagram.IsCorner μ c), ε ⟨c, hc⟩ = 1 ↔ c.1 < b.1 := by
  classical
  have huniq : ∀ {b₁ b₂ : ℕ × ℕ},
      YoungDiagram.IsAddable μ b₁ → YoungDiagram.IsAddable μ b₂ →
      (∀ c (hc : YoungDiagram.IsCorner μ c), ε ⟨c, hc⟩ = 1 ↔ c.1 < b₁.1) →
      (∀ c (hc : YoungDiagram.IsCorner μ c), ε ⟨c, hc⟩ = 1 ↔ c.1 < b₂.1) →
      b₁ = b₂ := by
    intro b₁ b₂ hb₁ hb₂ h₁ h₂
    rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
    · obtain ⟨c, hc, _, hlt'⟩ := exists_corner_between_addables hb₂ hlt
      have := (h₁ c hc).mp ((h₂ c hc).mpr hlt'); omega
    · exact hb₁.eq_of_fst_eq hb₂ heq
    · obtain ⟨c, hc, _, hlt'⟩ := exists_corner_between_addables hb₁ hgt
      have := (h₂ c hc).mp ((h₁ c hc).mpr hlt'); omega
  let P : Finset (ℕ × ℕ) :=
    (YoungDiagram.corners μ).filter
      fun c ↦ ∃ hc : YoungDiagram.IsCorner μ c, ε ⟨c, hc⟩ = 1
  by_cases hP : P.Nonempty
  · obtain ⟨c₀, hc₀P, hc₀max⟩ := P.exists_max_image Prod.fst hP
    obtain ⟨_, hc₀, hε₀⟩ := Finset.mem_filter.mp hc₀P
    let b : ℕ × ℕ := (c₀.1 + 1, μ.rowLen (c₀.1 + 1))
    have hb : YoungDiagram.IsAddable μ b := by
      rw [YoungDiagram.isAddable_iff_rowLen]
      refine ⟨rfl, fun i' hi' ↦ ?_⟩
      obtain rfl : i' = c₀.1 := by omega
      have hr0 : μ.rowLen c₀.1 = c₀.2 + 1 := hc₀.rowLen_eq_snd_add_one
      have hnot : ¬ c₀.2 < μ.rowLen (c₀.1 + 1) :=
        fun h ↦ hc₀.below_notMem (YoungDiagram.mem_iff_lt_rowLen.mpr h)
      omega
    have hiff : ∀ c (hc : YoungDiagram.IsCorner μ c), ε ⟨c, hc⟩ = 1 ↔ c.1 < b.1 := by
      intro c hc; refine ⟨fun h1 ↦ ?_, fun hlt ↦ ?_⟩
      · have := hc₀max c (Finset.mem_filter.mpr ⟨YoungDiagram.mem_corners.mpr hc, hc, h1⟩)
        dsimp [b]; omega
      · dsimp [b] at hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · rcases Int.units_eq_one_or (ε ⟨c, hc⟩) with h1 | hm1
          · exact h1
          · exact absurd (hmono ⟨c, hc⟩ ⟨c₀, hc₀⟩ hlt' hm1) (by rw [hε₀]; decide)
        · exact hc.eq_of_fst_eq hc₀ heq ▸ hε₀
    exact ⟨b, ⟨hb, hiff⟩, fun b' ⟨hb', hiff'⟩ ↦ huniq hb' hb hiff' hiff⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    let b : ℕ × ℕ := (0, μ.rowLen 0)
    have hb : YoungDiagram.IsAddable μ b := by
      rw [YoungDiagram.isAddable_iff_rowLen]; exact ⟨rfl, fun _ hi' ↦ by omega⟩
    have hiff : ∀ c (hc : YoungDiagram.IsCorner μ c), ε ⟨c, hc⟩ = 1 ↔ c.1 < b.1 := by
      intro c hc; refine ⟨fun h1 ↦ ?_, fun hlt ↦ by dsimp [b] at hlt; omega⟩
      have hcP : c ∈ P := Finset.mem_filter.mpr ⟨YoungDiagram.mem_corners.mpr hc, hc, h1⟩
      rw [hP] at hcP; exact absurd hcP (Finset.notMem_empty _)
    exact ⟨b, ⟨hb, hiff⟩, fun b' ⟨hb', hiff'⟩ ↦ huniq hb' hb hiff' hiff⟩

/-- For two distinct outer corners `c₁, c₂` of `μ` with `c₁.1 < c₂.1`, `c₂` stays a corner
of `erase μ c₁`, and there exists an outer corner `c₃` of `erase (erase μ c₁) c₂` with
`c₁.1 ≤ c₃.1 < c₂.1`, `c₂.2 ≤ c₃.2`, and
`sytReadingPos μ c₂ < sytReadingPos μ c₃ < sytReadingPos μ c₁`. -/
theorem exists_corner_strictly_between_corners {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : YoungDiagram.IsCorner μ c₁) (hc₂ : YoungDiagram.IsCorner μ c₂)
    (hrow : c₁.1 < c₂.1) :
    YoungDiagram.IsCorner (YoungDiagram.erase μ c₁) c₂ ∧
      ∃ c₃ : ℕ × ℕ,
        YoungDiagram.IsCorner (YoungDiagram.erase (YoungDiagram.erase μ c₁) c₂) c₃ ∧
        c₁.1 ≤ c₃.1 ∧ c₃.1 < c₂.1 ∧ c₂.2 ≤ c₃.2 ∧
        sytReadingPos μ c₂ < sytReadingPos μ c₃ ∧
        sytReadingPos μ c₃ < sytReadingPos μ c₁ := by
  have hne : c₁ ≠ c₂ := fun h ↦ by have := congrArg Prod.fst h; omega
  have hcol : c₂.2 < c₁.2 := by
    by_contra hle; exact hne (hc₁.eq_of_le hc₂.mem ⟨hrow.le, Nat.le_of_not_lt hle⟩).symm
  have hc₂_er : YoungDiagram.IsCorner (YoungDiagram.erase μ c₁) c₂ :=
    (YoungDiagram.isCorner_def _ _).mpr ⟨hc₁.mem_erase_iff.mpr ⟨hc₂.mem, hne.symm⟩,
      fun h ↦ hc₂.right_notMem (YoungDiagram.mem_of_mem_erase h),
      fun h ↦ hc₂.below_notMem (YoungDiagram.mem_of_mem_erase h)⟩
  let μ' := YoungDiagram.erase (YoungDiagram.erase μ c₁) c₂
  let S := μ'.cells.filter fun x ↦ c₁.1 ≤ x.1 ∧ x.1 < c₂.1 ∧ c₂.2 ≤ x.2
  have hS : S.Nonempty := ⟨(c₁.1, c₂.2), Finset.mem_filter.mpr
    ⟨hc₂_er.mem_erase_iff.mpr ⟨hc₁.mem_erase_iff.mpr
        ⟨μ.up_left_mem le_rfl hcol.le hc₁.mem,
          fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega⟩,
        fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩,
      le_rfl, hrow, le_rfl⟩⟩
  obtain ⟨c₃, hc₃S, hc₃max⟩ := S.exists_max_image (fun x ↦ x.1 + x.2) hS
  obtain ⟨hc₃_mem, hc₃_r1, hc₃_r2, hc₃_c2⟩ := Finset.mem_filter.mp hc₃S
  have hc₃_cor : YoungDiagram.IsCorner μ' c₃ := by
    rw [YoungDiagram.isCorner_def]; refine ⟨hc₃_mem, fun hr ↦ ?_, fun hd ↦ ?_⟩
    · have := hc₃max _ (Finset.mem_filter.mpr ⟨hr, hc₃_r1, hc₃_r2, by omega⟩)
      dsimp at this; omega
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hc₃_r2) with hlt | heq
      · have := hc₃max _ (Finset.mem_filter.mpr ⟨hd, by omega, hlt, hc₃_c2⟩)
        dsimp at this; omega
      · exact (hc₂_er.mem_erase_iff.mp hd).2 (hc₂.eq_of_le
          (YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hd))
          ⟨by omega, hc₃_c2⟩)
  have hc₃_mem_μ : c₃ ∈ μ :=
    YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hc₃_mem)
  have hc₃_lt1 : c₁.1 < c₃.1 ∨ (c₃.1 = c₁.1 ∧ c₃.2 < c₁.2) := by
    rcases Nat.lt_or_eq_of_le hc₃_r1 with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq.symm, ?_⟩; by_contra hge
      exact (hc₁.mem_erase_iff.mp (YoungDiagram.mem_of_mem_erase hc₃_mem)).2
        (hc₁.eq_of_le hc₃_mem_μ ⟨heq.le, Nat.le_of_not_lt hge⟩)
  exact ⟨hc₂_er, c₃, hc₃_cor, hc₃_r1, hc₃_r2, hc₃_c2,
    (sytReadingPos_lt_iff hc₂.mem hc₃_mem_μ).mpr (Or.inl hc₃_r2),
    (sytReadingPos_lt_iff hc₃_mem_μ hc₁.mem).mpr hc₃_lt1⟩

end CornerGeometry

/-! ### Standard Young tableau cell-position and extension helpers -/

section SYTHelpers

/-- Strict betweenness of `b` between `a` and `c` in either order. -/
abbrev sytBetween (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- Transport a standard Young tableau across an equality of Young diagrams. -/
def sytEquivOfEq {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) :
    StandardYoungTableau μ₁ ≃ StandardYoungTableau μ₂ :=
  Equiv.cast (congrArg StandardYoungTableau h)

@[simp] theorem sytEquivOfEq_rfl {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    sytEquivOfEq rfl T = T := by rfl

theorem sytEquivOfEq_trans {μ₁ μ₂ μ₃ : YoungDiagram} (h₁ : μ₁ = μ₂)
    (h₂ : μ₂ = μ₃) (T : StandardYoungTableau μ₁) :
    sytEquivOfEq h₂ (sytEquivOfEq h₁ T) = sytEquivOfEq (h₁.trans h₂) T := by
  subst h₁ h₂; rfl

theorem sytEquivOfEq_maxCell {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    (h₁ : 0 < μ₁.card) (T : StandardYoungTableau μ₁) :
    (sytEquivOfEq h T).maxCell (h ▸ h₁) = T.maxCell h₁ := by
  subst h; rfl

@[simp] theorem sytEquivOfEq_sytDes {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    (T : StandardYoungTableau μ₁) : sytDes (sytEquivOfEq h T) = sytDes T := by subst h; rfl

theorem sytEquivOfEq_sytDualEquiv {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < μ₁.card) (T : StandardYoungTableau μ₁) :
    sytDualEquiv k hk1 (h ▸ hk2) (sytEquivOfEq h T) =
      sytEquivOfEq h (sytDualEquiv k hk1 hk2 T) := by subst h; rfl

theorem sytReadingPos_lt_of_le {μ₁ μ₂ : YoungDiagram} (h : μ₁ ≤ μ₂) {x y : ℕ × ℕ}
    (hx : x ∈ μ₁) (hy : y ∈ μ₁) (hlt : sytReadingPos μ₁ x < sytReadingPos μ₁ y) :
    sytReadingPos μ₂ x < sytReadingPos μ₂ y :=
  (sytReadingPos_lt_iff (h hx) (h hy)).mpr ((sytReadingPos_lt_iff hx hy).mp hlt)

/-- The unique cell of `μ` carrying 0-indexed entry `k` in a standard Young tableau `T`. -/
noncomputable def cellOf {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : ℕ) (hk : k < μ.card) : ℕ × ℕ := (T.toTableau.symm ⟨k, hk⟩ : ℕ × ℕ)

theorem cellOf_congr {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {j k : ℕ} (h : j = k) (hj : j < μ.card) : cellOf T j hj = cellOf T k (h ▸ hj) := by
  subst h; rfl

private theorem cellOf_mem {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : ℕ) (hk : k < μ.card) : cellOf T k hk ∈ μ := (T.toTableau.symm ⟨k, hk⟩).2

private theorem apply_cellOf {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : ℕ) (hk : k < μ.card) : T ⟨cellOf T k hk, cellOf_mem T k hk⟩ = ⟨k, hk⟩ :=
  T.toTableau.apply_symm_apply ⟨k, hk⟩

private theorem cellOf_eq_iff {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {k : ℕ} (hk : k < μ.card) {c : ℕ × ℕ} (hc : c ∈ μ) :
    cellOf T k hk = c ↔ (T ⟨c, hc⟩).1 = k := by
  refine ⟨fun h ↦ by subst h; exact congrArg Fin.val (apply_cellOf T k hk), fun h ↦ ?_⟩
  exact congrArg Subtype.val ((Equiv.symm_apply_apply T.toTableau ⟨c, hc⟩).symm.trans
    (congrArg T.toTableau.symm (Fin.ext h))).symm

private theorem cellOf_maxCell {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hμ : 0 < μ.card) : cellOf T (μ.card - 1) (by omega) = T.maxCell hμ :=
  (cellOf_eq_iff T (by omega) (T.maxCell_mem hμ)).mpr (by have := T.apply_maxCell hμ; omega)

theorem cellOf_sytEquivOfEq {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    (T : StandardYoungTableau μ₁) (k : ℕ) (hk : k < μ₁.card) :
    cellOf (sytEquivOfEq h T) k (h ▸ hk) = cellOf T k hk := by subst h; rfl

theorem syt_eq_of_cellOf_eq {μ : YoungDiagram} {T S : StandardYoungTableau μ}
    (h : ∀ k (hk : k < μ.card), cellOf T k hk = cellOf S k hk) : T = S := by
  ext d; exact ((cellOf_eq_iff S (T d).2 d.2).mp ((h (T d).1 (T d).2).symm.trans
    ((cellOf_eq_iff T (T d).2 d.2).mpr rfl))).symm

private theorem mem_sytDes_iff_cellOf {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {k : ℕ} (hk : k + 1 < μ.card) :
    k ∈ sytDes T ↔ (cellOf T k (by omega)).1 < (cellOf T (k + 1) hk).1 := by
  rw [mem_sytDes_iff_of_lt T hk, YoungTableau.rowIndex_def, YoungTableau.rowIndex_def]; rfl

private theorem sytDualEquiv_apply {μ : YoungDiagram} (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 < μ.card) (T : StandardYoungTableau μ) (d : ↥μ.cells) :
    sytDualEquiv i hi1 hi2 T d =
      if sytBetween (sytReadingPos μ (cellOf T i (by omega)))
          (sytReadingPos μ (cellOf T (i - 1) (by omega)))
          (sytReadingPos μ (cellOf T (i + 1) hi2)) then
        Equiv.swap (⟨i, by omega⟩ : Fin μ.card) ⟨i + 1, hi2⟩ (T d)
      else if sytBetween (sytReadingPos μ (cellOf T (i - 1) (by omega)))
          (sytReadingPos μ (cellOf T (i + 1) hi2))
          (sytReadingPos μ (cellOf T i (by omega))) then
        Equiv.swap (⟨i - 1, by omega⟩ : Fin μ.card) ⟨i, by omega⟩ (T d)
      else T d := by
  have happly : ∀ U : StandardYoungTableau μ, U d = sytReadingWord U (sytReadingEquiv μ d) :=
    fun U ↦ by rw [sytReadingWord_def]; simp
  have hlt : ∀ {j k : ℕ} (hj : j < μ.card) (hk : k < μ.card),
      (sytReadingWord T).symm ⟨j, hj⟩ < (sytReadingWord T).symm ⟨k, hk⟩ ↔
        sytReadingPos μ (cellOf T j hj) < sytReadingPos μ (cellOf T k hk) := fun hj hk ↦ by
    rw [Fin.lt_def, sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
      YoungTableau.rowIndex_def, YoungTableau.colIndex_def,
      YoungTableau.rowIndex_def, YoungTableau.colIndex_def]; rfl
  rw [happly (sytDualEquiv i hi1 hi2 T), permDualEquiv_sytReadingWord, permDualEquiv_def]
  simp only [hlt]; split_ifs <;> simp only [Equiv.Perm.mul_apply, ← happly T]

theorem cellOf_sytDualEquiv_upper {μ : YoungDiagram} {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i + 1 < μ.card) (T : StandardYoungTableau μ)
    (hbet : sytBetween (sytReadingPos μ (cellOf T i (by omega)))
      (sytReadingPos μ (cellOf T (i - 1) (by omega)))
      (sytReadingPos μ (cellOf T (i + 1) hi2))) {k : ℕ} (hk : k < μ.card) :
    cellOf (sytDualEquiv i hi1 hi2 T) k hk =
      if k = i then cellOf T (i + 1) hi2 else if k = i + 1 then cellOf T i (by omega)
      else cellOf T k hk := by
  split_ifs with h1 h2
  · refine (cellOf_eq_iff _ _ (cellOf_mem T (i + 1) hi2)).mpr ?_
    rw [sytDualEquiv_apply, ite_eq_left hbet, apply_cellOf, Equiv.swap_apply_right, h1]
  · refine (cellOf_eq_iff _ _ (cellOf_mem T i (by omega))).mpr ?_
    rw [sytDualEquiv_apply, ite_eq_left hbet, apply_cellOf, Equiv.swap_apply_left, h2]
  · refine (cellOf_eq_iff _ _ (cellOf_mem T k hk)).mpr ?_
    rw [sytDualEquiv_apply, ite_eq_left hbet, apply_cellOf,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
        (fun h ↦ h2 (congrArg Fin.val h))]

theorem cellOf_sytDualEquiv_lower {μ : YoungDiagram} {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i + 1 < μ.card) (T : StandardYoungTableau μ)
    (hbet : sytBetween (sytReadingPos μ (cellOf T (i - 1) (by omega)))
      (sytReadingPos μ (cellOf T (i + 1) hi2))
      (sytReadingPos μ (cellOf T i (by omega)))) {k : ℕ} (hk : k < μ.card) :
    cellOf (sytDualEquiv i hi1 hi2 T) k hk =
      if k = i - 1 then cellOf T i (by omega) else if k = i then cellOf T (i - 1) (by omega)
      else cellOf T k hk := by
  have hnot : ¬ sytBetween (sytReadingPos μ (cellOf T i (by omega)))
      (sytReadingPos μ (cellOf T (i - 1) (by omega)))
      (sytReadingPos μ (cellOf T (i + 1) hi2)) := by simp only [sytBetween] at hbet ⊢; omega
  split_ifs with h1 h2
  · refine (cellOf_eq_iff _ _ (cellOf_mem T i (by omega))).mpr ?_
    rw [sytDualEquiv_apply, ite_eq_right hnot, ite_eq_left hbet, apply_cellOf,
      Equiv.swap_apply_right, h1]
  · refine (cellOf_eq_iff _ _ (cellOf_mem T (i - 1) (by omega))).mpr ?_
    rw [sytDualEquiv_apply, ite_eq_right hnot, ite_eq_left hbet, apply_cellOf,
      Equiv.swap_apply_left, h2]
  · refine (cellOf_eq_iff _ _ (cellOf_mem T k hk)).mpr ?_
    rw [sytDualEquiv_apply, ite_eq_right hnot, ite_eq_left hbet, apply_cellOf,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
        (fun h ↦ h2 (congrArg Fin.val h))]

theorem stdDualEquivGraph_sig_eq_one_iff {n : ℕ} (μ : Nat.Partition n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) (j : Fin (n - 1)) :
    (stdDualEquivGraph μ).sig T j = 1 ↔ j.1 ∈ sytDes T := by
  have hc : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  rw [← SignedColoredGraph.mem_sigDes_iff, stdDualEquivGraph_sigDes, Finset.mem_map]
  refine ⟨fun ⟨j', hj', hjeq⟩ ↦ ?_, fun h ↦ ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩⟩
  · have hjv : j'.1 = j.1 := by simpa using congrArg Fin.val hjeq
    have hj'lt : j'.1 + 1 < (YoungDiagram.ofPartition μ).card := by omega
    rw [mem_sytDescentSet_iff, ← mem_sytDes_iff_of_lt T hj'lt] at hj'; exact hjv ▸ hj'
  · rw [mem_sytDescentSet_iff, ← mem_sytDes_iff_of_lt T (by omega)]; exact h

theorem cellOf_extend_of_lt {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    {k : ℕ} (hk : k < (YoungDiagram.erase μ c).card) :
    cellOf (StandardYoungTableau.extend hc T) k (by have := hc.card_erase; omega) =
      cellOf T k hk := by
  have hcard := hc.card_erase; have hmem := cellOf_mem T k hk
  refine (cellOf_eq_iff _ (by omega) (YoungDiagram.mem_of_mem_erase hmem)).mpr ?_
  rw [StandardYoungTableau.extend_apply_val_of_ne hc T _ (hc.mem_erase_iff.mp hmem).2]
  exact congrArg Fin.val (apply_cellOf T k hk)

@[simp] theorem cellOf_extend_top {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c)) :
    cellOf (StandardYoungTableau.extend hc T) (μ.card - 1) (by have := hc.card_pos; omega) = c :=
  (cellOf_eq_iff _ (by have := hc.card_pos; omega) hc.mem).mpr
    (StandardYoungTableau.extend_apply_val_of_eq hc T ⟨c, hc.mem⟩ rfl)

@[simp] theorem maxCell_extend {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c)) :
    (StandardYoungTableau.extend hc T).maxCell hc.card_pos = c := by
  rw [← cellOf_maxCell]; exact cellOf_extend_top hc T

theorem mem_sytDes_extend_of_lt {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    {k : ℕ} (hk : k + 1 < (YoungDiagram.erase μ c).card) :
    k ∈ sytDes (StandardYoungTableau.extend hc T) ↔ k ∈ sytDes T := by
  have hcard := hc.card_erase
  rw [mem_sytDes_iff_cellOf _ (by omega), mem_sytDes_iff_cellOf _ hk,
    cellOf_extend_of_lt hc T (by omega), cellOf_extend_of_lt hc T hk]

private theorem mem_sytDes_extend_top {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    (hpos : 0 < (YoungDiagram.erase μ c).card) :
    (YoungDiagram.erase μ c).card - 1 ∈ sytDes (StandardYoungTableau.extend hc T) ↔
      (T.maxCell hpos).1 < c.1 := by
  have hcard := hc.card_erase
  rw [mem_sytDes_iff_cellOf _ (by omega), cellOf_congr (StandardYoungTableau.extend hc T)
    (show (YoungDiagram.erase μ c).card - 1 + 1 = μ.card - 1 by omega) (by omega),
    cellOf_extend_of_lt hc T (by omega), cellOf_extend_top hc T, cellOf_maxCell]

/-- Extending a standard Young tableau at an outer corner `c` commutes with `sytDualEquiv k` for
every `k` strictly below the top two entries (`k + 1 < (erase μ c).card`). -/
theorem sytDualEquiv_extend' {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < (YoungDiagram.erase μ c).card) :
    sytDualEquiv k hk1 (by have := hc.card_erase; omega) (StandardYoungTableau.extend hc T) =
      StandardYoungTableau.extend hc (sytDualEquiv k hk1 hk2 T) := by
  have hcard := hc.card_erase
  have hpos_iff : ∀ {a b : ℕ} (ha : a < (YoungDiagram.erase μ c).card)
      (hb : b < (YoungDiagram.erase μ c).card),
      sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) a (by omega)) <
        sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) b (by omega)) ↔
      sytReadingPos (YoungDiagram.erase μ c) (cellOf T a ha) <
        sytReadingPos (YoungDiagram.erase μ c) (cellOf T b hb) := fun {a b} ha hb ↦ by
    rw [cellOf_extend_of_lt hc T ha, cellOf_extend_of_lt hc T hb,
      sytReadingPos_lt_iff (YoungDiagram.mem_of_mem_erase (cellOf_mem T a ha))
        (YoungDiagram.mem_of_mem_erase (cellOf_mem T b hb)),
      sytReadingPos_lt_iff (cellOf_mem T a ha) (cellOf_mem T b hb)]
  have hbet1 : sytBetween
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) k (by omega)))
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k - 1) (by omega)))
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k + 1) (by omega))) ↔
      sytBetween (sytReadingPos (YoungDiagram.erase μ c) (cellOf T k (by omega)))
        (sytReadingPos (YoungDiagram.erase μ c) (cellOf T (k - 1) (by omega)))
        (sytReadingPos (YoungDiagram.erase μ c) (cellOf T (k + 1) hk2)) := by
    dsimp only [sytBetween]
    rw [hpos_iff (by omega) (by omega), hpos_iff (by omega) hk2,
      hpos_iff hk2 (by omega), hpos_iff (by omega) (by omega)]
  have hbet2 : sytBetween
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k - 1) (by omega)))
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k + 1) (by omega)))
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) k (by omega))) ↔
      sytBetween (sytReadingPos (YoungDiagram.erase μ c) (cellOf T (k - 1) (by omega)))
        (sytReadingPos (YoungDiagram.erase μ c) (cellOf T (k + 1) hk2))
        (sytReadingPos (YoungDiagram.erase μ c) (cellOf T k (by omega))) := by
    dsimp only [sytBetween]
    rw [hpos_iff (by omega) hk2, hpos_iff hk2 (by omega),
      hpos_iff (by omega) hk2, hpos_iff hk2 (by omega)]
  refine syt_eq_of_cellOf_eq fun m hm ↦ ?_
  by_cases h1 : sytBetween
      (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) k (by omega)))
      (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k - 1) (by omega)))
      (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k + 1) (by omega)))
  · rw [cellOf_sytDualEquiv_upper hk1 (by omega) _ h1 hm]
    by_cases htop : m = μ.card - 1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        cellOf_congr _ htop hm, cellOf_congr _ htop hm, cellOf_extend_top, cellOf_extend_top]
    · rw [cellOf_extend_of_lt hc (sytDualEquiv k hk1 hk2 T) (by omega),
        cellOf_sytDualEquiv_upper hk1 hk2 T (hbet1.mp h1)]
      split_ifs <;> exact cellOf_extend_of_lt hc T _
  · by_cases h2 : sytBetween
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k - 1) (by omega)))
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) (k + 1) (by omega)))
        (sytReadingPos μ (cellOf (StandardYoungTableau.extend hc T) k (by omega)))
    · rw [cellOf_sytDualEquiv_lower hk1 (by omega) _ h2 hm]
      by_cases htop : m = μ.card - 1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          cellOf_congr _ htop hm, cellOf_congr _ htop hm, cellOf_extend_top, cellOf_extend_top]
      · rw [cellOf_extend_of_lt hc (sytDualEquiv k hk1 hk2 T) (by omega),
          cellOf_sytDualEquiv_lower hk1 hk2 T (hbet2.mp h2)]
        split_ifs <;> exact cellOf_extend_of_lt hc T _
    · have hfix : ∀ d, sytDualEquiv k hk1 (by omega) (StandardYoungTableau.extend hc T) d =
          StandardYoungTableau.extend hc T d := fun d ↦ by
        rw [sytDualEquiv_apply, ite_eq_right h1, ite_eq_right h2]
      have hfix' : ∀ d, sytDualEquiv k hk1 hk2 T d = T d := fun d ↦ by
        rw [sytDualEquiv_apply, ite_eq_right (mt hbet1.mpr h1), ite_eq_right (mt hbet2.mpr h2)]
      rw [show sytDualEquiv k hk1 (by omega) (StandardYoungTableau.extend hc T) =
          StandardYoungTableau.extend hc T from by ext d; exact congrArg Fin.val (hfix d),
        show sytDualEquiv k hk1 hk2 T = T from by ext d; exact congrArg Fin.val (hfix' d)]

private theorem sytDualWord_extend' {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    (ls : List ℕ) (hls : ∀ k ∈ ls, 1 ≤ k ∧ k + 1 < (YoungDiagram.erase μ c).card) :
    sytDualWord ls (StandardYoungTableau.extend hc T) =
      StandardYoungTableau.extend hc (sytDualWord ls T) := by
  have hcard := hc.card_erase
  induction ls generalizing T with
  | nil => simp [sytDualWord_nil]
  | cons k ls ih =>
    have hk := hls k List.mem_cons_self
    simp only [sytDualWord_cons, dite_eq_left (⟨hk.1, by omega⟩ : 1 ≤ k ∧ k + 1 < μ.card),
      dite_eq_left hk]
    rw [sytDualEquiv_extend' hc T hk.1 hk.2, ih _ fun j hj ↦ hls j (List.mem_cons_of_mem _ hj)]

end SYTHelpers

/-! ### Local dual equivalence graph lemmas -/

section LocalDEGLemmas

private theorem int_units_ne_neg_self (a : ℤˣ) : a ≠ -a := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> decide

private theorem units_eq_neg_of_eq_neg {a b : ℤˣ} (h : a = -b) : b = -a := by
  rw [h, neg_neg]

private theorem units_eq_neg_of_ne {a b : ℤˣ} (h : a ≠ b) : a = -b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp_all

/-- The subgraph induced on any connected component `C` of `G.allEdges` is connected. -/
theorem restrictComponent_connected {n : ℕ} {V : Type*} (G : SignedColoredGraph n V)
    (C : G.allEdges.ConnectedComponent) :
    (G.restrictSubgraph (· ∈ C.supp)).allEdges.Connected where
  preconnected u v := by
    have hlift : ∀ {a b : V} (w : G.allEdges.Walk a b) (ha : a ∈ C.supp),
        ∃ hb : b ∈ C.supp,
          Nonempty ((G.allEdges.induce C.supp).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
      intro a b w; induction w with
      | nil => intro ha; exact ⟨ha, ⟨SimpleGraph.Walk.nil⟩⟩
      | @cons x y z hxy _ ih =>
        intro ha
        have hy : y ∈ C.supp := (ConnectedComponent.mem_supp_iff C y).mpr
          ((ConnectedComponent.eq.mpr hxy.reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff C x).mp ha))
        obtain ⟨hz, ⟨w'⟩⟩ := ih hy
        exact ⟨hz, ⟨SimpleGraph.Walk.cons
          (show (G.allEdges.induce C.supp).Adj ⟨x, ha⟩ ⟨y, hy⟩ from hxy) w'⟩⟩
    obtain ⟨w⟩ := ConnectedComponent.eq.mp
      (((ConnectedComponent.mem_supp_iff C u.1).mp u.2).trans
        ((ConnectedComponent.mem_supp_iff C v.1).mp v.2).symm)
    obtain ⟨_, ⟨w'⟩⟩ := hlift w u.2
    rw [show (G.restrictSubgraph (· ∈ C.supp)).allEdges = G.allEdges.induce C.supp from by
      ext a b; simp]; exact ⟨w'⟩
  nonempty := let ⟨v, hv⟩ := C.nonempty_supp; ⟨⟨v, hv⟩⟩

/-- If an `i`-edge flips coordinate `i - 2`, then it is also an `(i - 1)`-edge (double edge). -/
theorem double_edge_of_flip_pred {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    {i : ℕ} (hi2 : 2 ≤ i) (hin : i + 1 < n) {x y : V}
    (hxy : (G.edge i (by omega) hin).Adj x y)
    (hflip : G.sig x ⟨i - 2, by omega⟩ = -G.sig y ⟨i - 2, by omega⟩) :
    (G.edge (i - 1) (by omega) (by omega)).Adj x y := by
  let K := (G.intervalEdges (i - 1) i (by omega) hin).connectedComponentMk x
  have hxK : x ∈ K.supp := (ConnectedComponent.mem_supp_iff K x).mpr rfl
  have hyK : y ∈ K.supp := (ConnectedComponent.mem_supp_iff K y).mpr (ConnectedComponent.eq.mpr
    ((G.intervalEdges_adj (by omega) hin).mpr ⟨i, by omega, le_rfl, hxy⟩).reachable.symm)
  rcases hG.ax4_two i hi2 hin K ⟨⟨x, hxK⟩, ⟨y, hyK⟩, fun h ↦
      (G.edge i (by omega) hin).ne_of_adj hxy (congrArg Subtype.val h)⟩ with
    ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
  · exfalso
    have hab2 := (he2 (e.symm ⟨x, hxK⟩) (e.symm ⟨y, hyK⟩)).mp (by simpa using hxy)
    have h12 : (G.edge i (by omega) hin).Adj (e 1).1 (e 2).1 :=
      (he2 1 2).mpr (Or.inl ⟨rfl, rfl⟩)
    have h01 : (G.edge (i - 1) (by omega) (by omega)).Adj (e 1).1 (e 0).1 :=
      (he1 1 0).mpr (Or.inr ⟨rfl, rfl⟩)
    have hno2 : ∀ w, ¬ (G.edge (i - 1) (by omega) (by omega)).Adj (e 2).1 w := fun w hw ↦ by
      have hwK : w ∈ K.supp := (ConnectedComponent.mem_supp_iff K w).mpr
        ((ConnectedComponent.eq.mpr ((G.intervalEdges_adj (by omega) hin).mpr
          ⟨i - 1, le_rfl, by omega, hw⟩).reachable).symm.trans
          ((ConnectedComponent.mem_supp_iff K (e 2).1).mp (e 2).2))
      rcases (he1 2 (e.symm ⟨w, hwK⟩)).mp (by simpa using hw) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    have hs1 : G.sig (e 1).1 ⟨i - 2, by omega⟩ = -G.sig (e 1).1 ⟨i - 1, by omega⟩ := by
      simpa [show i - 1 - 1 = i - 2 by omega] using
        (hG.ax1 (i - 1) (by omega) (by omega) (e 1).1).1.mpr ⟨(e 0).1, h01⟩
    have hs2 : G.sig (e 2).1 ⟨i - 2, by omega⟩ = G.sig (e 2).1 ⟨i - 1, by omega⟩ := by
      simpa [show i - 1 - 1 = i - 2 by omega] using
        (hG.degInvolution_eq_self_iff (i - 1) (by omega) (by omega) (e 2).1).mp
          (hG.degInvolution_eq_self_of_not_edge (by omega) (by omega) hno2)
    have hsame : G.sig (e 1).1 ⟨i - 2, by omega⟩ = G.sig (e 2).1 ⟨i - 2, by omega⟩ := by
      rw [hs1, hs2, (hG.ax2 i (by omega) hin h12).1, neg_neg]
    rcases hab2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [show (e 1).1 = x by rw [← ha]; simp, show (e 2).1 = y by rw [← hb]; simp] at hsame
      exact int_units_ne_neg_self _ (hsame.symm.trans hflip)
    · rw [show (e 2).1 = x by rw [← ha]; simp, show (e 1).1 = y by rw [← hb]; simp] at hsame
      exact int_units_ne_neg_self _ (hsame.trans hflip)
  · simpa using (he1 (e.symm ⟨x, hxK⟩) (e.symm ⟨y, hyK⟩)).mpr
      ((he2 (e.symm ⟨x, hxK⟩) (e.symm ⟨y, hyK⟩)).mp (by simpa using hxy))

/-- If an `(i - 1)`-edge flips coordinate `i`, then it is also an `i`-edge (double edge). -/
theorem double_edge_of_flip_succ {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    {i : ℕ} (hi2 : 2 ≤ i) (hin : i + 1 < n) {x y : V}
    (hxy : (G.edge (i - 1) (by omega) (by omega)).Adj x y)
    (hflip : G.sig x ⟨i, by omega⟩ = -G.sig y ⟨i, by omega⟩) :
    (G.edge i (by omega) hin).Adj x y := by
  let K := (G.intervalEdges (i - 1) i (by omega) hin).connectedComponentMk x
  have hxK : x ∈ K.supp := (ConnectedComponent.mem_supp_iff K x).mpr rfl
  have hyK : y ∈ K.supp := (ConnectedComponent.mem_supp_iff K y).mpr (ConnectedComponent.eq.mpr
    ((G.intervalEdges_adj (by omega) hin).mpr ⟨i - 1, le_rfl, by omega, hxy⟩).reachable.symm)
  rcases hG.ax4_two i hi2 hin K ⟨⟨x, hxK⟩, ⟨y, hyK⟩, fun h ↦
      (G.edge (i - 1) (by omega) (by omega)).ne_of_adj hxy (congrArg Subtype.val h)⟩ with
    ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
  · exfalso
    have hab1 := (he1 (e.symm ⟨x, hxK⟩) (e.symm ⟨y, hyK⟩)).mp (by simpa using hxy)
    have h01 : (G.edge (i - 1) (by omega) (by omega)).Adj (e 0).1 (e 1).1 :=
      (he1 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    have h12 : (G.edge i (by omega) hin).Adj (e 1).1 (e 2).1 :=
      (he2 1 2).mpr (Or.inl ⟨rfl, rfl⟩)
    have hno0 : ∀ w, ¬ (G.edge i (by omega) hin).Adj (e 0).1 w := fun w hw ↦ by
      have hwK : w ∈ K.supp := (ConnectedComponent.mem_supp_iff K w).mpr
        ((ConnectedComponent.eq.mpr ((G.intervalEdges_adj (by omega) hin).mpr
          ⟨i, by omega, le_rfl, hw⟩).reachable).symm.trans
          ((ConnectedComponent.mem_supp_iff K (e 0).1).mp (e 0).2))
      rcases (he2 0 (e.symm ⟨w, hwK⟩)).mp (by simpa using hw) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    have hs0 : G.sig (e 0).1 ⟨i - 1, by omega⟩ = G.sig (e 0).1 ⟨i, by omega⟩ :=
      (hG.degInvolution_eq_self_iff i (by omega) hin (e 0).1).mp
        (hG.degInvolution_eq_self_of_not_edge (by omega) hin hno0)
    have hs1 : G.sig (e 1).1 ⟨i - 1, by omega⟩ = -G.sig (e 1).1 ⟨i, by omega⟩ :=
      (hG.ax1 i (by omega) hin (e 1).1).1.mpr ⟨(e 2).1, h12⟩
    have hsame : G.sig (e 0).1 ⟨i, by omega⟩ = G.sig (e 1).1 ⟨i, by omega⟩ := by
      rw [← hs0, (hG.ax2 (i - 1) (by omega) (by omega) h01).2.1, hs1, neg_neg]
    rcases hab1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [show (e 0).1 = x by rw [← ha]; simp, show (e 1).1 = y by rw [← hb]; simp] at hsame
      exact int_units_ne_neg_self _ (hsame.symm.trans hflip)
    · rw [show (e 1).1 = x by rw [← ha]; simp, show (e 0).1 = y by rw [← hb]; simp] at hsame
      exact int_units_ne_neg_self _ (hsame.trans hflip)
  · simpa using (he2 (e.symm ⟨x, hxK⟩) (e.symm ⟨y, hyK⟩)).mpr
      ((he1 (e.symm ⟨x, hxK⟩) (e.symm ⟨y, hyK⟩)).mp (by simpa using hxy))

/-- On an allowed 3-color component, given a non-double `E₃`-edge `{v, w}` with `E₁`-edges
`{v, x₄}` and `{w, y₄}`, if `x₄` admits an `E₃`-edge and an `E₂`-edge `{x₄, x₅}`, then `y₄`
lacks an `E₃`-edge iff `{x₄, x₅}` is a double `(E₂, E₃)`-edge. -/
private theorem threeColor_dichotomy {C : Type*} {E₁ E₂ E₃ : SimpleGraph C}
    (h : AllowedThreeColorComponent E₁ E₂ E₃) {v w x₄ y₄ x₅ : C}
    (hvw3 : E₃.Adj v w) (hvw2 : ¬ E₂.Adj v w) (hvx1 : E₁.Adj v x₄) (hwy1 : E₁.Adj w y₄)
    (hx3 : ∃ z, E₃.Adj x₄ z) (hxx2 : E₂.Adj x₄ x₅) :
    (¬ ∃ z, E₃.Adj y₄ z) ↔ E₃.Adj x₄ x₅ := by
  rcases h with ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩
  · exfalso
    rcases (he3 (e.symm v) (e.symm w)).mp (by simpa using hvw3) with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
      rcases (he1 (e.symm v) (e.symm x₄)).mp (by simpa using hvx1) with
        ⟨hv', _⟩ | ⟨hv', _⟩ <;>
      rw [hv] at hv' <;> simp at hv'
  · obtain ⟨z, hz⟩ := hx3
    have h3vw := (he3 (e.symm v) (e.symm w)).mp (by simpa using hvw3)
    have h1vx := (he1 (e.symm v) (e.symm x₄)).mp (by simpa using hvx1)
    have h1wy := (he1 (e.symm w) (e.symm y₄)).mp (by simpa using hwy1)
    have h3xz := (he3 (e.symm x₄) (e.symm z)).mp (by simpa using hz)
    have h2xx5 := (he2 (e.symm x₄) (e.symm x₅)).mp (by simpa using hxx2)
    have hp : e.symm x₄ = 3 ∧ e.symm y₄ = 0 ∧ e.symm x₅ = 4 := by
      rcases h3vw with ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩
      · rcases h1vx with ⟨hv', hx⟩ | ⟨hv', hx⟩ | ⟨hv', hx⟩ | ⟨hv', hx⟩ <;>
          rw [hv] at hv' <;> simp at hv'
        rcases h3xz with ⟨hx', _⟩ | ⟨hx', _⟩ | ⟨hx', _⟩ | ⟨hx', _⟩ <;>
          rw [hx] at hx' <;> simp at hx'
      · rcases h1vx with ⟨hv', hx⟩ | ⟨hv', hx⟩ | ⟨hv', hx⟩ | ⟨hv', hx⟩ <;>
          rw [hv] at hv' <;> simp at hv'
        rcases h1wy with ⟨hw', hy⟩ | ⟨hw', hy⟩ | ⟨hw', hy⟩ | ⟨hw', hy⟩ <;>
          rw [hw] at hw' <;> simp at hw'
        rcases h2xx5 with ⟨hx', hx5⟩ | ⟨hx', hx5⟩ | ⟨hx', hx5⟩ | ⟨hx', hx5⟩ <;>
          rw [hx] at hx' <;> simp at hx'
        exact ⟨hx, hy, hx5⟩
      · exact absurd (by simpa using
          (he2 (e.symm v) (e.symm w)).mpr (Or.inr (Or.inr (Or.inl ⟨hv, hw⟩)))) hvw2
      · exact absurd (by simpa using
          (he2 (e.symm v) (e.symm w)).mpr (Or.inr (Or.inr (Or.inr ⟨hv, hw⟩)))) hvw2
    refine iff_of_true (fun ⟨u, hu⟩ ↦ by
      have h3yu := (he3 (e.symm y₄) (e.symm u)).mp (by simpa using hu)
      rw [hp.2.1] at h3yu; simp at h3yu)
      (by simpa using (he3 (e.symm x₄) (e.symm x₅)).mpr (by rw [hp.1, hp.2.2]; decide))
  · have h1wy := (he1 (e.symm w) (e.symm y₄)).mp (by simpa using hwy1)
    have h2xx5 := (he2 (e.symm x₄) (e.symm x₅)).mp (by simpa using hxx2)
    refine iff_of_false (fun hno ↦ ?_) (fun h3xx5 ↦ ?_)
    · have hex : ∃ u : Fin 6, E₃.Adj (e (e.symm y₄)) (e u) := by
        rcases h1wy with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ <;> rw [hy]
        · exact ⟨4, (he3 2 4).mpr (by decide)⟩
        · exact ⟨3, (he3 1 3).mpr (by decide)⟩
        · exact ⟨2, (he3 4 2).mpr (by decide)⟩
        · exact ⟨1, (he3 3 1).mpr (by decide)⟩
      obtain ⟨u, hu⟩ := hex; exact hno ⟨e u, by simpa using hu⟩
    · have h3 := (he3 (e.symm x₄) (e.symm x₅)).mp (by simpa using h3xx5)
      rcases h2xx5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2] at h3 <;> simp at h3

/-- Combined Axiom 4(b) + Axiom 4(a) sign-flip equivalence on `{n - 4, n - 3, n - 2}`:
in the setup of `threeColor_dichotomy` with `G.sig x₄ (n - 3) = -s`, `G.sig x₄ (n - 2) = s`, and
`G.sig y₄ (n - 2) = -s`, we have `G.sig y₄ (n - 3) = -s ↔ G.sig x₅ (n - 2) = -s`. -/
theorem threeColor_flip_iff {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) (hn : 6 ≤ n)
    {K : (G.intervalEdges (n - 4) (n - 2) (by omega) (by omega)).ConnectedComponent}
    {v w x₄ y₄ x₅ : V} (hvK : v ∈ K.supp) (hwK : w ∈ K.supp) (hxK : x₄ ∈ K.supp)
    (hyK : y₄ ∈ K.supp) (hx5K : x₅ ∈ K.supp)
    (hvw3 : (G.edge (n - 2) (by omega) (by omega)).Adj v w)
    (hvw2 : ¬ (G.edge (n - 3) (by omega) (by omega)).Adj v w)
    (hvx1 : (G.edge (n - 4) (by omega) (by omega)).Adj v x₄)
    (hwy1 : (G.edge (n - 4) (by omega) (by omega)).Adj w y₄)
    (hxx2 : (G.edge (n - 3) (by omega) (by omega)).Adj x₄ x₅)
    {s : ℤˣ} (hx1 : G.sig x₄ ⟨n - 3, by omega⟩ = -s)
    (hx2 : G.sig x₄ ⟨n - 2, by omega⟩ = s) (hy2 : G.sig y₄ ⟨n - 2, by omega⟩ = -s) :
    G.sig y₄ ⟨n - 3, by omega⟩ = -s ↔ G.sig x₅ ⟨n - 2, by omega⟩ = -s := by
  have hi_eq : (⟨n - 2 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 3, by omega⟩ :=
    Fin.ext (show n - 2 - 1 = n - 3 by omega)
  have hmemK : ∀ {a b : V}, a ∈ K.supp → (G.edge (n - 2) (by omega) (by omega)).Adj a b →
      b ∈ K.supp := fun ha hab ↦ (ConnectedComponent.mem_supp_iff K _).mpr
    ((ConnectedComponent.eq.mpr ((G.intervalEdges_adj (by omega) (by omega)).mpr
      ⟨n - 2, by omega, le_rfl, hab⟩).reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff K _).mp ha))
  obtain ⟨zx, hzx⟩ := (hG.ax1 (n - 2) (by omega) (by omega) x₄).1.mp (by rw [hi_eq, hx1, hx2])
  have h3c := hG.ax4_three (n - 2) (by omega) (by omega)
    (show (G.intervalEdges (n - 2 - 2) (n - 2) (by omega) (by omega)).ConnectedComponent from K)
    ⟨⟨v, hvK⟩, ⟨w, hwK⟩, fun h ↦ (G.edge (n - 2) (by omega) (by omega)).ne_of_adj hvw3
      (congrArg Subtype.val h)⟩
  have hdich := threeColor_dichotomy h3c (v := ⟨v, hvK⟩) (w := ⟨w, hwK⟩)
    (x₄ := ⟨x₄, hxK⟩) (y₄ := ⟨y₄, hyK⟩) (x₅ := ⟨x₅, hx5K⟩)
    hvw3 hvw2 hvx1 hwy1 ⟨⟨zx, hmemK hxK hzx⟩, hzx⟩ hxx2
  have hlhs : G.sig y₄ ⟨n - 3, by omega⟩ = -s ↔
      ¬ ∃ z : K.supp,
        ((G.edge (n - 2) (by omega) (by omega)).induce K.supp).Adj ⟨y₄, hyK⟩ z := by
    constructor
    · rintro hy1 ⟨z, hz⟩
      have h1 := (hG.ax1 (n - 2) (by omega) (by omega) y₄).1.mpr ⟨z.1, hz⟩
      rw [hi_eq, hy1, hy2] at h1; exact int_units_ne_neg_self _ h1
    · intro hno; by_contra hne
      obtain ⟨z, hz⟩ := (hG.ax1 (n - 2) (by omega) (by omega) y₄).1.mp
        (by rw [hi_eq, hy2]; exact units_eq_neg_of_ne hne)
      exact hno ⟨⟨z, hmemK hyK hz⟩, hz⟩
  have hrhs : (G.edge (n - 2) (by omega) (by omega)).Adj x₄ x₅ ↔
      G.sig x₅ ⟨n - 2, by omega⟩ = -s := by
    refine ⟨fun hadj ↦ ?_, fun hx5 ↦
      double_edge_of_flip_succ hG (i := n - 2) (by omega) (by omega)
        (show (G.edge (n - 2 - 1) _ _).Adj x₄ x₅ from hxx2) (by rw [hx2, hx5, neg_neg])⟩
    have h2 := (hG.ax2 (n - 2) (by omega) (by omega) hadj).2.1
    rw [hx2] at h2; exact units_eq_neg_of_eq_neg h2
  exact hlhs.trans (hdich.trans hrhs)

end LocalDEGLemmas

/-! ### Component classification, monotonicity, and local embeddings -/

section LocalEmbedding

/-- Local tableau embedding data on a connected component `C` of `G.restrictDegree (n - 1)`:
a Young diagram `shape` of size `n` with a distinguished outer corner `corner` and a map
`toSYT : C.supp → StandardYoungTableau shape` bijecting `C.supp` onto the tableaux with
`maxCell = corner`, preserving all signatures of `G` and intertwining colors `1 ≤ k ≤ n - 3`. -/
structure LocalEmbed {n : ℕ} {V : Type*} [Fintype V]
    (G : SignedColoredGraph n V) (hG : IsDualEquivalenceGraph G) (hn : 6 ≤ n)
    (C : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent) where
  /-- Extended Young diagram of size `n` obtained by adjoining `corner` to the shape of `C`. -/
  shape : YoungDiagram
  card_eq : shape.card = n
  /-- Distinguished outer corner of `shape` occupied by the maximum entry `n - 1`. -/
  corner : ℕ × ℕ
  corner_isCorner : YoungDiagram.IsCorner shape corner
  /-- Signature- and lower-involution-preserving tableau embedding of `C`. -/
  toSYT : C.supp → StandardYoungTableau shape
  maxCell_toSYT : ∀ v, (toSYT v).maxCell (by omega) = corner
  bijective_fiber : Function.Bijective (fun v : C.supp ↦
    (⟨toSYT v, ((toSYT v).maxCell_eq_iff (by omega) corner_isCorner.mem).mp
      (maxCell_toSYT v)⟩ :
      {T : StandardYoungTableau shape // (T ⟨corner, corner_isCorner.mem⟩).1 + 1 = shape.card}))
  sig_iff : ∀ (v : C.supp) (j : Fin (n - 1)), G.sig v.1 j = 1 ↔ j.1 ∈ sytDes (toSYT v)
  map_degInvolution : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n - 1) (v : C.supp),
    ∃ hv' : hG.degInvolution k hk1 (by omega) v.1 ∈ C.supp,
      toSYT ⟨hG.degInvolution k hk1 (by omega) v.1, hv'⟩ =
        sytDualEquiv k hk1 (by omega) (toSYT v)

namespace LocalEmbed

variable {n : ℕ} {V : Type*} [Fintype V] {G : SignedColoredGraph n V}
variable {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
variable {C : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}

theorem toSYT_injective (E : LocalEmbed G hG hn C) : Function.Injective E.toSYT :=
  fun _ _ h ↦ E.bijective_fiber.1 (Subtype.ext h)

/-- Inverse of `E.toSYT` on standard Young tableaux of shape `E.shape` whose maximum entry occupies
`E.corner`. -/
noncomputable def ofSYT (E : LocalEmbed G hG hn C) (T : StandardYoungTableau E.shape)
    (hT : T.maxCell (by have := E.card_eq; omega) = E.corner) : C.supp :=
  (Equiv.ofBijective _ E.bijective_fiber).symm
    ⟨T, (T.maxCell_eq_iff (by have := E.card_eq; omega) E.corner_isCorner.mem).mp hT⟩

@[simp] theorem toSYT_ofSYT (E : LocalEmbed G hG hn C) (T : StandardYoungTableau E.shape)
    (hT : T.maxCell (by have := E.card_eq; omega) = E.corner) : E.toSYT (E.ofSYT T hT) = T :=
  congrArg Subtype.val ((Equiv.ofBijective _ E.bijective_fiber).apply_symm_apply _)

private theorem sig_eq_neg_one_iff (E : LocalEmbed G hG hn C) (v : C.supp) (j : Fin (n - 1)) :
    G.sig v.1 j = -1 ↔ j.1 ∉ sytDes (E.toSYT v) := by
  rw [← E.sig_iff v j]; rcases Int.units_eq_one_or (G.sig v.1 j) with h | h <;> simp [h]

theorem sig_cellOf_iff (E : LocalEmbed G hG hn C) (v : C.supp) {k : ℕ} (hk : k + 1 < n) :
    G.sig v.1 ⟨k, by omega⟩ = 1 ↔
      (cellOf (E.toSYT v) k (by have := E.card_eq; omega)).1 <
        (cellOf (E.toSYT v) (k + 1) (by have := E.card_eq; omega)).1 := by
  have := E.card_eq; rw [E.sig_iff, mem_sytDes_iff_cellOf _ (by omega)]

theorem sig_cellOf_neg_iff (E : LocalEmbed G hG hn C) (v : C.supp) {k : ℕ}
    (hk : k + 1 < n) : G.sig v.1 ⟨k, by omega⟩ = -1 ↔
      ¬ (cellOf (E.toSYT v) k (by have := E.card_eq; omega)).1 <
        (cellOf (E.toSYT v) (k + 1) (by have := E.card_eq; omega)).1 := by
  have := E.card_eq; rw [E.sig_eq_neg_one_iff, mem_sytDes_iff_cellOf _ (by omega)]

end LocalEmbed

/-- Given a connected component `C` of `G.restrictDegree (n - 1)` together with an isomorphism `ψ`
from the induced subgraph on `C` to `stdDualEquivGraph μ` (`μ : Nat.Partition (n - 1)`), produce
the canonical `LocalEmbed` extending `μ` by its unique addable corner. -/
noncomputable def localEmbedOfComponent {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) (hn : 6 ≤ n)
    (C : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent)
    (μ : Nat.Partition (n - 1))
    (ψ : SignedColoredGraphIso
      ((G.restrictDegree (n - 1) (by omega)).restrictSubgraph (· ∈ C.supp))
      (stdDualEquivGraph μ)) : LocalEmbed G hG hn C := by
  classical
  let Dμ := YoungDiagram.ofPartition μ
  have hDμ : Dμ.card = n - 1 := YoungDiagram.card_ofPartition μ
  have hDμ_pos : 0 < Dμ.card := by omega
  have hG' := (hG.restrictDegree (n - 1) (by omega)).restrictComponent C
  have hstep_ψ : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n - 1) (v : C.supp),
      ∃ hv' : hG.degInvolution k hk1 (by omega) v.1 ∈ C.supp,
        ψ ⟨hG.degInvolution k hk1 (by omega) v.1, hv'⟩ =
          sytDualEquiv k hk1 (by rw [← hDμ] at hk2; exact hk2) (ψ v) := by
    intro k hk1 hk2 v
    have hm := hG'.map_degInvolution (isDualEquivalenceGraph_stdDualEquivGraph μ) ψ k hk1 hk2 v
    rw [degInvolution_stdDualEquivGraph] at hm
    set w := hG'.degInvolution k hk1 hk2 v
    have hw_eq : w.1 = hG.degInvolution k hk1 (by omega) v.1 := by
      by_cases hex : ∃ u, (G.edge k hk1 (by omega)).Adj v.1 u
      · obtain ⟨u, hu⟩ := hex
        have hu' : ((G.restrictDegree (n - 1) (by omega)).edge k hk1 hk2).Adj v.1 u := by
          simpa [SignedColoredGraph.restrictDegree_edge] using hu
        have huC : u ∈ C.supp := (ConnectedComponent.mem_supp_iff C u).mpr
          ((ConnectedComponent.eq.mpr (((G.restrictDegree (n - 1) (by omega)).allEdges_adj).mpr
            ⟨k, hk1, hk2, hu'⟩).reachable).symm.trans
              ((ConnectedComponent.mem_supp_iff C v.1).mp v.2))
        rw [hG.degInvolution_eq_of_edge hk1 (by omega) hu]
        exact congrArg Subtype.val (hG'.degInvolution_eq_of_edge hk1 hk2
          ((SignedColoredGraph.restrictSubgraph_edge_adj _ _ k hk1 hk2 v ⟨u, huC⟩).mpr hu'))
      · push Not at hex
        rw [hG.degInvolution_eq_self_of_not_edge hk1 (by omega) hex]
        exact congrArg Subtype.val (hG'.degInvolution_eq_self_of_not_edge hk1 hk2 fun u hu ↦
          hex u.1 (by simpa [SignedColoredGraph.restrictSubgraph_edge_adj,
            SignedColoredGraph.restrictDegree_edge] using hu))
    refine ⟨hw_eq ▸ w.2, ?_⟩
    rwa [show (⟨_, hw_eq ▸ w.2⟩ : C.supp) = w from Subtype.ext hw_eq.symm]
  have hsig_word : ∀ (ls : List ℕ), (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < n - 2) →
      ∀ v : C.supp, G.sig (ψ.symm (sytDualWord ls (ψ v))).1 ⟨n - 2, by omega⟩ =
        G.sig v.1 ⟨n - 2, by omega⟩ := by
    intro ls; induction ls with
    | nil => intro _ v; simp
    | cons k ls ih =>
      intro hls v; have hk := hls k List.mem_cons_self
      rw [sytDualWord_cons, dite_eq_left (⟨hk.1, by change k + 1 < Dμ.card; omega⟩)]
      obtain ⟨hv', hψ'⟩ := hstep_ψ k hk.1 (by omega) v
      set v' : C.supp := ⟨hG.degInvolution k hk.1 (by omega) v.1, hv'⟩
      have htail := ih (fun j hj ↦ hls j (List.mem_cons_of_mem _ hj)) v'
      rw [hψ'] at htail; rw [htail]
      by_cases heq : v'.1 = v.1
      · rw [heq]
      · exact ((hG.ax2 k hk.1 (by omega) ((hG.edge_iff_ne_and_degInvolution_eq hk.1 (by omega)
          v.1 v'.1).mpr ⟨Ne.symm heq, rfl⟩)).2.2 ⟨n - 2, by omega⟩
            (Or.inr (by dsimp; omega))).symm
  have hsig_const : ∀ u v : C.supp, (ψ u).maxCell hDμ_pos = (ψ v).maxCell hDμ_pos →
      G.sig u.1 ⟨n - 2, by omega⟩ = G.sig v.1 ⟨n - 2, by omega⟩ := by
    intro u v hmc
    set c := (ψ u).maxCell hDμ_pos; have hc := (ψ u).isCorner_maxCell hDμ_pos
    have hmax_v : ((ψ v) ⟨c, hc.mem⟩).1 + 1 = Dμ.card := by
      simpa [c, ← hmc] using (ψ v).apply_maxCell hDμ_pos
    obtain ⟨ls, hls, heq⟩ := sytDualEquiv_connected (YoungDiagram.erase Dμ c)
      (StandardYoungTableau.restrict hc (ψ u) ((ψ u).apply_maxCell hDμ_pos))
      (StandardYoungTableau.restrict hc (ψ v) hmax_v)
    have hcard_er : (YoungDiagram.erase Dμ c).card + 1 = Dμ.card := hc.card_erase
    have hword : sytDualWord ls (ψ u) = ψ v := by
      rw [← StandardYoungTableau.extend_restrict hc (ψ u) ((ψ u).apply_maxCell hDμ_pos),
        ← StandardYoungTableau.extend_restrict hc (ψ v) hmax_v,
        sytDualWord_extend' hc _ ls hls, heq]
    have h := hsig_word ls (fun k hk ↦ by have := hls k hk; omega) u
    rw [hword, ψ.symm_apply_apply] at h; exact h.symm
  let ε : {c : ℕ × ℕ // YoungDiagram.IsCorner Dμ c} → ℤˣ := fun ⟨c, hc⟩ ↦
    G.sig (ψ.symm (StandardYoungTableau.extend hc
      (StandardYoungTableau.rowSuperstandard (YoungDiagram.erase Dμ c)))).1 ⟨n - 2, by omega⟩
  have hε_eq : ∀ v : C.supp, G.sig v.1 ⟨n - 2, by omega⟩ =
      ε ⟨(ψ v).maxCell hDμ_pos, (ψ v).isCorner_maxCell hDμ_pos⟩ :=
    fun v ↦ hsig_const v _ (by simp [maxCell_extend])
  have hmono : ∀ c₁ c₂ : {c // YoungDiagram.IsCorner Dμ c},
      c₁.1.1 < c₂.1.1 → ε c₁ = -1 → ε c₂ = -1 := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hrow h1
    rcases Int.units_eq_one_or (ε ⟨c₂, hc₂⟩) with h2 | h2
    · exfalso
      obtain ⟨hc₂_er, c₃, hc₃, _, _, _, hpos23, hpos31⟩ :=
        exists_corner_strictly_between_corners hc₁ hc₂ hrow
      let T : StandardYoungTableau Dμ := StandardYoungTableau.extend hc₁
        (StandardYoungTableau.extend hc₂_er (StandardYoungTableau.extend hc₃
          (StandardYoungTableau.rowSuperstandard
            (YoungDiagram.erase (YoungDiagram.erase (YoungDiagram.erase Dμ c₁) c₂) c₃))))
      have hcard1 := hc₁.card_erase; have hcard2 := hc₂_er.card_erase
      have hTc1 : cellOf T (n - 2) (by omega) = c₁ :=
        (cellOf_congr T (show n - 2 = Dμ.card - 1 by omega) (by omega)).trans
          (cellOf_extend_top hc₁ _)
      have hTc2 : cellOf T (n - 3) (by omega) = c₂ :=
        (cellOf_extend_of_lt hc₁ _ (k := n - 3) (by omega)).trans
          ((cellOf_congr _ (show n - 3 = (YoungDiagram.erase Dμ c₁).card - 1 by omega)
            (by omega)).trans (cellOf_extend_top hc₂_er _))
      have hTc3 : cellOf T (n - 4) (by omega) = c₃ :=
        (cellOf_extend_of_lt hc₁ _ (k := n - 4) (by omega)).trans
          ((cellOf_extend_of_lt hc₂_er _ (k := n - 4) (by omega)).trans
            ((cellOf_congr _
              (show n - 4 =
                (YoungDiagram.erase (YoungDiagram.erase Dμ c₁) c₂).card - 1 by omega)
              (by omega)).trans (cellOf_extend_top hc₃ _)))
      let S := sytDualEquiv (n - 3) (by omega) (by omega) T
      have hbet : sytBetween (sytReadingPos Dμ (cellOf T (n - 3) (by omega)))
          (sytReadingPos Dμ (cellOf T (n - 3 - 1) (by omega)))
          (sytReadingPos Dμ (cellOf T (n - 3 + 1) (by omega))) := by
        rw [hTc2, (cellOf_congr T (show n - 3 - 1 = n - 4 by omega) (by omega)).trans hTc3,
          (cellOf_congr T (show n - 3 + 1 = n - 2 by omega) (by omega)).trans hTc1]
        exact Or.inl ⟨hpos23, hpos31⟩
      have hSc2 : S.maxCell hDμ_pos = c₂ := by
        rw [← cellOf_maxCell, cellOf_congr S (show Dμ.card - 1 = n - 3 + 1 by omega) (by omega),
          cellOf_sytDualEquiv_upper (by omega) (by omega) T hbet]
        simp only [show ¬ n - 3 + 1 = n - 3 by omega, ↓reduceIte, hTc2]
      have hTmc : T.maxCell hDμ_pos = c₁ := by
        rw [← cellOf_maxCell,
          cellOf_congr T (show Dμ.card - 1 = n - 2 by omega) (by omega), hTc1]
      have hne : T ≠ S := fun h ↦ by
        have := congrArg (fun U : StandardYoungTableau Dμ ↦ U.maxCell hDμ_pos) h
        rw [hTmc, hSc2] at this; have := congrArg Prod.fst this; omega
      let v := ψ.symm T; let w := ψ.symm S
      have hvw : (G.edge (n - 3) (by omega) (by omega)).Adj v.1 w.1 := by
        have h := (ψ.map_edge (n - 3) (by omega) (by omega) v w).mp
          ((stdDualEquivGraph_edge_adj μ (n - 3) (by omega) (by omega) (ψ v) (ψ w)).mpr
            ⟨by simpa [v, w] using hne, by simp [v, w, S]⟩)
        simpa [SignedColoredGraph.restrictSubgraph_edge_adj,
          SignedColoredGraph.restrictDegree_edge] using h
      have hsig_v_top : G.sig v.1 ⟨n - 2, by omega⟩ = -1 := by rw [hε_eq v]; simp [v, hTmc, h1]
      have hsig_w_top : G.sig w.1 ⟨n - 2, by omega⟩ = 1 := by rw [hε_eq w]; simp [w, hSc2, h2]
      have hsig_v_pred : G.sig v.1 ⟨n - 3, by omega⟩ = -1 := by
        have hm := ψ.map_sig v ⟨n - 3, by omega⟩
        simp only [v, ψ.apply_symm_apply, SignedColoredGraph.restrictSubgraph_sig,
          SignedColoredGraph.restrictDegree_sig] at hm
        rw [← hm]
        rcases Int.units_eq_one_or ((stdDualEquivGraph μ).sig T ⟨n - 3, by omega⟩) with hs | hs
        · have hdes := (stdDualEquivGraph_sig_eq_one_iff μ T ⟨n - 3, by omega⟩).mp hs
          rw [mem_sytDes_iff_cellOf T (by omega),
            cellOf_congr T (show n - 3 + 1 = n - 2 by omega) (by omega), hTc2, hTc1] at hdes; omega
        · exact hs
      have hax3 := (hG.ax3 (n - 3) (by omega) (by omega) hvw).2 (by omega)
        (by simp [show n - 3 + 1 = n - 2 by omega, hsig_v_top, hsig_w_top])
      simp only [show n - 3 + 1 = n - 2 by omega, hsig_v_top, hsig_v_pred] at hax3
      exact absurd hax3 (by decide)
    · exact h2
  let hex := exists_unique_addable_of_monotone_corner_sign ε hmono
  let b := Classical.choose hex
  have hb_add : YoungDiagram.IsAddable Dμ b := (Classical.choose_spec hex).1.1
  have hb_iff := (Classical.choose_spec hex).1.2
  let D_next := YoungDiagram.addCell Dμ b
  have hD_card : D_next.card = n := by rw [hb_add.card_addCell, hDμ]; omega
  have hb_cor : YoungDiagram.IsCorner D_next b := hb_add.isCorner_addCell
  have her_eq : YoungDiagram.erase D_next b = Dμ := hb_add.erase_addCell
  let toSYT : C.supp → StandardYoungTableau D_next := fun v ↦
    StandardYoungTableau.extend hb_cor (sytEquivOfEq her_eq.symm (ψ v))
  refine ⟨D_next, hD_card, b, hb_cor, toSYT, fun v ↦ maxCell_extend hb_cor _, ?_, ?_, ?_⟩
  · refine ⟨fun u v h ↦ ψ.toEquiv.injective ((sytEquivOfEq her_eq.symm).injective
      (syt_eq_of_cellOf_eq fun k hk ↦ by
        have h' : toSYT u = toSYT v := congrArg Subtype.val h
        rw [← cellOf_extend_of_lt hb_cor _ hk, ← cellOf_extend_of_lt hb_cor _ hk]
        exact congrArg (fun X ↦ cellOf X k (by have := hb_cor.card_erase; omega)) h')),
      fun ⟨T, hT⟩ ↦ ⟨ψ.symm ((sytEquivOfEq her_eq.symm).symm
        (StandardYoungTableau.restrict hb_cor T hT)),
        Subtype.ext (by simp [toSYT, StandardYoungTableau.extend_restrict])⟩⟩
  · intro v j
    by_cases hj : j.1 < n - 2
    · have hm := ψ.map_sig v ⟨j.1, by omega⟩
      simp only [SignedColoredGraph.restrictSubgraph_sig,
        SignedColoredGraph.restrictDegree_sig] at hm
      rw [← hm, stdDualEquivGraph_sig_eq_one_iff μ (ψ v) ⟨j.1, by omega⟩,
        ← sytEquivOfEq_sytDes her_eq.symm (ψ v),
        ← mem_sytDes_extend_of_lt hb_cor _ (by rw [her_eq, hDμ]; omega)]
    · have hj_val : j.1 = n - 2 := by have := j.2; omega
      have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext hj_val
      rw [hj_eq, hε_eq v, hb_iff _ ((ψ v).isCorner_maxCell hDμ_pos),
        show (⟨n - 2, by omega⟩ : Fin (n - 1)).1 = (YoungDiagram.erase D_next b).card - 1 by
          rw [her_eq, hDμ]; dsimp; omega,
        mem_sytDes_extend_top hb_cor (sytEquivOfEq her_eq.symm (ψ v))
          (by rw [her_eq]; exact hDμ_pos),
        sytEquivOfEq_maxCell her_eq.symm hDμ_pos (ψ v)]
  · intro k hk1 hk2 v; obtain ⟨hv', hψ'⟩ := hstep_ψ k hk1 hk2 v
    refine ⟨hv', ?_⟩; dsimp only [toSYT]
    rw [hψ', ← sytEquivOfEq_sytDualEquiv her_eq.symm k hk1 (by omega) (ψ v),
      ← sytDualEquiv_extend' hb_cor _ hk1 (by rw [her_eq, hDμ]; omega)]

end LocalEmbedding

end DualEquivalence
