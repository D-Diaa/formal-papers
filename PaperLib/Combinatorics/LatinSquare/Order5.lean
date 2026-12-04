module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.FinCases

/-!
# Isotopy Invariants and Complete Isotopy Classification of Order-5 Latin Squares

This module introduces diagonal conjugation and intercalates (`2 × 2` Latin subsquares) as general
isotopy invariants on `LatinSquare α`, and proves the complete isotopy classification of Latin
squares of order `5`: every Latin square on a `5`-element carrier is isotopic to a unique
representative among `LatinSquare.order5Rep 0` (the cyclic group $\mathbb{Z}/5\mathbb{Z}$ addition
table, which is intercalate-free) and `LatinSquare.order5Rep 1` (the non-cyclic reduced order-`5`
Latin square, which contains an intercalate).

## Main declarations

- `LatinSquare.conjIsotopism`, `LatinSquare.conjIsotopism_def`, `LatinSquare.conjIsotopism_apply`,
  `LatinSquare.isotopic_conjIsotopism`, `LatinSquare.IsReducedAt.conjIsotopism`: diagonal
  conjugation of a Latin square by a permutation `σ : Equiv.Perm α`, preserving isotopy and
  reduction at fixed points of `σ`.
- `LatinSquare.HasIntercalate`, `LatinSquare.hasIntercalate_def`, `LatinSquare.hasIntercalate_iff`,
  `LatinSquare.Isotopism.hasIntercalate_iff`, `LatinSquare.Isotopic.hasIntercalate_iff`,
  `LatinSquare.hasIntercalate_add_zmodTwo`, `LatinSquare.not_hasIntercalate_add_zmodThree`:
  existence of a `2 × 2` Latin subsquare (intercalate), its invariance under isotopy, and
  nontrivial positive and negative witnesses on `ZMod 2` and `ZMod 3`.
- `LatinSquare.order5Rep`, `LatinSquare.order5Rep_zero_def`, `LatinSquare.order5Rep_one_def`,
  `LatinSquare.order5Rep_zero_apply`, `LatinSquare.order5Rep_one_apply`,
  `LatinSquare.isReducedAt_order5Rep`, `LatinSquare.not_hasIntercalate_order5Rep_zero`,
  `LatinSquare.hasIntercalate_order5Rep_one`, `LatinSquare.not_isotopic_order5Rep_zero_one`: the
  two canonical reduced isotopy representatives on `Fin 5`, separated by `HasIntercalate`.
- `LatinSquare.exists_isotopic_order5Rep`, `LatinSquare.existsUnique_isotopic_order5Rep`,
  `LatinSquare.existsUnique_isotopic_order5Rep_of_card_eq`: complete isotopy classification of all
  Latin squares on `Fin 5` and on arbitrary finite carriers of cardinality `5`.
-/

@[expose] public section

namespace LatinSquare

/-! ### Diagonal conjugation -/

section ConjIsotopism

variable {α : Type*}

/-- Diagonal conjugation of a Latin square `L` by a permutation `σ : Equiv.Perm α`, applying `σ`
simultaneously to rows, columns, and symbols. -/
def conjIsotopism (L : LatinSquare α) (σ : Equiv.Perm α) : LatinSquare α :=
  L.isotopicMap σ σ σ

/-- Definitional unfolding of `LatinSquare.conjIsotopism`. -/
lemma conjIsotopism_def (L : LatinSquare α) (σ : Equiv.Perm α) :
    L.conjIsotopism σ = L.isotopicMap σ σ σ := rfl

/-- Evaluating `L.conjIsotopism σ` at `(i, j)` returns `σ (L (σ.symm i) (σ.symm j))`. -/
@[simp, grind =] lemma conjIsotopism_apply (L : LatinSquare α) (σ : Equiv.Perm α) (i j : α) :
    L.conjIsotopism σ i j = σ (L (σ.symm i) (σ.symm j)) := rfl

/-- Every Latin square `L` is isotopic to its diagonal conjugate `L.conjIsotopism σ`. -/
theorem isotopic_conjIsotopism (L : LatinSquare α) (σ : Equiv.Perm α) :
    L.Isotopic (L.conjIsotopism σ) :=
  L.isotopic_isotopicMap σ σ σ

/-- Diagonal conjugation by a permutation `σ` fixing `e` preserves reduction at `e`. -/
theorem IsReducedAt.conjIsotopism {L : LatinSquare α} {e : α} (hL : L.IsReducedAt e)
    {σ : Equiv.Perm α} (hσ : σ e = e) : (L.conjIsotopism σ).IsReducedAt e := by
  have hσ_symm : σ.symm e = e := σ.symm_apply_eq.mpr hσ.symm
  rw [isReducedAt_iff] at hL ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [conjIsotopism_apply, hσ_symm, hL.1, σ.apply_symm_apply]
  · rw [conjIsotopism_apply, hσ_symm, hL.2, σ.apply_symm_apply]

end ConjIsotopism

/-! ### Intercalates (`2 × 2` Latin subsquares) -/

section Intercalate

/-- A Latin square `L` has an intercalate (a `2 × 2` Latin subsquare) when there exist distinct
rows `r₁ ≠ r₂` and distinct columns `c₁ ≠ c₂` whose entries satisfy `L r₁ c₁ = L r₂ c₂` and
`L r₁ c₂ = L r₂ c₁`. -/
def HasIntercalate {α : Type*} (L : LatinSquare α) : Prop :=
  ∃ r₁ r₂ c₁ c₂ : α, r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁

/-- Definitional unfolding of `LatinSquare.HasIntercalate`. -/
lemma hasIntercalate_def {α : Type*} (L : LatinSquare α) :
    L.HasIntercalate =
      (∃ r₁ r₂ c₁ c₂ : α, r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁) := rfl

/-- Characterization of `L.HasIntercalate` by existence of a `2 × 2` subsquare. -/
@[simp, grind =] lemma hasIntercalate_iff {α : Type*} {L : LatinSquare α} :
    L.HasIntercalate ↔
      ∃ r₁ r₂ c₁ c₂ : α, r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁ := Iff.rfl

private theorem Isotopism.hasIntercalate {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (h : L₁.HasIntercalate) : L₂.HasIntercalate := by
  rcases h with ⟨r₁, r₂, c₁, c₂, hr, hc, h₁, h₂⟩
  refine ⟨φ.rowEquiv r₁, φ.rowEquiv r₂, φ.colEquiv c₁, φ.colEquiv c₂,
    φ.rowEquiv.injective.ne hr, φ.colEquiv.injective.ne hc, ?_, ?_⟩
  · rw [← φ.map_apply, ← φ.map_apply, h₁]
  · rw [← φ.map_apply, ← φ.map_apply, h₂]

/-- An isotopism between Latin squares preserves the existence of an intercalate. -/
theorem Isotopism.hasIntercalate_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : L₁.HasIntercalate ↔ L₂.HasIntercalate :=
  ⟨φ.hasIntercalate, φ.symm.hasIntercalate⟩

/-- Isotopic Latin squares either both possess an intercalate or neither does. -/
theorem Isotopic.hasIntercalate_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (h : L₁.Isotopic L₂) : L₁.HasIntercalate ↔ L₂.HasIntercalate :=
  let ⟨φ⟩ := h
  φ.hasIntercalate_iff

/-- Positive witness on a nontrivial carrier: the addition Latin square on `ZMod 2` has an
intercalate. -/
theorem hasIntercalate_add_zmodTwo : (LatinSquare.add (ZMod 2)).HasIntercalate :=
  ⟨0, 1, 0, 1, by decide, by decide, by decide, by decide⟩

/-- In the addition Latin square of an abelian group `A`, any intercalate produces a nonzero
element of order `2`. -/
private theorem exists_ne_zero_add_self_eq_zero_of_hasIntercalate_add {A : Type*} [AddCommGroup A]
    (h : (LatinSquare.add A).HasIntercalate) : ∃ d : A, d ≠ 0 ∧ d + d = 0 := by
  rcases h with ⟨r₁, r₂, c₁, c₂, hr, _, h₁, h₂⟩
  simp only [add_apply] at h₁ h₂
  refine ⟨r₁ - r₂, sub_ne_zero.mpr hr, ?_⟩
  have hsub1 : r₁ - r₂ = c₂ - c₁ := sub_eq_sub_iff_add_eq_add.mpr (by rw [h₁, add_comm])
  have hsub2 : r₁ - r₂ = c₁ - c₂ := sub_eq_sub_iff_add_eq_add.mpr (by rw [h₂, add_comm])
  calc
    (r₁ - r₂) + (r₁ - r₂) = (c₂ - c₁) + (c₁ - c₂) := congrArg₂ (· + ·) hsub1 hsub2
    _ = 0 := by rw [sub_add_sub_cancel, sub_self]

/-- Negative witness on a nontrivial carrier: the addition Latin square on `ZMod 3` has no
intercalate. -/
theorem not_hasIntercalate_add_zmodThree : ¬ (LatinSquare.add (ZMod 3)).HasIntercalate := by
  intro h
  obtain ⟨d, hne, hadd⟩ := exists_ne_zero_add_self_eq_zero_of_hasIntercalate_add h
  fin_cases d
  · exact hne rfl
  · exact absurd hadd (by decide)
  · exact absurd hadd (by decide)

end Intercalate

/-! ### Canonical order-5 isotopy representatives -/

section Order5Reps

/-- Raw table of the non-cyclic canonical order-`5` Latin square `order5Rep 1`. -/
def order5RepOneTable : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![1, 0, 3, 4, 2]
  | 2 => ![2, 3, 4, 0, 1]
  | 3 => ![3, 4, 1, 2, 0]
  | 4 => ![4, 2, 0, 1, 3]

/-- Definitional unfolding of `LatinSquare.order5RepOneTable`. -/
lemma order5RepOneTable_def (i j : Fin 5) :
    order5RepOneTable i j =
      (![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1],
        ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]] : Fin 5 → Fin 5 → Fin 5) i j := by
  fin_cases i <;> rfl

/-- The table `order5RepOneTable` satisfies `IsLatinRectangle`. -/
theorem isLatinRectangle_order5RepOneTable : IsLatinRectangle order5RepOneTable := by
  refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases j <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The two canonical reduced order-`5` Latin squares on `Fin 5`: `order5Rep 0` is the cyclic
addition square on `Fin 5`, and `order5Rep 1` is the non-cyclic square with an intercalate at rows
`{0, 1}` and columns `{0, 1}`. -/
def order5Rep : Fin 2 → LatinSquare (Fin 5)
  | 0 => LatinSquare.add (Fin 5)
  | 1 => LatinSquare.ofIsLatinRectangle isLatinRectangle_order5RepOneTable

/-- Definitional unfolding of `LatinSquare.order5Rep` at `0`. -/
lemma order5Rep_zero_def : order5Rep 0 = LatinSquare.add (Fin 5) := rfl

/-- Definitional unfolding of `LatinSquare.order5Rep` at `1`. -/
lemma order5Rep_one_def :
    order5Rep 1 = LatinSquare.ofIsLatinRectangle isLatinRectangle_order5RepOneTable := rfl

/-- Evaluating `order5Rep 0` at `(i, j)` returns `i + j` in `Fin 5`. -/
@[simp, grind =] lemma order5Rep_zero_apply (i j : Fin 5) : order5Rep 0 i j = i + j := rfl

/-- Evaluating `order5Rep 1` at `(i, j)` returns `order5RepOneTable i j`. -/
@[simp, grind =] lemma order5Rep_one_apply (i j : Fin 5) :
    order5Rep 1 i j = order5RepOneTable i j := rfl

/-- Both canonical order-`5` representatives `order5Rep 0` and `order5Rep 1` are reduced at `0`. -/
theorem isReducedAt_order5Rep (k : Fin 2) : (order5Rep k).IsReducedAt 0 := by
  fin_cases k
  · exact isReducedAt_zero_add
  · refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl

/-- The cyclic order-`5` representative `order5Rep 0` contains no intercalate. -/
theorem not_hasIntercalate_order5Rep_zero : ¬ (order5Rep 0).HasIntercalate := by
  rw [order5Rep_zero_def]
  intro h
  obtain ⟨d, hne, hadd⟩ := exists_ne_zero_add_self_eq_zero_of_hasIntercalate_add h
  fin_cases d
  · exact hne rfl
  · exact absurd hadd (by decide)
  · exact absurd hadd (by decide)
  · exact absurd hadd (by decide)
  · exact absurd hadd (by decide)

/-- The non-cyclic order-`5` representative `order5Rep 1` contains an intercalate at rows `0, 1`
and columns `0, 1`. -/
theorem hasIntercalate_order5Rep_one : (order5Rep 1).HasIntercalate :=
  ⟨0, 1, 0, 1, by decide, by decide, rfl, rfl⟩

/-- The two canonical order-`5` representatives `order5Rep 0` and `order5Rep 1` are not isotopic. -/
theorem not_isotopic_order5Rep_zero_one : ¬ (order5Rep 0).Isotopic (order5Rep 1) := fun h ↦
  not_hasIntercalate_order5Rep_zero (h.hasIntercalate_iff.mpr hasIntercalate_order5Rep_one)

end Order5Reps

/-! ### Complete isotopy classification of order-5 Latin squares -/

section Order5Classification

private def permFin5 (v w : Fin 5 → Fin 5) (hvw : ∀ i, v (w i) = i) (hwv : ∀ i, w (v i) = i) :
    Equiv.Perm (Fin 5) :=
  ⟨v, w, hwv, hvw⟩

private lemma exists_perm_map_pair_zero_one {a b : Fin 5} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 := by
  let τ : Equiv.Perm (Fin 5) := Equiv.swap a 0
  let σ : Equiv.Perm (Fin 5) := τ.trans (Equiv.swap (τ b) 1)
  refine ⟨σ, ?_, ?_⟩
  · have hτb : τ b ≠ 0 := by
      intro h0
      exact hab (τ.injective (h0.trans (Equiv.swap_apply_left a 0).symm)).symm
    change Equiv.swap (τ b) 1 (τ a) = 0
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτb.symm (by decide)
  · change Equiv.swap (τ b) 1 (τ b) = 1
    exact Equiv.swap_apply_left _ _

private lemma row_ne {L : LatinSquare (Fin 5)} {r c c' : Fin 5} (h : c ≠ c') : L r c ≠ L r c' :=
  fun heq ↦ h (L.row_injective r heq)

private lemma col_ne {L : LatinSquare (Fin 5)} {r r' c : Fin 5} (h : r ≠ r') : L r c ≠ L r' c :=
  fun heq ↦ h (L.col_injective c heq)

private lemma ne_of_row_eq {L : LatinSquare (Fin 5)} {r c c' v : Fin 5}
    (hc : c ≠ c') (hv : L r c' = v) : L r c ≠ v :=
  hv ▸ row_ne hc

private lemma ne_of_col_eq {L : LatinSquare (Fin 5)} {r r' c v : Fin 5}
    (hr : r ≠ r') (hv : L r' c = v) : L r c ≠ v :=
  hv ▸ col_ne hr

private lemma fin5_eq_of_ne_four (a b c d e : Fin 5) {x : Fin 5}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d)
    (hcover : ∀ y : Fin 5, y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = e) : x = e := by
  rcases hcover x with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · exact absurd rfl hb
  · exact absurd rfl hc
  · exact absurd rfl hd
  · rfl

private lemma fin5_eq_or_of_ne_three (a b c d e : Fin 5) {x : Fin 5}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c)
    (hcover : ∀ y : Fin 5, y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = e) : x = d ∨ x = e := by
  rcases hcover x with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · exact absurd rfl hb
  · exact absurd rfl hc
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma row_val_of_four_cols_blocked {L : LatinSquare (Fin 5)} {r s c0 c1 c2 c3 c4 : Fin 5}
    (h0 : L r c0 ≠ s) (h1 : L r c1 ≠ s) (h2 : L r c2 ≠ s) (h3 : L r c3 ≠ s)
    (hcover : ∀ y : Fin 5, y = c0 ∨ y = c1 ∨ y = c2 ∨ y = c3 ∨ y = c4) : L r c4 = s := by
  obtain ⟨c, hc⟩ := L.row_surjective r s
  have hc4 : c = c4 := fin5_eq_of_ne_four c0 c1 c2 c3 c4
    (fun h ↦ h0 (h ▸ hc)) (fun h ↦ h1 (h ▸ hc)) (fun h ↦ h2 (h ▸ hc)) (fun h ↦ h3 (h ▸ hc)) hcover
  rwa [hc4] at hc

private lemma fin5_exists_pair_compl {x : Fin 5} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ u v : Fin 5, u ≠ v ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ x ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ x ∧
      ∀ w : Fin 5, w = 0 ∨ w = 1 ∨ w = x ∨ w = u ∨ w = v := by
  fin_cases x
  · exact absurd rfl hx0
  · exact absurd rfl hx1
  · exact ⟨3, 4, by decide⟩
  · exact ⟨2, 4, by decide⟩
  · exact ⟨2, 3, by decide⟩

private lemma fin5_exists_compl4 {x y : Fin 5}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyx : y ≠ x) :
    ∃ w : Fin 5, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ x ∧ w ≠ y ∧
      ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = x ∨ t = y ∨ t = w := by
  fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl hx0
    | exact absurd rfl hx1
    | exact absurd rfl hy0
    | exact absurd rfl hy1
    | exact absurd rfl hyx
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩

private lemma fin5_cover_five {x y z : Fin 5}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyx : y ≠ x)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∀ t : Fin 5, t = 1 ∨ t = x ∨ t = y ∨ t = z ∨ t = 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals first
    | exact absurd rfl hx0
    | exact absurd rfl hx1
    | exact absurd rfl hy0
    | exact absurd rfl hy1
    | exact absurd rfl hyx
    | exact absurd rfl hz0
    | exact absurd rfl hz1
    | exact absurd rfl hzx
    | exact absurd rfl hzy
    | decide

private lemma table_eq_of_rows {L : LatinSquare (Fin 5)} (r0 r1 r2 r3 r4 : Fin 5 → Fin 5)
    (h0 : ∀ j, L 0 j = r0 j) (h1 : ∀ j, L 1 j = r1 j) (h2 : ∀ j, L 2 j = r2 j)
    (h3 : ∀ j, L 3 j = r3 j) (h4 : ∀ j, L 4 j = r4 j) (i j : Fin 5) :
    L i j = ![r0, r1, r2, r3, r4] i j := by
  fin_cases i
  · exact h0 j
  · exact h1 j
  · exact h2 j
  · exact h3 j
  · exact h4 j

private lemma row_eq_vec {L : LatinSquare (Fin 5)} {i : Fin 5} {a b c d e : Fin 5}
    (h0 : L i 0 = a) (h1 : L i 1 = b) (h2 : L i 2 = c) (h3 : L i 3 = d) (h4 : L i 4 = e)
    (j : Fin 5) : L i j = ![a, b, c, d, e] j := by
  fin_cases j <;> assumption

private theorem isotopic_order5Rep_of_table {L : LatinSquare (Fin 5)} {k : Fin 2}
    (T : Fin 5 → Fin 5 → Fin 5) (hLT : ∀ i j, L i j = T i j)
    (σR σC σS : Equiv.Perm (Fin 5))
    (hmap : ∀ i j, σS (T i j) = order5Rep k (σR i) (σC j)) :
    L.Isotopic (order5Rep k) :=
  ⟨⟨σR, σC, σS, fun i j ↦ by rw [hLT i j, hmap i j]⟩⟩

private theorem exists_isotopic_reduced_row1_intercalate {L : LatinSquare (Fin 5)}
    (hI : L.HasIntercalate) :
    ∃ N : LatinSquare (Fin 5),
      L.Isotopic N ∧ N.IsReducedAt 0 ∧
        N 1 0 = 1 ∧ N 1 1 = 0 ∧ N 1 2 = 3 ∧ N 1 3 = 4 ∧ N 1 4 = 2 := by
  rcases hI with ⟨r₁, r₂, c₁, c₂, hr, hc, h₁, h₂⟩
  obtain ⟨σR, hσR₁, hσR₂⟩ := exists_perm_map_pair_zero_one hr
  obtain ⟨σC, hσC₁, hσC₂⟩ := exists_perm_map_pair_zero_one hc
  have hσR₁' : σR.symm 0 = r₁ := σR.symm_apply_eq.mpr hσR₁.symm
  have hσR₂' : σR.symm 1 = r₂ := σR.symm_apply_eq.mpr hσR₂.symm
  have hσC₁' : σC.symm 0 = c₁ := σC.symm_apply_eq.mpr hσC₁.symm
  have hσC₂' : σC.symm 1 = c₂ := σC.symm_apply_eq.mpr hσC₂.symm
  let M : LatinSquare (Fin 5) := L.isotopicMap σR σC (Equiv.refl (Fin 5))
  have hM00 : M 0 0 = L r₁ c₁ := by simp [M, hσR₁', hσC₁']
  have hM01 : M 0 1 = L r₁ c₂ := by simp [M, hσR₁', hσC₂']
  have hM10 : M 1 0 = L r₂ c₁ := by simp [M, hσR₂', hσC₁']
  have hM11 : M 1 1 = L r₂ c₂ := by simp [M, hσR₂', hσC₂']
  let N₀ : LatinSquare (Fin 5) := M.reduceAt 0
  have hLN₀ : L.Isotopic N₀ := (L.isotopic_isotopicMap σR σC (Equiv.refl _)).trans
    ⟨M.isotopismReduceAt 0⟩
  have hN₀_red : N₀.IsReducedAt 0 := M.isReducedAt_reduceAt 0
  have hN₀11 : N₀ 1 1 = 0 := by
    change M.ldiv 0 (M (M.rdiv (M 0 1) 0) 1) = 0
    have hrdiv : M.rdiv (M 0 1) 0 = 1 :=
      M.rdiv_eq_iff.mpr (by rw [hM10, hM01, h₂])
    rw [hrdiv, hM11, ← h₁, ← hM00, M.ldiv_apply]
  have hN₀12_cases : N₀ 1 2 = 3 ∨ N₀ 1 2 = 4 := fin5_eq_or_of_ne_three 0 1 2 3 4
    (ne_of_row_eq (by decide) hN₀11)
    (ne_of_row_eq (by decide) (hN₀_red.2 1))
    (ne_of_col_eq (by decide) (hN₀_red.1 2)) (by decide)
  have hstep : ∃ N : LatinSquare (Fin 5),
      L.Isotopic N ∧ N.IsReducedAt 0 ∧ N 1 1 = 0 ∧ N 1 2 = 3 := by
    rcases hN₀12_cases with h3 | h4
    · exact ⟨N₀, hLN₀, hN₀_red, hN₀11, h3⟩
    · refine ⟨N₀.conjIsotopism (Equiv.swap 3 4), hLN₀.trans (N₀.isotopic_conjIsotopism _),
        hN₀_red.conjIsotopism (by decide), ?_, ?_⟩
      · have hsw1 : (Equiv.swap (3 : Fin 5) 4) 1 = 1 := by decide
        have hsw0 : (Equiv.swap (3 : Fin 5) 4) 0 = 0 := by decide
        simp [hsw1, hN₀11, hsw0]
      · have hsw1 : (Equiv.swap (3 : Fin 5) 4) 1 = 1 := by decide
        have hsw2 : (Equiv.swap (3 : Fin 5) 4) 2 = 2 := by decide
        simp [hsw1, hsw2, h4]
  rcases hstep with ⟨N, hLN, hNred, hN11, hN12⟩
  have hN13 : N 1 3 = 4 := by
    have hne2 : N 1 3 ≠ 2 := by
      intro h2
      have h14_4 : N 1 4 = 4 := fin5_eq_of_ne_four 0 1 2 3 4
        (ne_of_row_eq (by decide) hN11)
        (ne_of_row_eq (by decide) (hNred.2 1))
        (ne_of_row_eq (by decide) h2)
        (ne_of_row_eq (by decide) hN12) (by decide)
      exact ne_of_col_eq (by decide) (hNred.1 4) h14_4
    exact fin5_eq_of_ne_four 0 1 2 3 4
      (ne_of_row_eq (by decide) hN11)
      (ne_of_row_eq (by decide) (hNred.2 1))
      hne2
      (ne_of_row_eq (by decide) hN12) (by decide)
  have hN14 : N 1 4 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
    (ne_of_row_eq (by decide) hN11)
    (ne_of_row_eq (by decide) (hNred.2 1))
    (ne_of_row_eq (by decide) hN12)
    (ne_of_row_eq (by decide) hN13) (by decide)
  exact ⟨N, hLN, hNred, hNred.2 1, hN11, hN12, hN13, hN14⟩

private theorem isotopic_order5Rep_one_of_row1 {L : LatinSquare (Fin 5)}
    (hred : L.IsReducedAt 0)
    (h10 : L 1 0 = 1) (h11 : L 1 1 = 0) (h12 : L 1 2 = 3) (h13 : L 1 3 = 4) (h14 : L 1 4 = 2) :
    L.Isotopic (order5Rep 1) := by
  have h00 : L 0 0 = 0 := hred.1 0
  have h01 : L 0 1 = 1 := hred.1 1
  have h02 : L 0 2 = 2 := hred.1 2
  have h03 : L 0 3 = 3 := hred.1 3
  have h04 : L 0 4 = 4 := hred.1 4
  have h20 : L 2 0 = 2 := hred.2 2
  have h30 : L 3 0 = 3 := hred.2 3
  have h40 : L 4 0 = 4 := hred.2 4
  have hrow0 : ∀ j, L 0 j = ![0, 1, 2, 3, 4] j := row_eq_vec h00 h01 h02 h03 h04
  have hrow1 : ∀ j, L 1 j = ![1, 0, 3, 4, 2] j := row_eq_vec h10 h11 h12 h13 h14
  have h21_cases : L 2 1 = 3 ∨ L 2 1 = 4 := fin5_eq_or_of_ne_three 0 1 2 3 4
    (ne_of_col_eq (by decide) h11)
    (ne_of_col_eq (by decide) h01)
    (ne_of_row_eq (by decide) h20) (by decide)
  rcases h21_cases with h21 | h21
  · have h41 : L 4 1 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
      (ne_of_col_eq (by decide) h11)
      (ne_of_col_eq (by decide) h01)
      (ne_of_col_eq (by decide) h21)
      (ne_of_row_eq (by decide) h40) (by decide)
    have h31 : L 3 1 = 4 := fin5_eq_of_ne_four 0 1 2 3 4
      (ne_of_col_eq (by decide) h11)
      (ne_of_col_eq (by decide) h01)
      (ne_of_col_eq (by decide) h41)
      (ne_of_col_eq (by decide) h21) (by decide)
    have h22 : L 2 2 = 4 := row_val_of_four_cols_blocked (c0 := 0) (c1 := 1) (c2 := 3) (c3 := 4)
      (by rw [h20]; decide) (by rw [h21]; decide)
      (ne_of_col_eq (by decide) h13) (ne_of_col_eq (by decide) h04) (by decide)
    have h23_cases : L 2 3 = 0 ∨ L 2 3 = 1 := fin5_eq_or_of_ne_three 2 3 4 0 1
      (ne_of_row_eq (by decide) h20)
      (ne_of_row_eq (by decide) h21)
      (ne_of_row_eq (by decide) h22) (by decide)
    rcases h23_cases with h23 | h23
    · have h24 : L 2 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_row_eq (by decide) h23) (ne_of_row_eq (by decide) h20)
        (ne_of_row_eq (by decide) h21) (ne_of_row_eq (by decide) h22) (by decide)
      have h34 : L 3 4 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h14)
        (ne_of_row_eq (by decide) h30) (ne_of_col_eq (by decide) h04) (by decide)
      have h44 : L 4 4 = 3 := fin5_eq_of_ne_four 0 1 2 4 3
        (ne_of_col_eq (by decide) h34) (ne_of_col_eq (by decide) h24)
        (ne_of_col_eq (by decide) h14) (ne_of_col_eq (by decide) h04) (by decide)
      have h43 : L 4 3 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h23) (ne_of_row_eq (by decide) h41)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h33 : L 3 3 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h43)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h32 : L 3 2 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_row_eq (by decide) h34) (ne_of_col_eq (by decide) h02)
        (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h22) (by decide)
      have h42 : L 4 2 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_col_eq (by decide) h32) (ne_of_col_eq (by decide) h02)
        (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h22) (by decide)
      have hL_eq : L = order5Rep 1 := by
        ext i j
        have htab := table_eq_of_rows ![0, 1, 2, 3, 4] ![1, 0, 3, 4, 2] ![2, 3, 4, 0, 1]
          ![3, 4, 1, 2, 0] ![4, 2, 0, 1, 3] hrow0 hrow1
          (row_eq_vec h20 h21 h22 h23 h24)
          (row_eq_vec h30 h31 h32 h33 h34)
          (row_eq_vec h40 h41 h42 h43 h44) i j
        rw [htab]
        fin_cases i <;> fin_cases j <;> rfl
      rw [hL_eq]
      exact Isotopic.refl _
    · have h24 : L 2 4 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_row_eq (by decide) h23) (ne_of_row_eq (by decide) h20)
        (ne_of_row_eq (by decide) h21) (ne_of_row_eq (by decide) h22) (by decide)
      have h34 : L 3 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h14)
        (ne_of_row_eq (by decide) h30) (ne_of_col_eq (by decide) h04) (by decide)
      have h44 : L 4 4 = 3 := fin5_eq_of_ne_four 0 1 2 4 3
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h34)
        (ne_of_col_eq (by decide) h14) (ne_of_col_eq (by decide) h04) (by decide)
      have h43 : L 4 3 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_col_eq (by decide) h23) (ne_of_row_eq (by decide) h41)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h33 : L 3 3 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_col_eq (by decide) h43) (ne_of_col_eq (by decide) h23)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h32 : L 3 2 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_row_eq (by decide) h34) (ne_of_col_eq (by decide) h02)
        (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h22) (by decide)
      have h42 : L 4 2 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h32) (ne_of_col_eq (by decide) h02)
        (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h22) (by decide)
      let σ : Equiv.Perm (Fin 5) := permFin5 ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3]
        (by decide) (by decide)
      let τ : Equiv.Perm (Fin 5) := permFin5 ![0, 1, 3, 2, 4] ![0, 1, 3, 2, 4]
        (by decide) (by decide)
      refine isotopic_order5Rep_of_table
        ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 1, 0], ![3, 4, 0, 2, 1], ![4, 2, 1, 0, 3]]
        (table_eq_of_rows _ _ _ _ _ hrow0 hrow1
          (row_eq_vec h20 h21 h22 h23 h24)
          (row_eq_vec h30 h31 h32 h33 h34)
          (row_eq_vec h40 h41 h42 h43 h44))
        σ σ τ (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  · have h31 : L 3 1 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
      (ne_of_col_eq (by decide) h11) (ne_of_col_eq (by decide) h01)
      (ne_of_row_eq (by decide) h30) (ne_of_col_eq (by decide) h21) (by decide)
    have h41 : L 4 1 = 3 := fin5_eq_of_ne_four 0 1 2 4 3
      (ne_of_col_eq (by decide) h11) (ne_of_col_eq (by decide) h01)
      (ne_of_col_eq (by decide) h31) (ne_of_col_eq (by decide) h21) (by decide)
    have h24 : L 2 4 = 3 := row_val_of_four_cols_blocked (c0 := 0) (c1 := 1) (c2 := 2) (c3 := 3)
      (by rw [h20]; decide) (by rw [h21]; decide)
      (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h03) (by decide)
    have h32 : L 3 2 = 4 := row_val_of_four_cols_blocked (c0 := 0) (c1 := 1) (c2 := 3) (c3 := 4)
      (by rw [h30]; decide) (by rw [h31]; decide)
      (ne_of_col_eq (by decide) h13) (ne_of_col_eq (by decide) h04) (by decide)
    have h22_cases : L 2 2 = 0 ∨ L 2 2 = 1 := fin5_eq_or_of_ne_three 2 3 4 0 1
      (ne_of_row_eq (by decide) h20)
      (ne_of_row_eq (by decide) h24)
      (ne_of_row_eq (by decide) h21) (by decide)
    rcases h22_cases with h22 | h22
    · have h23 : L 2 3 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_row_eq (by decide) h22) (ne_of_row_eq (by decide) h20)
        (ne_of_row_eq (by decide) h24) (ne_of_row_eq (by decide) h21) (by decide)
      have h42 : L 4 2 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h22) (ne_of_col_eq (by decide) h02)
        (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h32) (by decide)
      have h44 : L 4 4 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_row_eq (by decide) h42) (ne_of_col_eq (by decide) h14)
        (ne_of_row_eq (by decide) h41) (ne_of_row_eq (by decide) h40) (by decide)
      have h43 : L 4 3 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_row_eq (by decide) h44) (ne_of_row_eq (by decide) h42)
        (ne_of_row_eq (by decide) h41) (ne_of_row_eq (by decide) h40) (by decide)
      have h33 : L 3 3 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h43)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h34 : L 3 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h44) (ne_of_col_eq (by decide) h14)
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h04) (by decide)
      let σ : Equiv.Perm (Fin 5) := permFin5 ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3]
        (by decide) (by decide)
      let τ : Equiv.Perm (Fin 5) := permFin5 ![0, 1, 4, 3, 2] ![0, 1, 4, 3, 2]
        (by decide) (by decide)
      refine isotopic_order5Rep_of_table
        ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 4, 0, 1, 3], ![3, 2, 4, 0, 1], ![4, 3, 1, 2, 0]]
        (table_eq_of_rows _ _ _ _ _ hrow0 hrow1
          (row_eq_vec h20 h21 h22 h23 h24)
          (row_eq_vec h30 h31 h32 h33 h34)
          (row_eq_vec h40 h41 h42 h43 h44))
        σ τ σ (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    · have h23 : L 2 3 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_row_eq (by decide) h22) (ne_of_row_eq (by decide) h20)
        (ne_of_row_eq (by decide) h24) (ne_of_row_eq (by decide) h21) (by decide)
      have h42 : L 4 2 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_col_eq (by decide) h22) (ne_of_col_eq (by decide) h02)
        (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h32) (by decide)
      have h44 : L 4 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_row_eq (by decide) h42) (ne_of_col_eq (by decide) h14)
        (ne_of_row_eq (by decide) h41) (ne_of_row_eq (by decide) h40) (by decide)
      have h43 : L 4 3 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_row_eq (by decide) h42) (ne_of_row_eq (by decide) h44)
        (ne_of_row_eq (by decide) h41) (ne_of_row_eq (by decide) h40) (by decide)
      have h33 : L 3 3 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h43)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h34 : L 3 4 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
        (ne_of_col_eq (by decide) h44) (ne_of_col_eq (by decide) h14)
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h04) (by decide)
      let τ : Equiv.Perm (Fin 5) := permFin5 ![1, 0, 3, 4, 2] ![1, 0, 4, 2, 3]
        (by decide) (by decide)
      refine isotopic_order5Rep_of_table
        ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 4, 1, 0, 3], ![3, 2, 4, 1, 0], ![4, 3, 0, 2, 1]]
        (table_eq_of_rows _ _ _ _ _ hrow0 hrow1
          (row_eq_vec h20 h21 h22 h23 h24)
          (row_eq_vec h30 h31 h32 h33 h34)
          (row_eq_vec h40 h41 h42 h43 h44))
        (Equiv.refl _) τ τ (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)

private theorem exists_isotopic_reduced_row1_cyclic {L : LatinSquare (Fin 5)}
    (hnoI : ¬ L.HasIntercalate) :
    ∃ N : LatinSquare (Fin 5),
      L.Isotopic N ∧ N.IsReducedAt 0 ∧ ¬ N.HasIntercalate ∧
        N 1 0 = 1 ∧ N 1 1 = 2 ∧ N 1 2 = 3 ∧ N 1 3 = 4 ∧ N 1 4 = 0 := by
  let M : LatinSquare (Fin 5) := L.reduceAt 0
  have hLM : L.Isotopic M := ⟨L.isotopismReduceAt 0⟩
  have hMred : M.IsReducedAt 0 := L.isReducedAt_reduceAt 0
  have hMnoI : ¬ M.HasIntercalate := fun h ↦ hnoI (hLM.hasIntercalate_iff.mpr h)
  have hfix : ∀ a : Fin 5, M 1 a ≠ a := fun a h ↦
    (by decide : (1 : Fin 5) ≠ 0) (M.col_injective a (h.trans (hMred.1 a).symm))
  have hno2 : ∀ a b : Fin 5, a ≠ b → ¬ (M 1 a = b ∧ M 1 b = a) := fun a b hab ⟨h1, h2⟩ ↦
    hMnoI ⟨0, 1, a, b, by decide, hab, by rw [hMred.1 a, h2], by rw [hMred.1 b, h1]⟩
  set x : Fin 5 := M 1 1
  have hx0 : x ≠ 0 := fun h ↦ hno2 0 1 (by decide) ⟨hMred.2 1, h⟩
  have hx1 : x ≠ 1 := hfix 1
  set y : Fin 5 := M 1 x
  have hy1 : y ≠ 1 := fun h ↦ hx0 (M.row_injective 1 (h.trans (hMred.2 1).symm))
  have hyx : y ≠ x := hfix x
  have hy0 : y ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv, hu0, hu1, hux, hv0, hv1, hvx, hcover⟩ := fin5_exists_pair_compl hx0 hx1
    have hMu : M 1 u = v := fin5_eq_of_ne_four 0 1 x u v
      (fun h ↦ hux (M.row_injective 1 (h.trans h0.symm)))
      (fun h ↦ hu0 (M.row_injective 1 (h.trans (hMred.2 1).symm)))
      (fun h ↦ hu1 (M.row_injective 1 h))
      (hfix u) hcover
    have hMv : M 1 v = u := fin5_eq_of_ne_four 0 1 x v u
      (fun h ↦ hvx (M.row_injective 1 (h.trans h0.symm)))
      (fun h ↦ hv0 (M.row_injective 1 (h.trans (hMred.2 1).symm)))
      (fun h ↦ hv1 (M.row_injective 1 h))
      (hfix v) (fun w ↦ by rcases hcover w with rfl | rfl | rfl | rfl | rfl <;> tauto)
    exact hno2 u v huv ⟨hMu, hMv⟩
  set z : Fin 5 := M 1 y
  have hz1 : z ≠ 1 := fun h ↦ hy0 (M.row_injective 1 (h.trans (hMred.2 1).symm))
  have hzx : z ≠ x := fun h ↦ hy1 (M.row_injective 1 h)
  have hzy : z ≠ y := hfix y
  have hz0 : z ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw1, hwx, hwy, hcover⟩ := fin5_exists_compl4 hx0 hx1 hy0 hy1 hyx
    have hMw : M 1 w = w := fin5_eq_of_ne_four 0 1 x y w
      (fun h ↦ hwy (M.row_injective 1 (h.trans h0.symm)))
      (fun h ↦ hw0 (M.row_injective 1 (h.trans (hMred.2 1).symm)))
      (fun h ↦ hw1 (M.row_injective 1 h))
      (fun h ↦ hwx (M.row_injective 1 h)) hcover
    exact hfix w hMw
  have hMz : M 1 z = 0 := fin5_eq_of_ne_four 1 x y z 0
    (fun h ↦ hz0 (M.row_injective 1 (h.trans (hMred.2 1).symm)))
    (fun h ↦ hz1 (M.row_injective 1 h))
    (fun h ↦ hzx (M.row_injective 1 h))
    (hfix z) (fin5_cover_five hx0 hx1 hy0 hy1 hyx hz0 hz1 hzx hzy)
  let f : Fin 5 → Fin 5 := ![0, 1, x, y, z]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    all_goals first
      | rfl
      | exact absurd hab (by decide)
      | exact absurd hab hx0.symm
      | exact absurd hab hx0
      | exact absurd hab hx1.symm
      | exact absurd hab hx1
      | exact absurd hab hy0.symm
      | exact absurd hab hy0
      | exact absurd hab hy1.symm
      | exact absurd hab hy1
      | exact absurd hab hyx.symm
      | exact absurd hab hyx
      | exact absurd hab hz0.symm
      | exact absurd hab hz0
      | exact absurd hab hz1.symm
      | exact absurd hab hz1
      | exact absurd hab hzx.symm
      | exact absurd hab hzx
      | exact absurd hab hzy.symm
      | exact absurd hab hzy
  let σ : Equiv.Perm (Fin 5) :=
    (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).symm
  have hσ_symm : ∀ i, σ.symm i = f i := fun _ ↦ rfl
  have hσ0 : σ 0 = 0 := σ.eq_symm_apply.mp rfl
  have hσx : σ x = 2 := σ.eq_symm_apply.mp rfl
  have hσy : σ y = 3 := σ.eq_symm_apply.mp rfl
  have hσz : σ z = 4 := σ.eq_symm_apply.mp rfl
  let N : LatinSquare (Fin 5) := M.conjIsotopism σ
  have hMN : M.Isotopic N := M.isotopic_conjIsotopism σ
  have hLN : L.Isotopic N := hLM.trans hMN
  have hNred : N.IsReducedAt 0 := hMred.conjIsotopism hσ0
  have hNnoI : ¬ N.HasIntercalate := fun h ↦ hMnoI (hMN.hasIntercalate_iff.mpr h)
  refine ⟨N, hLN, hNred, hNnoI, hNred.2 1, ?_, ?_, ?_, ?_⟩
  · simp [N, hσ_symm, f, x, hσx]
  · simp [N, hσ_symm, f, y, hσy]
  · simp [N, hσ_symm, f, z, hσz]
  · simp [N, hσ_symm, f, hMz, hσ0]

private theorem eq_order5Rep_zero_of_row1_not_hasIntercalate {L : LatinSquare (Fin 5)}
    (hred : L.IsReducedAt 0) (hnoI : ¬ L.HasIntercalate)
    (h10 : L 1 0 = 1) (h11 : L 1 1 = 2) (h12 : L 1 2 = 3) (h13 : L 1 3 = 4) (h14 : L 1 4 = 0) :
    L = order5Rep 0 := by
  have h00 : L 0 0 = 0 := hred.1 0
  have h01 : L 0 1 = 1 := hred.1 1
  have h02 : L 0 2 = 2 := hred.1 2
  have h03 : L 0 3 = 3 := hred.1 3
  have h04 : L 0 4 = 4 := hred.1 4
  have h20 : L 2 0 = 2 := hred.2 2
  have h30 : L 3 0 = 3 := hred.2 3
  have h40 : L 4 0 = 4 := hred.2 4
  have h21_ne0 : L 2 1 ≠ 0 := by
    intro h21
    have h31 : L 3 1 = 4 := fin5_eq_of_ne_four 0 1 2 3 4
      (ne_of_col_eq (by decide) h21) (ne_of_col_eq (by decide) h01)
      (ne_of_col_eq (by decide) h11) (ne_of_row_eq (by decide) h30) (by decide)
    have h41 : L 4 1 = 3 := fin5_eq_of_ne_four 0 1 2 4 3
      (ne_of_col_eq (by decide) h21) (ne_of_col_eq (by decide) h01)
      (ne_of_col_eq (by decide) h11) (ne_of_col_eq (by decide) h31) (by decide)
    exact hnoI ⟨3, 4, 0, 1, by decide, by decide, by rw [h30, h41], by rw [h31, h40]⟩
  have h21_ne4 : L 2 1 ≠ 4 := by
    intro h21
    have h22_ne0 : L 2 2 ≠ 0 := fun h22 ↦
      hnoI ⟨0, 2, 0, 2, by decide, by decide, by rw [h00, h22], by rw [h02, h20]⟩
    have h22 : L 2 2 = 1 := fin5_eq_of_ne_four 0 2 3 4 1 h22_ne0
      (ne_of_row_eq (by decide) h20) (ne_of_col_eq (by decide) h12)
      (ne_of_row_eq (by decide) h21) (by decide)
    have h23 : L 2 3 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
      (ne_of_row_eq (by decide) h22) (ne_of_row_eq (by decide) h20)
      (ne_of_col_eq (by decide) h03) (ne_of_row_eq (by decide) h21) (by decide)
    have h24 : L 2 4 = 3 := fin5_eq_of_ne_four 0 1 2 4 3
      (ne_of_row_eq (by decide) h23) (ne_of_row_eq (by decide) h22)
      (ne_of_row_eq (by decide) h20) (ne_of_row_eq (by decide) h21) (by decide)
    have h33_cases : L 3 3 = 1 ∨ L 3 3 = 2 := fin5_eq_or_of_ne_three 0 3 4 1 2
      (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h03)
      (ne_of_col_eq (by decide) h13) (by decide)
    rcases h33_cases with h33 | h33
    · have h43 : L 4 3 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h33)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h34 : L 3 4 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_col_eq (by decide) h14) (ne_of_row_eq (by decide) h33)
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h04) (by decide)
      have h44 : L 4 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h14) (ne_of_col_eq (by decide) h34)
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h04) (by decide)
      exact hnoI ⟨3, 4, 3, 4, by decide, by decide, by rw [h33, h44], by rw [h34, h43]⟩
    · have h43 : L 4 3 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h33)
        (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
      have h34 : L 3 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
        (ne_of_col_eq (by decide) h14) (ne_of_row_eq (by decide) h33)
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h04) (by decide)
      have h44 : L 4 4 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
        (ne_of_col_eq (by decide) h14) (ne_of_col_eq (by decide) h34)
        (ne_of_col_eq (by decide) h24) (ne_of_col_eq (by decide) h04) (by decide)
      exact hnoI ⟨3, 4, 3, 4, by decide, by decide, by rw [h33, h44], by rw [h34, h43]⟩
  have h21 : L 2 1 = 3 := fin5_eq_of_ne_four 0 1 2 4 3 h21_ne0
    (ne_of_col_eq (by decide) h01) (ne_of_col_eq (by decide) h11) h21_ne4 (by decide)
  have h22 : L 2 2 = 4 := row_val_of_four_cols_blocked (c0 := 0) (c1 := 1) (c2 := 3) (c3 := 4)
    (by rw [h20]; decide) (by rw [h21]; decide)
    (ne_of_col_eq (by decide) h13) (ne_of_col_eq (by decide) h04) (by decide)
  have h24 : L 2 4 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
    (ne_of_col_eq (by decide) h14) (ne_of_row_eq (by decide) h20)
    (ne_of_row_eq (by decide) h21) (ne_of_row_eq (by decide) h22) (by decide)
  have h23 : L 2 3 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
    (ne_of_row_eq (by decide) h24) (ne_of_row_eq (by decide) h20)
    (ne_of_row_eq (by decide) h21) (ne_of_row_eq (by decide) h22) (by decide)
  have h41 : L 4 1 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
    (ne_of_col_eq (by decide) h01) (ne_of_col_eq (by decide) h11)
    (ne_of_col_eq (by decide) h21) (ne_of_row_eq (by decide) h40) (by decide)
  have h31 : L 3 1 = 4 := fin5_eq_of_ne_four 0 1 2 3 4
    (ne_of_col_eq (by decide) h41) (ne_of_col_eq (by decide) h01)
    (ne_of_col_eq (by decide) h11) (ne_of_col_eq (by decide) h21) (by decide)
  have h34 : L 3 4 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
    (ne_of_col_eq (by decide) h14) (ne_of_col_eq (by decide) h24)
    (ne_of_row_eq (by decide) h30) (ne_of_col_eq (by decide) h04) (by decide)
  have h44 : L 4 4 = 3 := fin5_eq_of_ne_four 0 1 2 4 3
    (ne_of_col_eq (by decide) h14) (ne_of_col_eq (by decide) h24)
    (ne_of_col_eq (by decide) h34) (ne_of_col_eq (by decide) h04) (by decide)
  have h33 : L 3 3 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
    (ne_of_col_eq (by decide) h23) (ne_of_row_eq (by decide) h34)
    (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
  have h43 : L 4 3 = 2 := fin5_eq_of_ne_four 0 1 3 4 2
    (ne_of_col_eq (by decide) h23) (ne_of_col_eq (by decide) h33)
    (ne_of_col_eq (by decide) h03) (ne_of_col_eq (by decide) h13) (by decide)
  have h32 : L 3 2 = 0 := fin5_eq_of_ne_four 1 2 3 4 0
    (ne_of_row_eq (by decide) h33) (ne_of_col_eq (by decide) h02)
    (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h22) (by decide)
  have h42 : L 4 2 = 1 := fin5_eq_of_ne_four 0 2 3 4 1
    (ne_of_col_eq (by decide) h32) (ne_of_col_eq (by decide) h02)
    (ne_of_col_eq (by decide) h12) (ne_of_col_eq (by decide) h22) (by decide)
  ext i j
  have htab := table_eq_of_rows ![0, 1, 2, 3, 4] ![1, 2, 3, 4, 0] ![2, 3, 4, 0, 1]
    ![3, 4, 0, 1, 2] ![4, 0, 1, 2, 3]
    (row_eq_vec h00 h01 h02 h03 h04)
    (row_eq_vec h10 h11 h12 h13 h14)
    (row_eq_vec h20 h21 h22 h23 h24)
    (row_eq_vec h30 h31 h32 h33 h34)
    (row_eq_vec h40 h41 h42 h43 h44) i j
  rw [htab]
  fin_cases i <;> fin_cases j <;> rfl

/-- Every Latin square of order `5` on `Fin 5` is isotopic to either `order5Rep 0` (when
intercalate-free) or `order5Rep 1` (when containing an intercalate). -/
theorem exists_isotopic_order5Rep (L : LatinSquare (Fin 5)) :
    ∃ k : Fin 2, L.Isotopic (order5Rep k) := by
  by_cases hI : L.HasIntercalate
  · obtain ⟨N, hLN, hNred, h10, h11, h12, h13, h14⟩ :=
      exists_isotopic_reduced_row1_intercalate hI
    exact ⟨1, hLN.trans (isotopic_order5Rep_one_of_row1 hNred h10 h11 h12 h13 h14)⟩
  · obtain ⟨N, hLN, hNred, hNnoI, h10, h11, h12, h13, h14⟩ :=
      exists_isotopic_reduced_row1_cyclic hI
    have hNeq : N = order5Rep 0 :=
      eq_order5Rep_zero_of_row1_not_hasIntercalate hNred hNnoI h10 h11 h12 h13 h14
    exact ⟨0, hNeq ▸ hLN⟩

/-- Complete isotopy classification of Latin squares on `Fin 5`: every `L : LatinSquare (Fin 5)` is
isotopic to a unique canonical representative `order5Rep k` (`k : Fin 2`). -/
theorem existsUnique_isotopic_order5Rep (L : LatinSquare (Fin 5)) :
    ∃! k : Fin 2, L.Isotopic (order5Rep k) := by
  obtain ⟨k, hk⟩ := exists_isotopic_order5Rep L
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  have hjk : (order5Rep j).Isotopic (order5Rep k) := hj.symm.trans hk
  fin_cases j <;> fin_cases k
  · rfl
  · exact absurd hjk not_isotopic_order5Rep_zero_one
  · exact absurd hjk.symm not_isotopic_order5Rep_zero_one
  · rfl

/-- Complete isotopy classification on any `5`-element finite carrier `α`: every `L : LatinSquare α`
is isotopic to a unique canonical representative `order5Rep k` (`k : Fin 2`). -/
theorem existsUnique_isotopic_order5Rep_of_card_eq {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 5) (L : LatinSquare α) :
    ∃! k : Fin 2, L.Isotopic (order5Rep k) := by
  let e : α ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let L' : LatinSquare (Fin 5) :=
    ⟨fun i j ↦ e (L (e.symm i) (e.symm j)),
      fun i ↦ e.bijective.comp ((L.row_bijective (e.symm i)).comp e.symm.bijective),
      fun j ↦ e.bijective.comp ((L.col_bijective (e.symm j)).comp e.symm.bijective)⟩
  have hLL' : L.Isotopic L' := ⟨⟨e, e, e, fun i j ↦ by simp [L']⟩⟩
  obtain ⟨k, hk, huniq⟩ := existsUnique_isotopic_order5Rep L'
  exact ⟨k, hLL'.trans hk, fun j hj ↦ huniq j (hLL'.symm.trans hj)⟩

end Order5Classification

end LatinSquare
