module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Hales--Jewett Numbers and Combinatorial-Line Ramsey Thresholds

This module defines the combinatorial-line Ramsey predicate `Combinatorics.IsLineRamsey` and the
classical Hales--Jewett numbers `Combinatorics.halesJewett` (`HJ(t, r)`) on standard finite
hypercubes `Fin n → Fin t`, establishing finitary attainment, dimensional persistence, alphabet and
palette monotonicity, and exact boundary values including `HJ(2, 2) = 2`.

## Main declarations

- `Combinatorics.IsLineRamsey`, `Combinatorics.halesJewett`: combinatorial-line Ramsey predicate on
  `Fin n → α` and the classical Hales--Jewett number `HJ(t, r)`.
- `Combinatorics.not_isLineRamsey_zero`, `Combinatorics.IsLineRamsey.mono_dim`,
  `Combinatorics.IsLineRamsey.of_leftInverse_alphabet`,
  `Combinatorics.IsLineRamsey.of_injective_color`, `Combinatorics.isLineRamsey_congr`: dimensional
  persistence, alphabet-retraction transfer, palette-injection transfer, and bijection invariance.
- `Combinatorics.exists_isLineRamsey`, `Combinatorics.isLineRamsey_halesJewett`,
  `Combinatorics.halesJewett_le_iff`, `Combinatorics.lt_halesJewett_iff`,
  `Combinatorics.one_le_halesJewett`, `Combinatorics.halesJewett_mono_left`,
  `Combinatorics.halesJewett_mono_right`: finitary attainment, exact threshold equivalences,
  positivity, and parameter monotonicity.
- `Combinatorics.halesJewett_zero_right`, `Combinatorics.halesJewett_zero_left`,
  `Combinatorics.halesJewett_one_left`, `Combinatorics.halesJewett_one_right`,
  `Combinatorics.halesJewett_two_two`: exact boundary values and `HJ(2, 2) = 2`.

## References

* A. W. Hales and R. I. Jewett, *Regularity and positional games*,
  Trans. Amer. Math. Soc. 106 (1963), 222--229.
* R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*,
  2nd ed., Wiley, 1990.
-/

public section

universe u u' v v'

namespace Combinatorics

section Definitions

/-- Dimension `n` is *line-Ramsey* for alphabet `α` and color type `κ` if every coloring
`C : (Fin n → α) → κ` of the hypercube `Fin n → α` admits a monochromatic combinatorial line
`l : Line α (Fin n)`. -/
@[expose] def IsLineRamsey (n : ℕ) (α : Type u) (κ : Type v) : Prop :=
  ∀ C : (Fin n → α) → κ, ∃ l : Line α (Fin n), l.IsMono C

/-- Definitional equality for `Combinatorics.IsLineRamsey`. -/
theorem isLineRamsey_def (n : ℕ) (α : Type u) (κ : Type v) :
    IsLineRamsey n α κ = ∀ C : (Fin n → α) → κ, ∃ l : Line α (Fin n), l.IsMono C := rfl

/-- Unfolding equivalence for `Combinatorics.IsLineRamsey`. -/
theorem isLineRamsey_iff {n : ℕ} {α : Type u} {κ : Type v} :
    IsLineRamsey n α κ ↔ ∀ C : (Fin n → α) → κ, ∃ l : Line α (Fin n), l.IsMono C := Iff.rfl

/-- Negation characterization of `Combinatorics.IsLineRamsey`: there exists a line-free coloring of
`Fin n → α` by `κ`. -/
theorem not_isLineRamsey_iff {n : ℕ} {α : Type u} {κ : Type v} :
    ¬ IsLineRamsey n α κ ↔ ∃ C : (Fin n → α) → κ, ∀ l : Line α (Fin n), ¬ l.IsMono C := by
  rw [isLineRamsey_iff]; push Not; rfl

/-- The *Hales--Jewett number* `HJ(t, r)`, defined as the least dimension `n : ℕ` such that every
`r`-coloring of `Fin n → Fin t` contains a monochromatic combinatorial line. -/
@[expose] noncomputable def halesJewett (t r : ℕ) : ℕ :=
  sInf {n : ℕ | IsLineRamsey n (Fin t) (Fin r)}

/-- Definitional equality for `Combinatorics.halesJewett`. -/
theorem halesJewett_def (t r : ℕ) :
    halesJewett t r = sInf {n : ℕ | IsLineRamsey n (Fin t) (Fin r)} := rfl

end Definitions

section Structural

/-- Dimension `0` is never line-Ramsey when `κ` is nonempty, because `Line α (Fin 0)` is empty
while `Fin 0 → α` admits a constant `κ`-coloring. -/
theorem not_isLineRamsey_zero (α : Type u) (κ : Type v) [Nonempty κ] :
    ¬ IsLineRamsey 0 α κ := by
  rw [not_isLineRamsey_iff]
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  exact ⟨fun _ ↦ c₀, fun l ↦ Fin.elim0 l.proper.choose⟩

/-- Upward persistence of `Combinatorics.IsLineRamsey` in the dimension `n` when the alphabet `α`
is nonempty. -/
theorem IsLineRamsey.mono_dim {n m : ℕ} {α : Type u} {κ : Type v} [Nonempty α] (hnm : n ≤ m)
    (hn : IsLineRamsey n α κ) : IsLineRamsey m α κ := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro C
  let pad : (Fin n → α) → (Fin m → α) := fun w j ↦
    if hj : j.1 < n then w ⟨j.1, hj⟩ else a₀
  obtain ⟨l, c, hl⟩ := hn (fun w ↦ C (pad w))
  obtain ⟨i₀, hi₀⟩ := l.proper
  let l' : Line α (Fin m) :=
    { idxFun := fun j ↦ if hj : j.1 < n then l.idxFun ⟨j.1, hj⟩ else some a₀
      proper := ⟨Fin.castLE hnm i₀, by simp [i₀.2, hi₀]⟩ }
  refine ⟨l', c, fun x ↦ ?_⟩
  have hpad : l' x = pad (l x) := by
    funext j
    by_cases hj : j.1 < n
    · simp [l', pad, hj]
    · simp [l', pad, hj]
  rw [hpad]
  exact hl x

/-- Transfer of `Combinatorics.IsLineRamsey` along an alphabet retraction `g ∘ f = id`. -/
theorem IsLineRamsey.of_leftInverse_alphabet {n : ℕ} {α : Type u} {α' : Type u'} {κ : Type v}
    {f : α → α'} {g : α' → α} (hgf : Function.LeftInverse g f) (h : IsLineRamsey n α' κ) :
    IsLineRamsey n α κ := by
  intro C
  obtain ⟨l', c, hl'⟩ := h (fun w' ↦ C (g ∘ w'))
  refine ⟨l'.map g, c, fun x ↦ ?_⟩
  have heq : l'.map g x = g ∘ l' (f x) := by
    funext i
    cases hi : l'.idxFun i with
    | none => simp [Line.apply_def, Line.map, hi, hgf x]
    | some b' => simp [Line.apply_def, Line.map, hi]
  rw [heq]
  exact hl' (f x)

/-- Transfer of `Combinatorics.IsLineRamsey` along an injective palette map `h : κ → κ'` when the
alphabet `α` is nonempty. -/
theorem IsLineRamsey.of_injective_color {n : ℕ} {α : Type u} {κ : Type v} {κ' : Type v'}
    [Nonempty α] {h : κ → κ'} (hh : Function.Injective h) (hn : IsLineRamsey n α κ') :
    IsLineRamsey n α κ := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  intro C
  obtain ⟨l, c', hl⟩ := hn (h ∘ C)
  refine ⟨l, C (l x₀), fun x ↦ hh ?_⟩
  exact (hl x).trans (hl x₀).symm

private lemma isLineRamsey_imp_of_equiv {n : ℕ} {α : Type u} {α' : Type u'} {κ : Type v}
    {κ' : Type v'} (eα : α ≃ α') (eκ : κ ≃ κ') (h : IsLineRamsey n α κ) :
    IsLineRamsey n α' κ' := by
  intro C'
  obtain ⟨l, c, hl⟩ := h (fun w ↦ eκ.symm (C' (eα ∘ w)))
  refine ⟨l.map eα, eκ c, fun x' ↦ ?_⟩
  have heq : l.map eα x' = eα ∘ l (eα.symm x') := by
    simpa [eα.apply_symm_apply] using l.map_apply eα (eα.symm x')
  rw [heq]
  exact (eκ.eq_symm_apply.mp (hl (eα.symm x')).symm).symm

/-- Bijection invariance of `Combinatorics.IsLineRamsey` in both alphabet and color types. -/
theorem isLineRamsey_congr {n : ℕ} {α : Type u} {α' : Type u'} {κ : Type v} {κ' : Type v'}
    (eα : α ≃ α') (eκ : κ ≃ κ') : IsLineRamsey n α κ ↔ IsLineRamsey n α' κ' :=
  ⟨isLineRamsey_imp_of_equiv eα eκ, isLineRamsey_imp_of_equiv eα.symm eκ.symm⟩

end Structural

section Thresholds

/-- Finitary Hales--Jewett existence in terms of `Combinatorics.IsLineRamsey`. -/
theorem exists_isLineRamsey (α : Type u) [Finite α] (κ : Type v) [Finite κ] :
    ∃ n : ℕ, IsLineRamsey n α κ :=
  Line.exists_fin_mono_line α κ

/-- Nonemptiness of the set of line-Ramsey dimensions for any finite alphabet and palette. -/
theorem nonempty_setOf_isLineRamsey (α : Type u) [Finite α] (κ : Type v) [Finite κ] :
    {n : ℕ | IsLineRamsey n α κ}.Nonempty :=
  exists_isLineRamsey α κ

/-- Attainment of the Hales--Jewett threshold: `Combinatorics.halesJewett t r` is line-Ramsey for
`Fin t` and `Fin r`. -/
theorem isLineRamsey_halesJewett (t r : ℕ) :
    IsLineRamsey (halesJewett t r) (Fin t) (Fin r) :=
  Nat.sInf_mem (nonempty_setOf_isLineRamsey (Fin t) (Fin r))

/-- Every line-Ramsey dimension for `(Fin t, Fin r)` upper-bounds `halesJewett t r`. -/
theorem halesJewett_le {t r n : ℕ} (h : IsLineRamsey n (Fin t) (Fin r)) :
    halesJewett t r ≤ n :=
  Nat.sInf_le h

/-- Exact threshold characterization of `Combinatorics.halesJewett t r` for `1 ≤ t`. -/
theorem halesJewett_le_iff {t r n : ℕ} (ht : 1 ≤ t) :
    halesJewett t r ≤ n ↔ IsLineRamsey n (Fin t) (Fin r) := by
  have hne : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact ⟨fun h ↦ (isLineRamsey_halesJewett t r).mono_dim h, halesJewett_le⟩

/-- Strict lower-bound characterization of `Combinatorics.halesJewett t r` for `1 ≤ t`:
`n < HJ(t, r)` if and only if `Fin n → Fin t` admits a line-free `r`-coloring. -/
theorem lt_halesJewett_iff {t r n : ℕ} (ht : 1 ≤ t) :
    n < halesJewett t r ↔ ¬ IsLineRamsey n (Fin t) (Fin r) := by
  rw [← not_le, halesJewett_le_iff ht]

/-- Positivity of Hales--Jewett numbers whenever `1 ≤ r`. -/
theorem one_le_halesJewett (t : ℕ) {r : ℕ} (hr : 1 ≤ r) : 1 ≤ halesJewett t r := by
  by_contra hlt
  have hzero : halesJewett t r = 0 := by omega
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact not_isLineRamsey_zero (Fin t) (Fin r) (hzero ▸ isLineRamsey_halesJewett t r)

/-- Boundary value `HJ(t, 0) = 0` for `1 ≤ t`. -/
theorem halesJewett_zero_right {t : ℕ} (ht : 1 ≤ t) : halesJewett t 0 = 0 :=
  Nat.eq_zero_of_le_zero <| halesJewett_le fun C ↦ Fin.elim0 (C fun _ ↦ ⟨0, ht⟩)

/-- Boundary value `HJ(0, r) = 1` for `1 ≤ r`. -/
theorem halesJewett_zero_left {r : ℕ} (hr : 1 ≤ r) : halesJewett 0 r = 1 := by
  apply le_antisymm
  · exact halesJewett_le fun _ ↦ ⟨Line.diagonal (Fin 0) (Fin 1), ⟨0, hr⟩, fun x ↦ Fin.elim0 x⟩
  · exact one_le_halesJewett 0 hr

/-- Boundary value `HJ(1, r) = 1` for `1 ≤ r`. -/
theorem halesJewett_one_left {r : ℕ} (hr : 1 ≤ r) : halesJewett 1 r = 1 := by
  apply le_antisymm
  · refine halesJewett_le fun C ↦ ⟨Line.diagonal (Fin 1) (Fin 1), C (fun _ ↦ 0), fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · exact one_le_halesJewett 1 hr

/-- Boundary value `HJ(t, 1) = 1` for every `t : ℕ`. -/
theorem halesJewett_one_right (t : ℕ) : halesJewett t 1 = 1 := by
  apply le_antisymm
  · exact halesJewett_le fun C ↦
      ⟨Line.diagonal (Fin t) (Fin 1), 0, fun x ↦ Subsingleton.elim (C _) 0⟩
  · exact one_le_halesJewett t (le_refl 1)

/-- Monotonicity of `Combinatorics.halesJewett t r` in the alphabet size `t` when `1 ≤ t ≤ t'`. -/
theorem halesJewett_mono_left {t t' : ℕ} (ht : 1 ≤ t) (htt' : t ≤ t') (r : ℕ) :
    halesJewett t r ≤ halesJewett t' r := by
  let f : Fin t → Fin t' := Fin.castLE htt'
  let g : Fin t' → Fin t := fun y ↦ if hy : y.1 < t then ⟨y.1, hy⟩ else ⟨0, ht⟩
  have hgf : Function.LeftInverse g f := fun x ↦ by
    ext
    simp [f, g, x.2]
  exact halesJewett_le ((isLineRamsey_halesJewett t' r).of_leftInverse_alphabet hgf)

/-- Monotonicity of `Combinatorics.halesJewett t r` in the number of colors `r` when `1 ≤ t` and
`r ≤ r'`. -/
theorem halesJewett_mono_right {t r r' : ℕ} (ht : 1 ≤ t) (hrr' : r ≤ r') :
    halesJewett t r ≤ halesJewett t r' := by
  have hne : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact halesJewett_le
    ((isLineRamsey_halesJewett t r').of_injective_color (Fin.castLE_injective hrr'))

end Thresholds

section TwoTwo

/-- Dimension `1` is not line-Ramsey for `2` letters and `2` colors. -/
theorem not_isLineRamsey_one_two_two : ¬ IsLineRamsey 1 (Fin 2) (Fin 2) := by
  rw [not_isLineRamsey_iff]
  refine ⟨fun w ↦ w 0, fun l ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := l.proper
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hc0 : l 0 0 = c := hc 0
  have hc1 : l 1 0 = c := hc 1
  rw [l.apply_none 0 0 hi] at hc0
  rw [l.apply_none 1 0 hi] at hc1
  exact absurd (hc0.trans hc1.symm) (by decide)

/-- Dimension `2` is line-Ramsey for `2` letters and `2` colors. -/
theorem isLineRamsey_two_two_two : IsLineRamsey 2 (Fin 2) (Fin 2) := by
  intro C
  let w00 : Fin 2 → Fin 2 := fun _ ↦ 0
  let w01 : Fin 2 → Fin 2 := ![0, 1]
  let w11 : Fin 2 → Fin 2 := fun _ ↦ 1
  by_cases h01 : C w00 = C w01
  · let l : Line (Fin 2) (Fin 2) :=
      { idxFun := ![some 0, none]
        proper := ⟨1, rfl⟩ }
    refine ⟨l, C w00, fun x ↦ ?_⟩
    have hl0 : l 0 = w00 := by funext i; fin_cases i <;> rfl
    have hl1 : l 1 = w01 := by funext i; fin_cases i <;> rfl
    fin_cases x
    · exact congrArg C hl0
    · exact (congrArg C hl1).trans h01.symm
  · by_cases h12 : C w01 = C w11
    · let l : Line (Fin 2) (Fin 2) :=
        { idxFun := ![none, some 1]
          proper := ⟨0, rfl⟩ }
      refine ⟨l, C w01, fun x ↦ ?_⟩
      have hl0 : l 0 = w01 := by funext i; fin_cases i <;> rfl
      have hl1 : l 1 = w11 := by funext i; fin_cases i <;> rfl
      fin_cases x
      · exact congrArg C hl0
      · exact (congrArg C hl1).trans h12.symm
    · have h02 : C w00 = C w11 := by
        have hc00 : C w00 = 0 ∨ C w00 = 1 := by omega
        have hc01 : C w01 = 0 ∨ C w01 = 1 := by omega
        have hc11 : C w11 = 0 ∨ C w11 = 1 := by omega
        omega
      refine ⟨Line.diagonal (Fin 2) (Fin 2), C w00, fun x ↦ ?_⟩
      fin_cases x
      · exact congrArg C (Line.diagonal_apply 0)
      · exact (congrArg C (Line.diagonal_apply 1)).trans h02.symm

/-- Exact two-letter, two-color Hales--Jewett number `HJ(2, 2) = 2`. -/
@[simp]
theorem halesJewett_two_two : halesJewett 2 2 = 2 := by
  apply le_antisymm
  · exact halesJewett_le isLineRamsey_two_two_two
  · have hlt : 1 < halesJewett 2 2 :=
      (lt_halesJewett_iff (by decide)).mpr not_isLineRamsey_one_two_two
    omega

end TwoTwo

end Combinatorics
