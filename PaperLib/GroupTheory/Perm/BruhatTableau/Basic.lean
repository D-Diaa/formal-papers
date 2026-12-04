module

public import Mathlib.Basic.Real.Basic
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Type-`A` Reflections, Order-Reversing Longest Element, and Transposition Length Shifts

This module establishes the foundational type-`A` Coxeter combinatorics on `Equiv.Perm (Fin n)`
directly on top of `TauCeti.permCoxeterSystem n`:

1. **Reflections, order-reversing longest element, and normalized length**: the Coxeter
   reflections of `TauCeti.permCoxeterSystem n` are precisely the transpositions `Equiv.swap i j`
   (`i < j`); `Fin.revPerm` is the unique longest element of length $\binom{n}{2}$, reversing
   strong Bruhat order under left and right multiplication and preserving it under conjugation;
   and `Equiv.Perm.normalizedCoxeterLength` lies in $[0, 1]$, vanishes at `1`, equals $1$ at
   `Fin.revPerm`, and equals $2 / n$ on `finRotate n` for $n \ge 2$.
2. **Betweenness sets and exact transposition length shifts**: `Equiv.Perm.leftBetweennessSet`
   and `Equiv.Perm.rightBetweennessSet` govern the exact length-shift formulas
   $\ell(w (a\,b)) = \ell(w) + 1 + 2\,|\mathrm{Bet}_R(w, a, b)|$ and
   $\ell((i\,j) w) = \ell(w) + 1 + 2\,|\mathrm{Bet}_L(w, i, j)|$, characterizing Bruhat edges
   and Bruhat covers by transpositions.

## Main declarations

- `Equiv.Perm.isReflection_permCoxeterSystem_swap`,
  `Equiv.Perm.isReflection_permCoxeterSystem_iff`,
  `Equiv.Perm.permCoxeterSystem_length_revPerm`,
  `Equiv.Perm.isLongest_permCoxeterSystem_revPerm`,
  `Equiv.Perm.permCoxeterSystem_length_le_choose_two`,
  `Equiv.Perm.permCoxeterSystem_length_revPerm_mul`,
  `Equiv.Perm.permCoxeterSystem_length_mul_revPerm`,
  `Equiv.Perm.bruhatLE_revPerm`, `Equiv.Perm.bruhatLE_revPerm_mul_iff`,
  `Equiv.Perm.bruhatLE_mul_revPerm_iff`, `Equiv.Perm.bruhatLE_revPerm_conj_iff`,
  `Equiv.Perm.permCoxeterSystem_length_finRotate`,
  `Equiv.Perm.normalizedCoxeterLength`,
  `Equiv.Perm.normalizedCoxeterLength_nonneg`,
  `Equiv.Perm.normalizedCoxeterLength_le_one`,
  `Equiv.Perm.normalizedCoxeterLength_one`,
  `Equiv.Perm.normalizedCoxeterLength_eq_zero_of_le_one`,
  `Equiv.Perm.normalizedCoxeterLength_revPerm`,
  `Equiv.Perm.normalizedCoxeterLength_finRotate`.
- `Equiv.Perm.leftBetweennessSet`, `Equiv.Perm.rightBetweennessSet`,
  `Equiv.Perm.length_mul_swap_eq`, `Equiv.Perm.length_swap_mul_eq`,
  `Equiv.Perm.bruhatStep_mul_swap_iff`, `Equiv.Perm.bruhatStep_swap_mul_iff`,
  `Equiv.Perm.bruhatStep_iff_exists_mul_swap`, `Equiv.Perm.bruhatStep_iff_exists_swap_mul`,
  `Equiv.Perm.bruhatLE_swap_mul_and_length_eq_succ_iff`.
-/

@[expose] public section

open TauCeti TauCeti.BraidGroup

/-! ### Reflections, Order-Reversing Longest Element, and Normalized Length -/

section ReflectionsAndLongest

namespace Equiv.Perm

variable {n : ℕ}

private theorem conj_swap_eq {α : Type*} [DecidableEq α] (w : Perm α) (a b : α) :
    w * Equiv.swap a b * w⁻¹ = Equiv.swap (w a) (w b) := by
  ext x
  simp only [mul_apply, Equiv.swap_apply_def, inv_def]
  by_cases h1 : x = w a
  · subst h1; simp
  · by_cases h2 : x = w b
    · subst h2; simp [h1]
    · have ha : w.symm x ≠ a := fun h ↦ h1 (by rw [← h, w.apply_symm_apply])
      have hb : w.symm x ≠ b := fun h ↦ h2 (by rw [← h, w.apply_symm_apply])
      simp [h1, h2, ha, hb]

/-- Every transposition of two distinct elements of `Fin n` is a reflection of the type-`A`
Coxeter system `TauCeti.permCoxeterSystem n`. -/
theorem isReflection_permCoxeterSystem_swap {i j : Fin n} (hij : i ≠ j) :
    (TauCeti.permCoxeterSystem n).IsReflection (Equiv.swap i j) := by
  suffices ∀ a b : Fin n, a < b → (TauCeti.permCoxeterSystem n).IsReflection (Equiv.swap a b) by
    rcases hij.lt_or_gt with h | h
    · exact this i j h
    · rw [Equiv.swap_comm]; exact this j i h
  intro a b hab
  let k : Fin (n - 1) := ⟨a.val, by omega⟩
  have hka : strand k = a := Fin.ext (by simp [k])
  let σ : Perm (Fin n) := Equiv.swap (strandSucc k) b
  have hσa : σ (strand k) = a := by
    rw [hka]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hab.ne
    exact fun h ↦ by have := congrArg Fin.val h; simp [k] at this
  have hσb : σ (strandSucc k) = b := Equiv.swap_apply_left _ _
  have hconj : σ * (TauCeti.permCoxeterSystem n).simple k * σ⁻¹ = Equiv.swap a b := by
    rw [permCoxeterSystem_simple, transposition_eq_swap, conj_swap_eq, hσa, hσb]
  exact hconj ▸ ((TauCeti.permCoxeterSystem n).isReflection_simple k).conj σ

/-- An element of `Equiv.Perm (Fin n)` is a reflection of `TauCeti.permCoxeterSystem n` if and only
if it is a transposition `Equiv.swap i j` with `i < j`. -/
theorem isReflection_permCoxeterSystem_iff {t : Perm (Fin n)} :
    (TauCeti.permCoxeterSystem n).IsReflection t ↔
      ∃ i j : Fin n, i < j ∧ t = Equiv.swap i j := by
  constructor
  · rintro ⟨w, k, rfl⟩
    rw [permCoxeterSystem_simple, transposition_eq_swap, conj_swap_eq]
    have hne : w (strand k) ≠ w (strandSucc k) := w.injective.ne (strand_ne_strandSucc k)
    rcases hne.lt_or_gt with h | h
    · exact ⟨w (strand k), w (strandSucc k), h, rfl⟩
    · exact ⟨w (strandSucc k), w (strand k), h, Equiv.swap_comm _ _⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact isReflection_permCoxeterSystem_swap hij.ne

/-- The order-reversing involution `Fin.revPerm` has Coxeter length `n.choose 2`. -/
@[simp]
theorem permCoxeterSystem_length_revPerm (n : ℕ) :
    (TauCeti.permCoxeterSystem n).length (Fin.revPerm : Perm (Fin n)) = n.choose 2 := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  have h : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    Finset.filter_congr fun p _ ↦ by simp
  rw [h, Fintype.card_product_filter_lt, Fintype.card_fin]

private theorem length_revPerm_mul_add_length (w : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length (Fin.revPerm * w) +
      (TauCeti.permCoxeterSystem n).length w = n.choose 2 := by
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion]
  set S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ ((Fin.revPerm : Perm (Fin n)) * w) p.2 <
        ((Fin.revPerm : Perm (Fin n)) * w) p.1) =
      S.filter fun p ↦ ¬ w p.2 < w p.1 := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mul_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev]
    constructor
    · rintro ⟨hab, hlt⟩
      exact ⟨hab, not_lt.mpr hlt.le⟩
    · rintro ⟨hab, hnot⟩
      exact ⟨hab, lt_of_le_of_ne (not_lt.mp hnot) (w.injective.ne hab.ne)⟩
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1) =
      S.filter fun p ↦ w p.2 < w p.1 := by
    ext p; simp [S]
  rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not]
  rw [show S = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 from rfl,
    Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The order-reversing involution `Fin.revPerm` is the unique longest element of
`TauCeti.permCoxeterSystem n`. -/
theorem isLongest_permCoxeterSystem_revPerm (n : ℕ) :
    (TauCeti.permCoxeterSystem n).IsLongest (Fin.revPerm : Perm (Fin n)) := by
  rw [CoxeterSystem.isLongest_iff]
  intro w
  rw [permCoxeterSystem_length_revPerm,
    ← (TauCeti.permCoxeterSystem n).length_inv (w * Fin.revPerm),
    mul_inv_rev, ← (TauCeti.permCoxeterSystem n).length_inv w]
  have hinv : (Fin.revPerm : Perm (Fin n))⁻¹ = Fin.revPerm := by
    ext x; simp
  rw [hinv]
  exact length_revPerm_mul_add_length w⁻¹

/-- Every permutation in `Equiv.Perm (Fin n)` has Coxeter length at most `n.choose 2`. -/
theorem permCoxeterSystem_length_le_choose_two (w : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length w ≤ n.choose 2 := by
  have := (isLongest_permCoxeterSystem_revPerm n).length_le w
  rwa [permCoxeterSystem_length_revPerm] at this

/-- Left multiplication by `Fin.revPerm` complements Coxeter length in `n.choose 2`. -/
theorem permCoxeterSystem_length_revPerm_mul (w : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length (Fin.revPerm * w) =
      n.choose 2 - (TauCeti.permCoxeterSystem n).length w := by
  have := length_revPerm_mul_add_length w
  omega

/-- Right multiplication by `Fin.revPerm` complements Coxeter length in `n.choose 2`. -/
theorem permCoxeterSystem_length_mul_revPerm (w : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length (w * Fin.revPerm) =
      n.choose 2 - (TauCeti.permCoxeterSystem n).length w := by
  have := (isLongest_permCoxeterSystem_revPerm n).length_mul_add_length w
  rw [permCoxeterSystem_length_revPerm] at this
  omega

/-- Every permutation lies below `Fin.revPerm` in strong Bruhat order. -/
@[simp]
theorem bruhatLE_revPerm (w : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).BruhatLE w Fin.revPerm :=
  (isLongest_permCoxeterSystem_revPerm n).bruhatLE w

/-- Left multiplication by `Fin.revPerm` reverses strong Bruhat order. -/
theorem bruhatLE_revPerm_mul_iff {u v : Perm (Fin n)} :
    (TauCeti.permCoxeterSystem n).BruhatLE (Fin.revPerm * u) (Fin.revPerm * v) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE v u :=
  (isLongest_permCoxeterSystem_revPerm n).bruhatLE_mul_left_iff

/-- Right multiplication by `Fin.revPerm` reverses strong Bruhat order. -/
theorem bruhatLE_mul_revPerm_iff {u v : Perm (Fin n)} :
    (TauCeti.permCoxeterSystem n).BruhatLE (u * Fin.revPerm) (v * Fin.revPerm) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE v u :=
  (isLongest_permCoxeterSystem_revPerm n).bruhatLE_mul_iff

/-- Conjugation by `Fin.revPerm` is an order automorphism of strong Bruhat order. -/
theorem bruhatLE_revPerm_conj_iff {u v : Perm (Fin n)} :
    (TauCeti.permCoxeterSystem n).BruhatLE
        (Fin.revPerm * u * Fin.revPerm) (Fin.revPerm * v * Fin.revPerm) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE u v := by
  rw [bruhatLE_mul_revPerm_iff, bruhatLE_revPerm_mul_iff]

/-- The standard `n`-cycle `finRotate n` has Coxeter length `n - 1`. -/
@[simp]
theorem permCoxeterSystem_length_finRotate (n : ℕ) :
    (TauCeti.permCoxeterSystem n).length (finRotate n) = n - 1 := by
  cases n with
  | zero =>
    rw [Subsingleton.elim (finRotate 0) 1, (TauCeti.permCoxeterSystem 0).length_one]
  | succ m =>
    rw [permCoxeterSystem_length_eq_card_inversion]
    have hset : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
        p.1 < p.2 ∧ finRotate (m + 1) p.2 < finRotate (m + 1) p.1) =
        (Finset.univ.filter fun a : Fin (m + 1) ↦ a < Fin.last m).image
          (fun a ↦ (a, Fin.last m)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hinv⟩
        by_cases hb : b = Fin.last m
        · exact ⟨a, hb ▸ hab, rfl, hb.symm⟩
        · have ha : a ≠ Fin.last m := fun h ↦ by
            rw [h] at hab; exact not_lt_of_ge (Fin.le_last b) hab
          rw [Fin.lt_def, coe_finRotate_of_ne_last hb, coe_finRotate_of_ne_last ha] at hinv
          rw [Fin.lt_def] at hab
          omega
      · rintro ⟨a', ha', rfl, rfl⟩
        refine ⟨ha', ?_⟩
        rw [finRotate_last, Fin.lt_def, Fin.val_zero, coe_finRotate_of_ne_last ha'.ne]
        omega
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have hlt : (Finset.univ.filter fun a : Fin (m + 1) ↦ a < Fin.last m) =
        Finset.Iio (Fin.last m) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_Iio]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
    rw [hlt, Fin.card_Iio, Fin.val_last]
    omega

/-- The normalized Coxeter length $\ell_C(w) = \ell(w) / \binom{n}{2} \in \mathbb{R}$ of a
permutation $w \in \mathrm{Perm}(\mathrm{Fin}\,n)$ (equal to $0$ for $n \le 1$). -/
noncomputable def normalizedCoxeterLength (w : Perm (Fin n)) : ℝ :=
  ((TauCeti.permCoxeterSystem n).length w : ℝ) / (n.choose 2 : ℝ)

theorem normalizedCoxeterLength_def (w : Perm (Fin n)) :
    normalizedCoxeterLength w = ((TauCeti.permCoxeterSystem n).length w : ℝ) / (n.choose 2 : ℝ) :=
  rfl

/-- The normalized Coxeter length is non-negative. -/
theorem normalizedCoxeterLength_nonneg (w : Perm (Fin n)) :
    0 ≤ normalizedCoxeterLength w :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The normalized Coxeter length is at most `1`. -/
theorem normalizedCoxeterLength_le_one (w : Perm (Fin n)) :
    normalizedCoxeterLength w ≤ 1 := by
  rw [normalizedCoxeterLength_def]
  rcases eq_or_ne (n.choose 2) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast permCoxeterSystem_length_le_choose_two w

/-- The identity permutation has normalized Coxeter length `0`. -/
@[simp]
theorem normalizedCoxeterLength_one (n : ℕ) :
    normalizedCoxeterLength (1 : Perm (Fin n)) = 0 := by
  simp [normalizedCoxeterLength_def]

/-- For `n ≤ 1`, the normalized Coxeter length vanishes identically. -/
theorem normalizedCoxeterLength_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (w : Perm (Fin n)) :
    normalizedCoxeterLength w = 0 := by
  have h0 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [normalizedCoxeterLength_def, h0]

/-- For `n ≥ 2`, the order-reversing involution `Fin.revPerm` has normalized Coxeter length `1`. -/
theorem normalizedCoxeterLength_revPerm {n : ℕ} (hn : 2 ≤ n) :
    normalizedCoxeterLength (Fin.revPerm : Perm (Fin n)) = 1 := by
  rw [normalizedCoxeterLength_def, permCoxeterSystem_length_revPerm]
  have hpos : 0 < n.choose 2 := Nat.choose_pos hn
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- For `n ≥ 2`, the standard `n`-cycle `finRotate n` has normalized Coxeter length `2 / n`. -/
theorem normalizedCoxeterLength_finRotate {n : ℕ} (hn : 2 ≤ n) :
    normalizedCoxeterLength (finRotate n) = 2 / (n : ℝ) := by
  rw [normalizedCoxeterLength_def, permCoxeterSystem_length_finRotate]
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    positivity
  rw [hchoose, div_div_eq_mul_div, mul_comm ((n - 1 : ℕ) : ℝ) 2,
    mul_div_mul_right 2 (n : ℝ) hm0]

end Equiv.Perm

end ReflectionsAndLongest

/-! ### Betweenness Sets and Exact Transposition Length Shifts -/

section BetweennessAndLengthShift

namespace Equiv.Perm

variable {n : ℕ}

/-- The left betweenness set of `w : Equiv.Perm (Fin n)` between `i` and `j`: the indices `k`
satisfying `i < k < j` and `w⁻¹ i < w⁻¹ k < w⁻¹ j`. -/
def leftBetweennessSet (w : Perm (Fin n)) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ i < k ∧ k < j ∧ w⁻¹ i < w⁻¹ k ∧ w⁻¹ k < w⁻¹ j

/-- The right betweenness set of `w : Equiv.Perm (Fin n)` between `a` and `b`: the indices `k`
satisfying `a < k < b` and `w a < w k < w b`. -/
def rightBetweennessSet (w : Perm (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ a < k ∧ k < b ∧ w a < w k ∧ w k < w b

theorem leftBetweennessSet_def (w : Perm (Fin n)) (i j : Fin n) :
    leftBetweennessSet w i j =
      Finset.univ.filter fun k ↦ i < k ∧ k < j ∧ w⁻¹ i < w⁻¹ k ∧ w⁻¹ k < w⁻¹ j :=
  rfl

theorem rightBetweennessSet_def (w : Perm (Fin n)) (a b : Fin n) :
    rightBetweennessSet w a b =
      Finset.univ.filter fun k ↦ a < k ∧ k < b ∧ w a < w k ∧ w k < w b :=
  rfl

@[simp, grind =]
theorem mem_leftBetweennessSet {w : Perm (Fin n)} {i j k : Fin n} :
    k ∈ leftBetweennessSet w i j ↔ i < k ∧ k < j ∧ w⁻¹ i < w⁻¹ k ∧ w⁻¹ k < w⁻¹ j := by
  simp [leftBetweennessSet_def]

@[simp, grind =]
theorem mem_rightBetweennessSet {w : Perm (Fin n)} {a b k : Fin n} :
    k ∈ rightBetweennessSet w a b ↔ a < k ∧ k < b ∧ w a < w k ∧ w k < w b := by
  simp [rightBetweennessSet_def]

@[simp]
theorem leftBetweennessSet_inv (w : Perm (Fin n)) (a b : Fin n) :
    leftBetweennessSet w⁻¹ a b = rightBetweennessSet w a b := by
  ext k; simp

@[simp]
theorem rightBetweennessSet_inv (w : Perm (Fin n)) (i j : Fin n) :
    rightBetweennessSet w⁻¹ i j = leftBetweennessSet w i j := by
  ext k; simp

/-- Split a double sum over `Fin n × Fin n` whose summand vanishes off `{a, b}` into its four
corner entries and the cross terms with `k ∉ {a, b}`. -/
private theorem sum_double_split_pair {a b : Fin n} (hab : a ≠ b) (D : Fin n → Fin n → ℤ)
    (hzero : ∀ p q : Fin n, p ≠ a → p ≠ b → q ≠ a → q ≠ b → D p q = 0) :
    (∑ p : Fin n, ∑ q : Fin n, D p q) =
      D a a + D a b + D b a + D b b +
        ∑ k ∈ (Finset.univ.erase a).erase b, (D a k + D b k + D k a + D k b) := by
  set R : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hbR : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hsplit : ∀ f : Fin n → ℤ, (∑ x : Fin n, f x) = f a + f b + ∑ k ∈ R, f k := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
      ← Finset.add_sum_erase _ f hbR, add_assoc]
  rw [hsplit (fun p ↦ ∑ q : Fin n, D p q), hsplit (D a), hsplit (D b)]
  have hR : ∑ k ∈ R, ∑ q : Fin n, D k q = ∑ k ∈ R, (D k a + D k b) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hsplit (D k)]
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have htail : ∑ q ∈ R, D k q = 0 := Finset.sum_eq_zero fun q hq ↦
      hzero k q hka hkb (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        (Finset.mem_erase.mp hq).1
    rw [htail, add_zero]
  rw [hR]
  simp only [Finset.sum_add_distrib]
  ring

/-- **Exact right-transposition length-shift formula**: for `a < b` with `w a < w b`, right
multiplication by `Equiv.swap a b` increases the Coxeter length by
`1 + 2 * (rightBetweennessSet w a b).card`. -/
theorem length_mul_swap_eq (w : Perm (Fin n)) {a b : Fin n} (hab : a < b) (hw : w a < w b) :
    (TauCeti.permCoxeterSystem n).length (w * Equiv.swap a b) =
      (TauCeti.permCoxeterSystem n).length w + 1 + 2 * (rightBetweennessSet w a b).card := by
  set w' : Perm (Fin n) := w * Equiv.swap a b
  let I : Perm (Fin n) → Fin n → Fin n → ℤ := fun u p q ↦ if p < q ∧ u q < u p then 1 else 0
  have hlenZ : ∀ u : Perm (Fin n),
      ((TauCeti.permCoxeterSystem n).length u : ℤ) = ∑ p : Fin n, ∑ q : Fin n, I u p q := by
    intro u
    rw [permCoxeterSystem_length_eq_card_inversion, Finset.card_filter, Nat.cast_sum,
      ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ ↦ by simp [I]
  let D : Fin n → Fin n → ℤ := fun p q ↦ I w' p q - I w p q
  have hw'_apply : ∀ x : Fin n, x ≠ a → x ≠ b → w' x = w x := fun x hxa hxb ↦ by
    simp [w', Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hw'a : w' a = w b := by simp [w']
  have hw'b : w' b = w a := by simp [w']
  have hdiff : ((TauCeti.permCoxeterSystem n).length w' : ℤ) -
      ((TauCeti.permCoxeterSystem n).length w : ℤ) = ∑ p : Fin n, ∑ q : Fin n, D p q := by
    rw [hlenZ w', hlenZ w, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_sub_distrib _ _).symm
  rw [sum_double_split_pair hab.ne D (fun p q hpa hpb hqa hqb ↦ by
    simp [D, I, hw'_apply p hpa hpb, hw'_apply q hqa hqb])] at hdiff
  have hDaa : D a a = 0 := by simp [D, I]
  have hDbb : D b b = 0 := by simp [D, I]
  have hDba : D b a = 0 := by simp [D, I, hab.not_gt]
  have hDab : D a b = 1 := by simp [D, I, hab, hw, hw'a, hw'b, hw.not_gt]
  have hcross : ∀ k ∈ (Finset.univ.erase a).erase b,
      D a k + D b k + D k a + D k b =
        if k ∈ rightBetweennessSet w a b then (2 : ℤ) else 0 := by
    intro k hk
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hwk : w' k = w k := hw'_apply k hka hkb
    have hne_a : w k ≠ w a := w.injective.ne hka
    have hne_b : w k ≠ w b := w.injective.ne hkb
    simp only [D, I, hw'a, hw'b, hwk, mem_rightBetweennessSet]
    rcases lt_or_gt_of_ne hka with hlt_a | hgt_a
    · have hlt_b : k < b := hlt_a.trans hab
      simp only [hlt_a, hlt_b, hlt_a.not_gt, hlt_b.not_gt, false_and, true_and, ite_false,
        sub_self, zero_add]
      ring
    · rcases lt_or_gt_of_ne hkb with hlt_b | hgt_b
      · simp only [hgt_a, hlt_b, hgt_a.not_gt, hlt_b.not_gt, false_and, true_and, ite_false,
          sub_self, add_zero]
        rcases lt_or_gt_of_ne hne_a with h1 | h1
        · have h2 : w k < w b := h1.trans hw
          simp [h1, h2, h1.not_gt, h2.not_gt]
        · rcases lt_or_gt_of_ne hne_b with h2 | h2
          · simp [h1, h2, h1.not_gt, h2.not_gt]
          · simp [h1, h2, h1.not_gt, h2.not_gt]
      · have hgt_a' : a < k := hab.trans hgt_b
        simp only [hgt_a', hgt_b, hgt_a'.not_gt, hgt_b.not_gt, false_and, true_and, ite_false,
          sub_self, add_zero]
        ring
  rw [hDaa, hDab, hDba, hDbb, Finset.sum_congr rfl hcross] at hdiff
  have hsub : rightBetweennessSet w a b ⊆ (Finset.univ.erase a).erase b := by
    intro k hk
    rw [mem_rightBetweennessSet] at hk
    exact Finset.mem_erase.mpr ⟨hk.2.1.ne, Finset.mem_erase.mpr ⟨hk.1.ne', Finset.mem_univ _⟩⟩
  have hsum_bet :
      (∑ k ∈ (Finset.univ.erase a).erase b,
        if k ∈ rightBetweennessSet w a b then (2 : ℤ) else 0) =
      2 * (rightBetweennessSet w a b).card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hsum_bet] at hdiff
  omega

/-- **Exact left-transposition length-shift formula**: for `i < j` with `w⁻¹ i < w⁻¹ j`, left
multiplication by `Equiv.swap i j` increases the Coxeter length by
`1 + 2 * (leftBetweennessSet w i j).card`. -/
theorem length_swap_mul_eq (w : Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (hw : w⁻¹ i < w⁻¹ j) :
    (TauCeti.permCoxeterSystem n).length (Equiv.swap i j * w) =
      (TauCeti.permCoxeterSystem n).length w + 1 + 2 * (leftBetweennessSet w i j).card := by
  have h := length_mul_swap_eq w⁻¹ hij hw
  rw [rightBetweennessSet_inv, (TauCeti.permCoxeterSystem n).length_inv] at h
  have hinv : (w⁻¹ * Equiv.swap i j)⁻¹ = Equiv.swap i j * w := by
    rw [mul_inv_rev, Equiv.swap_inv, inv_inv]
  rw [← (TauCeti.permCoxeterSystem n).length_inv (w⁻¹ * Equiv.swap i j), hinv] at h
  exact h

/-- For `a < b`, right multiplication by `Equiv.swap a b` is a Bruhat step if and only if
`w a < w b`. -/
theorem bruhatStep_mul_swap_iff (w : Perm (Fin n)) {a b : Fin n} (hab : a < b) :
    (TauCeti.permCoxeterSystem n).BruhatStep w (w * Equiv.swap a b) ↔ w a < w b := by
  constructor
  · intro hstep
    have hlt := hstep.length_lt
    rcases (w.injective.ne hab.ne).lt_or_gt with h | h
    · exact h
    · exfalso
      have hw' : (w * Equiv.swap a b) a < (w * Equiv.swap a b) b := by simpa using h
      have hlen := length_mul_swap_eq (w * Equiv.swap a b) hab hw'
      rw [Equiv.mul_swap_mul_self] at hlen
      omega
  · intro hw
    have hconj : w * Equiv.swap a b = Equiv.swap (w a) (w b) * w := by
      have := conj_swap_eq w a b
      calc w * Equiv.swap a b = (w * Equiv.swap a b * w⁻¹) * w := by simp [mul_assoc]
        _ = Equiv.swap (w a) (w b) * w := by rw [this]
    rw [CoxeterSystem.bruhatStep_iff]
    refine ⟨Equiv.swap (w a) (w b), isReflection_permCoxeterSystem_swap hw.ne, hconj, ?_⟩
    have := length_mul_swap_eq w hab hw
    omega

/-- For `i < j`, left multiplication by `Equiv.swap i j` is a Bruhat step if and only if
`w⁻¹ i < w⁻¹ j`. -/
theorem bruhatStep_swap_mul_iff (w : Perm (Fin n)) {i j : Fin n} (hij : i < j) :
    (TauCeti.permCoxeterSystem n).BruhatStep w (Equiv.swap i j * w) ↔ w⁻¹ i < w⁻¹ j := by
  rw [← bruhatStep_mul_swap_iff w⁻¹ hij]
  constructor
  · intro h
    simpa [mul_inv_rev, Equiv.swap_inv] using h.inv
  · intro h
    simpa [mul_inv_rev, Equiv.swap_inv] using h.inv

/-- A pair `(u, v)` is a Bruhat step in `Equiv.Perm (Fin n)` if and only if `v = u * Equiv.swap a b`
for some `a < b` with `u a < u b`. -/
theorem bruhatStep_iff_exists_mul_swap {u v : Perm (Fin n)} :
    (TauCeti.permCoxeterSystem n).BruhatStep u v ↔
      ∃ a b : Fin n, a < b ∧ u a < u b ∧ v = u * Equiv.swap a b := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl, hlt⟩ := (TauCeti.permCoxeterSystem n).bruhatStep_iff.mp h
    have hconj : (TauCeti.permCoxeterSystem n).IsReflection (u⁻¹ * t * u) := by
      simpa using ht.conj u⁻¹
    obtain ⟨a, b, hab, heq⟩ := isReflection_permCoxeterSystem_iff.mp hconj
    have htu : t * u = u * Equiv.swap a b := by
      rw [← heq]; simp [mul_assoc]
    refine ⟨a, b, hab, ?_, htu⟩
    exact (bruhatStep_mul_swap_iff u hab).mp
      ((TauCeti.permCoxeterSystem n).bruhatStep_iff.mpr ⟨t, ht, htu.symm, htu ▸ hlt⟩)
  · rintro ⟨a, b, hab, hu, rfl⟩
    exact (bruhatStep_mul_swap_iff u hab).mpr hu

/-- A pair `(u, v)` is a Bruhat step in `Equiv.Perm (Fin n)` if and only if `v = Equiv.swap i j * u`
for some `i < j` with `u⁻¹ i < u⁻¹ j`. -/
theorem bruhatStep_iff_exists_swap_mul {u v : Perm (Fin n)} :
    (TauCeti.permCoxeterSystem n).BruhatStep u v ↔
      ∃ i j : Fin n, i < j ∧ u⁻¹ i < u⁻¹ j ∧ v = Equiv.swap i j * u := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl, hlt⟩ := (TauCeti.permCoxeterSystem n).bruhatStep_iff.mp h
    obtain ⟨i, j, hij, rfl⟩ := isReflection_permCoxeterSystem_iff.mp ht
    exact ⟨i, j, hij, (bruhatStep_swap_mul_iff u hij).mp h, rfl⟩
  · rintro ⟨i, j, hij, hu, rfl⟩
    exact (bruhatStep_swap_mul_iff u hij).mpr hu

/-- **Transposition covering criterion**: for `i < j`, `w` is covered by `Equiv.swap i j * w` in
strong Bruhat order if and only if `w⁻¹ i < w⁻¹ j` and `leftBetweennessSet w i j = ∅`. -/
theorem bruhatLE_swap_mul_and_length_eq_succ_iff (w : Perm (Fin n)) {i j : Fin n} (hij : i < j) :
    ((TauCeti.permCoxeterSystem n).BruhatLE w (Equiv.swap i j * w) ∧
      (TauCeti.permCoxeterSystem n).length (Equiv.swap i j * w) =
        (TauCeti.permCoxeterSystem n).length w + 1) ↔
      w⁻¹ i < w⁻¹ j ∧ leftBetweennessSet w i j = ∅ := by
  constructor
  · rintro ⟨_, hlen⟩
    have hstep : (TauCeti.permCoxeterSystem n).BruhatStep w (Equiv.swap i j * w) :=
      (TauCeti.permCoxeterSystem n).bruhatStep_iff.mpr
        ⟨Equiv.swap i j, isReflection_permCoxeterSystem_swap hij.ne, rfl, by omega⟩
    have hw : w⁻¹ i < w⁻¹ j := (bruhatStep_swap_mul_iff w hij).mp hstep
    have hshift := length_swap_mul_eq w hij hw
    refine ⟨hw, Finset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨hw, hempty⟩
    have hshift := length_swap_mul_eq w hij hw
    rw [hempty, Finset.card_empty] at hshift
    exact ⟨((bruhatStep_swap_mul_iff w hij).mpr hw).bruhatLE, by omega⟩

end Equiv.Perm

end BetweennessAndLengthShift
