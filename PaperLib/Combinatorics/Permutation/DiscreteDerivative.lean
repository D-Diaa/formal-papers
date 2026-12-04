module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Derivatives and Fundamental Symmetries of Permutations

This module develops the fundamental reversal and complementation involutions on the symmetric
group `Equiv.Perm (Fin n)` together with the first and second discrete derivatives of permutations
introduced by Brualdi and Dahl.

For a permutation `σ : Equiv.Perm (Fin n)`, its reverse `reverse σ = σ * Fin.revPerm` reverses the
one-line sequence (`i ↦ σ i.rev`), and its complement `complement σ = Fin.revPerm * σ` complements
the values (`i ↦ (σ i).rev`). Its first discrete derivative `firstDeriv σ : Fin (n - 1) → ℤ`
records adjacent differences `(σ (j + 1) : ℤ) - (σ j : ℤ)`, and its second discrete derivative
`secondDeriv σ : Fin (n - 2) → ℤ` records adjacent differences of `firstDeriv σ`.

## Main declarations

* `PaperLib.Equiv.Perm.reverse`, `PaperLib.Equiv.Perm.reverseEquiv`: reversal involution
  `σ ↦ σ * Fin.revPerm` on `Equiv.Perm (Fin n)` and its bundled equivalence.
* `PaperLib.Equiv.Perm.complement`, `PaperLib.Equiv.Perm.complementEquiv`,
  `PaperLib.Equiv.Perm.complement_reverse`, `PaperLib.Equiv.Perm.val_complement_apply_int`:
  value-complementation involution `σ ↦ Fin.revPerm * σ`, commutativity with reversal, and integer
  evaluation formula.
* `PaperLib.Equiv.Perm.firstDeriv`, `PaperLib.Equiv.Perm.firstDeriv_ne_zero`,
  `PaperLib.Equiv.Perm.abs_firstDeriv_le`, `PaperLib.Equiv.Perm.firstDeriv_complement`,
  `PaperLib.Equiv.Perm.firstDeriv_reverse`, `PaperLib.Equiv.Perm.sum_Icc_firstDeriv`,
  `PaperLib.Equiv.Perm.sub_eq_sum_firstDeriv`: first discrete derivative, symmetry laws, bounds,
  and telescoping identities.
* `PaperLib.Equiv.Perm.firstDeriv_injective`: injectivity of the first discrete derivative map on
  `Equiv.Perm (Fin n)` for all `n : ℕ`.
* `PaperLib.Equiv.Perm.exists_firstDeriv_eq_iff`: exact characterization of integer vectors
  `β : Fin (n - 1) → ℤ` realized as the first discrete derivative of a permutation in
  `Equiv.Perm (Fin n)`.
* `PaperLib.Equiv.Perm.secondDeriv`, `PaperLib.Equiv.Perm.secondDeriv_eq_add_sub_two_mul`,
  `PaperLib.Equiv.Perm.secondDeriv_complement`, `PaperLib.Equiv.Perm.secondDeriv_reverse`,
  `PaperLib.Equiv.Perm.secondDeriv_eq_zero_iff`: second discrete derivative, symmetry laws, and
  characterization of permutations with vanishing second derivative as `{1, Fin.revPerm}`.
* `PaperLib.Equiv.Perm.exists_secondDeriv_ne_zero_fin4`,
  `PaperLib.Equiv.Perm.exists_firstDeriv_eq_witness_fin4`,
  `PaperLib.Equiv.Perm.not_exists_firstDeriv_eq_zero_sum_fin4`,
  `PaperLib.Equiv.Perm.not_exists_firstDeriv_eq_large_sum_fin4`: non-vacuity and sharpness
  witnesses on `Fin 4`.
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)

section ReverseComplement

variable {n : ℕ}

/-- The reversal of a permutation `σ : Perm (Fin n)`, defined by right multiplication with
`Fin.revPerm` so that `reverse σ i = σ i.rev`. -/
def reverse (σ : Perm (Fin n)) : Perm (Fin n) :=
  σ * Fin.revPerm

theorem reverse_def (σ : Perm (Fin n)) : reverse σ = σ * Fin.revPerm := by
  rfl

@[simp, grind =]
theorem reverse_apply (σ : Perm (Fin n)) (i : Fin n) : reverse σ i = σ i.rev := by
  rfl

@[simp, grind =]
theorem reverse_reverse (σ : Perm (Fin n)) : reverse (reverse σ) = σ := by
  ext i
  simp

@[simp, grind =]
theorem reverse_one : reverse (1 : Perm (Fin n)) = Fin.revPerm := by
  ext i
  simp

@[simp, grind =]
theorem reverse_revPerm : reverse (Fin.revPerm (n := n)) = 1 := by
  ext i
  simp

/-- Reversal is an involution on `Perm (Fin n)`. -/
theorem reverse_involutive : Function.Involutive (reverse (n := n)) :=
  reverse_reverse

/-- Reversal is injective on `Perm (Fin n)`. -/
theorem reverse_injective : Function.Injective (reverse (n := n)) :=
  reverse_involutive.injective

/-- The reversal involution on `Perm (Fin n)` bundled as an equivalence. -/
def reverseEquiv : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_involutive
  right_inv := reverse_involutive

@[simp, grind =]
theorem reverseEquiv_apply (σ : Perm (Fin n)) : reverseEquiv σ = reverse σ := by
  rfl

@[simp, grind =]
theorem reverseEquiv_symm_apply (σ : Perm (Fin n)) : reverseEquiv.symm σ = reverse σ := by
  rfl

/-- The value complement of a permutation `σ : Perm (Fin n)`, defined by left multiplication
with `Fin.revPerm` so that `complement σ i = (σ i).rev`. -/
def complement (σ : Perm (Fin n)) : Perm (Fin n) :=
  Fin.revPerm * σ

theorem complement_def (σ : Perm (Fin n)) : complement σ = Fin.revPerm * σ := by
  rfl

@[simp, grind =]
theorem complement_apply (σ : Perm (Fin n)) (i : Fin n) : complement σ i = (σ i).rev := by
  rfl

@[simp, grind =]
theorem complement_complement (σ : Perm (Fin n)) : complement (complement σ) = σ := by
  ext i
  simp

@[simp, grind =]
theorem complement_one : complement (1 : Perm (Fin n)) = Fin.revPerm := by
  ext i
  simp

@[simp, grind =]
theorem complement_revPerm : complement (Fin.revPerm (n := n)) = 1 := by
  ext i
  simp

/-- Reversal and complementation commute on `Perm (Fin n)`. -/
theorem complement_reverse (σ : Perm (Fin n)) :
    complement (reverse σ) = reverse (complement σ) := by
  ext i
  simp

/-- Complementation is an involution on `Perm (Fin n)`. -/
theorem complement_involutive : Function.Involutive (complement (n := n)) :=
  complement_complement

/-- Complementation is injective on `Perm (Fin n)`. -/
theorem complement_injective : Function.Injective (complement (n := n)) :=
  complement_involutive.injective

/-- The value-complementation involution on `Perm (Fin n)` bundled as an equivalence. -/
def complementEquiv : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := complement
  invFun := complement
  left_inv := complement_involutive
  right_inv := complement_involutive

@[simp, grind =]
theorem complementEquiv_apply (σ : Perm (Fin n)) : complementEquiv σ = complement σ := by
  rfl

@[simp, grind =]
theorem complementEquiv_symm_apply (σ : Perm (Fin n)) :
    complementEquiv.symm σ = complement σ := by
  rfl

/-- Inverting the reversal of `σ` equals the complement of `σ⁻¹`. -/
theorem reverse_inv (σ : Perm (Fin n)) : (reverse σ)⁻¹ = complement σ⁻¹ := by
  rw [reverse_def, complement_def, mul_inv_rev]
  rfl

/-- Inverting the complement of `σ` equals the reversal of `σ⁻¹`. -/
theorem complement_inv (σ : Perm (Fin n)) : (complement σ)⁻¹ = reverse σ⁻¹ := by
  rw [complement_def, reverse_def, mul_inv_rev]
  rfl

/-- Integer value formula for the complement of a permutation:
`(complement σ i : ℤ) = (n : ℤ) - 1 - (σ i : ℤ)`. -/
theorem val_complement_apply_int (σ : Perm (Fin n)) (i : Fin n) :
    (complement σ i : ℤ) = (n : ℤ) - 1 - (σ i : ℤ) := by
  rw [complement_apply, Fin.val_rev]
  have hlt : (σ i : ℕ) < n := (σ i).isLt
  omega

end ReverseComplement

section FirstDeriv

variable {n : ℕ}

/-- The first discrete derivative of a permutation `σ : Perm (Fin n)` at index
`j : Fin (n - 1)`, given by `(σ (j + 1) : ℤ) - (σ j : ℤ)`. -/
def firstDeriv (σ : Perm (Fin n)) (j : Fin (n - 1)) : ℤ :=
  (σ ⟨j.val + 1, by omega⟩ : ℤ) - (σ ⟨j.val, by omega⟩ : ℤ)

theorem firstDeriv_def (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    firstDeriv σ j = (σ ⟨j.val + 1, by omega⟩ : ℤ) - (σ ⟨j.val, by omega⟩ : ℤ) := by
  rfl

/-- Every entry of the first discrete derivative of a permutation is nonzero. -/
theorem firstDeriv_ne_zero (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    firstDeriv σ j ≠ 0 := by
  intro h
  rw [firstDeriv_def, sub_eq_zero] at h
  have heq : σ ⟨j.val + 1, by omega⟩ = σ ⟨j.val, by omega⟩ :=
    Fin.ext (Int.ofNat.inj h)
  have hidx : (⟨j.val + 1, by omega⟩ : Fin n).val = (⟨j.val, by omega⟩ : Fin n).val :=
    congrArg Fin.val (σ.injective heq)
  dsimp at hidx
  omega

/-- Every entry of the first discrete derivative of `σ : Perm (Fin n)` has absolute value
at most `n - 1`. -/
theorem abs_firstDeriv_le (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    |firstDeriv σ j| ≤ (n : ℤ) - 1 := by
  rw [firstDeriv_def, abs_le]
  have h1 : (σ ⟨j.val + 1, by omega⟩ : ℕ) < n := (σ ⟨j.val + 1, by omega⟩).isLt
  have h2 : (σ ⟨j.val, by omega⟩ : ℕ) < n := (σ ⟨j.val, by omega⟩).isLt
  omega

@[simp, grind =]
theorem firstDeriv_one (j : Fin (n - 1)) : firstDeriv (1 : Perm (Fin n)) j = 1 := by
  rw [firstDeriv_def]
  simp only [Perm.coe_one, id_eq]
  omega

@[simp, grind =]
theorem firstDeriv_revPerm (j : Fin (n - 1)) : firstDeriv (Fin.revPerm (n := n)) j = -1 := by
  rw [firstDeriv_def]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

@[simp, grind =]
theorem firstDeriv_complement (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    firstDeriv (complement σ) j = -firstDeriv σ j := by
  rw [firstDeriv_def, firstDeriv_def, val_complement_apply_int, val_complement_apply_int]
  ring

@[simp, grind =]
theorem firstDeriv_reverse (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    firstDeriv (reverse σ) j = -firstDeriv σ j.rev := by
  rw [firstDeriv_def, firstDeriv_def, reverse_apply, reverse_apply]
  have h1 : (⟨j.val + 1, by omega⟩ : Fin n).rev = ⟨j.rev.val, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have h2 : (⟨j.val, by omega⟩ : Fin n).rev = ⟨j.rev.val + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  rw [h1, h2]
  ring

/-- Telescoping sum of `firstDeriv σ` over a closed interval `Finset.Icc j k` in `Fin (n - 1)`. -/
theorem sum_Icc_firstDeriv (σ : Perm (Fin n)) {j k : Fin (n - 1)} (hjk : j ≤ k) :
    ∑ i ∈ Finset.Icc j k, firstDeriv σ i =
      (σ ⟨k.val + 1, by omega⟩ : ℤ) - (σ ⟨j.val, by omega⟩ : ℤ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k.val = j.val + d := Nat.exists_eq_add_of_le (Fin.le_def.mp hjk)
  induction d generalizing k with
  | zero =>
    have hkj : k = j := Fin.ext (by omega)
    subst hkj
    simp only [Finset.Icc_self, Finset.sum_singleton, firstDeriv_def]
  | succ d ih =>
    let k' : Fin (n - 1) := ⟨j.val + d, by omega⟩
    have hjk' : j ≤ k' := Fin.le_def.mpr (by dsimp [k']; omega)
    have hIcc : Finset.Icc j k = insert k (Finset.Icc j k') := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      dsimp [k']
      omega
    have hk_not_mem : k ∉ Finset.Icc j k' := by
      simp only [Finset.mem_Icc, Fin.le_def]
      dsimp [k']
      omega
    rw [hIcc, Finset.sum_insert hk_not_mem, ih hjk' (by dsimp [k'])]
    rw [firstDeriv_def]
    have heq : (⟨k'.val + 1, by omega⟩ : Fin n) = ⟨k.val, by omega⟩ := by
      apply Fin.ext
      dsimp [k']
      omega
    rw [heq]
    ring

/-- Telescoping identity expressing `(σ b : ℤ) - (σ a : ℤ)` for `a ≤ b` in `Fin n` as a sum of
first discrete derivatives over `Finset.Ico a.val b.val`. -/
theorem sub_eq_sum_firstDeriv (σ : Perm (Fin n)) {a b : Fin n} (hab : a ≤ b) :
    (σ b : ℤ) - (σ a : ℤ) =
      ∑ i ∈ Finset.Ico a.val b.val, if h : i < n - 1 then firstDeriv σ ⟨i, h⟩ else 0 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlt_val : a.val < b.val := Fin.lt_def.mp hlt
    have hb_lt : b.val < n := b.isLt
    let j : Fin (n - 1) := ⟨a.val, by omega⟩
    let k : Fin (n - 1) := ⟨b.val - 1, by omega⟩
    have hjk : j ≤ k := Fin.le_def.mpr (by dsimp [j, k]; omega)
    have hsum := sum_Icc_firstDeriv σ hjk
    have ha_eq : (⟨j.val, by omega⟩ : Fin n) = a := Fin.ext rfl
    have hb_eq : (⟨k.val + 1, by omega⟩ : Fin n) = b := by
      apply Fin.ext
      dsimp [k]
      omega
    rw [ha_eq, hb_eq] at hsum
    rw [← hsum]
    refine Finset.sum_nbij (fun x : Fin (n - 1) ↦ x.val) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_Icc, Fin.le_def] at hx
      simp only [Finset.mem_Ico]
      dsimp [j, k] at hx
      omega
    · intro x _ y _ hxy
      exact Fin.ext hxy
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Ico] at hi
      refine ⟨⟨i, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_Icc, Fin.le_def]
      dsimp [j, k]
      omega
    · intro x _
      simp [x.isLt]

/-- A permutation in `Perm (Fin n)` is uniquely determined by its first discrete
derivative. -/
theorem firstDeriv_injective (n : ℕ) : Function.Injective (firstDeriv (n := n)) := by
  intro σ τ h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact i.elim0
  · let z : Fin n := ⟨0, hn⟩
    let c : ℤ := (σ z : ℤ) - (τ z : ℤ)
    have hshift : ∀ i : Fin n, (σ i : ℤ) = (τ i : ℤ) + c := by
      intro i
      have hzi : z ≤ i := Fin.le_def.mpr (Nat.zero_le _)
      have hσ := sub_eq_sum_firstDeriv σ hzi
      have hτ := sub_eq_sum_firstDeriv τ hzi
      rw [h] at hσ
      have heq : (σ i : ℤ) - (σ z : ℤ) = (τ i : ℤ) - (τ z : ℤ) := hσ.trans hτ.symm
      dsimp [c]
      omega
    have hsum_σ : ∑ i : Fin n, (σ i : ℤ) = ∑ i : Fin n, (i : ℤ) :=
      _root_.Equiv.sum_comp σ (fun i : Fin n ↦ (i : ℤ))
    have hsum_τ : ∑ i : Fin n, (τ i : ℤ) = ∑ i : Fin n, (i : ℤ) :=
      _root_.Equiv.sum_comp τ (fun i : Fin n ↦ (i : ℤ))
    have hsum_eq : ∑ i : Fin n, (σ i : ℤ) = (∑ i : Fin n, (τ i : ℤ)) + (n : ℤ) * c := by
      calc
        ∑ i : Fin n, (σ i : ℤ) = ∑ i : Fin n, ((τ i : ℤ) + c) :=
          Finset.sum_congr rfl fun i _ ↦ hshift i
        _ = (∑ i : Fin n, (τ i : ℤ)) + ∑ _i : Fin n, c := Finset.sum_add_distrib
        _ = (∑ i : Fin n, (τ i : ℤ)) + (n : ℤ) * c := by
          simp [Finset.sum_const, Finset.card_univ]
    have hnc : (n : ℤ) * c = 0 := by omega
    have hc : c = 0 := (mul_eq_zero.mp hnc).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    ext i
    have hi := hshift i
    rw [hc, add_zero] at hi
    exact Int.ofNat.inj hi

/-- An integer vector `β : Fin (n - 1) → ℤ` is the first discrete derivative of some permutation
in `Perm (Fin n)` if and only if every nonempty contiguous block sum `∑ i ∈ Icc j k, β i`
is nonzero and has absolute value at most `n - 1`. -/
theorem exists_firstDeriv_eq_iff (n : ℕ) (β : Fin (n - 1) → ℤ) :
    (∃ σ : Perm (Fin n), firstDeriv σ = β) ↔
      ∀ j k : Fin (n - 1), j ≤ k →
        0 < |∑ i ∈ Finset.Icc j k, β i| ∧ |∑ i ∈ Finset.Icc j k, β i| ≤ (n : ℤ) - 1 := by
  constructor
  · rintro ⟨σ, rfl⟩ j k hjk
    rw [sum_Icc_firstDeriv σ hjk]
    have hne : σ ⟨k.val + 1, by omega⟩ ≠ σ ⟨j.val, by omega⟩ := fun heq ↦ by
      have hidx : (⟨k.val + 1, by omega⟩ : Fin n).val = (⟨j.val, by omega⟩ : Fin n).val :=
        congrArg Fin.val (σ.injective heq)
      have := Fin.le_def.mp hjk
      dsimp at hidx; omega
    have hsub_ne : (σ ⟨k.val + 1, by omega⟩ : ℤ) - (σ ⟨j.val, by omega⟩ : ℤ) ≠ 0 :=
      fun h0 ↦ hne (Fin.ext (Int.ofNat.inj (sub_eq_zero.mp h0)))
    refine ⟨abs_pos.mpr hsub_ne, ?_⟩
    rw [abs_le]
    have h1 := (σ ⟨k.val + 1, by omega⟩).isLt
    have h2 := (σ ⟨j.val, by omega⟩).isLt
    omega
  · intro hβ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, funext fun j ↦ j.elim0⟩
    · let p : Fin n → ℤ := fun i ↦
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < i.val), β t
      have hp_sub : ∀ {a b : Fin n} (hab : a < b),
          p b - p a =
            ∑ t ∈ Finset.Icc (⟨a.val, by omega⟩ : Fin (n - 1)) ⟨b.val - 1, by omega⟩, β t := by
        intro a b hab
        have hlt_val : a.val < b.val := Fin.lt_def.mp hab
        have hsub :
            Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < a.val) ⊆
              Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < b.val) := fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
        have hsdiff :
            Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < b.val) \
              Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < a.val) =
              Finset.Icc (⟨a.val, by omega⟩ : Fin (n - 1)) ⟨b.val - 1, by omega⟩ := by
          ext t
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Icc, Fin.le_def]
          omega
        have hsum := Finset.sum_sdiff hsub (f := β)
        rw [hsdiff] at hsum; dsimp [p]; omega
      have hp_lt : ∀ {a b : Fin n} (hab : a < b),
          0 < |p b - p a| ∧ |p b - p a| ≤ (n : ℤ) - 1 := fun {a b} hab ↦ by
        rw [hp_sub hab]
        exact hβ ⟨a.val, by omega⟩ ⟨b.val - 1, by omega⟩
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hab; dsimp; omega))
      have hp_inj : Function.Injective p := by
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos := (hp_lt hlt).1; rw [hab, sub_self, abs_zero] at hpos; exact lt_irrefl 0 hpos
        · have hpos := (hp_lt hgt).1; rw [hab, sub_self, abs_zero] at hpos; exact lt_irrefl 0 hpos
      have hp_bound : ∀ a b : Fin n, |p b - p a| ≤ (n : ℤ) - 1 := fun a b ↦ by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact (hp_lt hlt).2
        · simp only [sub_self, abs_zero]; omega
        · rw [abs_sub_comm]; exact (hp_lt hgt).2
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let m : ℤ := Finset.univ.inf' hne_univ p
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne_univ p
      have hm_le : ∀ i : Fin n, m ≤ p i := fun i ↦ Finset.inf'_le p (Finset.mem_univ i)
      have hp_le : ∀ i : Fin n, p i - m ≤ (n : ℤ) - 1 := fun i ↦ by
        have hb := hp_bound i₀ i
        change p i - Finset.univ.inf' hne_univ p ≤ (n : ℤ) - 1
        rw [hi₀]; exact (abs_le.mp hb).2
      let f : Fin n → Fin n := fun i ↦ ⟨(p i - m).toNat, by
        have := hm_le i; have := hp_le i; omega⟩
      have hf_val : ∀ i : Fin n, (f i : ℤ) = p i - m := fun i ↦ by
        dsimp [f]; have := hm_le i; omega
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have hval : (f a : ℤ) = (f b : ℤ) := by rw [hab]
        rw [hf_val, hf_val] at hval; exact hp_inj (by omega)
      refine ⟨_root_.Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
        funext fun j ↦ ?_⟩
      rw [firstDeriv_def]
      change (f ⟨j.val + 1, by omega⟩ : ℤ) - (f ⟨j.val, by omega⟩ : ℤ) = β j
      rw [hf_val, hf_val]
      have hdiff := hp_sub (a := ⟨j.val, by omega⟩) (b := ⟨j.val + 1, by omega⟩)
        (Fin.lt_def.mpr (Nat.lt_succ_self _))
      have hsub_eq : (p ⟨j.val + 1, by omega⟩ - m) - (p ⟨j.val, by omega⟩ - m) =
          p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩ := by ring
      rw [hsub_eq, hdiff]
      have hleft : (⟨(⟨j.val, by omega⟩ : Fin n).val, j.isLt⟩ : Fin (n - 1)) = j := Fin.ext rfl
      have hright : (⟨(⟨j.val + 1, by omega⟩ : Fin n).val - 1,
          by dsimp; have := j.isLt; omega⟩ : Fin (n - 1)) = j :=
        Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hleft, hright, Finset.Icc_self, Finset.sum_singleton]

end FirstDeriv

section SecondDeriv

variable {n : ℕ}

/-- The second discrete derivative of a permutation `σ : Perm (Fin n)` at index
`j : Fin (n - 2)`, given by `firstDeriv σ (j + 1) - firstDeriv σ j`. -/
def secondDeriv (σ : Perm (Fin n)) (j : Fin (n - 2)) : ℤ :=
  firstDeriv σ ⟨j.val + 1, by omega⟩ - firstDeriv σ ⟨j.val, by omega⟩

theorem secondDeriv_def (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    secondDeriv σ j = firstDeriv σ ⟨j.val + 1, by omega⟩ - firstDeriv σ ⟨j.val, by omega⟩ := by
  rfl

/-- Expansion of the second discrete derivative in terms of three consecutive values of `σ`. -/
theorem secondDeriv_eq_add_sub_two_mul (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    secondDeriv σ j =
      (σ ⟨j.val + 2, by omega⟩ : ℤ) + (σ ⟨j.val, by omega⟩ : ℤ) -
        2 * (σ ⟨j.val + 1, by omega⟩ : ℤ) := by
  rw [secondDeriv_def, firstDeriv_def, firstDeriv_def]
  ring

@[simp, grind =]
theorem secondDeriv_one (j : Fin (n - 2)) : secondDeriv (1 : Perm (Fin n)) j = 0 := by
  rw [secondDeriv_def, firstDeriv_one, firstDeriv_one, sub_self]

@[simp, grind =]
theorem secondDeriv_revPerm (j : Fin (n - 2)) :
    secondDeriv (Fin.revPerm (n := n)) j = 0 := by
  rw [secondDeriv_def, firstDeriv_revPerm, firstDeriv_revPerm, sub_self]

@[simp, grind =]
theorem secondDeriv_complement (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    secondDeriv (complement σ) j = -secondDeriv σ j := by
  rw [secondDeriv_def, secondDeriv_def, firstDeriv_complement, firstDeriv_complement]
  ring

@[simp, grind =]
theorem secondDeriv_reverse (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    secondDeriv (reverse σ) j = secondDeriv σ j.rev := by
  rw [secondDeriv_def, secondDeriv_def, firstDeriv_reverse, firstDeriv_reverse]
  have h1 : (⟨j.val + 1, by omega⟩ : Fin (n - 1)).rev = ⟨j.rev.val, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have h2 : (⟨j.val, by omega⟩ : Fin (n - 1)).rev = ⟨j.rev.val + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  rw [h1, h2]
  ring

/-- A permutation in `Perm (Fin n)` has identically zero second discrete derivative if and
only if it is the identity permutation `1` or the full reversal `Fin.revPerm`. -/
theorem secondDeriv_eq_zero_iff (n : ℕ) (σ : Perm (Fin n)) :
    secondDeriv σ = 0 ↔ σ = 1 ∨ σ = Fin.revPerm := by
  constructor
  · intro h
    by_cases hn : n < 2
    · left
      ext i
      have hi := i.isLt
      have hσ := (σ i).isLt
      omega
    · have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
      let d : ℤ := firstDeriv σ ⟨0, by omega⟩
      have hconst : ∀ k : Fin (n - 1), firstDeriv σ k = d := by
        intro ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          have hstep := congrFun h ⟨k, by omega⟩
          simp only [Pi.zero_apply, secondDeriv_def, sub_eq_zero] at hstep
          exact hstep.trans (ih (by omega))
      let j0 : Fin (n - 1) := ⟨0, by omega⟩
      let jlast : Fin (n - 1) := ⟨n - 2, by omega⟩
      have hle : j0 ≤ jlast := Fin.le_def.mpr (Nat.zero_le _)
      have hIcc_univ : Finset.Icc j0 jlast = Finset.univ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_def]
        dsimp [j0, jlast]
        omega
      have hsum := sum_Icc_firstDeriv σ hle
      rw [hIcc_univ] at hsum
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hsum_const : ∑ i : Fin (n - 1), firstDeriv σ i = ((n : ℤ) - 1) * d := by
        calc
          ∑ i : Fin (n - 1), firstDeriv σ i = ∑ _i : Fin (n - 1), d :=
            Finset.sum_congr rfl fun i _ ↦ hconst i
          _ = ((n - 1 : ℕ) : ℤ) * d := by simp [Finset.sum_const, Finset.card_univ]
          _ = ((n : ℤ) - 1) * d := by rw [hcast]
      rw [hsum_const] at hsum
      have h1 : (σ ⟨jlast.val + 1, by omega⟩ : ℕ) < n := (σ ⟨jlast.val + 1, by omega⟩).isLt
      have h2 : (σ ⟨j0.val, by omega⟩ : ℕ) < n := (σ ⟨j0.val, by omega⟩).isLt
      have habs_le : |((n : ℤ) - 1) * d| ≤ (n : ℤ) - 1 := by
        rw [hsum, abs_le]
        omega
      have hn1_pos : (0 : ℤ) < (n : ℤ) - 1 := by omega
      rw [abs_mul, abs_of_pos hn1_pos] at habs_le
      have hd_le : |d| ≤ 1 := by nlinarith
      have hd_ne : d ≠ 0 := firstDeriv_ne_zero σ ⟨0, by omega⟩
      have hd_cases : d = 1 ∨ d = -1 := by
        rcases abs_le.mp hd_le with ⟨hlo, hhi⟩
        omega
      rcases hd_cases with hd1 | hdm1
      · left
        apply firstDeriv_injective n
        funext k
        rw [hconst k, hd1, firstDeriv_one]
      · right
        apply firstDeriv_injective n
        funext k
        rw [hconst k, hdm1, firstDeriv_revPerm]
  · rintro (rfl | rfl)
    · funext j
      exact secondDeriv_one j
    · funext j
      exact secondDeriv_revPerm j

end SecondDeriv

section Witnesses

/-- Non-vacuity witness on `Fin 4`: the transposition `Equiv.swap 0 1` has nonzero second discrete
derivative (with value `3` at index `0`). -/
theorem exists_secondDeriv_ne_zero_fin4 :
    ∃ σ : Perm (Fin 4), secondDeriv σ ≠ 0 := by
  refine ⟨_root_.Equiv.swap (0 : Fin 4) 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp only [Pi.zero_apply, secondDeriv_eq_add_sub_two_mul] at h0
  norm_num [_root_.Equiv.swap_apply_def] at h0

/-- Non-vacuity witness on `Fin 4`: there exists an integer vector `β : Fin 3 → ℤ` realized as
the first discrete derivative of a permutation distinct from `1` and `Fin.revPerm`. -/
theorem exists_firstDeriv_eq_witness_fin4 :
    ∃ β : Fin 3 → ℤ, ∃ σ : Perm (Fin 4),
      σ ≠ 1 ∧ σ ≠ Fin.revPerm ∧ firstDeriv σ = β := by
  let σ : Perm (Fin 4) := _root_.Equiv.swap (0 : Fin 4) 1
  refine ⟨firstDeriv σ, σ, ?_, ?_, rfl⟩
  · intro h
    have h0 := DFunLike.congr_fun h 0
    simp [σ] at h0
  · intro h
    have h0 := DFunLike.congr_fun h 0
    simp [σ] at h0

/-- Sharpness witness for the positivity condition in `exists_firstDeriv_eq_iff` on `Fin 4`:
`β = ![1, -1, 1]` has every entry in `{±1}`, yet fails to be realized because its contiguous sum
over `[0, 1]` vanishes. -/
theorem not_exists_firstDeriv_eq_zero_sum_fin4 :
    ∃ β : Fin 3 → ℤ, (∀ i : Fin 3, 0 < |β i| ∧ |β i| ≤ 3) ∧
      ¬ ∃ σ : Perm (Fin 4), firstDeriv σ = β := by
  let β : Fin 3 → ℤ := ![1, -1, 1]
  refine ⟨β, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rw [exists_firstDeriv_eq_iff]
    intro h
    have h01 := (h 0 1 (by decide)).1
    have hsum : ∑ i ∈ Finset.Icc (0 : Fin 3) 1, β i = 0 := by decide
    rw [hsum, abs_zero] at h01
    exact lt_irrefl 0 h01

/-- Sharpness witness for the upper-bound condition in `exists_firstDeriv_eq_iff` on `Fin 4`:
`β = ![2, 2, -1]` has every nonempty contiguous block sum nonzero and every single entry bounded
by `3`, yet fails to be realized because `|β 0 + β 1| = 4 > 3`. -/
theorem not_exists_firstDeriv_eq_large_sum_fin4 :
    ∃ β : Fin 3 → ℤ,
      (∀ i : Fin 3, |β i| ≤ 3) ∧
      (∀ j k : Fin 3, j ≤ k → 0 < |∑ i ∈ Finset.Icc j k, β i|) ∧
      ¬ ∃ σ : Perm (Fin 4), firstDeriv σ = β := by
  let β : Fin 3 → ℤ := ![2, 2, -1]
  refine ⟨β, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro j k hjk
    revert j k hjk
    decide
  · rw [exists_firstDeriv_eq_iff]
    intro h
    have h01 := (h 0 1 (by decide)).2
    have hsum : ∑ i ∈ Finset.Icc (0 : Fin 3) 1, β i = 4 := by decide
    rw [hsum] at h01
    norm_num at h01

end Witnesses

end PaperLib.Equiv.Perm
