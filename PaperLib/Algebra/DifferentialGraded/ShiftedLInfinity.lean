module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.LinearAlgebra.Graded.Multilinear

import Mathlib.Tactic.Abel
import TauCeti.Algebra.Ring.NegOnePow

/-!
# All-Arity Shifted $L_\infty$-Algebras and Koszul Sign Calculus

This module develops Koszul permutation signs, `(p, q)`-unshuffles, graded symmetry of
multilinear maps, and all-arity shifted $L_\infty$-algebras ($L_\infty[1]$-algebras) over an
arbitrary commutative ring `R`, together with strict specialization and the canonical embedding
of differential graded Lie algebras (`TauCeti.IsDGLieAlgebra`).

## Main definitions and results

* `DifferentialGraded.koszulExp`, `DifferentialGraded.koszulSign`,
  `DifferentialGraded.koszulSign_mul`, `DifferentialGraded.koszulSign_inv`: Koszul inversion
  exponents and signs with the 1-cocycle and inversion laws.
* `DifferentialGraded.IsUnshuffle`, `DifferentialGraded.unshuffles`,
  `DifferentialGraded.unshuffles_zero_right`, `DifferentialGraded.unshuffles_one_one`:
  `(p, q)`-unshuffles and low-arity classifications.
* `DifferentialGraded.IsGradedSymmetric`, `DifferentialGraded.unshuffleTerm`,
  `DifferentialGraded.unshuffleEval`, `DifferentialGraded.unshuffleEval_one`,
  `DifferentialGraded.unshuffleEval_two`, `DifferentialGraded.unshuffleEval_three`:
  graded-symmetric multilinear maps and all-arity unshuffle composition.
* `DifferentialGraded.ShiftedLInfinityAlgebra`, `DifferentialGraded.ShiftedLInfinityAlgebra.ext`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.differential`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.b_one_comp_self`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.differential_comp_self`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.graded_leibniz`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.homotopy_jacobi`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.IsStrict`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.IsStrict.strict_jacobi`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.ofDGLie`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.ofDGLie_isStrict`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.ofDGLie_differential`,
  `DifferentialGraded.ShiftedLInfinityAlgebra.ofDGLie_b_two_of_mem`.
-/

public section

namespace DifferentialGraded

open scoped BigOperators
open TauCeti

/-! ### 1. Koszul permutation signs, `(p, q)`-unshuffles, and graded symmetry -/

section KoszulSigns

/-- The Koszul inversion exponent of a permutation `σ` on a degree vector `d : Fin n → ℤ`:
the sum of `d (σ i) * d (σ j)` over all pairs `i < j` with `σ j < σ i`. -/
def koszulExp {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ j < σ i then d (σ i) * d (σ j) else 0

/-- Definitional equation for `koszulExp`. -/
theorem koszulExp_def {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    koszulExp d σ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ j < σ i then d (σ i) * d (σ j) else 0 := by rfl

/-- The Koszul inversion exponent of the identity permutation is zero. -/
@[simp]
theorem koszulExp_one {n : ℕ} (d : Fin n → ℤ) : koszulExp d (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [koszulExp_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl i)

/-- The Koszul sign `(-1)^(koszulExp d σ) ∈ ℤˣ` of a permutation `σ` on degrees `d`. -/
def koszulSign {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℤˣ :=
  (koszulExp d σ).negOnePow

/-- Definitional equation for `koszulSign`. -/
theorem koszulSign_def {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    koszulSign d σ = (koszulExp d σ).negOnePow := by rfl

/-- The Koszul sign of the identity permutation is `1`. -/
@[simp]
theorem koszulSign_one {n : ℕ} (d : Fin n → ℤ) : koszulSign d (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [koszulSign_def]

private theorem koszulExp_eq_sum_inv {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    koszulExp d σ =
      ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ σ.symm v < σ.symm u then d u * d v else 0 := by
  rw [koszulExp_def, ← Equiv.sum_comp σ.symm]
  trans ∑ v : Fin n, ∑ u : Fin n, if u < v ∧ σ.symm v < σ.symm u then d u * d v else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp only [Equiv.apply_symm_apply]
    by_cases h : u < v ∧ σ.symm v < σ.symm u
    · simp [h.1, h.2, mul_comm]
    · have h' : ¬(σ.symm v < σ.symm u ∧ u < v) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩; simp [h, h']
  · exact Finset.sum_comm

private theorem koszulExp_comp_eq_sum_xor {n : ℕ} (d : Fin n → ℤ) (σ τ : Equiv.Perm (Fin n)) :
    koszulExp (d ∘ σ) τ =
      ∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧
            ((σ.symm u < σ.symm v ∧ (σ * τ).symm v < (σ * τ).symm u) ∨
             (σ.symm v < σ.symm u ∧ (σ * τ).symm u < (σ * τ).symm v))
        then d u * d v else 0 := by
  rw [koszulExp_eq_sum_inv]
  have hre : (∑ a : Fin n, ∑ b : Fin n,
      if a < b ∧ τ.symm b < τ.symm a then (d ∘ σ) a * (d ∘ σ) b else 0) =
      ∑ u : Fin n, ∑ v : Fin n,
        if σ.symm u < σ.symm v ∧ (σ * τ).symm v < (σ * τ).symm u then d u * d v else 0 := by
    rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmul : ∀ w : Fin n, τ.symm (σ.symm w) = (σ * τ).symm w := fun _ ↦ rfl
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hmul]
  rw [hre]
  have hsplit : ∀ (f : Fin n → Fin n → ℤ), (∀ u, f u u = 0) →
      (∑ u : Fin n, ∑ v : Fin n, f u v) =
        ∑ u : Fin n, ∑ v : Fin n, if u < v then f u v + f v u else 0 := fun f hf ↦ by
    have h1 : (∑ u : Fin n, ∑ v : Fin n, f u v) =
        (∑ u : Fin n, ∑ v : Fin n, if u < v then f u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if v < u then f u v else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hf u]
      · simp [hgt, not_lt.mpr hgt.le]
    rw [h1, Finset.sum_comm (s := Finset.univ) (f := fun u v ↦ if v < u then f u v else 0)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> abel
  rw [hsplit _ (fun u ↦ by simp)]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u < v
  · rcases lt_or_gt_of_ne (fun h ↦ huv.ne (σ.symm.injective h)) with hlt | hgt
    · simp [huv, hlt, not_lt.mpr hlt.le]
    · simp [huv, hgt, not_lt.mpr hgt.le, mul_comm]
  · simp [huv]

/-- The 1-cocycle law for Koszul signs:
`koszulSign d (σ * τ) = koszulSign d σ * koszulSign (d ∘ σ) τ`. -/
theorem koszulSign_mul {n : ℕ} (d : Fin n → ℤ) (σ τ : Equiv.Perm (Fin n)) :
    koszulSign d (σ * τ) = koszulSign d σ * koszulSign (d ∘ σ) τ := by
  rw [koszulSign_def, koszulSign_def, koszulSign_def, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  have heven : Even (koszulExp d (σ * τ) + (koszulExp d σ + koszulExp (d ∘ σ) τ)) := by
    rw [koszulExp_eq_sum_inv d (σ * τ), koszulExp_eq_sum_inv d σ, koszulExp_comp_eq_sum_xor d σ τ]
    simp only [← Finset.sum_add_distrib]
    refine Finset.even_sum _ fun u _ ↦ Finset.even_sum _ fun v _ ↦ ?_
    by_cases huv : u < v
    · rcases lt_or_gt_of_ne (fun h ↦ huv.ne (σ.symm.injective h)) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (fun h ↦ huv.ne ((σ * τ).symm.injective h)) with h2 | h2 <;>
        simp [huv, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
    · simp [huv]
  obtain ⟨k, hk⟩ := heven; exact ⟨k - (koszulExp d σ + koszulExp (d ∘ σ) τ), by omega⟩

/-- Koszul sign of an inverse permutation. -/
theorem koszulSign_inv {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    koszulSign (d ∘ σ) σ⁻¹ = koszulSign d σ := by
  have h := koszulSign_mul d σ σ⁻¹; rw [mul_inv_cancel, koszulSign_one] at h
  calc koszulSign (d ∘ σ) σ⁻¹ = koszulSign d σ * (koszulSign d σ * koszulSign (d ∘ σ) σ⁻¹) := by
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = koszulSign d σ := by rw [← h, mul_one]

/-- Koszul sign of swapping two elements of degrees `p` and `q`. -/
@[simp]
theorem koszulSign_swap_fin_two (p q : ℤ) :
    koszulSign ![p, q] (Equiv.swap (0 : Fin 2) 1) = (p * q).negOnePow := by
  rw [koszulSign_def, koszulExp_def]; simp [Fin.sum_univ_two, mul_comm]

/-- A `(p, q)`-unshuffle is a permutation of `Fin (p + q)` that is strictly increasing on the
first `p` positions and strictly increasing on the last `q` positions. -/
def IsUnshuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ i j : Fin p, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
  (∀ i j : Fin q, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j))

/-- Characterization of `(p, q)`-unshuffles. -/
@[simp, grind =]
theorem isUnshuffle_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    IsUnshuffle p q σ ↔
      (∀ i j : Fin p, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
      (∀ i j : Fin q, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j)) := by rfl

/-- The finite set of all `(p, q)`-unshuffles in `Equiv.Perm (Fin (p + q))`. -/
noncomputable def unshuffles (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  by classical exact Finset.univ.filter (IsUnshuffle p q)

/-- Membership in `unshuffles p q`. -/
@[simp]
theorem mem_unshuffles {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    σ ∈ unshuffles p q ↔ IsUnshuffle p q σ := by classical simp [unshuffles]

/-- The identity permutation is always a `(p, q)`-unshuffle. -/
theorem isUnshuffle_one (p q : ℕ) : IsUnshuffle p q (1 : Equiv.Perm (Fin (p + q))) :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ Nat.add_lt_add_left h p⟩

private theorem perm_eq_one_of_strictMono {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) :
    σ = 1 := by
  have hge : ∀ (τ : Equiv.Perm (Fin n)), StrictMono τ → ∀ (k : ℕ) (hk : k < n),
      k ≤ (τ ⟨k, hk⟩).val := fun τ hτ k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih => intro hk; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (hτ (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)))
  have hinv : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hnot; have := h.monotone (le_of_not_gt hnot)
    simp only [Equiv.apply_symm_apply] at this; exact not_lt_of_ge this hab
  ext i; refine le_antisymm ?_ (hge σ h i.1 i.2)
  simpa using h.monotone (show (i : Fin n) ≤ σ.symm i from hge σ.symm hinv i.1 i.2)

/-- When `q = 0`, the identity permutation is the unique `(p, 0)`-unshuffle. -/
theorem unshuffles_zero_right (p : ℕ) :
    unshuffles p 0 = {(1 : Equiv.Perm (Fin (p + 0)))} := by
  ext σ; simp only [mem_unshuffles, Finset.mem_singleton]
  refine ⟨fun h ↦ perm_eq_one_of_strictMono fun i j hij ↦ ?_, fun h ↦ h ▸ isUnshuffle_one p 0⟩
  simpa using h.1 (Fin.cast (Nat.add_zero p) i) (Fin.cast (Nat.add_zero p) j) hij

private theorem fin2_perm_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have := (σ 0).isLt; have := (σ 1).isLt
  have : (σ 0).val ≠ (σ 1).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  by_cases h : (σ 0).val = 0
  · left; ext i; fin_cases i <;> simp <;> omega
  · right; ext i; fin_cases i <;> simp <;> omega

/-- Explicit enumeration of `(1, 1)`-unshuffles. -/
theorem unshuffles_one_one :
    unshuffles 1 1 = {(1 : Equiv.Perm (Fin (1 + 1))), Equiv.swap 0 1} := by
  ext σ; simp only [mem_unshuffles, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun _ ↦ fin2_perm_cases σ, fun _ ↦ ⟨fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega⟩⟩

private theorem fin3_perm_vals :
    (Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2) ∧
    (Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1) ∧
    ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 = 2 ∧
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 2 = 1) ∧
    ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 = 1 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2 = 0) := by decide

/-- Explicit enumeration of `(1, 2)`-unshuffles. -/
theorem unshuffles_one_two :
    unshuffles 1 2 =
      {(1 : Equiv.Perm (Fin (1 + 2))), Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  have hs := fin3_perm_vals.1; have hc := fin3_perm_vals.2.2.1
  ext σ; simp only [mem_unshuffles, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (σ 1).val < (σ 2).val := h.2 0 1 (by decide)
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    have : (σ 0).val ≠ (σ 1).val := fun e ↦ absurd (σ.injective (Fin.ext e)) (by decide)
    have : (σ 0).val ≠ (σ 2).val := fun e ↦ absurd (σ.injective (Fin.ext e)) (by decide)
    by_cases ha : (σ 0).val = 0
    · left; ext i; fin_cases i <;> simp <;> omega
    · by_cases hb : (σ 0).val = 1
      · right; left; ext i; fin_cases i <;> simp [hs.1, hs.2.1, hs.2.2] <;> omega
      · right; right; ext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2] <;> omega
  · rcases h with rfl | rfl | rfl
    · exact isUnshuffle_one 1 2
    · exact ⟨fun _ _ _ ↦ by omega,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.natAdd]⟩
    · exact ⟨fun _ _ _ ↦ by omega,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.natAdd]⟩

/-- Explicit enumeration of `(2, 1)`-unshuffles. -/
theorem unshuffles_two_one :
    unshuffles 2 1 =
      {(1 : Equiv.Perm (Fin (2 + 1))), Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  have hs := fin3_perm_vals.2.1; have hc := fin3_perm_vals.2.2.2
  ext σ; simp only [mem_unshuffles, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (σ 0).val < (σ 1).val := h.1 0 1 (by decide)
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    have : (σ 0).val ≠ (σ 2).val := fun e ↦ absurd (σ.injective (Fin.ext e)) (by decide)
    have : (σ 1).val ≠ (σ 2).val := fun e ↦ absurd (σ.injective (Fin.ext e)) (by decide)
    by_cases ha : (σ 2).val = 2
    · left; ext i; fin_cases i <;> simp <;> omega
    · by_cases hb : (σ 2).val = 1
      · right; left; ext i; fin_cases i <;> simp [hs.1, hs.2.1, hs.2.2] <;> omega
      · right; right; ext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2] <;> omega
  · rcases h with rfl | rfl | rfl
    · exact isUnshuffle_one 2 1
    · exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.castAdd],
        fun _ _ _ ↦ by omega⟩
    · exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.castAdd],
        fun _ _ _ ↦ by omega⟩

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- A multilinear map `f : V^n → W` is **graded symmetric** with respect to
`G : InternalGrading R V ℤ` if permuting homogeneous inputs multiplies the output by the
corresponding Koszul sign. -/
def IsGradedSymmetric (G : InternalGrading R V ℤ) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤ) (x : Fin n → V),
    (∀ i, x i ∈ G.piece (d i)) → f (x ∘ σ) = koszulSign d σ • f x

/-- Characterization of `IsGradedSymmetric`. -/
@[simp, grind =]
theorem isGradedSymmetric_iff (G : InternalGrading R V ℤ) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) :
    IsGradedSymmetric G f ↔
      ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤ) (x : Fin n → V),
        (∀ i, x i ∈ G.piece (d i)) → f (x ∘ σ) = koszulSign d σ • f x := by rfl

/-- The zero multilinear map is graded symmetric. -/
theorem isGradedSymmetric_zero (G : InternalGrading R V ℤ) (n : ℕ) :
    IsGradedSymmetric G (0 : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W) :=
  fun _ _ _ _ ↦ by simp

/-- Every unary multilinear map is automatically graded symmetric. -/
theorem isGradedSymmetric_of_fin_one (G : InternalGrading R V ℤ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ V) W) :
    IsGradedSymmetric G f := fun σ _ _ _ ↦ by rw [Subsingleton.elim σ 1]; simp

/-- Graded symmetry of a binary multilinear map on homogeneous elements. -/
theorem IsGradedSymmetric.swap_two {G : InternalGrading R V ℤ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) W} (hf : IsGradedSymmetric G f)
    {p q : ℤ} {x y : V} (hx : x ∈ G.piece p) (hy : y ∈ G.piece q) :
    f ![y, x] = (p * q).negOnePow • f ![x, y] := by
  have h := hf (Equiv.swap (0 : Fin 2) 1) ![p, q] ![x, y] (fun i ↦ by fin_cases i <;> assumption)
  have hcomp : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by ext i; fin_cases i <;> rfl
  rwa [hcomp, koszulSign_swap_fin_two] at h

end KoszulSigns

/-! ### 2. Unshuffle composition and all-arity shifted $L_\infty$-algebras -/

section UnshuffleEval

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The `(p, q)`-unshuffle composition term
`∑_{σ ∈ Unsh(p, q)} ε(σ; d) • f_{q + 1}(g_p(x_{σ(0)}, ..., x_{σ(p - 1)}), x_{σ(p)}, ...)`. -/
noncomputable def unshuffleTerm
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V)
    {p q : ℕ} (d : Fin (p + q) → ℤ) (x : Fin (p + q) → V) : W :=
  ∑ σ ∈ unshuffles p q,
    koszulSign d σ •
      f (q + 1)
        (Fin.cons (g p fun i ↦ x (σ (Fin.castAdd q i))) (fun j ↦ x (σ (Fin.natAdd p j))))

/-- Definitional equation for `unshuffleTerm`. -/
theorem unshuffleTerm_def
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V)
    {p q : ℕ} (d : Fin (p + q) → ℤ) (x : Fin (p + q) → V) :
    unshuffleTerm f g d x =
      ∑ σ ∈ unshuffles p q,
        koszulSign d σ •
          f (q + 1)
            (Fin.cons (g p fun i ↦ x (σ (Fin.castAdd q i)))
              (fun j ↦ x (σ (Fin.natAdd p j)))) := by rfl

/-- The all-arity unshuffle composition sum encoding both the generalized Jacobi identities
(`f = g = b`) and the left-hand side of $L_\infty$-morphism equations. -/
noncomputable def unshuffleEval
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → V) : W :=
  ∑ p ∈ Finset.Icc 1 n,
    if hpn : p ≤ n then
      unshuffleTerm f g (d ∘ finCongr (Nat.add_sub_of_le hpn))
        (x ∘ finCongr (Nat.add_sub_of_le hpn))
    else 0

/-- Definitional equation for `unshuffleEval`. -/
theorem unshuffleEval_def
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → V) :
    unshuffleEval f g d x =
      ∑ p ∈ Finset.Icc 1 n,
        if hpn : p ≤ n then
          unshuffleTerm f g (d ∘ finCongr (Nat.add_sub_of_le hpn))
            (x ∘ finCongr (Nat.add_sub_of_le hpn))
        else 0 := by rfl

/-- Unshuffle composition term with `q = 0`. -/
theorem unshuffleTerm_zero_right
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V)
    {p : ℕ} (d : Fin (p + 0) → ℤ) (x : Fin (p + 0) → V) :
    unshuffleTerm f g d x = f 1 ![g p fun i ↦ x (Fin.castAdd 0 i)] := by
  rw [unshuffleTerm_def, unshuffles_zero_right, Finset.sum_singleton, koszulSign_one, one_smul]
  congr 1; ext i; fin_cases i; rfl

/-- Unshuffle evaluation at arity `1`. -/
theorem unshuffleEval_one
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V) (p : ℤ) (x : V) :
    unshuffleEval f g ![p] ![x] = f 1 ![g 1 ![x]] := by
  rw [unshuffleEval_def, Finset.Icc_self, Finset.sum_singleton]; simp only [le_refl, ↓reduceDIte]
  rw [show (![x] ∘ finCongr (Nat.add_sub_of_le (le_refl 1))) = ![x] from by ext i; fin_cases i; rfl,
    unshuffleTerm_zero_right,
    show (fun i : Fin 1 ↦ ![x] (Fin.castAdd 0 i)) = ![x] from by ext i; fin_cases i; rfl]

/-- Unshuffle evaluation at arity `2`. -/
theorem unshuffleEval_two
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V) (p q : ℤ) (x y : V) :
    unshuffleEval f g ![p, q] ![x, y] =
      f 2 ![g 1 ![x], y] + (p * q).negOnePow • f 2 ![g 1 ![y], x] + f 1 ![g 2 ![x, y]] := by
  rw [unshuffleEval_def, show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
  split_ifs with h1 _ <;> try omega
  rw [show (![p, q] ∘ finCongr (Nat.add_sub_of_le h1)) = ![p, q] from by
      ext i; fin_cases i <;> rfl,
    show (![x, y] ∘ finCongr (Nat.add_sub_of_le h1)) = ![x, y] from by
      ext i; fin_cases i <;> rfl,
    unshuffleTerm_def, unshuffles_one_one, Finset.sum_pair (by decide), koszulSign_one, one_smul,
    koszulSign_swap_fin_two, unshuffleTerm_zero_right]
  have h2 : ∀ (σ : Equiv.Perm (Fin 2)) (a b : V), ![x, y] (σ 0) = a → ![x, y] (σ 1) = b →
      Fin.cons (g 1 fun i ↦ ![x, y] (σ (Fin.castAdd 1 i)))
        (fun j ↦ ![x, y] (σ (Fin.natAdd 1 j))) = ![g 1 ![a], b] := fun σ a b h0 h1 ↦ by
    ext i; fin_cases i; · change g 1 _ = g 1 ![a]; congr 1; ext j; fin_cases j; exact h0
    · exact h1
  rw [h2 1 x y rfl rfl, h2 _ y x rfl rfl,
    show (fun i : Fin 2 ↦ ![x, y] (Fin.castAdd 0 i)) = ![x, y] from by ext i; fin_cases i <;> rfl]

/-- Koszul signs of the nontrivial `3`-element permutations appearing in `(1, 2)`- and
`(2, 1)`-unshuffles on degree vector `![p, q, r]`. -/
theorem koszulSign_fin3_vals (p q r : ℤ) :
    koszulSign ![p, q, r] (Equiv.swap (0 : Fin 3) 1) = (p * q).negOnePow ∧
    koszulSign ![p, q, r] (Equiv.swap (1 : Fin 3) 2) = (q * r).negOnePow ∧
    koszulSign ![p, q, r] (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) =
      ((p + q) * r).negOnePow ∧
    koszulSign ![p, q, r] (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) =
      (p * (q + r)).negOnePow := by
  have hv := fin3_perm_vals
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [koszulSign_def, koszulExp_def]
    simp [Fin.sum_univ_three, hv.1.1, hv.1.2.1, hv.1.2.2, mul_comm]
  · rw [koszulSign_def, koszulExp_def]
    simp [Fin.sum_univ_three, hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2, mul_comm]
  · rw [koszulSign_def, koszulExp_def]
    simp only [Fin.sum_univ_three, hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.1.2.2, lt_irrefl, false_and,
      ↓reduceIte, zero_add, add_zero, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide,
      show ¬((1 : Fin 3) < 0) by decide, show ¬((2 : Fin 3) < 0) by decide,
      show ¬((2 : Fin 3) < 1) by decide, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  · rw [koszulSign_def, koszulExp_def]
    simp only [Fin.sum_univ_three, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, lt_irrefl, false_and,
      ↓reduceIte, zero_add, add_zero, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide,
      show ¬((1 : Fin 3) < 0) by decide, show ¬((2 : Fin 3) < 0) by decide,
      show ¬((2 : Fin 3) < 1) by decide, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring

/-- Unshuffle evaluation at arity `3`. -/
theorem unshuffleEval_three
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V) (p q r : ℤ) (x y z : V) :
    unshuffleEval f g ![p, q, r] ![x, y, z] =
      f 3 ![g 1 ![x], y, z] + (p * q).negOnePow • f 3 ![g 1 ![y], x, z] +
        ((p + q) * r).negOnePow • f 3 ![g 1 ![z], x, y] +
      (f 2 ![g 2 ![x, y], z] + (q * r).negOnePow • f 2 ![g 2 ![x, z], y] +
        (p * (q + r)).negOnePow • f 2 ![g 2 ![y, z], x]) +
      f 1 ![g 3 ![x, y, z]] := by
  rw [unshuffleEval_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  split_ifs with h1 _ _ <;> try omega
  have hk := koszulSign_fin3_vals p q r; have hv := fin3_perm_vals
  rw [show (![p, q, r] ∘ finCongr (Nat.add_sub_of_le h1)) = ![p, q, r] from by
      ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ finCongr (Nat.add_sub_of_le h1)) = ![x, y, z] from by
      ext i; fin_cases i <;> rfl,
    unshuffleTerm_def, unshuffleTerm_def, unshuffles_one_two, unshuffles_two_one,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    koszulSign_one, one_smul, one_smul, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, unshuffleTerm_zero_right]
  have h1' : ∀ (σ : Equiv.Perm (Fin 3)) (a b c : V),
      ![x, y, z] (σ 0) = a → ![x, y, z] (σ 1) = b → ![x, y, z] (σ 2) = c →
      Fin.cons (g 1 fun i ↦ ![x, y, z] (σ (Fin.castAdd 2 i)))
        (fun j ↦ ![x, y, z] (σ (Fin.natAdd 1 j))) = ![g 1 ![a], b, c] := fun σ a b c h0 h1 h2 ↦ by
    ext i; fin_cases i
    · change g 1 _ = g 1 ![a]; congr 1; ext j; fin_cases j; exact h0
    · exact h1
    · exact h2
  have h2' : ∀ (σ : Equiv.Perm (Fin 3)) (a b c : V),
      ![x, y, z] (σ 0) = a → ![x, y, z] (σ 1) = b → ![x, y, z] (σ 2) = c →
      Fin.cons (g 2 fun i ↦ ![x, y, z] (σ (Fin.castAdd 1 i)))
        (fun j ↦ ![x, y, z] (σ (Fin.natAdd 2 j))) = ![g 2 ![a, b], c] := fun σ a b c h0 h1 h2 ↦ by
    ext i; fin_cases i
    · change g 2 _ = g 2 ![a, b]; congr 1; ext j; fin_cases j <;> assumption
    · exact h2
  rw [h1' 1 x y z rfl rfl rfl,
    h1' _ y x z (by rw [hv.1.1]; rfl) (by rw [hv.1.2.1]; rfl) (by rw [hv.1.2.2]; rfl),
    h1' _ z x y (by rw [hv.2.2.1.1]; rfl) (by rw [hv.2.2.1.2.1]; rfl) (by rw [hv.2.2.1.2.2]; rfl),
    h2' 1 x y z rfl rfl rfl,
    h2' _ x z y (by rw [hv.2.1.1]; rfl) (by rw [hv.2.1.2.1]; rfl) (by rw [hv.2.1.2.2]; rfl),
    h2' _ y z x (by rw [hv.2.2.2.1]; rfl) (by rw [hv.2.2.2.2.1]; rfl) (by rw [hv.2.2.2.2.2]; rfl),
    show (fun i : Fin 3 ↦ ![x, y, z] (Fin.castAdd 0 i)) = ![x, y, z] from by
      ext i; fin_cases i <;> rfl]
  abel

end UnshuffleEval

/-- An **all-arity shifted $L_\infty$-algebra** ($L_\infty[1]$-algebra) on a module `V` over a
commutative ring `R`: an internal `ℤ`-grading `grading` equipped with graded-symmetric
degree-`+1` multilinear brackets `b n` (`n ≥ 1`, `b 0 = 0`) satisfying the all-arity generalized
Jacobi (`D² = 0`) unshuffle identities. -/
@[ext]
structure ShiftedLInfinityAlgebra (R : Type*) (V : Type*)
    [CommRing R] [AddCommGroup V] [Module R V] where
  /-- The internal `ℤ`-grading on the shifted underlying module `V`. -/
  grading : InternalGrading R V ℤ
  /-- The `n`-ary symmetric multilinear brackets (`b 0 = 0`). -/
  b : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V
  /-- The nullary bracket vanishes (uncurved). -/
  b_zero : b 0 = 0
  /-- Every positive-arity bracket is homogeneous of degree `+1`. -/
  b_degree : ∀ n : ℕ, 0 < n →
    TauCeti.MultilinearMap.IsHomogeneous (b n) (fun _ ↦ grading.piece) grading.piece 1
  /-- Every bracket is graded symmetric with respect to `grading`. -/
  b_symm : ∀ n : ℕ, IsGradedSymmetric grading (b n)
  /-- All-arity generalized Jacobi identity (`D² = 0`). -/
  gen_jacobi : ∀ (n : ℕ), 0 < n → ∀ (d : Fin n → ℤ) (x : Fin n → V),
    (∀ i, x i ∈ grading.piece (d i)) → unshuffleEval b b d x = 0

namespace ShiftedLInfinityAlgebra

section Operations

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The linear differential `b_1 : V →ₗ[R] V` of a shifted $L_\infty$-algebra. -/
def differential (L : ShiftedLInfinityAlgebra R V) : V →ₗ[R] V where
  toFun x := L.b 1 ![x]
  map_add' x y := by
    have h := (L.b 1).map_update_add ![x] 0 x y
    rwa [show Function.update (![x] : Fin 1 → V) 0 (x + y) = ![x + y] from by
        ext i; fin_cases i; rfl,
      show Function.update (![x] : Fin 1 → V) 0 x = ![x] from by ext i; fin_cases i; rfl,
      show Function.update (![x] : Fin 1 → V) 0 y = ![y] from by ext i; fin_cases i; rfl] at h
  map_smul' r x := by
    have h := (L.b 1).map_update_smul ![x] 0 r x
    rwa [show Function.update (![x] : Fin 1 → V) 0 (r • x) = ![r • x] from by
        ext i; fin_cases i; rfl,
      show Function.update (![x] : Fin 1 → V) 0 x = ![x] from by ext i; fin_cases i; rfl] at h

/-- Definitional function coercion of `differential`. -/
theorem differential_def (L : ShiftedLInfinityAlgebra R V) :
    ⇑L.differential = fun x ↦ L.b 1 ![x] := by rfl

/-- Evaluation of `differential`. -/
@[simp]
theorem differential_apply (L : ShiftedLInfinityAlgebra R V) (x : V) :
    L.differential x = L.b 1 ![x] := by rfl

/-- The differential `b_1` is homogeneous of degree `+1`. -/
theorem isHomogeneous_differential (L : ShiftedLInfinityAlgebra R V) :
    TauCeti.LinearMap.IsHomogeneous L.differential L.grading.piece L.grading.piece 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
  simpa using (L.b_degree 1 (by decide)).map_mem ![p] ![x] (fun i ↦ by fin_cases i; exact hx)

/-- Arity-1 generalized Jacobi identity: `b_1 (b_1 x) = 0` for all `x : V`. -/
theorem b_one_comp_self (L : ShiftedLInfinityAlgebra R V) (x : V) :
    L.b 1 ![L.b 1 ![x]] = 0 := by
  have h : L.differential ∘ₗ L.differential = 0 :=
    L.grading.linearMap_ext fun p u hu ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, differential_apply]
      have hj := L.gen_jacobi 1 (by decide) ![p] ![u] (fun i ↦ by fin_cases i; exact hu)
      rwa [unshuffleEval_one] at hj
  simpa [differential_apply] using LinearMap.congr_fun h x

/-- The differential of a shifted $L_\infty$-algebra squares to zero (`d ∘ₗ d = 0`). -/
theorem differential_comp_self (L : ShiftedLInfinityAlgebra R V) :
    L.differential ∘ₗ L.differential = 0 := by ext x; exact L.b_one_comp_self x

/-- Arity-2 generalized Jacobi identity: `b_1` is a graded derivation of `b_2`. -/
theorem graded_leibniz (L : ShiftedLInfinityAlgebra R V) {p q : ℤ} {x y : V}
    (hx : x ∈ L.grading.piece p) (hy : y ∈ L.grading.piece q) :
    L.b 1 ![L.b 2 ![x, y]] + L.b 2 ![L.b 1 ![x], y] + p.negOnePow • L.b 2 ![x, L.b 1 ![y]] = 0 := by
  have hj := L.gen_jacobi 2 (by decide) ![p, q] ![x, y] (fun i ↦ by fin_cases i <;> assumption)
  have hby : L.b 1 ![y] ∈ L.grading.piece (q + 1) := L.isHomogeneous_differential.map_mem hy
  rw [unshuffleEval_two, (L.b_symm 2).swap_two hx hby, smul_smul,
    show (p * q).negOnePow * (p * (q + 1)).negOnePow = p.negOnePow from by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩] at hj
  rw [← hj]; abel

/-- Arity-3 generalized Jacobi identity: graded homotopy Jacobi identity for `b_2` up to
`b_1 b_3 + b_3 b_1`. -/
theorem homotopy_jacobi (L : ShiftedLInfinityAlgebra R V) {p q r : ℤ} {x y z : V}
    (hx : x ∈ L.grading.piece p) (hy : y ∈ L.grading.piece q) (hz : z ∈ L.grading.piece r) :
    L.b 2 ![L.b 2 ![x, y], z] + (q * r).negOnePow • L.b 2 ![L.b 2 ![x, z], y] +
      (p * (q + r)).negOnePow • L.b 2 ![L.b 2 ![y, z], x] +
      L.b 1 ![L.b 3 ![x, y, z]] + L.b 3 ![L.b 1 ![x], y, z] +
      p.negOnePow • L.b 3 ![x, L.b 1 ![y], z] +
      (p + q).negOnePow • L.b 3 ![x, y, L.b 1 ![z]] = 0 := by
  have hj := L.gen_jacobi 3 (by decide) ![p, q, r] ![x, y, z]
    (fun i ↦ by fin_cases i <;> assumption)
  rw [unshuffleEval_three] at hj
  have hby : L.b 1 ![y] ∈ L.grading.piece (q + 1) := L.isHomogeneous_differential.map_mem hy
  have hbz : L.b 1 ![z] ∈ L.grading.piece (r + 1) := L.isHomogeneous_differential.map_mem hz
  have hv := fin3_perm_vals
  have hsw1 : L.b 3 ![L.b 1 ![y], x, z] = (p * (q + 1)).negOnePow • L.b 3 ![x, L.b 1 ![y], z] := by
    have h := L.b_symm 3 (Equiv.swap (0 : Fin 3) 1) ![p, q + 1, r] ![x, L.b 1 ![y], z]
      (fun i ↦ by fin_cases i <;> assumption)
    rwa [show (![x, L.b 1 ![y], z] ∘ Equiv.swap (0 : Fin 3) 1) = ![L.b 1 ![y], x, z] from by
      ext i; fin_cases i <;> simp [hv.1.1, hv.1.2.1, hv.1.2.2],
      (koszulSign_fin3_vals p (q + 1) r).1] at h
  have hsw2 : L.b 3 ![L.b 1 ![z], x, y] =
      ((p + q) * (r + 1)).negOnePow • L.b 3 ![x, y, L.b 1 ![z]] := by
    let τ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
    have h := L.b_symm 3 τ ![p, q, r + 1] ![x, y, L.b 1 ![z]]
      (fun i ↦ by fin_cases i <;> assumption)
    have hc : (![x, y, L.b 1 ![z]] ∘ τ) = ![L.b 1 ![z], x, y] := by
      ext i; fin_cases i
      · change ![x, y, L.b 1 ![z]] (τ 0) = _; rw [hv.2.2.1.1]; rfl
      · change ![x, y, L.b 1 ![z]] (τ 1) = _; rw [hv.2.2.1.2.1]; rfl
      · change ![x, y, L.b 1 ![z]] (τ 2) = _; rw [hv.2.2.1.2.2]; rfl
    rwa [hc, (koszulSign_fin3_vals p q (r + 1)).2.2.1] at h
  rw [hsw1, hsw2, smul_smul, smul_smul,
    show (p * q).negOnePow * (p * (q + 1)).negOnePow = p.negOnePow from by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩,
    show ((p + q) * r).negOnePow * ((p + q) * (r + 1)).negOnePow = (p + q).negOnePow from by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨(p + q) * r, by ring⟩] at hj
  rw [← hj]; abel

/-- A shifted $L_\infty$-algebra is **strict** (a DG Lie algebra) if all brackets of arity
`≥ 3` vanish. -/
def IsStrict (L : ShiftedLInfinityAlgebra R V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → L.b n = 0

/-- Characterization of strict shifted $L_\infty$-algebras. -/
@[simp, grind =]
theorem isStrict_iff (L : ShiftedLInfinityAlgebra R V) :
    L.IsStrict ↔ ∀ n : ℕ, 3 ≤ n → L.b n = 0 := by rfl

/-- In a strict shifted $L_\infty$-algebra, `b_2` satisfies the strict graded Jacobi identity. -/
theorem IsStrict.strict_jacobi {L : ShiftedLInfinityAlgebra R V} (hL : L.IsStrict)
    {p q r : ℤ} {x y z : V} (hx : x ∈ L.grading.piece p) (hy : y ∈ L.grading.piece q)
    (hz : z ∈ L.grading.piece r) :
    L.b 2 ![L.b 2 ![x, y], z] + (q * r).negOnePow • L.b 2 ![L.b 2 ![x, z], y] +
      (p * (q + r)).negOnePow • L.b 2 ![L.b 2 ![y, z], x] = 0 := by
  have hj := L.homotopy_jacobi hx hy hz
  simp only [hL 3 le_rfl, zero_apply, smul_zero, add_zero] at hj
  have h10 : L.b 1 ![0] = 0 := by simpa [differential_apply] using L.differential.map_zero
  rwa [h10, add_zero] at hj

/-- Degree-`1` Koszul twist on a homogeneous element `x ∈ G.piece p` acts as `p.negOnePow • x`. -/
theorem koszulTwist_one_eq_smul (G : InternalGrading R V ℤ) {p : ℤ} {x : V}
    (hx : x ∈ G.piece p) : G.koszulTwist 1 x = p.negOnePow • x := by
  rw [G.koszulTwist_one_apply_of_mem hx, ← negOnePowCast_eq_intCast,
    ← negOnePow_smul_eq_negOnePowCast_smul (R := R)]

private noncomputable def dgLieBracket (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) :
    ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V
  | 1 =>
    { toFun := fun x ↦ d (x 0)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp }
  | 2 =>
    { toFun := fun x ↦ bracket ((G.shift (1 - s)).koszulTwist 1 (x 0)) (x 1)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp }
  | _ => 0

/-- Construct a strict shifted $L_\infty$-algebra on `G.shift (1 - s)` from any differential
graded Lie algebra `(G, s, bracket, d)` (`TauCeti.IsDGLieAlgebra`). -/
noncomputable def ofDGLie (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V)
    [hL : IsDGLieAlgebra G.piece s bracket d] : ShiftedLInfinityAlgebra R V where
  grading := G.shift (1 - s)
  b := dgLieBracket G s bracket d
  b_zero := rfl
  b_degree := fun n hn ↦ by
    match n with
    | 0 => omega
    | 1 =>
      rw [TauCeti.MultilinearMap.isHomogeneous_def]; intro deg x hx
      have hd := hL.map_mem (by simpa [InternalGrading.shift_piece] using hx 0)
      rw [show deg 0 + (1 - s) + 1 = (deg 0 + 1) + (1 - s) by ring] at hd
      simpa [dgLieBracket, InternalGrading.shift_piece, Fin.sum_univ_one] using hd
    | 2 =>
      rw [TauCeti.MultilinearMap.isHomogeneous_def]; intro deg x hx
      have hb := hL.bracket_mem (by simpa [InternalGrading.shift_piece] using hx 0)
        (by simpa [InternalGrading.shift_piece] using hx 1)
      rw [show deg 0 + (1 - s) + (deg 1 + (1 - s)) + s =
        (deg 0 + deg 1 + 1) + (1 - s) by ring] at hb
      simpa [dgLieBracket, (G.shift (1 - s)).koszulTwist_one_apply_of_mem (hx 0),
        InternalGrading.shift_piece, Fin.sum_univ_two] using
        (G.piece _).smul_mem (((deg 0).negOnePow : ℤ) : R) hb
    | _ + 3 => exact TauCeti.MultilinearMap.isHomogeneous_zero _ _ _
  b_symm := fun n ↦ by
    match n with
    | 0 => exact isGradedSymmetric_zero _ 0
    | 1 => exact isGradedSymmetric_of_fin_one _ _
    | 2 =>
      intro σ deg x hx; rcases fin2_perm_cases σ with rfl | rfl
      · simp
      · have h0 : x 0 ∈ G.piece (deg 0 + (1 - s)) := by
          simpa [InternalGrading.shift_piece] using hx 0
        have h1 : x 1 ∈ G.piece (deg 1 + (1 - s)) := by
          simpa [InternalGrading.shift_piece] using hx 1
        have hks : koszulSign deg (Equiv.swap (0 : Fin 2) 1) = (deg 0 * deg 1).negOnePow := by
          rw [show deg = ![deg 0, deg 1] from by ext i; fin_cases i <;> rfl]
          exact koszulSign_swap_fin_two (deg 0) (deg 1)
        have hsk := hL.skew h0 h1
        rw [show deg 0 + (1 - s) + s = deg 0 + 1 by ring,
          show deg 1 + (1 - s) + s = deg 1 + 1 by ring] at hsk
        simp only [dgLieBracket, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          MultilinearMap.coe_mk, koszulTwist_one_eq_smul _ (hx 0), koszulTwist_one_eq_smul _ (hx 1),
          LinearMap.map_smul_of_tower, LinearMap.smul_apply, hks, hsk, smul_neg, smul_smul]
        rw [← Units.neg_smul]; congr 1
        rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← neg_one_mul,
          show (-1 : ℤˣ) = (1 : ℤ).negOnePow from rfl, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
        exact ⟨deg 1 + 1, by ring⟩
    | n + 3 => exact isGradedSymmetric_zero _ (n + 3)
  gen_jacobi := fun n hn deg x hx ↦ by
    match n with
    | 0 => omega
    | 1 =>
      rw [show deg = ![deg 0] from by ext i; fin_cases i; rfl,
        show x = ![x 0] from by ext i; fin_cases i; rfl, unshuffleEval_one]
      exact hL.sq_zero (x 0)
    | 2 =>
      rw [show deg = ![deg 0, deg 1] from by ext i; fin_cases i <;> rfl,
        show x = ![x 0, x 1] from by ext i; fin_cases i <;> rfl, unshuffleEval_two]
      have h0 : x 0 ∈ G.piece (deg 0 + (1 - s)) := by
        simpa [InternalGrading.shift_piece] using hx 0
      have h1 : x 1 ∈ G.piece (deg 1 + (1 - s)) := by
        simpa [InternalGrading.shift_piece] using hx 1
      have hd0 : d (x 0) ∈ (G.shift (1 - s)).piece (deg 0 + 1) := by
        rw [InternalGrading.shift_piece, show deg 0 + 1 + (1 - s) = deg 0 + (1 - s) + 1 by ring]
        exact hL.map_mem h0
      have hd1 : d (x 1) ∈ (G.shift (1 - s)).piece (deg 1 + 1) := by
        rw [InternalGrading.shift_piece, show deg 1 + 1 + (1 - s) = deg 1 + (1 - s) + 1 by ring]
        exact hL.map_mem h1
      have hleib := hL.leibniz h0 (x 1); have hsk := hL.skew h0 (hL.map_mem h1)
      rw [show deg 0 + (1 - s) + s = deg 0 + 1 by ring] at hleib hsk
      rw [show deg 1 + (1 - s) + 1 + s = deg 1 + 2 by ring] at hsk
      simp only [dgLieBracket, MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        koszulTwist_one_eq_smul _ (hx 0), koszulTwist_one_eq_smul _ hd0,
        koszulTwist_one_eq_smul _ hd1, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
        hleib, hsk, smul_add, smul_neg, smul_smul]
      have hs1 : (deg 0 + 1).negOnePow = -(deg 0).negOnePow := by
        rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]
      have hs2 : (deg 0).negOnePow * (deg 0 + 1).negOnePow = -1 := by
        rw [hs1, mul_neg, Int.units_mul_self]
      have hs3 : (deg 0 * deg 1).negOnePow * ((deg 1 + 1).negOnePow *
          ((deg 0 + 1) * (deg 1 + 2)).negOnePow) = -1 := by
        simp only [← Int.negOnePow_add, show (-1 : ℤˣ) = (1 : ℤ).negOnePow from rfl,
          Int.negOnePow_eq_iff]; exact ⟨deg 0 * deg 1 + deg 0 + deg 1 + 1, by ring⟩
      rw [hs2, hs3, hs1, Units.neg_smul, Units.neg_smul, one_smul, neg_neg]; abel
    | 3 =>
      rw [show deg = ![deg 0, deg 1, deg 2] from by ext i; fin_cases i <;> rfl,
        show x = ![x 0, x 1, x 2] from by ext i; fin_cases i <;> rfl, unshuffleEval_three]
      have hmem : ∀ i : Fin 3, x i ∈ G.piece (deg i + (1 - s)) := fun i ↦ by
        simpa [InternalGrading.shift_piece] using hx i
      have hbmem : ∀ i j : Fin 3,
          bracket (x i) (x j) ∈ (G.shift (1 - s)).piece (deg i + deg j + 1) := fun i j ↦ by
        rw [InternalGrading.shift_piece]
        simpa [show deg i + (1 - s) + (deg j + (1 - s)) + s =
          deg i + deg j + 1 + (1 - s) by ring] using hL.bracket_mem (hmem i) (hmem j)
      have hjac := hL.jacobi (hmem 0) (hmem 1) (hmem 2)
      have hsk02 := hL.skew (hL.bracket_mem (hmem 0) (hmem 2)) (hmem 1)
      have hsk12 := hL.skew (hL.bracket_mem (hmem 1) (hmem 2)) (hmem 0)
      rw [show deg 0 + (1 - s) + s = deg 0 + 1 by ring,
        show deg 1 + (1 - s) + s = deg 1 + 1 by ring] at hjac
      rw [show deg 0 + (1 - s) + (deg 2 + (1 - s)) + s + s = deg 0 + deg 2 + 2 by ring,
        show deg 1 + (1 - s) + s = deg 1 + 1 by ring] at hsk02
      rw [show deg 1 + (1 - s) + (deg 2 + (1 - s)) + s + s = deg 1 + deg 2 + 2 by ring,
        show deg 0 + (1 - s) + s = deg 0 + 1 by ring] at hsk12
      have h01' := eq_sub_of_add_eq hjac.symm
      simp only [dgLieBracket, zero_apply, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero, smul_zero, add_zero, zero_add,
        koszulTwist_one_eq_smul _ (hx 0), koszulTwist_one_eq_smul _ (hx 1),
        koszulTwist_one_eq_smul _ (hbmem 0 1), koszulTwist_one_eq_smul _ (hbmem 0 2),
        koszulTwist_one_eq_smul _ (hbmem 1 2), LinearMap.map_smul_of_tower, LinearMap.smul_apply,
        h01', hsk02, hsk12, smul_sub, smul_neg, smul_smul]
      have hsA : (deg 0).negOnePow * (deg 0 + deg 1 + 1).negOnePow *
          ((deg 1 + deg 2 + 2) * (deg 0 + 1)).negOnePow =
          (deg 0 * (deg 1 + deg 2)).negOnePow *
            ((deg 1).negOnePow * (deg 1 + deg 2 + 1).negOnePow) := by
        simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨2 * deg 0 + 1, by ring⟩
      have hsB : (deg 0).negOnePow * (deg 0 + deg 1 + 1).negOnePow *
          (((deg 0 + 1) * (deg 1 + 1)).negOnePow *
            ((deg 0 + deg 2 + 2) * (deg 1 + 1)).negOnePow) =
          -((deg 1 * deg 2).negOnePow *
            ((deg 0).negOnePow * (deg 0 + deg 2 + 1).negOnePow)) := by
        simp only [← Int.negOnePow_add]
        rw [← neg_one_mul, show (-1 : ℤˣ) = (1 : ℤ).negOnePow from rfl, ← Int.negOnePow_add,
          Int.negOnePow_eq_iff]
        exact ⟨deg 0 + deg 0 * deg 1 + 2 * deg 1 + 1, by ring⟩
      rw [hsA, hsB, Units.neg_smul, neg_neg, sub_eq_add_neg]; abel
    | n + 4 =>
      rw [unshuffleEval_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpn : p ≤ n + 4 := (Finset.mem_Icc.mp hp).2
      split_ifs; rw [unshuffleTerm_def]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
      by_cases hp3 : p ≤ 2
      · obtain ⟨k, hk⟩ : ∃ k, n + 4 - p + 1 = k + 3 := ⟨n + 4 - p - 2, by omega⟩
        rw [show ∀ y, dgLieBracket G s bracket d (n + 4 - p + 1) y = 0 from by
          rw [hk]; intro _; rfl, smul_zero]
      · obtain ⟨m, hm⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
        rw [show ∀ y, dgLieBracket G s bracket d p y = 0 from by rw [hm]; intro _; rfl,
          (dgLieBracket G s bracket d (n + 4 - p + 1)).map_coord_zero 0 rfl, smul_zero]

/-- The grading of `ofDGLie G s bracket d` is `G.shift (1 - s)`. -/
@[simp]
theorem ofDGLie_grading (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d] :
    (ofDGLie G s bracket d).grading = G.shift (1 - s) := by rfl

/-- `ofDGLie` always yields a strict shifted $L_\infty$-algebra. -/
theorem ofDGLie_isStrict (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d] :
    (ofDGLie G s bracket d).IsStrict := fun n hn ↦ by
  match n with | 0 | 1 | 2 => omega | _ + 3 => rfl

/-- The nullary bracket of `ofDGLie` is zero. -/
@[simp]
theorem ofDGLie_b_zero (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d] :
    (ofDGLie G s bracket d).b 0 = 0 := by rfl

/-- Evaluation of the unary bracket of `ofDGLie`. -/
@[simp]
theorem ofDGLie_b_one (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d]
    (x : Fin 1 → V) :
    (ofDGLie G s bracket d).b 1 x = d (x 0) := by rfl

/-- Evaluation of the binary bracket of `ofDGLie`. -/
theorem ofDGLie_b_two (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d]
    (x : Fin 2 → V) :
    (ofDGLie G s bracket d).b 2 x = bracket ((G.shift (1 - s)).koszulTwist 1 (x 0)) (x 1) := by rfl

/-- Vanishing of higher brackets `n + 3` of `ofDGLie`. -/
@[simp]
theorem ofDGLie_b_add_three (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d]
    (n : ℕ) :
    (ofDGLie G s bracket d).b (n + 3) = 0 := by rfl

/-- The unary bracket of `ofDGLie` is the differential `d`. -/
@[simp]
theorem ofDGLie_differential (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d] :
    (ofDGLie G s bracket d).differential = d := by ext x; rfl

/-- The binary bracket of `ofDGLie` on a homogeneous first argument
`x ∈ (G.shift (1 - s)).piece p` equals `p.negOnePow • bracket x y`. -/
theorem ofDGLie_b_two_of_mem (G : InternalGrading R V ℤ) (s : ℤ)
    (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V) [IsDGLieAlgebra G.piece s bracket d]
    {p : ℤ} {x : V} (hx : x ∈ (G.shift (1 - s)).piece p) (y : V) :
    (ofDGLie G s bracket d).b 2 ![x, y] = p.negOnePow • bracket x y := by
  change bracket ((G.shift (1 - s)).koszulTwist 1 x) y = p.negOnePow • bracket x y
  rw [koszulTwist_one_eq_smul _ hx, LinearMap.map_smul_of_tower, LinearMap.smul_apply]

end Operations

end ShiftedLInfinityAlgebra

end DifferentialGraded
