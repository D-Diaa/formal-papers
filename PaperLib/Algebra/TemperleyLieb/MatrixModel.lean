module

public import PaperLib.Algebra.TemperleyLieb.KauffmanPair
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.KnotTheory.Burau.Reduced.Basic

import PaperLib.Algebra.TemperleyLieb.Basic

/-!
# Temperley--Lieb Matrix Models, Three-Strand Wedderburn Structure, and Jones--Burau Conjugacy

This module constructs the standard `2 × 2` matrix realization of adjacent Temperley--Lieb
generator pairs, establishes Catalan `5`-monomial spanning and the Artin--Wedderburn structure
theorem for `TauCeti.TemperleyLieb R δ 3`, and proves the `3`-strand Jones--Burau conjugacy
theorem.

## Main declarations

* `TauCeti.TemperleyLieb.stdMatrixLeft`, `TauCeti.TemperleyLieb.stdMatrixRight`,
  `TauCeti.TemperleyLieb.stdMatrixSwap`: standard `2 × 2` Temperley--Lieb matrices and swap.
* `TauCeti.TemperleyLieb.isTemperleyLiebPair_stdMatrix`, `TauCeti.TemperleyLieb.threeStrandRep`:
  `2 × 2` Temperley--Lieb pair and `3`-strand representation proving noncommutativity.
* `TauCeti.TemperleyLieb.catalanMonomialsThree`, `TauCeti.TemperleyLieb.span_catalanMonomialsThree`:
  five Catalan monomials `{1, e δ 0, e δ 1, e δ 0 * e δ 1, e δ 1 * e δ 0}` spanning `TL_3`.
* `TauCeti.TemperleyLieb.wedderburnHomThree`, `TauCeti.TemperleyLieb.wedderburnInvThree`,
  `TauCeti.TemperleyLieb.wedderburnAlgEquivThree`: Artin--Wedderburn homomorphism, four-way unit
  characterization (`wedderburnHomThree_bijective_tfae`), explicit inverse, and Jones--Wenzl image.
* `TauCeti.TemperleyLieb.jonesBurauGauge`, `TauCeti.TemperleyLieb.threeStrandUnitsHom`,
  `TauCeti.TemperleyLieb.jones_three_conj_eq_reducedBurauCol`: diagonal gauge conjugating `3`-strand
  Jones onto `q ^ e(b)` times reduced `3`-strand Burau at `t = q⁻⁴`.
-/

@[expose] public section

open Matrix

namespace TauCeti.TemperleyLieb

/-! ### 1. Standard two-by-two Temperley--Lieb matrices -/

section SwapDef

variable (R : Type*) [Semiring R]

/-- Anti-diagonal `2 × 2` permutation matrix `[[0, 1], [1, 0]]` swapping the two basis vectors. -/
def stdMatrixSwap : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Defining formula for `TauCeti.TemperleyLieb.stdMatrixSwap`. -/
theorem stdMatrixSwap_def : stdMatrixSwap R = Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 := rfl

end SwapDef

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- First standard `2 × 2` Temperley--Lieb generator matrix `[[δ, 1], [0, 0]]`. -/
def stdMatrixLeft (δ : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => δ | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Defining formula for `TauCeti.TemperleyLieb.stdMatrixLeft`. -/
theorem stdMatrixLeft_def (δ : R) : stdMatrixLeft δ = Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => δ | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0 := rfl

/-- The `(0, 0)`-entry of `stdMatrixLeft δ` is `δ`. -/
@[simp, grind =] theorem stdMatrixLeft_apply_zero_zero (δ : R) : stdMatrixLeft δ 0 0 = δ := rfl

/-- The `(0, 1)`-entry of `stdMatrixLeft δ` is `1`. -/
@[simp, grind =] theorem stdMatrixLeft_apply_zero_one (δ : R) : stdMatrixLeft δ 0 1 = 1 := rfl

/-- The `(1, 0)`-entry of `stdMatrixLeft δ` is `0`. -/
@[simp, grind =] theorem stdMatrixLeft_apply_one_zero (δ : R) : stdMatrixLeft δ 1 0 = 0 := rfl

/-- The `(1, 1)`-entry of `stdMatrixLeft δ` is `0`. -/
@[simp, grind =] theorem stdMatrixLeft_apply_one_one (δ : R) : stdMatrixLeft δ 1 1 = 0 := rfl

/-- Second standard `2 × 2` Temperley--Lieb generator matrix `[[0, 0], [1, δ]]`. -/
def stdMatrixRight (δ : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => δ

/-- Defining formula for `TauCeti.TemperleyLieb.stdMatrixRight`. -/
theorem stdMatrixRight_def (δ : R) : stdMatrixRight δ = Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => δ := rfl

/-- The `(0, 0)`-entry of `stdMatrixRight δ` is `0`. -/
@[simp, grind =] theorem stdMatrixRight_apply_zero_zero (δ : R) : stdMatrixRight δ 0 0 = 0 := rfl

/-- The `(0, 1)`-entry of `stdMatrixRight δ` is `0`. -/
@[simp, grind =] theorem stdMatrixRight_apply_zero_one (δ : R) : stdMatrixRight δ 0 1 = 0 := rfl

/-- The `(1, 0)`-entry of `stdMatrixRight δ` is `1`. -/
@[simp, grind =] theorem stdMatrixRight_apply_one_zero (δ : R) : stdMatrixRight δ 1 0 = 1 := rfl

/-- The `(1, 1)`-entry of `stdMatrixRight δ` is `δ`. -/
@[simp, grind =] theorem stdMatrixRight_apply_one_one (δ : R) : stdMatrixRight δ 1 1 = δ := rfl

/-- Entrywise ring-homomorphism naturality of `stdMatrixLeft`. -/
@[simp, grind =] theorem map_stdMatrixLeft (f : R →+* S) (δ : R) :
    (stdMatrixLeft δ).map f = stdMatrixLeft (f δ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise ring-homomorphism naturality of `stdMatrixRight`. -/
@[simp, grind =] theorem map_stdMatrixRight (f : R →+* S) (δ : R) :
    (stdMatrixRight δ).map f = stdMatrixRight (f δ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `(0, 0)`-entry of `stdMatrixSwap R` is `0`. -/
@[simp, grind =] theorem stdMatrixSwap_apply_zero_zero : stdMatrixSwap R 0 0 = 0 := rfl

/-- The `(0, 1)`-entry of `stdMatrixSwap R` is `1`. -/
@[simp, grind =] theorem stdMatrixSwap_apply_zero_one : stdMatrixSwap R 0 1 = 1 := rfl

/-- The `(1, 0)`-entry of `stdMatrixSwap R` is `1`. -/
@[simp, grind =] theorem stdMatrixSwap_apply_one_zero : stdMatrixSwap R 1 0 = 1 := rfl

/-- The `(1, 1)`-entry of `stdMatrixSwap R` is `0`. -/
@[simp, grind =] theorem stdMatrixSwap_apply_one_one : stdMatrixSwap R 1 1 = 0 := rfl

/-- `stdMatrixSwap R` is an involution. -/
@[simp, grind =] theorem stdMatrixSwap_mul_self : stdMatrixSwap R * stdMatrixSwap R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `stdMatrixLeft δ` by `stdMatrixSwap R` yields `stdMatrixRight δ`. -/
@[simp, grind =] theorem stdMatrixSwap_mul_stdMatrixLeft_mul_stdMatrixSwap (δ : R) :
    stdMatrixSwap R * stdMatrixLeft δ * stdMatrixSwap R = stdMatrixRight δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `stdMatrixRight δ` by `stdMatrixSwap R` yields `stdMatrixLeft δ`. -/
@[simp, grind =] theorem stdMatrixSwap_mul_stdMatrixRight_mul_stdMatrixSwap (δ : R) :
    stdMatrixSwap R * stdMatrixRight δ * stdMatrixSwap R = stdMatrixLeft δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The transpose of `stdMatrixLeft δ` equals `stdMatrixRight δ` if and only if `δ = 0`. -/
@[simp, grind =] theorem transpose_stdMatrixLeft_eq_stdMatrixRight_iff (δ : R) :
    (stdMatrixLeft δ).transpose = stdMatrixRight δ ↔ δ = 0 := by
  refine ⟨fun h ↦ by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h, ?_⟩
  rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The transpose of `stdMatrixRight δ` equals `stdMatrixLeft δ` if and only if `δ = 0`. -/
@[simp, grind =] theorem transpose_stdMatrixRight_eq_stdMatrixLeft_iff (δ : R) :
    (stdMatrixRight δ).transpose = stdMatrixLeft δ ↔ δ = 0 := by
  refine ⟨fun h ↦ by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) h, ?_⟩
  rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The trace of `stdMatrixLeft δ` is `δ`. -/
@[simp, grind =] theorem trace_stdMatrixLeft (δ : R) : (stdMatrixLeft δ).trace = δ := by
  rw [Matrix.trace_fin_two, stdMatrixLeft_apply_zero_zero, stdMatrixLeft_apply_one_one, add_zero]

/-- The trace of `stdMatrixRight δ` is `δ`. -/
@[simp, grind =] theorem trace_stdMatrixRight (δ : R) : (stdMatrixRight δ).trace = δ := by
  rw [Matrix.trace_fin_two, stdMatrixRight_apply_zero_zero, stdMatrixRight_apply_one_one, zero_add]

/-- Explicit `2 × 2` product formula `stdMatrixLeft δ * stdMatrixRight δ = [[1, δ], [0, 0]]`. -/
theorem stdMatrixLeft_mul_stdMatrixRight (δ : R) :
    stdMatrixLeft δ * stdMatrixRight δ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => δ | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The `(0, 0)`-entry of `stdMatrixLeft δ * stdMatrixRight δ` is `1`. -/
@[simp, grind =] theorem stdMatrixLeft_mul_stdMatrixRight_apply_zero_zero (δ : R) :
    (stdMatrixLeft δ * stdMatrixRight δ) 0 0 = 1 := by rw [stdMatrixLeft_mul_stdMatrixRight]; rfl

/-- The `(0, 1)`-entry of `stdMatrixLeft δ * stdMatrixRight δ` is `δ`. -/
@[simp, grind =] theorem stdMatrixLeft_mul_stdMatrixRight_apply_zero_one (δ : R) :
    (stdMatrixLeft δ * stdMatrixRight δ) 0 1 = δ := by rw [stdMatrixLeft_mul_stdMatrixRight]; rfl

/-- The `(1, 0)`-entry of `stdMatrixLeft δ * stdMatrixRight δ` is `0`. -/
@[simp, grind =] theorem stdMatrixLeft_mul_stdMatrixRight_apply_one_zero (δ : R) :
    (stdMatrixLeft δ * stdMatrixRight δ) 1 0 = 0 := by rw [stdMatrixLeft_mul_stdMatrixRight]; rfl

/-- The `(1, 1)`-entry of `stdMatrixLeft δ * stdMatrixRight δ` is `0`. -/
@[simp, grind =] theorem stdMatrixLeft_mul_stdMatrixRight_apply_one_one (δ : R) :
    (stdMatrixLeft δ * stdMatrixRight δ) 1 1 = 0 := by rw [stdMatrixLeft_mul_stdMatrixRight]; rfl

/-- Explicit `2 × 2` product formula `stdMatrixRight δ * stdMatrixLeft δ = [[0, 0], [δ, 1]]`. -/
theorem stdMatrixRight_mul_stdMatrixLeft (δ : R) :
    stdMatrixRight δ * stdMatrixLeft δ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => δ | ⟨1, _⟩, ⟨1, _⟩ => 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The `(0, 0)`-entry of `stdMatrixRight δ * stdMatrixLeft δ` is `0`. -/
@[simp, grind =] theorem stdMatrixRight_mul_stdMatrixLeft_apply_zero_zero (δ : R) :
    (stdMatrixRight δ * stdMatrixLeft δ) 0 0 = 0 := by rw [stdMatrixRight_mul_stdMatrixLeft]; rfl

/-- The `(0, 1)`-entry of `stdMatrixRight δ * stdMatrixLeft δ` is `0`. -/
@[simp, grind =] theorem stdMatrixRight_mul_stdMatrixLeft_apply_zero_one (δ : R) :
    (stdMatrixRight δ * stdMatrixLeft δ) 0 1 = 0 := by rw [stdMatrixRight_mul_stdMatrixLeft]; rfl

/-- The `(1, 0)`-entry of `stdMatrixRight δ * stdMatrixLeft δ` is `δ`. -/
@[simp, grind =] theorem stdMatrixRight_mul_stdMatrixLeft_apply_one_zero (δ : R) :
    (stdMatrixRight δ * stdMatrixLeft δ) 1 0 = δ := by rw [stdMatrixRight_mul_stdMatrixLeft]; rfl

/-- The `(1, 1)`-entry of `stdMatrixRight δ * stdMatrixLeft δ` is `1`. -/
@[simp, grind =] theorem stdMatrixRight_mul_stdMatrixLeft_apply_one_one (δ : R) :
    (stdMatrixRight δ * stdMatrixLeft δ) 1 1 = 1 := by rw [stdMatrixRight_mul_stdMatrixLeft]; rfl

/-- Over any nontrivial semiring, `stdMatrixLeft δ` and `stdMatrixRight δ` are distinct. -/
theorem stdMatrixLeft_ne_stdMatrixRight [Nontrivial R] (δ : R) :
    stdMatrixLeft δ ≠ stdMatrixRight δ := by
  intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h; simp at h01

/-- Over any nontrivial semiring, `stdMatrixLeft δ` and `stdMatrixRight δ` do not commute. -/
theorem stdMatrixLeft_mul_ne_mul_stdMatrixLeft [Nontrivial R] (δ : R) :
    stdMatrixLeft δ * stdMatrixRight δ ≠ stdMatrixRight δ * stdMatrixLeft δ := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h; simp at h00

end Semiring

/-! ### 2. Temperley--Lieb pair laws, three-strand matrix model, and noncommutativity -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Product-form Temperley--Lieb quadratic scaling for `stdMatrixLeft δ`. -/
@[simp, grind =] theorem stdMatrixLeft_mul_self (δ : R) :
    stdMatrixLeft δ * stdMatrixLeft δ = δ • stdMatrixLeft δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Square-form Temperley--Lieb quadratic scaling for `stdMatrixLeft δ`. -/
@[simp, grind =] theorem stdMatrixLeft_sq (δ : R) : stdMatrixLeft δ ^ 2 = δ • stdMatrixLeft δ := by
  rw [sq, stdMatrixLeft_mul_self]

/-- Product-form Temperley--Lieb quadratic scaling for `stdMatrixRight δ`. -/
@[simp, grind =] theorem stdMatrixRight_mul_self (δ : R) :
    stdMatrixRight δ * stdMatrixRight δ = δ • stdMatrixRight δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Square-form Temperley--Lieb quadratic scaling for `stdMatrixRight δ`. -/
@[simp, grind =] theorem stdMatrixRight_sq (δ : R) :
    stdMatrixRight δ ^ 2 = δ • stdMatrixRight δ := by rw [sq, stdMatrixRight_mul_self]

/-- First cubic Temperley--Lieb absorption law for `(stdMatrixLeft δ, stdMatrixRight δ)`. -/
@[simp, grind =] theorem stdMatrixLeft_mul_stdMatrixRight_mul_stdMatrixLeft (δ : R) :
    stdMatrixLeft δ * stdMatrixRight δ * stdMatrixLeft δ = stdMatrixLeft δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Second cubic Temperley--Lieb absorption law for `(stdMatrixLeft δ, stdMatrixRight δ)`. -/
@[simp, grind =] theorem stdMatrixRight_mul_stdMatrixLeft_mul_stdMatrixRight (δ : R) :
    stdMatrixRight δ * stdMatrixLeft δ * stdMatrixRight δ = stdMatrixRight δ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- `(stdMatrixLeft δ, stdMatrixRight δ)` forms a Temperley--Lieb pair of loop parameter `δ`. -/
theorem isTemperleyLiebPair_stdMatrix (δ : R) :
    IsTemperleyLiebPair δ (stdMatrixLeft δ) (stdMatrixRight δ) :=
  isTemperleyLiebPair_iff.mpr ⟨stdMatrixLeft_sq δ, stdMatrixRight_sq δ,
    stdMatrixLeft_mul_stdMatrixRight_mul_stdMatrixLeft δ,
    stdMatrixRight_mul_stdMatrixLeft_mul_stdMatrixRight δ⟩

/-- Standard `2 × 2` matrix representation of `TemperleyLieb R δ 3`. -/
def threeStrandRep (δ : R) : TemperleyLieb R δ 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  liftThree (isTemperleyLiebPair_stdMatrix δ)

/-- Defining formula for `TauCeti.TemperleyLieb.threeStrandRep`. -/
theorem threeStrandRep_def (δ : R) :
    threeStrandRep δ = liftThree (isTemperleyLiebPair_stdMatrix δ) := rfl

/-- `threeStrandRep δ` maps the first `3`-strand generator `e δ 0` to `stdMatrixLeft δ`. -/
@[simp, grind =] theorem threeStrandRep_e_zero (δ : R) :
    threeStrandRep δ (e δ 0) = stdMatrixLeft δ := by rw [threeStrandRep_def, liftThree_e_zero]

/-- `threeStrandRep δ` maps the second `3`-strand generator `e δ 1` to `stdMatrixRight δ`. -/
@[simp, grind =] theorem threeStrandRep_e_one (δ : R) :
    threeStrandRep δ (e δ 1) = stdMatrixRight δ := by rw [threeStrandRep_def, liftThree_e_one]

/-- Any `R`-algebra map sending `e δ 0 ↦ stdMatrixLeft δ` and `e δ 1 ↦ stdMatrixRight δ` equals
`threeStrandRep δ`. -/
theorem threeStrandRep_unique (δ : R) {F : TemperleyLieb R δ 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R}
    (h0 : F (e δ 0) = stdMatrixLeft δ) (h1 : F (e δ 1) = stdMatrixRight δ) :
    F = threeStrandRep δ :=
  liftThree_unique (isTemperleyLiebPair_stdMatrix δ) h0 h1

/-- `threeStrandRep δ (e δ 1)` coincides with `twoStrandRep δ (e δ 0)`. -/
theorem threeStrandRep_e_one_eq_twoStrandRep_e_zero (δ : R) :
    threeStrandRep δ (e δ 1) = twoStrandRep δ (e δ 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoStrandRep_e]

/-- Over any nontrivial commutative semiring, `e δ 0 ≠ 0` in `TemperleyLieb R δ 3`. -/
theorem e_zero_ne_zero_three [Nontrivial R] (δ : R) : (e δ 0 : TemperleyLieb R δ 3) ≠ 0 := by
  intro h; have hmat := congrArg (fun x ↦ threeStrandRep δ x 0 1) h; simp at hmat

/-- Over any nontrivial commutative semiring, `e δ 1 ≠ 0` in `TemperleyLieb R δ 3`. -/
theorem e_one_ne_zero_three [Nontrivial R] (δ : R) : (e δ 1 : TemperleyLieb R δ 3) ≠ 0 := by
  intro h; have hmat := congrArg (fun x ↦ threeStrandRep δ x 1 0) h; simp at hmat

/-- Over any nontrivial commutative semiring, `e δ 0 ≠ e δ 1` in `TemperleyLieb R δ 3`. -/
theorem e_zero_ne_e_one_three [Nontrivial R] (δ : R) : (e δ 0 : TemperleyLieb R δ 3) ≠ e δ 1 := by
  intro h; apply stdMatrixLeft_ne_stdMatrixRight δ
  simpa only [threeStrandRep_e_zero, threeStrandRep_e_one] using congrArg (threeStrandRep δ) h

/-- Over any nontrivial commutative semiring, `e δ 0` and `e δ 1` do not commute in `TL_3`. -/
theorem e_zero_mul_e_one_ne_comm_three [Nontrivial R] (δ : R) :
    (e δ 0 : TemperleyLieb R δ 3) * e δ 1 ≠ e δ 1 * e δ 0 := by
  intro h; apply stdMatrixLeft_mul_ne_mul_stdMatrixLeft δ
  simpa only [map_mul, threeStrandRep_e_zero, threeStrandRep_e_one] using
    congrArg (threeStrandRep δ) h

/-- Over any nontrivial commutative semiring, `TemperleyLieb R δ 3` is noncommutative. -/
theorem exists_mul_ne_mul_three [Nontrivial R] (δ : R) :
    ∃ x y : TemperleyLieb R δ 3, x * y ≠ y * x :=
  ⟨e δ 0, e δ 1, e_zero_mul_e_one_ne_comm_three δ⟩

end CommSemiring

section CommRingDet

variable {R : Type*} [CommRing R]

/-- The determinant of `stdMatrixLeft δ` is `0`. -/
@[simp, grind =]
theorem det_stdMatrixLeft (δ : R) : (stdMatrixLeft δ).det = 0 := by simp [Matrix.det_fin_two]

/-- The determinant of `stdMatrixRight δ` is `0`. -/
@[simp, grind =]
theorem det_stdMatrixRight (δ : R) : (stdMatrixRight δ).det = 0 := by simp [Matrix.det_fin_two]

end CommRingDet

/-! ### 3. Concrete integer matrix witnesses -/

section IntWitnesses

/-- In `Matrix (Fin 2) (Fin 2) ℤ`, `(1, 1)` is not a Temperley--Lieb pair of loop parameter `0`. -/
theorem not_isTemperleyLiebPair_zero_one_matrix_int :
    ¬ IsTemperleyLiebPair (0 : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 :=
  not_isTemperleyLiebPair_zero_one_one

/-- At `q = qInv = (1 : ℤ)`, the Kauffman loop parameter equals `-2`. -/
@[simp, grind =] theorem kauffmanLoopParam_one_one_int : kauffmanLoopParam (1 : ℤ) 1 = -2 := by
  rw [kauffmanLoopParam_def]; norm_num

/-- At `q = qInv = (1 : ℤ)`, the Kauffman braid matrices of `E_1(-2)` and `E_2(-2)` are distinct. -/
theorem kauffmanBraid_stdMatrixLeft_ne_right_int :
    kauffmanBraid (1 : ℤ) 1 (stdMatrixLeft (-2 : ℤ)) ≠
      kauffmanBraid (1 : ℤ) 1 (stdMatrixRight (-2 : ℤ)) := by
  intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  simp [kauffmanBraid_def, hne] at h01

/-- At `q = qInv = (1 : ℤ)`, the Kauffman braid matrices of `E_1(-2)` and `E_2(-2)` braid. -/
theorem satisfiesArtinBraid_kauffmanBraid_stdMatrix_int :
    SatisfiesArtinBraid (kauffmanBraid (1 : ℤ) 1 (stdMatrixLeft (-2 : ℤ)))
      (kauffmanBraid (1 : ℤ) 1 (stdMatrixRight (-2 : ℤ))) := by
  have hpair : IsTemperleyLiebPair (kauffmanLoopParam (1 : ℤ) 1)
      (stdMatrixLeft (-2 : ℤ)) (stdMatrixRight (-2 : ℤ)) := by
    rw [kauffmanLoopParam_one_one_int]; exact isTemperleyLiebPair_stdMatrix (-2 : ℤ)
  exact hpair.satisfiesArtinBraid_kauffmanBraid (one_mul (1 : ℤ))

/-- Concrete `3`-strand braid representation `BraidGroup 3 →* GL_2(ℤ)` at `q = qInv = 1`. -/
def stdMatrixIntBraidRep : BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  (by rw [kauffmanLoopParam_one_one_int]; exact isTemperleyLiebPair_stdMatrix (-2 : ℤ) :
      IsTemperleyLiebPair (kauffmanLoopParam (1 : ℤ) 1)
        (stdMatrixLeft (-2 : ℤ)) (stdMatrixRight (-2 : ℤ))).kauffmanBraidRep (one_mul (1 : ℤ))

/-- `stdMatrixIntBraidRep` maps `sigma 0` and `sigma 1` to distinct units in `GL_2(ℤ)`. -/
theorem stdMatrixIntBraidRep_sigma_zero_ne_sigma_one :
    stdMatrixIntBraidRep (BraidGroup.sigma 0) ≠ stdMatrixIntBraidRep (BraidGroup.sigma 1) := by
  intro h; apply kauffmanBraid_stdMatrixLeft_ne_right_int
  simpa [stdMatrixIntBraidRep] using congrArg Units.val h

/-- First `2 × 2` integer matrix `[[1, 1], [0, 1]]` of the explicit non-Artin witness pair. -/
def artinCounterexampleLeftInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1

/-- Second `2 × 2` integer matrix `[[1, 0], [0, 2]]` of the explicit non-Artin witness pair. -/
def artinCounterexampleRightInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 2

/-- Explicit negative Artin braid witness in `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem not_satisfiesArtinBraid_artinCounterexampleInt :
    ¬ SatisfiesArtinBraid artinCounterexampleLeftInt artinCounterexampleRightInt := by
  rw [satisfiesArtinBraid_iff]; intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h
  simp [artinCounterexampleLeftInt, artinCounterexampleRightInt, Matrix.mul_apply,
    Fin.sum_univ_two] at h01

end IntWitnesses

/-! ### 4. Catalan five-monomial spanning and Artin--Wedderburn structure of `TL_3` -/

section CatalanSpanning

variable {R : Type*} [CommSemiring R]

/-- The set `{1, e δ 0, e δ 1, e δ 0 * e δ 1, e δ 1 * e δ 0}` in `TemperleyLieb R δ 3`. -/
def catalanMonomialsThree (δ : R) : Set (TemperleyLieb R δ 3) :=
  {1, e δ 0, e δ 1, e δ 0 * e δ 1, e δ 1 * e δ 0}

/-- Defining formula for `TauCeti.TemperleyLieb.catalanMonomialsThree`. -/
theorem catalanMonomialsThree_def (δ : R) : catalanMonomialsThree δ =
    ({1, e δ 0, e δ 1, e δ 0 * e δ 1, e δ 1 * e δ 0} : Set (TemperleyLieb R δ 3)) := rfl

/-- `1` belongs to `catalanMonomialsThree δ`. -/
@[simp, grind .] theorem one_mem_catalanMonomialsThree (δ : R) : 1 ∈ catalanMonomialsThree δ :=
  by simp [catalanMonomialsThree_def]

/-- `e δ 0` belongs to `catalanMonomialsThree δ`. -/
@[simp, grind .] theorem e_zero_mem_catalanMonomialsThree (δ : R) :
    e δ 0 ∈ catalanMonomialsThree δ := by simp [catalanMonomialsThree_def]

/-- `e δ 1` belongs to `catalanMonomialsThree δ`. -/
@[simp, grind .] theorem e_one_mem_catalanMonomialsThree (δ : R) :
    e δ 1 ∈ catalanMonomialsThree δ := by simp [catalanMonomialsThree_def]

/-- `e δ 0 * e δ 1` belongs to `catalanMonomialsThree δ`. -/
@[simp, grind .] theorem e_zero_mul_e_one_mem_catalanMonomialsThree (δ : R) :
    e δ 0 * e δ 1 ∈ catalanMonomialsThree δ := by simp [catalanMonomialsThree_def]

/-- `e δ 1 * e δ 0` belongs to `catalanMonomialsThree δ`. -/
@[simp, grind .] theorem e_one_mul_e_zero_mem_catalanMonomialsThree (δ : R) :
    e δ 1 * e δ 0 ∈ catalanMonomialsThree δ := by simp [catalanMonomialsThree_def]

private theorem mul_e_mem_span_catalanMonomialsThree (δ : R) (i : Fin (3 - 1))
    {w : TemperleyLieb R δ 3} (hw : w ∈ Submodule.span R (catalanMonomialsThree (R := R) δ)) :
    w * e δ i ∈ Submodule.span R (catalanMonomialsThree (R := R) δ) := by
  have hmem := Submodule.subset_span (R := R) (s := catalanMonomialsThree (R := R) δ)
  refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hw
  rintro x hx
  simp only [catalanMonomialsThree_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  fin_cases i
  · rw [Fin.zero_eta]; rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [one_mul]; exact hmem (e_zero_mem_catalanMonomialsThree δ)
    · rw [e_mul_self]; exact Submodule.smul_mem _ δ (hmem (e_zero_mem_catalanMonomialsThree δ))
    · exact hmem (e_one_mul_e_zero_mem_catalanMonomialsThree δ)
    · rw [e_mul_e_mul_e (Or.inl rfl)]; exact hmem (e_zero_mem_catalanMonomialsThree δ)
    · rw [mul_assoc, e_mul_self, mul_smul_comm]
      exact Submodule.smul_mem _ δ (hmem (e_one_mul_e_zero_mem_catalanMonomialsThree δ))
  · rw [Fin.mk_one]; rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [one_mul]; exact hmem (e_one_mem_catalanMonomialsThree δ)
    · exact hmem (e_zero_mul_e_one_mem_catalanMonomialsThree δ)
    · rw [e_mul_self]; exact Submodule.smul_mem _ δ (hmem (e_one_mem_catalanMonomialsThree δ))
    · rw [mul_assoc, e_mul_self, mul_smul_comm]
      exact Submodule.smul_mem _ δ (hmem (e_zero_mul_e_one_mem_catalanMonomialsThree δ))
    · rw [e_mul_e_mul_e (Or.inr rfl)]; exact hmem (e_one_mem_catalanMonomialsThree δ)

/-- The five Catalan monomials span `TemperleyLieb R δ 3` as an `R`-module. -/
theorem span_catalanMonomialsThree (δ : R) :
    Submodule.span R (catalanMonomialsThree (R := R) δ) = ⊤ := by
  have hstab : ∀ x : TemperleyLieb R δ 3,
      ∀ w ∈ Submodule.span R (catalanMonomialsThree (R := R) δ),
        w * x ∈ Submodule.span R (catalanMonomialsThree (R := R) δ) := fun x ↦ by
    induction x using TemperleyLieb.induction with
    | e i => intro w hw; exact mul_e_mem_span_catalanMonomialsThree δ i hw
    | algebraMap r =>
        intro w hw; rw [← Algebra.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ r hw
    | add y z hy hz => intro w hw; rw [mul_add]; exact Submodule.add_mem _ (hy w hw) (hz w hw)
    | mul y z hy hz => intro w hw; rw [← mul_assoc]; exact hz (w * y) (hy w hw)
  rw [eq_top_iff]; intro x _
  simpa only [one_mul] using hstab x 1 (Submodule.subset_span (one_mem_catalanMonomialsThree δ))

end CatalanSpanning

section WedderburnThree

variable {R : Type*} [CommRing R]

/-- Artin--Wedderburn `R`-algebra homomorphism `(aug, threeStrandRep δ)`. -/
def wedderburnHomThree (δ : R) : TemperleyLieb R δ 3 →ₐ[R] R × Matrix (Fin 2) (Fin 2) R :=
  AlgHom.prod aug (threeStrandRep δ)

/-- Defining formula for `TauCeti.TemperleyLieb.wedderburnHomThree`. -/
theorem wedderburnHomThree_def (δ : R) :
    wedderburnHomThree δ = AlgHom.prod aug (threeStrandRep δ) := rfl

/-- Pointwise evaluation of `wedderburnHomThree δ x` as `(aug x, threeStrandRep δ x)`. -/
@[grind =] theorem wedderburnHomThree_apply (δ : R) (x : TemperleyLieb R δ 3) :
    wedderburnHomThree δ x = (aug x, threeStrandRep δ x) := rfl

/-- First projection of `wedderburnHomThree δ x` is the augmentation `aug x`. -/
@[simp, grind =] theorem wedderburnHomThree_fst (δ : R) (x : TemperleyLieb R δ 3) :
    (wedderburnHomThree δ x).1 = aug x := rfl

/-- Second projection of `wedderburnHomThree δ x` is `threeStrandRep δ x`. -/
@[simp, grind =] theorem wedderburnHomThree_snd (δ : R) (x : TemperleyLieb R δ 3) :
    (wedderburnHomThree δ x).2 = threeStrandRep δ x := rfl

/-- Explicit five-term inverse candidate for `wedderburnHomThree δ` parameterized by `v : R`. -/
def wedderburnInvThree (δ v : R) (p : R × Matrix (Fin 2) (Fin 2) R) : TemperleyLieb R δ 3 :=
  p.1 • 1 + (v * (δ * (p.2 0 0 - p.1) - p.2 0 1)) • e δ 0 +
    (v * (δ * (p.2 1 1 - p.1) - p.2 1 0)) • e δ 1 +
    (v * (δ * p.2 0 1 - (p.2 0 0 - p.1))) • (e δ 0 * e δ 1) +
    (v * (δ * p.2 1 0 - (p.2 1 1 - p.1))) • (e δ 1 * e δ 0)

/-- Defining formula for `TauCeti.TemperleyLieb.wedderburnInvThree`. -/
theorem wedderburnInvThree_def (δ v : R) (p : R × Matrix (Fin 2) (Fin 2) R) :
    wedderburnInvThree δ v p = p.1 • 1 + (v * (δ * (p.2 0 0 - p.1) - p.2 0 1)) • e δ 0 +
      (v * (δ * (p.2 1 1 - p.1) - p.2 1 0)) • e δ 1 +
      (v * (δ * p.2 0 1 - (p.2 0 0 - p.1))) • (e δ 0 * e δ 1) +
      (v * (δ * p.2 1 0 - (p.2 1 1 - p.1))) • (e δ 1 * e δ 0) := rfl

private def wedderburnInvThreeLinear (δ v : R) :
    (R × Matrix (Fin 2) (Fin 2) R) →ₗ[R] TemperleyLieb R δ 3 where
  toFun := wedderburnInvThree δ v
  map_add' p q := by
    simp only [wedderburnInvThree_def, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    rw [show v * (δ * (p.2 0 0 + q.2 0 0 - (p.1 + q.1)) - (p.2 0 1 + q.2 0 1)) =
          v * (δ * (p.2 0 0 - p.1) - p.2 0 1) + v * (δ * (q.2 0 0 - q.1) - q.2 0 1) by ring,
        show v * (δ * (p.2 1 1 + q.2 1 1 - (p.1 + q.1)) - (p.2 1 0 + q.2 1 0)) =
          v * (δ * (p.2 1 1 - p.1) - p.2 1 0) + v * (δ * (q.2 1 1 - q.1) - q.2 1 0) by ring,
        show v * (δ * (p.2 0 1 + q.2 0 1) - (p.2 0 0 + q.2 0 0 - (p.1 + q.1))) =
          v * (δ * p.2 0 1 - (p.2 0 0 - p.1)) + v * (δ * q.2 0 1 - (q.2 0 0 - q.1)) by ring,
        show v * (δ * (p.2 1 0 + q.2 1 0) - (p.2 1 1 + q.2 1 1 - (p.1 + q.1))) =
          v * (δ * p.2 1 0 - (p.2 1 1 - p.1)) + v * (δ * q.2 1 0 - (q.2 1 1 - q.1)) by ring]
    module
  map_smul' c p := by
    simp only [wedderburnInvThree_def, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [show v * (δ * (c * p.2 0 0 - c * p.1) - c * p.2 0 1) =
          c * (v * (δ * (p.2 0 0 - p.1) - p.2 0 1)) by ring,
        show v * (δ * (c * p.2 1 1 - c * p.1) - c * p.2 1 0) =
          c * (v * (δ * (p.2 1 1 - p.1) - p.2 1 0)) by ring,
        show v * (δ * (c * p.2 0 1) - (c * p.2 0 0 - c * p.1)) =
          c * (v * (δ * p.2 0 1 - (p.2 0 0 - p.1))) by ring,
        show v * (δ * (c * p.2 1 0) - (c * p.2 1 1 - c * p.1)) =
          c * (v * (δ * p.2 1 0 - (p.2 1 1 - p.1))) by ring]
    module

/-- Right-inverse law for `wedderburnInvThree δ v` when `(δ ^ 2 - 1) * v = 1`. -/
theorem wedderburnHomThree_wedderburnInvThree {δ v : R} (hv : (δ ^ 2 - 1) * v = 1)
    (p : R × Matrix (Fin 2) (Fin 2) R) :
    wedderburnHomThree δ (wedderburnInvThree δ v p) = p := by
  apply Prod.ext; · simp [wedderburnInvThree_def]
  rw [wedderburnHomThree_snd]
  have hne01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have hne10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [wedderburnInvThree_def, map_add, map_smul, map_one, map_mul,
      threeStrandRep_e_zero, threeStrandRep_e_one, Matrix.add_apply, Matrix.smul_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq, hne01, hne10,
      stdMatrixLeft_apply_zero_zero, stdMatrixLeft_apply_zero_one,
      stdMatrixLeft_apply_one_zero, stdMatrixLeft_apply_one_one,
      stdMatrixRight_apply_zero_zero, stdMatrixRight_apply_zero_one,
      stdMatrixRight_apply_one_zero, stdMatrixRight_apply_one_one,
      stdMatrixLeft_mul_stdMatrixRight_apply_zero_zero,
      stdMatrixLeft_mul_stdMatrixRight_apply_zero_one,
      stdMatrixLeft_mul_stdMatrixRight_apply_one_zero,
      stdMatrixLeft_mul_stdMatrixRight_apply_one_one,
      stdMatrixRight_mul_stdMatrixLeft_apply_zero_zero,
      stdMatrixRight_mul_stdMatrixLeft_apply_zero_one,
      stdMatrixRight_mul_stdMatrixLeft_apply_one_zero,
      stdMatrixRight_mul_stdMatrixLeft_apply_one_one, smul_eq_mul]
  · linear_combination (p.2 0 0 - p.1) * hv
  · linear_combination p.2 0 1 * hv
  · linear_combination p.2 1 0 * hv
  · linear_combination (p.2 1 1 - p.1) * hv

/-- Left-inverse law for `wedderburnInvThree δ v` when `(δ ^ 2 - 1) * v = 1`. -/
theorem wedderburnInvThree_wedderburnHomThree {δ v : R} (hv : (δ ^ 2 - 1) * v = 1)
    (x : TemperleyLieb R δ 3) :
    wedderburnInvThree δ v (wedderburnHomThree δ x) = x := by
  let L : TemperleyLieb R δ 3 →ₗ[R] TemperleyLieb R δ 3 :=
    (wedderburnInvThreeLinear δ v).comp (wedderburnHomThree δ).toLinearMap
  change L x = (LinearMap.id : TemperleyLieb R δ 3 →ₗ[R] TemperleyLieb R δ 3) x
  refine DFunLike.congr_fun (LinearMap.ext_on (span_catalanMonomialsThree (R := R) δ) ?_) x
  rintro y hy
  simp only [catalanMonomialsThree_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have hv' : v * (δ * δ - 1) = 1 := by linear_combination hv
  have hz : v * (δ * 1 - δ) = 0 := by ring
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · simp [L, wedderburnInvThreeLinear, wedderburnInvThree_def, h01, h10]
  · change wedderburnInvThree δ v (aug (e δ 0), threeStrandRep δ (e δ 0)) = e δ 0
    simp only [aug_e, threeStrandRep_e_zero, wedderburnInvThree_def, stdMatrixLeft_apply_zero_zero,
      stdMatrixLeft_apply_zero_one, stdMatrixLeft_apply_one_zero, stdMatrixLeft_apply_one_one,
      sub_zero, mul_zero, zero_smul, zero_add, add_zero, hv', one_smul, hz]
  · change wedderburnInvThree δ v (aug (e δ 1), threeStrandRep δ (e δ 1)) = e δ 1
    simp only [aug_e, threeStrandRep_e_one, wedderburnInvThree_def, stdMatrixRight_apply_zero_zero,
      stdMatrixRight_apply_zero_one, stdMatrixRight_apply_one_zero, stdMatrixRight_apply_one_one,
      sub_zero, mul_zero, zero_smul, zero_add, add_zero, hv', one_smul, hz]
  · change wedderburnInvThree δ v
        (aug (e δ 0 * e δ 1), threeStrandRep δ (e δ 0 * e δ 1)) = e δ 0 * e δ 1
    simp only [map_mul, aug_e, threeStrandRep_e_zero, threeStrandRep_e_one, wedderburnInvThree_def,
      stdMatrixLeft_mul_stdMatrixRight_apply_zero_zero,
      stdMatrixLeft_mul_stdMatrixRight_apply_zero_one,
      stdMatrixLeft_mul_stdMatrixRight_apply_one_zero,
      stdMatrixLeft_mul_stdMatrixRight_apply_one_one, sub_zero, mul_one, mul_zero, sub_self,
      zero_smul, zero_add, add_zero, hv', one_smul]
  · change wedderburnInvThree δ v
        (aug (e δ 1 * e δ 0), threeStrandRep δ (e δ 1 * e δ 0)) = e δ 1 * e δ 0
    simp only [map_mul, aug_e, threeStrandRep_e_zero, threeStrandRep_e_one, wedderburnInvThree_def,
      stdMatrixRight_mul_stdMatrixLeft_apply_zero_zero,
      stdMatrixRight_mul_stdMatrixLeft_apply_zero_one,
      stdMatrixRight_mul_stdMatrixLeft_apply_one_zero,
      stdMatrixRight_mul_stdMatrixLeft_apply_one_one, sub_zero, mul_one, mul_zero, sub_self,
      zero_smul, zero_add, hv', one_smul]

private theorem dvd_wedderburnFunctional_threeStrandRep (δ : R) (x : TemperleyLieb R δ 3) :
    (δ ^ 2 - 1) ∣ (threeStrandRep δ x 0 0 - δ * threeStrandRep δ x 0 1 +
      δ * threeStrandRep δ x 1 0 - threeStrandRep δ x 1 1) := by
  let ψ : TemperleyLieb R δ 3 →ₗ[R] R :=
    { toFun := fun y ↦ threeStrandRep δ y 0 0 - δ * threeStrandRep δ y 0 1 +
        δ * threeStrandRep δ y 1 0 - threeStrandRep δ y 1 1
      map_add' := fun y z ↦ by simp only [map_add, Matrix.add_apply]; ring
      map_smul' := fun c y ↦ by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  change (δ ^ 2 - 1) ∣ ψ x
  have hx : x ∈ Submodule.span R (catalanMonomialsThree (R := R) δ) := by
    rw [span_catalanMonomialsThree]; trivial
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact dvd_zero _)
    (fun y z _ _ hy hz ↦ by rw [map_add]; exact dvd_add hy hz)
    (fun c y _ hy ↦ by rw [map_smul, smul_eq_mul]; exact dvd_mul_of_dvd_right hy c) hx
  rintro y hy
  simp only [catalanMonomialsThree_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [ψ, h01, h10]⟩
  · exact ⟨0, by simp [ψ]⟩
  · exact ⟨0, by simp [ψ]⟩
  · refine ⟨-1, by simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_mul, threeStrandRep_e_zero,
      threeStrandRep_e_one, stdMatrixLeft_mul_stdMatrixRight_apply_zero_zero,
      stdMatrixLeft_mul_stdMatrixRight_apply_zero_one,
      stdMatrixLeft_mul_stdMatrixRight_apply_one_zero,
      stdMatrixLeft_mul_stdMatrixRight_apply_one_one]; ring⟩
  · refine ⟨1, by simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_mul, threeStrandRep_e_zero,
      threeStrandRep_e_one, stdMatrixRight_mul_stdMatrixLeft_apply_zero_zero,
      stdMatrixRight_mul_stdMatrixLeft_apply_zero_one,
      stdMatrixRight_mul_stdMatrixLeft_apply_one_zero,
      stdMatrixRight_mul_stdMatrixLeft_apply_one_one]; ring⟩

/-- Four-way Artin--Wedderburn equivalence for `TemperleyLieb R δ 3`: `wedderburnHomThree δ` is
bijective, `threeStrandRep δ` is surjective, `δ ^ 2 - 1` is a unit, and `qInt R δ 3` is a unit. -/
theorem wedderburnHomThree_bijective_tfae (δ : R) :
    [Function.Bijective (wedderburnHomThree (R := R) δ),
      Function.Surjective (threeStrandRep (R := R) δ),
      IsUnit (δ ^ 2 - 1), IsUnit (qInt R δ 3)].TFAE := by
  tfae_have 1 → 2 := by
    intro hbij M; obtain ⟨x, hx⟩ := hbij.2 (0, M); exact ⟨x, congrArg Prod.snd hx⟩
  tfae_have 2 → 3 := by
    intro hsurj
    let E00 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0
    obtain ⟨x, hx⟩ := hsurj E00
    have hdvd := dvd_wedderburnFunctional_threeStrandRep δ x
    have hval : E00 0 0 - δ * E00 0 1 + δ * E00 1 0 - E00 1 1 = 1 := by
      change (1 : R) - δ * 0 + δ * 0 - 0 = 1; ring
    rw [hx, hval] at hdvd; exact isUnit_of_dvd_one hdvd
  tfae_have 3 ↔ 4 := by rw [qInt_three]
  tfae_have 3 → 1 := by
    rintro ⟨u, hu⟩
    have hv : (δ ^ 2 - 1) * (u⁻¹ : Rˣ) = 1 := by simpa only [← hu] using u.mul_inv
    exact Function.bijective_iff_has_inverse.mpr ⟨wedderburnInvThree δ (u⁻¹ : Rˣ),
      wedderburnInvThree_wedderburnHomThree hv, wedderburnHomThree_wedderburnInvThree hv⟩
  tfae_finish

/-- `wedderburnHomThree δ` is bijective if and only if `δ ^ 2 - 1` is a unit in `R`. -/
@[simp, grind =] theorem bijective_wedderburnHomThree_iff_isUnit_sq_sub_one (δ : R) :
    Function.Bijective (wedderburnHomThree (R := R) δ) ↔ IsUnit (δ ^ 2 - 1) :=
  (wedderburnHomThree_bijective_tfae δ).out 1 3

/-- `wedderburnHomThree δ` is bijective if and only if `qInt R δ 3` is a unit in `R`. -/
theorem bijective_wedderburnHomThree_iff_isUnit_qInt_three (δ : R) :
    Function.Bijective (wedderburnHomThree (R := R) δ) ↔ IsUnit (qInt R δ 3) :=
  (wedderburnHomThree_bijective_tfae δ).out 1 4

/-- `threeStrandRep δ` is surjective if and only if `δ ^ 2 - 1` is a unit in `R`. -/
@[simp, grind =] theorem surjective_threeStrandRep_iff_isUnit_sq_sub_one (δ : R) :
    Function.Surjective (threeStrandRep (R := R) δ) ↔ IsUnit (δ ^ 2 - 1) :=
  (wedderburnHomThree_bijective_tfae δ).out 2 3

/-- `threeStrandRep δ` is surjective if and only if `qInt R δ 3` is a unit in `R`. -/
theorem surjective_threeStrandRep_iff_isUnit_qInt_three (δ : R) :
    Function.Surjective (threeStrandRep (R := R) δ) ↔ IsUnit (qInt R δ 3) :=
  (wedderburnHomThree_bijective_tfae δ).out 2 4

/-- Explicit Artin--Wedderburn `R`-algebra equivalence when `IsUnit (δ ^ 2 - 1)`. -/
noncomputable def wedderburnAlgEquivThree {δ : R} (h : IsUnit (δ ^ 2 - 1)) :
    TemperleyLieb R δ 3 ≃ₐ[R] R × Matrix (Fin 2) (Fin 2) R :=
  AlgEquiv.ofLinearEquiv
    { (wedderburnHomThree δ).toLinearMap with
      invFun := wedderburnInvThree δ (Ring.inverse (δ ^ 2 - 1))
      left_inv := wedderburnInvThree_wedderburnHomThree (Ring.mul_inverse_cancel _ h)
      right_inv := wedderburnHomThree_wedderburnInvThree (Ring.mul_inverse_cancel _ h) }
    (map_one (wedderburnHomThree δ)) (map_mul (wedderburnHomThree δ))

/-- Forward evaluation of `TauCeti.TemperleyLieb.wedderburnAlgEquivThree`. -/
@[simp, grind =] theorem wedderburnAlgEquivThree_apply {δ : R} (h : IsUnit (δ ^ 2 - 1))
    (x : TemperleyLieb R δ 3) : wedderburnAlgEquivThree h x = wedderburnHomThree δ x := rfl

/-- Inverse evaluation of `TauCeti.TemperleyLieb.wedderburnAlgEquivThree`. -/
@[simp, grind =] theorem wedderburnAlgEquivThree_symm_apply {δ : R} (h : IsUnit (δ ^ 2 - 1))
    (p : R × Matrix (Fin 2) (Fin 2) R) : (wedderburnAlgEquivThree h).symm p =
      wedderburnInvThree δ (Ring.inverse (δ ^ 2 - 1)) p := rfl

/-- When `δ` and `δ ^ 2 - 1` are units, `wedderburnHomThree δ` maps `jonesWenzl δ 3` to `(1, 0)`. -/
theorem wedderburnHomThree_jonesWenzl {δ : R} (hδ : IsUnit δ) (h3 : IsUnit (δ ^ 2 - 1)) :
    wedderburnHomThree δ (jonesWenzl δ 3) = (1, 0) := by
  have hbij := (bijective_wedderburnHomThree_iff_isUnit_sq_sub_one δ).mpr h3
  have hq : ∀ k ∈ Finset.Icc 1 3, IsUnit (qInt R δ k) := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rw [qInt_one]; exact isUnit_one
    · rw [qInt_two]; exact hδ
    · rwa [qInt_three]
  set z : TemperleyLieb R δ 3 := (wedderburnAlgEquivThree h3).symm (1, 0)
  have hz_im : wedderburnHomThree δ z = (1, 0) := by
    simpa only [wedderburnAlgEquivThree_apply] using
      (wedderburnAlgEquivThree h3).apply_symm_apply (1, 0)
  have hz_kill : ∀ i : Fin (3 - 1), e δ i * z = 0 := fun i ↦
    hbij.1 (by rw [map_mul, map_zero, hz_im]; simp [wedderburnHomThree_apply])
  rw [← eq_jonesWenzl_of_e_mul_eq_zero hq (congrArg Prod.fst hz_im) hz_kill, hz_im]

/-- When `δ` and `δ ^ 2 - 1` are units, `threeStrandRep δ` annihilates `jonesWenzl δ 3`. -/
theorem threeStrandRep_jonesWenzl {δ : R} (hδ : IsUnit δ) (h3 : IsUnit (δ ^ 2 - 1)) :
    threeStrandRep δ (jonesWenzl δ 3) = 0 :=
  congrArg Prod.snd (wedderburnHomThree_jonesWenzl hδ h3)

/-- Positive non-vacuity witness over `ℚ`: at `δ = 2`, `wedderburnHomThree (2 : ℚ)` is bijective. -/
theorem bijective_wedderburnHomThree_two_rat : Function.Bijective (wedderburnHomThree (2 : ℚ)) := by
  rw [bijective_wedderburnHomThree_iff_isUnit_sq_sub_one]; norm_num

/-- Negative non-vacuity witness over `ℤ`: `wedderburnHomThree (2 : ℤ)` is not bijective. -/
theorem not_bijective_wedderburnHomThree_two_int :
    ¬ Function.Bijective (wedderburnHomThree (2 : ℤ)) := by
  rw [bijective_wedderburnHomThree_iff_isUnit_sq_sub_one]; norm_num [Int.isUnit_iff]

/-- Negative non-vacuity witness over `ℤ`: `threeStrandRep (2 : ℤ)` is not surjective. -/
theorem not_surjective_threeStrandRep_two_int :
    ¬ Function.Surjective (threeStrandRep (2 : ℤ)) := by
  rw [surjective_threeStrandRep_iff_isUnit_sq_sub_one]; norm_num [Int.isUnit_iff]

end WedderburnThree

/-! ### 5. Three-strand Jones--Burau equivalence -/

section JonesBurau

variable {R : Type*} [CommRing R]

/-- Diagonal `2 × 2` gauge matrix `diag(1, q⁻²)` for the `3`-strand Jones--Burau conjugacy. -/
def jonesBurauGaugeMatrix (q : Rˣ) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => ((q⁻¹ : Rˣ) : R) ^ 2

/-- Underlying `2 × 2` inverse diagonal gauge matrix `diag(1, q²)` for `jonesBurauGaugeMatrix q`. -/
def jonesBurauGaugeInvMatrix (q : Rˣ) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => (q : R) ^ 2

/-- The `(0, 0)`-entry of `jonesBurauGaugeMatrix q` is `1`. -/
@[simp, grind =] theorem jonesBurauGaugeMatrix_apply_zero_zero (q : Rˣ) :
    jonesBurauGaugeMatrix q 0 0 = 1 := rfl

/-- The `(0, 1)`-entry of `jonesBurauGaugeMatrix q` is `0`. -/
@[simp, grind =] theorem jonesBurauGaugeMatrix_apply_zero_one (q : Rˣ) :
    jonesBurauGaugeMatrix q 0 1 = 0 := rfl

/-- The `(1, 0)`-entry of `jonesBurauGaugeMatrix q` is `0`. -/
@[simp, grind =] theorem jonesBurauGaugeMatrix_apply_one_zero (q : Rˣ) :
    jonesBurauGaugeMatrix q 1 0 = 0 := rfl

/-- The `(1, 1)`-entry of `jonesBurauGaugeMatrix q` is `(↑q⁻¹) ^ 2`. -/
@[simp, grind =] theorem jonesBurauGaugeMatrix_apply_one_one (q : Rˣ) :
    jonesBurauGaugeMatrix q 1 1 = ((q⁻¹ : Rˣ) : R) ^ 2 := rfl

/-- The `(0, 0)`-entry of `jonesBurauGaugeInvMatrix q` is `1`. -/
@[simp, grind =] theorem jonesBurauGaugeInvMatrix_apply_zero_zero (q : Rˣ) :
    jonesBurauGaugeInvMatrix q 0 0 = 1 := rfl

/-- The `(0, 1)`-entry of `jonesBurauGaugeInvMatrix q` is `0`. -/
@[simp, grind =] theorem jonesBurauGaugeInvMatrix_apply_zero_one (q : Rˣ) :
    jonesBurauGaugeInvMatrix q 0 1 = 0 := rfl

/-- The `(1, 0)`-entry of `jonesBurauGaugeInvMatrix q` is `0`. -/
@[simp, grind =] theorem jonesBurauGaugeInvMatrix_apply_one_zero (q : Rˣ) :
    jonesBurauGaugeInvMatrix q 1 0 = 0 := rfl

/-- The `(1, 1)`-entry of `jonesBurauGaugeInvMatrix q` is `(q : R) ^ 2`. -/
@[simp, grind =] theorem jonesBurauGaugeInvMatrix_apply_one_one (q : Rˣ) :
    jonesBurauGaugeInvMatrix q 1 1 = (q : R) ^ 2 := rfl

/-- Right-inverse identity `jonesBurauGaugeMatrix q * jonesBurauGaugeInvMatrix q = 1`. -/
@[simp, grind =] theorem jonesBurauGaugeMatrix_mul_inv (q : Rˣ) :
    jonesBurauGaugeMatrix q * jonesBurauGaugeInvMatrix q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (((q⁻¹ : Rˣ) : R) * (q : R) + 1) * q.inv_mul

/-- Left-inverse identity `jonesBurauGaugeInvMatrix q * jonesBurauGaugeMatrix q = 1`. -/
@[simp, grind =] theorem jonesBurauGaugeInvMatrix_mul (q : Rˣ) :
    jonesBurauGaugeInvMatrix q * jonesBurauGaugeMatrix q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination ((q : R) * ((q⁻¹ : Rˣ) : R) + 1) * q.mul_inv

private theorem jonesBurauGaugeInv_conj_apply (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    jonesBurauGaugeInvMatrix q * M * jonesBurauGaugeMatrix q = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => M 0 0 | ⟨0, _⟩, ⟨1, _⟩ => M 0 1 * ((q⁻¹ : Rˣ) : R) ^ 2
      | ⟨1, _⟩, ⟨0, _⟩ => (q : R) ^ 2 * M 1 0
      | ⟨1, _⟩, ⟨1, _⟩ => (q : R) ^ 2 * M 1 1 * ((q⁻¹ : Rˣ) : R) ^ 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal gauge unit `G(q) = diag(1, q⁻²)` in `Matrix.GeneralLinearGroup (Fin 2) R`. -/
def jonesBurauGauge (q : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := jonesBurauGaugeMatrix q
  inv := jonesBurauGaugeInvMatrix q
  val_inv := jonesBurauGaugeMatrix_mul_inv q
  inv_val := jonesBurauGaugeInvMatrix_mul q

/-- Underlying `2 × 2` matrix of `TauCeti.TemperleyLieb.jonesBurauGauge`. -/
@[simp, grind =] theorem coe_jonesBurauGauge (q : Rˣ) :
    (jonesBurauGauge q : Matrix (Fin 2) (Fin 2) R) = jonesBurauGaugeMatrix q := rfl

/-- Underlying `2 × 2` matrix of `(TauCeti.TemperleyLieb.jonesBurauGauge q)⁻¹`. -/
@[simp, grind =] theorem coe_jonesBurauGauge_inv (q : Rˣ) :
    (↑(jonesBurauGauge q)⁻¹ : Matrix (Fin 2) (Fin 2) R) = jonesBurauGaugeInvMatrix q := rfl

/-- Unit-group homomorphism `(TemperleyLieb R δ 3)ˣ →* Matrix.GeneralLinearGroup (Fin 2) R`. -/
def threeStrandUnitsHom (δ : R) : (TemperleyLieb R δ 3)ˣ →* Matrix.GeneralLinearGroup (Fin 2) R :=
  Units.map (threeStrandRep δ).toMonoidHom

/-- Defining formula for `TauCeti.TemperleyLieb.threeStrandUnitsHom`. -/
theorem threeStrandUnitsHom_def (δ : R) :
    threeStrandUnitsHom δ = Units.map (threeStrandRep δ).toMonoidHom := rfl

/-- Underlying `2 × 2` matrix of `threeStrandUnitsHom δ u` is `threeStrandRep δ u`. -/
@[simp, grind =] theorem coe_threeStrandUnitsHom (δ : R) (u : (TemperleyLieb R δ 3)ˣ) :
    (threeStrandUnitsHom δ u : Matrix (Fin 2) (Fin 2) R) =
      threeStrandRep δ (u : TemperleyLieb R δ 3) := rfl

private theorem jonesBurau_sigma_zero_matrix (q : Rˣ) :
    jonesBurauGaugeInvMatrix q * threeStrandRep (jonesDelta q)
        (jonesUnit q (0 : Fin (3 - 1)) : TemperleyLieb R (jonesDelta q) 3) *
      jonesBurauGaugeMatrix q =
      (q : R) • KnotTheory.reducedBurauColMatrix (((q⁻¹ ^ 4 : Rˣ) : R)) (0 : Fin (3 - 1)) := by
  set t : R := ((q⁻¹ ^ 4 : Rˣ) : R)
  have ht : t = ((q⁻¹ : Rˣ) : R) ^ 4 := Units.val_pow_eq_pow_val q⁻¹ 4
  have h00 : KnotTheory.reducedBurauColMatrix t (0 : Fin (3 - 1)) 0 0 = -(((q⁻¹ : Rˣ) : R) ^ 4) :=
    by simp [ht]
  have h01 : KnotTheory.reducedBurauColMatrix t (0 : Fin (3 - 1)) 0 1 = ((q⁻¹ : Rˣ) : R) ^ 4 :=
    (KnotTheory.reducedBurauColMatrix_apply_of_succ t (i := 0) (j := 1) rfl).trans ht
  have h10 : KnotTheory.reducedBurauColMatrix t (0 : Fin (3 - 1)) 1 0 = 0 := by
    simpa only [ite_eq_right (by decide : (1 : Fin (3 - 1)) ≠ 0)] using
      KnotTheory.reducedBurauColMatrix_apply_of_ne t (i := (0 : Fin (3 - 1))) (a := 1) (by decide) 0
  have h11 : KnotTheory.reducedBurauColMatrix t (0 : Fin (3 - 1)) 1 1 = 1 := by
    simpa only [ite_true] using
      KnotTheory.reducedBurauColMatrix_apply_of_ne t (i := (0 : Fin (3 - 1))) (a := 1) (by decide) 1
  rw [jonesBurauGaugeInv_conj_apply, jonesUnit_val, crossing_def, map_add, map_smul, map_smul,
    map_one, threeStrandRep_e_zero]
  have hne01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have hne10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  ext r c; fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, hne01, hne10, stdMatrixLeft_apply_zero_zero,
      stdMatrixLeft_apply_zero_one, stdMatrixLeft_apply_one_zero, stdMatrixLeft_apply_one_one,
      h00, h01, h10, h11, jonesDelta_def, smul_eq_mul, mul_zero, add_zero]
  · linear_combination (-(q : R) + (((q⁻¹ : Rˣ) : R) ^ 3)) * q.mul_inv
  · linear_combination (-(((q⁻¹ : Rˣ) : R) ^ 3)) * q.mul_inv
  · linear_combination ((q : R) ^ 2 * ((q⁻¹ : Rˣ) : R) + (q : R)) * q.mul_inv

private theorem jonesBurau_sigma_one_matrix (q : Rˣ) :
    jonesBurauGaugeInvMatrix q * threeStrandRep (jonesDelta q)
        (jonesUnit q (1 : Fin (3 - 1)) : TemperleyLieb R (jonesDelta q) 3) *
      jonesBurauGaugeMatrix q =
      (q : R) • KnotTheory.reducedBurauColMatrix (((q⁻¹ ^ 4 : Rˣ) : R)) (1 : Fin (3 - 1)) := by
  set t : R := ((q⁻¹ ^ 4 : Rˣ) : R)
  have h00 : KnotTheory.reducedBurauColMatrix t (1 : Fin (3 - 1)) 0 0 = 1 := by
    simpa only [ite_true] using
      KnotTheory.reducedBurauColMatrix_apply_of_ne t (i := (1 : Fin (3 - 1))) (a := 0) (by decide) 0
  have h01 : KnotTheory.reducedBurauColMatrix t (1 : Fin (3 - 1)) 0 1 = 0 := by
    simpa only [ite_eq_right (by decide : (0 : Fin (3 - 1)) ≠ 1)] using
      KnotTheory.reducedBurauColMatrix_apply_of_ne t (i := (1 : Fin (3 - 1))) (a := 0) (by decide) 1
  have h10 : KnotTheory.reducedBurauColMatrix t (1 : Fin (3 - 1)) 1 0 = 1 :=
    KnotTheory.reducedBurauColMatrix_apply_of_succ_rev t (i := 1) (j := 0) rfl
  have h11 : KnotTheory.reducedBurauColMatrix t (1 : Fin (3 - 1)) 1 1 = -(((q⁻¹ : Rˣ) : R) ^ 4) :=
    by simp [t]
  rw [jonesBurauGaugeInv_conj_apply, jonesUnit_val, crossing_def, map_add, map_smul, map_smul,
    map_one, threeStrandRep_e_one]
  have hne01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have hne10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  ext r c; fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, hne01, hne10, stdMatrixRight_apply_zero_zero,
      stdMatrixRight_apply_zero_one, stdMatrixRight_apply_one_zero, stdMatrixRight_apply_one_one,
      h00, h01, h10, h11, jonesDelta_def, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one,
      zero_mul]
  · linear_combination (q : R) * q.mul_inv
  · linear_combination
      (-((q : R) ^ 3 * (((q⁻¹ : Rˣ) : R) ^ 2)) - (q : R) * (((q⁻¹ : Rˣ) : R) ^ 4)) * q.mul_inv

/-- Group-level `3`-strand Jones--Burau equivalence in `Matrix.GeneralLinearGroup (Fin 2) R`:
conjugating `threeStrandUnitsHom (jonesDelta q) (jones 3 q b)` by `jonesBurauGauge q` yields
`Matrix.GeneralLinearGroup.scalar (Fin 2) (q ^ e(b))` times `reducedBurauCol 3 (q⁻¹ ^ 4) b`. -/
theorem jones_three_conj_eq_scalar_mul_reducedBurauCol (q : Rˣ) (b : BraidGroup 3) :
    (jonesBurauGauge q)⁻¹ * threeStrandUnitsHom (jonesDelta q) (jones 3 q b) * jonesBurauGauge q =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
          (q ^ Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b)) *
        KnotTheory.reducedBurauCol 3 (q⁻¹ ^ 4) b := by
  let lhsHom : BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) R :=
    (MulAut.conj ((jonesBurauGauge q)⁻¹)).toMonoidHom.comp
      ((threeStrandUnitsHom (jonesDelta q)).comp (jones 3 q))
  let expHom : BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) R :=
    { toFun := fun x ↦ Matrix.GeneralLinearGroup.scalar (Fin 2)
        (q ^ Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp only [map_mul, toAdd_mul, _root_.zpow_add] }
  let rhsHom : BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) R :=
    { toFun := fun x ↦ expHom x * KnotTheory.reducedBurauCol 3 (q⁻¹ ^ 4) x
      map_one' := by simp [expHom]
      map_mul' := fun x y ↦ by
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc (expHom y),
          show expHom y * KnotTheory.reducedBurauCol 3 (q⁻¹ ^ 4) x =
              KnotTheory.reducedBurauCol 3 (q⁻¹ ^ 4) x * expHom y from
            Matrix.GeneralLinearGroup.scalar_commute _ _, mul_assoc] }
  have hEq : lhsHom = rhsHom := BraidGroup.hom_ext fun i ↦ Units.ext <| by
    have hsc (M : Matrix (Fin 2) (Fin 2) R) :
        (Matrix.GeneralLinearGroup.scalar (Fin 2) q : Matrix (Fin 2) (Fin 2) R) * M =
          (q : R) • M := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]; ext r c
      simp [Matrix.diagonal_mul]
    fin_cases i
    · simpa only [lhsHom, rhsHom, expHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, MonoidHom.coe_mk, OneHom.coe_mk,
        Fin.zero_eta, BraidGroup.exponentSum_sigma, toAdd_ofAdd, zpow_one, Units.val_mul,
        coe_jonesBurauGauge_inv, coe_threeStrandUnitsHom, jones_sigma, coe_jonesBurauGauge,
        KnotTheory.coe_reducedBurauCol_sigma, hsc, ← mul_assoc] using jonesBurau_sigma_zero_matrix q
    · simpa only [lhsHom, rhsHom, expHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, MonoidHom.coe_mk, OneHom.coe_mk,
        Fin.mk_one, BraidGroup.exponentSum_sigma, toAdd_ofAdd, zpow_one, Units.val_mul,
        coe_jonesBurauGauge_inv, coe_threeStrandUnitsHom, jones_sigma, coe_jonesBurauGauge,
        KnotTheory.coe_reducedBurauCol_sigma, hsc, ← mul_assoc] using jonesBurau_sigma_one_matrix q
  simpa only [lhsHom, rhsHom, expHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, MonoidHom.coe_mk, OneHom.coe_mk,
    mul_assoc] using DFunLike.congr_fun hEq b

/-- Matrix-level `3`-strand Jones--Burau equivalence: for every `b : BraidGroup 3`, conjugating
the `2 × 2` matrix of `jones 3 q b` under `threeStrandRep (jonesDelta q)` by `jonesBurauGauge q`
yields `q ^ e(b)` times the reduced `3`-strand Burau matrix in the Burau-column basis at
`t = q⁻¹ ^ 4`. -/
theorem jones_three_conj_eq_reducedBurauCol (q : Rˣ) (b : BraidGroup 3) :
    (((jonesBurauGauge q)⁻¹ * threeStrandUnitsHom (jonesDelta q) (jones 3 q b) *
        jonesBurauGauge q : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) •
        (KnotTheory.reducedBurauCol 3 (q⁻¹ ^ 4) b : Matrix (Fin 2) (Fin 2) R) := by
  rw [jones_three_conj_eq_scalar_mul_reducedBurauCol, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j; simp [Matrix.diagonal_mul]

end JonesBurau

end TauCeti.TemperleyLieb
