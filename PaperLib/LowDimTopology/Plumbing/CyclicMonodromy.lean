module

public import PaperLib.LowDimTopology.DehnSurgery.SlopeDistance
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung

import Mathlib.Data.List.Rotate

/-!
# Projective Hirzebruch–Jung Fractions, Cyclic Monodromy, and Toric Polygon Rays

This module develops three interconnected tools in the lattice and plumbing geometry of cyclic
chains of rational curves, torus-bundle monodromies, and toric four-manifold moment polygons:

1. **Projective Hirzebruch–Jung minus-continued fractions and blowup stabilization**: extending the
   rational minus-continued fraction `hjFraction` to the one-point compactification `OnePoint ℚ`
   (`ℚ ∪ {∞}`) via `hjDenom` and `hjProjectiveEval l = slopeValue (minusContinuant l, hjDenom l)`.
   This accommodates arbitrary integer sequences (including zero and negative entries), establishes
   coprimality of numerator and denominator, characterizes vanishing (`hjProjectiveEval l = 0 ↔
   minusContinuant l = 0`), proves trailing-zero blowdown contraction
   `hjProjectiveEval (l ++ [c, 0]) = hjProjectiveEval l`, and proves Neumann edge-blowup
   stabilization in both sign conventions (`[c₁ + 1, 1, c₂ + 1]` preserving `hjMatrix` and
   `[c₁ - 1, -1, c₂ - 1]` negating `hjMatrix`, both preserving `hjProjectiveEval`).
2. **Pinwheel monodromy matrices and the general cyclic continued fraction criterion**: defining
   the unimodular step matrix `pinwheelStepMatrix a = [[a, 1], [-1, 0]]`, the involution
   `hjConjMatrix = diag(1, -1)` conjugating `pinwheelStepMatrix a` to `hjStepMatrix a`, and the
   cyclic monodromy product `pinwheelMonodromy l = (l.reverse.map pinwheelStepMatrix).prod`
   (matching `ϑₖ ∘ ⋯ ∘ ϑ₁` and equal to `(hjMatrix l).transpose`). For every nonempty integer list
   `l`, `pinwheelMonodromy l ∈ {1, -1}` holds if and only if
   `minusContinuant l.dropLast = 0 ∧ minusContinuant l.tail = 0`, and if and only if every cyclic
   rotation satisfies `hjProjectiveEval ((l.rotate r).dropLast) = (0 : ℚ)`. Concrete examples
   verify the Symington 3-fold `[-1, -1, -1]`, the McDuff–Symington 4-fold `[0, 0, 0, 0]`, the
   alternating 4-fold `[-1, -2, -1, -2]`, and the non-trivial monodromy `[1, 0, 0]`.
3. **Orlik–Raymond toric polygon ray determinant calculus**: defining the sign-invariant triple
   determinant `orlikRaymondSelfInt u v w = det(u, v) * det(v, w) * det(u, w)` via
   `symplecticProd`, proving Cramer's linear relation
   `symplecticProd v w • u + symplecticProd u v • w = symplecticProd u w • v` and the smooth-fan
   relation `symplecticProd u v • u + symplecticProd v w • w = orlikRaymondSelfInt u v w • v`,
   deriving the vanishing and equal-isotropy rule (`u = w ∨ u = -w`), and verifying the Hirzebruch
   surface `𝔽₂` example `[(1, -1), (0, 1), (1, -1), (2, -1)]` with self-intersections
   `-2, 0, 2, 0`.

## Main declarations

- `TauCeti.hjDenom`, `TauCeti.hjMatrix_one_zero`, `TauCeti.isCoprime_minusContinuant_hjDenom`,
  `TauCeti.hjProjectiveEval`, `TauCeti.hjProjectiveEval_eq_zero_iff`:
  projective Hirzebruch–Jung continued fractions on `OnePoint ℚ` and vanishing characterization.
- `TauCeti.minusContinuant_append_zero`, `TauCeti.hjDenom_append_zero`,
  `TauCeti.hjProjectiveEval_append_zero`, `TauCeti.hjStepMatrix_blowup_one`,
  `TauCeti.hjStepMatrix_blowup_neg_one`, `TauCeti.hjMatrix_blowup_one`,
  `TauCeti.hjMatrix_blowup_neg_one`, `TauCeti.hjProjectiveEval_blowup_one`,
  `TauCeti.hjProjectiveEval_blowup_neg_one`:
  trailing-zero contraction and Neumann edge-blowup stabilization.
- `TauCeti.pinwheelStepMatrix`, `TauCeti.hjConjMatrix`, `TauCeti.pinwheelMonodromy`,
  `TauCeti.det_pinwheelMonodromy`, `TauCeti.pinwheelMonodromy_eq_transpose_hjMatrix`,
  `TauCeti.hjConjMatrix_mul_pinwheelMonodromy`, `TauCeti.pinwheelMonodromy_eq_pm_one_iff_hjMatrix`:
  pinwheel step matrices, conjugation/transpose bridges to `hjMatrix`, and `±1` equivalence.
- `TauCeti.hjMatrix_eq_pm_one_iff_two_continuants`,
  `TauCeti.hjMatrix_eq_pm_one_iff_forall_rotate_hjProjectiveEval`,
  `TauCeti.pinwheelMonodromy_eq_pm_one_iff_forall_rotate`:
  general cyclic continued fraction monodromy criterion and rotation invariance.
- `TauCeti.pinwheelMonodromy_symington_threefold`,
  `TauCeti.pinwheelMonodromy_mcduff_symington_fourfold`,
  `TauCeti.pinwheelMonodromy_alternating_fourfold`,
  `TauCeti.pinwheelMonodromy_not_pm_one_witness`:
  concrete cyclic monodromy examples.
- `TauCeti.orlikRaymondSelfInt`, `TauCeti.symplecticProd_cramer`,
  `TauCeti.orlikRaymondSelfInt_linear_relation`, `TauCeti.orlikRaymondSelfInt_eq_zero_iff`,
  `TauCeti.eq_neg_mul_smul_of_orlikRaymondSelfInt_eq_zero`,
  `TauCeti.eq_or_eq_neg_of_orlikRaymondSelfInt_eq_zero`,
  `TauCeti.orlikRaymondSelfInt_hirzebruch_two`:
  Orlik–Raymond ray determinant calculus, equal-isotropy rule, and `𝔽₂` example.
-/

public section

open scoped OnePoint

namespace TauCeti

/-! ### Part 1: Projective Hirzebruch–Jung Fractions and Blowup Stabilization -/

/-- The **Hirzebruch–Jung denominator** of an integer list `l`: `0` on the empty list (matching
`∞ = 1 / 0`) and `minusContinuant rest` on `a :: rest`. -/
def hjDenom : List ℤ → ℤ
  | [] => 0
  | _ :: rest => minusContinuant rest

/-- Definitional unfolding of `hjDenom`. -/
theorem hjDenom_def (l : List ℤ) :
    hjDenom l = match l with | [] => 0 | _ :: rest => minusContinuant rest := by
  cases l <;> rfl

/-- The Hirzebruch–Jung denominator of the empty list is `0`. -/
@[simp, grind =] theorem hjDenom_nil : hjDenom [] = 0 := (rfl)

/-- The Hirzebruch–Jung denominator of `a :: rest` is `minusContinuant rest`. -/
@[simp, grind =] theorem hjDenom_cons (a : ℤ) (rest : List ℤ) :
    hjDenom (a :: rest) = minusContinuant rest := (rfl)

/-- The `(1, 0)` entry of `hjMatrix l` equals `hjDenom l` for every integer list `l`. -/
@[grind =]
theorem hjMatrix_one_zero (l : List ℤ) : hjMatrix l 1 0 = hjDenom l := by
  cases l with
  | nil => simp
  | cons a rest => rw [hjMatrix_cons_one_zero, hjDenom_cons]

/-- Appending `z` places `-hjDenom l` in entry `(1, 1)` of `hjMatrix (l ++ [z])`. -/
theorem hjMatrix_append_singleton_one_one (l : List ℤ) (z : ℤ) :
    hjMatrix (l ++ [z]) 1 1 = -hjDenom l := by
  rw [hjMatrix_append, hjMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two, hjMatrix_one_zero]
  simp

/-- For every integer list `l`, `minusContinuant l` and `hjDenom l` are coprime in `ℤ`. -/
theorem isCoprime_minusContinuant_hjDenom (l : List ℤ) :
    IsCoprime (minusContinuant l) (hjDenom l) := by
  cases l with
  | nil => simpa using isCoprime_one_left
  | cons a rest => exact isCoprime_minusContinuant_cons a rest

/-- The **projective Hirzebruch–Jung minus-continued fraction evaluation** of an arbitrary integer
list `l` in `OnePoint ℚ` (`ℚ ∪ {∞}`), defined as `slopeValue (minusContinuant l, hjDenom l)`. -/
def hjProjectiveEval (l : List ℤ) : OnePoint ℚ :=
  slopeValue (minusContinuant l, hjDenom l)

/-- Definitional unfolding of `hjProjectiveEval`. -/
theorem hjProjectiveEval_def (l : List ℤ) :
    hjProjectiveEval l = slopeValue (minusContinuant l, hjDenom l) := (rfl)

/-- The projective Hirzebruch–Jung evaluation of the empty list is `∞`. -/
@[simp, grind =]
theorem hjProjectiveEval_nil : hjProjectiveEval [] = ∞ := by
  rw [hjProjectiveEval_def]
  exact slopeValue_of_snd_eq_zero hjDenom_nil

/-- The projective Hirzebruch–Jung evaluation of a singleton list `[a]` is `(a : ℚ)`. -/
@[simp, grind =]
theorem hjProjectiveEval_singleton (a : ℤ) : hjProjectiveEval [a] = (a : ℚ) := by
  rw [hjProjectiveEval_def, slopeValue_of_snd_ne_zero (by simp)]
  simp

/-- When `hjDenom l ≠ 0`, `hjProjectiveEval l` is the finite rational ratio
`minusContinuant l / hjDenom l`. -/
theorem hjProjectiveEval_of_hjDenom_ne_zero {l : List ℤ} (h : hjDenom l ≠ 0) :
    hjProjectiveEval l = ((minusContinuant l : ℚ) / (hjDenom l : ℚ) : ℚ) := by
  rw [hjProjectiveEval_def]
  exact slopeValue_of_snd_ne_zero h

/-- `hjProjectiveEval l` equals `∞` if and only if `hjDenom l = 0`. -/
theorem hjProjectiveEval_eq_infty_iff (l : List ℤ) :
    hjProjectiveEval l = ∞ ↔ hjDenom l = 0 := by
  by_cases h : hjDenom l = 0
  · rw [hjProjectiveEval_def, slopeValue_of_snd_eq_zero h]
    exact iff_of_true rfl h
  · rw [hjProjectiveEval_of_hjDenom_ne_zero h]
    exact iff_of_false (OnePoint.coe_ne_infty _) h

/-- **Projective vanishing criterion**: `hjProjectiveEval l = (0 : ℚ)` holds if and only if
`minusContinuant l = 0` (coprimality ensures `hjDenom l ≠ 0` whenever `minusContinuant l = 0`). -/
theorem hjProjectiveEval_eq_zero_iff (l : List ℤ) :
    hjProjectiveEval l = (0 : ℚ) ↔ minusContinuant l = 0 := by
  constructor
  · intro h
    have hden : hjDenom l ≠ 0 := by
      intro hd0
      have hinf : hjProjectiveEval l = ∞ := (hjProjectiveEval_eq_infty_iff l).mpr hd0
      rw [hinf] at h
      exact OnePoint.infty_ne_coe _ h
    rw [hjProjectiveEval_of_hjDenom_ne_zero hden, OnePoint.coe_eq_coe, div_eq_zero_iff] at h
    rcases h with hnum | hdq
    · exact_mod_cast hnum
    · exact absurd (by exact_mod_cast hdq : hjDenom l = 0) hden
  · intro hnum
    have hden : hjDenom l ≠ 0 := by
      intro hd0
      have hcop := isCoprime_minusContinuant_hjDenom l
      rw [hnum, hd0] at hcop
      exact not_isUnit_zero (isCoprime_zero_left.mp hcop)
    rw [hjProjectiveEval_of_hjDenom_ne_zero hden, hnum]
    simp

/-- Trailing `[c, 0]` negates the minus continuant of `l`. -/
@[simp]
theorem minusContinuant_append_zero (l : List ℤ) (c : ℤ) :
    minusContinuant (l ++ [c, 0]) = -minusContinuant l := by
  rw [← hjMatrix_zero_zero, hjMatrix_append, hjMatrix_cons, hjMatrix_singleton,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, hjMatrix_zero_zero]
  simp

/-- Trailing `[c, 0]` negates the Hirzebruch–Jung denominator of `l`. -/
@[simp]
theorem hjDenom_append_zero (l : List ℤ) (c : ℤ) :
    hjDenom (l ++ [c, 0]) = -hjDenom l := by
  rw [← hjMatrix_one_zero, hjMatrix_append, hjMatrix_cons, hjMatrix_singleton,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, hjMatrix_one_zero]
  simp

/-- **Trailing-zero blowdown contraction**: appending `[c, 0]` leaves `hjProjectiveEval l`
unchanged. -/
@[simp]
theorem hjProjectiveEval_append_zero (l : List ℤ) (c : ℤ) :
    hjProjectiveEval (l ++ [c, 0]) = hjProjectiveEval l := by
  rw [hjProjectiveEval_def, hjProjectiveEval_def, minusContinuant_append_zero,
    hjDenom_append_zero]
  exact slopeValue_neg (minusContinuant l, hjDenom l)

/-- **Neumann edge-blowup matrix identity (`+1` sign convention)**: inserting `1` and incrementing
both adjacent entries leaves the product of Hirzebruch–Jung step matrices unchanged. -/
theorem hjStepMatrix_blowup_one (c₁ c₂ : ℤ) :
    hjStepMatrix (c₁ + 1) * hjStepMatrix 1 * hjStepMatrix (c₂ + 1) =
      hjStepMatrix c₁ * hjStepMatrix c₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Neumann edge-blowup matrix identity (`-1` framing convention)**: inserting `-1` and
decrementing both adjacent entries negates the product of Hirzebruch–Jung step matrices. -/
theorem hjStepMatrix_blowup_neg_one (c₁ c₂ : ℤ) :
    hjStepMatrix (c₁ - 1) * hjStepMatrix (-1) * hjStepMatrix (c₂ - 1) =
      -(hjStepMatrix c₁ * hjStepMatrix c₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Inserting `[c₁ + 1, 1, c₂ + 1]` in place of `[c₁, c₂]` preserves `hjMatrix`. -/
theorem hjMatrix_blowup_one (l₁ l₂ : List ℤ) (c₁ c₂ : ℤ) :
    hjMatrix (l₁ ++ [c₁ + 1, 1, c₂ + 1] ++ l₂) = hjMatrix (l₁ ++ [c₁, c₂] ++ l₂) := by
  simp only [hjMatrix_append, hjMatrix_cons, hjMatrix_nil, Matrix.mul_one, ← Matrix.mul_assoc,
    hjStepMatrix_blowup_one]

/-- Inserting `[c₁ - 1, -1, c₂ - 1]` in place of `[c₁, c₂]` negates `hjMatrix`. -/
theorem hjMatrix_blowup_neg_one (l₁ l₂ : List ℤ) (c₁ c₂ : ℤ) :
    hjMatrix (l₁ ++ [c₁ - 1, -1, c₂ - 1] ++ l₂) = -hjMatrix (l₁ ++ [c₁, c₂] ++ l₂) := by
  have hmid : hjMatrix [c₁ - 1, -1, c₂ - 1] = -hjMatrix [c₁, c₂] := by
    simp only [hjMatrix_cons, hjMatrix_nil, Matrix.mul_one, ← Matrix.mul_assoc,
      hjStepMatrix_blowup_neg_one]
  rw [hjMatrix_append, hjMatrix_append, hmid, Matrix.mul_neg, Matrix.neg_mul,
    ← hjMatrix_append, ← hjMatrix_append]

/-- **Neumann edge-blowup invariance (`+1` sign convention)** for `hjProjectiveEval`. -/
theorem hjProjectiveEval_blowup_one (l₁ l₂ : List ℤ) (c₁ c₂ : ℤ) :
    hjProjectiveEval (l₁ ++ [c₁ + 1, 1, c₂ + 1] ++ l₂) =
      hjProjectiveEval (l₁ ++ [c₁, c₂] ++ l₂) := by
  have hM := hjMatrix_blowup_one l₁ l₂ c₁ c₂
  have hnum : minusContinuant (l₁ ++ [c₁ + 1, 1, c₂ + 1] ++ l₂) =
      minusContinuant (l₁ ++ [c₁, c₂] ++ l₂) := by
    rw [← hjMatrix_zero_zero, ← hjMatrix_zero_zero, hM]
  have hden : hjDenom (l₁ ++ [c₁ + 1, 1, c₂ + 1] ++ l₂) = hjDenom (l₁ ++ [c₁, c₂] ++ l₂) := by
    rw [← hjMatrix_one_zero, ← hjMatrix_one_zero, hM]
  rw [hjProjectiveEval_def, hjProjectiveEval_def, hnum, hden]

/-- **Neumann edge-blowup invariance (`-1` framing convention)** for `hjProjectiveEval`. -/
theorem hjProjectiveEval_blowup_neg_one (l₁ l₂ : List ℤ) (c₁ c₂ : ℤ) :
    hjProjectiveEval (l₁ ++ [c₁ - 1, -1, c₂ - 1] ++ l₂) =
      hjProjectiveEval (l₁ ++ [c₁, c₂] ++ l₂) := by
  have hM := hjMatrix_blowup_neg_one l₁ l₂ c₁ c₂
  have hnum : minusContinuant (l₁ ++ [c₁ - 1, -1, c₂ - 1] ++ l₂) =
      -minusContinuant (l₁ ++ [c₁, c₂] ++ l₂) := by
    rw [← hjMatrix_zero_zero, ← hjMatrix_zero_zero, hM, Matrix.neg_apply]
  have hden : hjDenom (l₁ ++ [c₁ - 1, -1, c₂ - 1] ++ l₂) =
      -hjDenom (l₁ ++ [c₁, c₂] ++ l₂) := by
    rw [← hjMatrix_one_zero, ← hjMatrix_one_zero, hM, Matrix.neg_apply]
  rw [hjProjectiveEval_def, hjProjectiveEval_def, hnum, hden]
  exact slopeValue_neg (minusContinuant (l₁ ++ [c₁, c₂] ++ l₂), hjDenom (l₁ ++ [c₁, c₂] ++ l₂))

/-! ### Part 2: Pinwheel Monodromy Matrices and the Cyclic Continued Fraction Criterion -/

/-- The `2 × 2` unimodular **pinwheel step matrix** `[[a, 1], [-1, 0]]` representing a single
gluing transition along a cyclic chain of rational curves or torus-bundle faces. -/
def pinwheelStepMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0

/-- Definitional unfolding of `pinwheelStepMatrix`. -/
theorem pinwheelStepMatrix_def (a : ℤ) :
    pinwheelStepMatrix a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 0 := (rfl)

/-- The `(0, 0)` entry of `pinwheelStepMatrix a` is `a`. -/
@[simp, grind =] theorem pinwheelStepMatrix_zero_zero (a : ℤ) :
    pinwheelStepMatrix a 0 0 = a := (rfl)

/-- The `(0, 1)` entry of `pinwheelStepMatrix a` is `1`. -/
@[simp, grind =] theorem pinwheelStepMatrix_zero_one (a : ℤ) :
    pinwheelStepMatrix a 0 1 = 1 := (rfl)

/-- The `(1, 0)` entry of `pinwheelStepMatrix a` is `-1`. -/
@[simp, grind =] theorem pinwheelStepMatrix_one_zero (a : ℤ) :
    pinwheelStepMatrix a 1 0 = -1 := (rfl)

/-- The `(1, 1)` entry of `pinwheelStepMatrix a` is `0`. -/
@[simp, grind =] theorem pinwheelStepMatrix_one_one (a : ℤ) :
    pinwheelStepMatrix a 1 1 = 0 := (rfl)

/-- Every pinwheel step matrix has determinant `1`. -/
@[simp]
theorem det_pinwheelStepMatrix (a : ℤ) : (pinwheelStepMatrix a).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Transposing `hjStepMatrix a` produces `pinwheelStepMatrix a`. -/
@[simp]
theorem transpose_hjStepMatrix (a : ℤ) : (hjStepMatrix a).transpose = pinwheelStepMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transposing `pinwheelStepMatrix a` produces `hjStepMatrix a`. -/
@[simp]
theorem transpose_pinwheelStepMatrix (a : ℤ) :
    (pinwheelStepMatrix a).transpose = hjStepMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The diagonal reflection matrix `diag(1, -1)` conjugating between `pinwheelStepMatrix` and
`hjStepMatrix`. -/
def hjConjMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

/-- Definitional unfolding of `hjConjMatrix`. -/
theorem hjConjMatrix_def :
    hjConjMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -1 := (rfl)

/-- The `(0, 0)` entry of `hjConjMatrix` is `1`. -/
@[simp, grind =] theorem hjConjMatrix_zero_zero : hjConjMatrix 0 0 = 1 := (rfl)

/-- The `(0, 1)` entry of `hjConjMatrix` is `0`. -/
@[simp, grind =] theorem hjConjMatrix_zero_one : hjConjMatrix 0 1 = 0 := (rfl)

/-- The `(1, 0)` entry of `hjConjMatrix` is `0`. -/
@[simp, grind =] theorem hjConjMatrix_one_zero : hjConjMatrix 1 0 = 0 := (rfl)

/-- The `(1, 1)` entry of `hjConjMatrix` is `-1`. -/
@[simp, grind =] theorem hjConjMatrix_one_one : hjConjMatrix 1 1 = -1 := (rfl)

/-- `hjConjMatrix` is an involution (`hjConjMatrix * hjConjMatrix = 1`). -/
@[simp]
theorem hjConjMatrix_mul_self : hjConjMatrix * hjConjMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `pinwheelStepMatrix a` by `hjConjMatrix` yields `hjStepMatrix a`. -/
theorem hjConjMatrix_mul_pinwheelStepMatrix (a : ℤ) :
    hjConjMatrix * pinwheelStepMatrix a * hjConjMatrix = hjStepMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `hjStepMatrix a` by `hjConjMatrix` yields `pinwheelStepMatrix a`. -/
theorem hjConjMatrix_mul_hjStepMatrix (a : ℤ) :
    hjConjMatrix * hjStepMatrix a * hjConjMatrix = pinwheelStepMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The **pinwheel monodromy matrix** `(l.reverse.map pinwheelStepMatrix).prod` of a cyclic
sequence `l = [a₁, …, aₖ]`, computing the composite gluing transition `ϑₖ ∘ ⋯ ∘ ϑ₁`. -/
def pinwheelMonodromy (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (l.reverse.map pinwheelStepMatrix).prod

/-- Definitional unfolding of `pinwheelMonodromy`. -/
theorem pinwheelMonodromy_def (l : List ℤ) :
    pinwheelMonodromy l = (l.reverse.map pinwheelStepMatrix).prod := (rfl)

/-- The pinwheel monodromy of the empty list is the identity matrix. -/
@[simp, grind =] theorem pinwheelMonodromy_nil : pinwheelMonodromy [] = 1 := (rfl)

/-- The pinwheel monodromy of a singleton list `[a]` is `pinwheelStepMatrix a`. -/
@[simp, grind =] theorem pinwheelMonodromy_singleton (a : ℤ) :
    pinwheelMonodromy [a] = pinwheelStepMatrix a := by
  simp [pinwheelMonodromy_def]

/-- Reverse-multiplicative cons recurrence for `pinwheelMonodromy`. -/
theorem pinwheelMonodromy_cons (a : ℤ) (l : List ℤ) :
    pinwheelMonodromy (a :: l) = pinwheelMonodromy l * pinwheelStepMatrix a := by
  simp [pinwheelMonodromy_def]

/-- Anti-multiplicativity of `pinwheelMonodromy` under list concatenation. -/
theorem pinwheelMonodromy_append (l₁ l₂ : List ℤ) :
    pinwheelMonodromy (l₁ ++ l₂) = pinwheelMonodromy l₂ * pinwheelMonodromy l₁ := by
  simp [pinwheelMonodromy_def, List.reverse_append]

/-- **Transpose bridge**: `pinwheelMonodromy l` is the transpose of `hjMatrix l`. -/
theorem pinwheelMonodromy_eq_transpose_hjMatrix (l : List ℤ) :
    pinwheelMonodromy l = (hjMatrix l).transpose := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [pinwheelMonodromy_cons, hjMatrix_cons, Matrix.transpose_mul, transpose_hjStepMatrix, ih]

/-- **Conjugation bridge**: conjugating `pinwheelMonodromy l` by `hjConjMatrix` gives
`hjMatrix l.reverse`. -/
theorem hjConjMatrix_mul_pinwheelMonodromy (l : List ℤ) :
    hjConjMatrix * pinwheelMonodromy l * hjConjMatrix = hjMatrix l.reverse := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [pinwheelMonodromy_cons, List.reverse_cons, hjMatrix_append, hjMatrix_singleton, ← ih,
      ← hjConjMatrix_mul_pinwheelStepMatrix a]
    calc hjConjMatrix * (pinwheelMonodromy rest * pinwheelStepMatrix a) * hjConjMatrix
        = hjConjMatrix * pinwheelMonodromy rest * (hjConjMatrix * hjConjMatrix) *
            pinwheelStepMatrix a * hjConjMatrix := by
              rw [hjConjMatrix_mul_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = hjConjMatrix * pinwheelMonodromy rest * hjConjMatrix *
            (hjConjMatrix * pinwheelStepMatrix a * hjConjMatrix) := by
              simp only [Matrix.mul_assoc]

/-- Every pinwheel monodromy matrix has determinant `1`. -/
@[simp]
theorem det_pinwheelMonodromy (l : List ℤ) : (pinwheelMonodromy l).det = 1 := by
  rw [pinwheelMonodromy_eq_transpose_hjMatrix, Matrix.det_transpose, det_hjMatrix]

/-- `pinwheelMonodromy l = 1` if and only if `hjMatrix l = 1`. -/
theorem pinwheelMonodromy_eq_one_iff_hjMatrix (l : List ℤ) :
    pinwheelMonodromy l = 1 ↔ hjMatrix l = 1 := by
  rw [pinwheelMonodromy_eq_transpose_hjMatrix]
  constructor
  · intro h
    have ht := congrArg Matrix.transpose h
    simpa using ht
  · intro h; simp [h]

/-- `pinwheelMonodromy l = -1` if and only if `hjMatrix l = -1`. -/
theorem pinwheelMonodromy_eq_neg_one_iff_hjMatrix (l : List ℤ) :
    pinwheelMonodromy l = -1 ↔ hjMatrix l = -1 := by
  rw [pinwheelMonodromy_eq_transpose_hjMatrix]
  constructor
  · intro h
    have ht := congrArg Matrix.transpose h
    simpa using ht
  · intro h; simp [h]

/-- `pinwheelMonodromy l` is `±1` if and only if `hjMatrix l` is `±1`. -/
theorem pinwheelMonodromy_eq_pm_one_iff_hjMatrix (l : List ℤ) :
    (pinwheelMonodromy l = 1 ∨ pinwheelMonodromy l = -1) ↔ (hjMatrix l = 1 ∨ hjMatrix l = -1) := by
  rw [pinwheelMonodromy_eq_one_iff_hjMatrix, pinwheelMonodromy_eq_neg_one_iff_hjMatrix]

private def invHjStepMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => a

private lemma invHjStepMatrix_mul (a : ℤ) : invHjStepMatrix a * hjStepMatrix a = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [invHjStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hjStepMatrix_mul_inv (a : ℤ) : hjStepMatrix a * invHjStepMatrix a = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [invHjStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hjMatrix_rotate_one_eq_iff (l : List ℤ) (s : Matrix (Fin 2) (Fin 2) ℤ)
    (hs : ∀ a : ℤ, invHjStepMatrix a * s * hjStepMatrix a = s ∧
      hjStepMatrix a * s * invHjStepMatrix a = s) :
    hjMatrix (l.rotate 1) = s ↔ hjMatrix l = s := by
  cases l with
  | nil => simp
  | cons a rest =>
    rw [List.rotate_cons_succ, List.rotate_zero, hjMatrix_append, hjMatrix_singleton, hjMatrix_cons]
    constructor
    · intro h
      calc hjStepMatrix a * hjMatrix rest
          = hjStepMatrix a * (hjMatrix rest * hjStepMatrix a) * invHjStepMatrix a := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hjStepMatrix_mul_inv, Matrix.mul_one]
        _ = hjStepMatrix a * s * invHjStepMatrix a := by rw [h]
        _ = s := (hs a).2
    · intro h
      calc hjMatrix rest * hjStepMatrix a
          = invHjStepMatrix a * (hjStepMatrix a * hjMatrix rest) * hjStepMatrix a := by
              rw [← Matrix.mul_assoc, invHjStepMatrix_mul, Matrix.one_mul]
        _ = invHjStepMatrix a * s * hjStepMatrix a := by rw [h]
        _ = s := (hs a).1

/-- Cyclic rotation of `l` preserves the identity condition `hjMatrix l = 1`. -/
theorem hjMatrix_rotate_eq_one_iff (l : List ℤ) (r : ℕ) :
    hjMatrix (l.rotate r) = 1 ↔ hjMatrix l = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← List.rotate_rotate, hjMatrix_rotate_one_eq_iff _ 1, ih]
    intro a
    exact ⟨by rw [Matrix.mul_one, invHjStepMatrix_mul],
      by rw [Matrix.mul_one, hjStepMatrix_mul_inv]⟩

/-- Cyclic rotation of `l` preserves the negative-identity condition `hjMatrix l = -1`. -/
theorem hjMatrix_rotate_eq_neg_one_iff (l : List ℤ) (r : ℕ) :
    hjMatrix (l.rotate r) = -1 ↔ hjMatrix l = -1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← List.rotate_rotate, hjMatrix_rotate_one_eq_iff _ (-1), ih]
    intro a
    exact ⟨by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, invHjStepMatrix_mul],
      by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hjStepMatrix_mul_inv]⟩

/-- Cyclic rotation of `l` preserves `pinwheelMonodromy l = 1`. -/
theorem pinwheelMonodromy_rotate_eq_one_iff (l : List ℤ) (r : ℕ) :
    pinwheelMonodromy (l.rotate r) = 1 ↔ pinwheelMonodromy l = 1 := by
  rw [pinwheelMonodromy_eq_one_iff_hjMatrix, pinwheelMonodromy_eq_one_iff_hjMatrix,
    hjMatrix_rotate_eq_one_iff]

/-- Cyclic rotation of `l` preserves `pinwheelMonodromy l = -1`. -/
theorem pinwheelMonodromy_rotate_eq_neg_one_iff (l : List ℤ) (r : ℕ) :
    pinwheelMonodromy (l.rotate r) = -1 ↔ pinwheelMonodromy l = -1 := by
  rw [pinwheelMonodromy_eq_neg_one_iff_hjMatrix, pinwheelMonodromy_eq_neg_one_iff_hjMatrix,
    hjMatrix_rotate_eq_neg_one_iff]

private lemma hjMatrix_zero_one_of_ne_nil {l : List ℤ} (hl : l ≠ []) :
    hjMatrix l 0 1 = -minusContinuant l.dropLast := by
  conv_lhs => rw [← List.dropLast_append_getLast hl]
  exact hjMatrix_append_singleton_zero_one l.dropLast (l.getLast hl)

private lemma hjMatrix_one_zero_of_ne_nil {l : List ℤ} (hl : l ≠ []) :
    hjMatrix l 1 0 = minusContinuant l.tail := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact hjMatrix_cons_one_zero a rest

/-- **Two-continuant monodromy criterion**: for any nonempty list `l : List ℤ` (`1 ≤ l.length`),
`hjMatrix l` equals `±1` if and only if both `minusContinuant l.dropLast = 0` and
`minusContinuant l.tail = 0`. -/
theorem hjMatrix_eq_pm_one_iff_two_continuants {l : List ℤ} (hl : 1 ≤ l.length) :
    (hjMatrix l = 1 ∨ hjMatrix l = -1) ↔
      minusContinuant l.dropLast = 0 ∧ minusContinuant l.tail = 0 := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h01 : hjMatrix l 0 1 = -minusContinuant l.dropLast := hjMatrix_zero_one_of_ne_nil hne
  have h10 : hjMatrix l 1 0 = minusContinuant l.tail := hjMatrix_one_zero_of_ne_nil hne
  constructor
  · rintro (h | h) <;>
      (have hc01 : hjMatrix l 0 1 = 0 := by rw [h]; rfl
       have hc10 : hjMatrix l 1 0 = 0 := by rw [h]; rfl
       exact ⟨by linarith, by linarith⟩)
  · rintro ⟨hd, ht⟩
    have hc01 : hjMatrix l 0 1 = 0 := by linarith
    have hc10 : hjMatrix l 1 0 = 0 := by linarith
    have hdet := det_hjMatrix l
    rw [Matrix.det_fin_two, hc01, hc10, mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, hc01, hc10]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, hc01, hc10]

/-- **General cyclic continued fraction monodromy criterion (`hjMatrix`)**: for every nonempty
integer list `l` (`1 ≤ l.length`), `hjMatrix l ∈ {1, -1}` holds if and only if every cyclic
rotation satisfies `hjProjectiveEval ((l.rotate r).dropLast) = (0 : ℚ)`. -/
theorem hjMatrix_eq_pm_one_iff_forall_rotate_hjProjectiveEval {l : List ℤ} (hl : 1 ≤ l.length) :
    (hjMatrix l = 1 ∨ hjMatrix l = -1) ↔
      ∀ r : ℕ, hjProjectiveEval ((l.rotate r).dropLast) = (0 : ℚ) := by
  constructor
  · intro h r
    have hr : hjMatrix (l.rotate r) = 1 ∨ hjMatrix (l.rotate r) = -1 := by
      rcases h with h1 | hm1
      · exact Or.inl ((hjMatrix_rotate_eq_one_iff l r).mpr h1)
      · exact Or.inr ((hjMatrix_rotate_eq_neg_one_iff l r).mpr hm1)
    have hlen : 1 ≤ (l.rotate r).length := by simpa using hl
    exact (hjProjectiveEval_eq_zero_iff _).mpr
      ((hjMatrix_eq_pm_one_iff_two_continuants hlen).mp hr).1
  · intro hall
    have h0 : minusContinuant l.dropLast = 0 := by
      have := (hjProjectiveEval_eq_zero_iff _).mp (hall 0)
      simpa using this
    have h1 : minusContinuant l.tail = 0 := by
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := (hjProjectiveEval_eq_zero_iff _).mp (hall 1)
      simpa using this
    exact (hjMatrix_eq_pm_one_iff_two_continuants hl).mpr ⟨h0, h1⟩

/-- **General cyclic continued fraction monodromy criterion (`pinwheelMonodromy`)**: for every
nonempty integer list `l` (`1 ≤ l.length`), `pinwheelMonodromy l ∈ {1, -1}` holds if and only if
every cyclic rotation satisfies `hjProjectiveEval ((l.rotate r).dropLast) = (0 : ℚ)`. -/
theorem pinwheelMonodromy_eq_pm_one_iff_forall_rotate {l : List ℤ} (hl : 1 ≤ l.length) :
    (pinwheelMonodromy l = 1 ∨ pinwheelMonodromy l = -1) ↔
      ∀ r : ℕ, hjProjectiveEval ((l.rotate r).dropLast) = (0 : ℚ) := by
  rw [pinwheelMonodromy_eq_pm_one_iff_hjMatrix,
    hjMatrix_eq_pm_one_iff_forall_rotate_hjProjectiveEval hl]

/-- **Symington 3-fold pinwheel example**: `pinwheelMonodromy [-1, -1, -1] = 1`. -/
theorem pinwheelMonodromy_symington_threefold :
    pinwheelMonodromy [-1, -1, -1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pinwheelMonodromy_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- **McDuff–Symington 4-fold pinwheel example**: `pinwheelMonodromy [0, 0, 0, 0] = 1`. -/
theorem pinwheelMonodromy_mcduff_symington_fourfold :
    pinwheelMonodromy [0, 0, 0, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pinwheelMonodromy_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Alternating 4-fold pinwheel example** (single edge blowup of `[-1, -1, -1]`):
`pinwheelMonodromy [-1, -2, -1, -2] = -1`. -/
theorem pinwheelMonodromy_alternating_fourfold :
    pinwheelMonodromy [-1, -2, -1, -2] = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pinwheelMonodromy_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Non-trivial monodromy example**: `[1, 0, 0]` does not have monodromy `±1`. -/
theorem pinwheelMonodromy_not_pm_one_witness :
    ¬ (pinwheelMonodromy [1, 0, 0] = 1 ∨ pinwheelMonodromy [1, 0, 0] = -1) := by
  rintro (h | h) <;>
    (have h10 := congrFun (congrFun h 1) 0;
     simp [pinwheelMonodromy_cons, Matrix.mul_apply, Fin.sum_univ_two] at h10)

/-- **Empty-list sharpness example**: `pinwheelMonodromy [] = 1` while
`hjProjectiveEval (([] : List ℤ).rotate 0).dropLast ≠ (0 : ℚ)`, showing that `1 ≤ l.length` cannot
be omitted from the cyclic continued fraction criterion. -/
theorem hjProjectiveEval_nil_ne_zero :
    pinwheelMonodromy [] = 1 ∧ hjProjectiveEval ((([] : List ℤ).rotate 0).dropLast) ≠ (0 : ℚ) :=
  ⟨pinwheelMonodromy_nil, by simp⟩

/-! ### Part 3: Orlik–Raymond Toric Polygon Ray Determinant Calculus -/

/-- The **Orlik–Raymond self-intersection formula** for three consecutive primitive edge isotropy
vectors `u, v, w ∈ ℤ × ℤ` around a vertex of a toric moment polygon:
`det(u, v) * det(v, w) * det(u, w)`. This expression is invariant under independently negating
any of `u, v, w`, hence descends to unoriented slopes. -/
def orlikRaymondSelfInt (u v w : ℤ × ℤ) : ℤ :=
  symplecticProd u v * symplecticProd v w * symplecticProd u w

/-- Definitional unfolding of `orlikRaymondSelfInt`. -/
theorem orlikRaymondSelfInt_def (u v w : ℤ × ℤ) :
    orlikRaymondSelfInt u v w = symplecticProd u v * symplecticProd v w * symplecticProd u w :=
  (rfl)

/-- Negating the left ray leaves `orlikRaymondSelfInt` unchanged. -/
@[simp, grind =]
theorem orlikRaymondSelfInt_neg_left (u v w : ℤ × ℤ) :
    orlikRaymondSelfInt (-u) v w = orlikRaymondSelfInt u v w := by
  simp only [orlikRaymondSelfInt_def, symplecticProd_neg_left]; ring

/-- Negating the middle ray leaves `orlikRaymondSelfInt` unchanged. -/
@[simp, grind =]
theorem orlikRaymondSelfInt_neg_mid (u v w : ℤ × ℤ) :
    orlikRaymondSelfInt u (-v) w = orlikRaymondSelfInt u v w := by
  simp only [orlikRaymondSelfInt_def, symplecticProd_neg_left, symplecticProd_neg_right]; ring

/-- Negating the right ray leaves `orlikRaymondSelfInt` unchanged. -/
@[simp, grind =]
theorem orlikRaymondSelfInt_neg_right (u v w : ℤ × ℤ) :
    orlikRaymondSelfInt u v (-w) = orlikRaymondSelfInt u v w := by
  simp only [orlikRaymondSelfInt_def, symplecticProd_neg_right]; ring

/-- Reversing the order of three rays negates `orlikRaymondSelfInt` (orientation reversal). -/
theorem orlikRaymondSelfInt_reverse (u v w : ℤ × ℤ) :
    orlikRaymondSelfInt w v u = -orlikRaymondSelfInt u v w := by
  simp only [orlikRaymondSelfInt_def, symplecticProd_comm w v, symplecticProd_comm v u,
    symplecticProd_comm w u]
  ring

/-- Acting by `A : GL (Fin 2) ℤ` multiplies `orlikRaymondSelfInt` by `det A ∈ {±1}` (in
particular, `SL₂(ℤ)` leaves `orlikRaymondSelfInt` invariant). -/
theorem orlikRaymondSelfInt_glProdEquiv (A : GL (Fin 2) ℤ) (u v w : ℤ × ℤ) :
    orlikRaymondSelfInt (glProdEquiv A u) (glProdEquiv A v) (glProdEquiv A w) =
      (A.det : ℤ) * orlikRaymondSelfInt u v w := by
  rw [orlikRaymondSelfInt_def, orlikRaymondSelfInt_def, symplecticProd_glProdEquiv,
    symplecticProd_glProdEquiv, symplecticProd_glProdEquiv]
  rcases Int.units_eq_one_or A.det with h | h <;> simp [h]

/-- **Cramer's linear relation in `ℤ × ℤ`**: for any three lattice vectors `u, v, w : ℤ × ℤ`,
`symplecticProd v w • u + symplecticProd u v • w = symplecticProd u w • v`. -/
theorem symplecticProd_cramer (u v w : ℤ × ℤ) :
    symplecticProd v w • u + symplecticProd u v • w = symplecticProd u w • v := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    symplecticProd_def] <;> ring

/-- **Smooth-fan linear relation**: when consecutive rays satisfy `|det(u, v)| = 1` and
`|det(v, w)| = 1`, `symplecticProd u v • u + symplecticProd v w • w =
orlikRaymondSelfInt u v w • v`. -/
theorem orlikRaymondSelfInt_linear_relation {u v w : ℤ × ℤ}
    (huv : (symplecticProd u v).natAbs = 1) (hvw : (symplecticProd v w).natAbs = 1) :
    symplecticProd u v • u + symplecticProd v w • w = orlikRaymondSelfInt u v w • v := by
  have h1 : symplecticProd u v * symplecticProd u v = 1 := by
    rcases Int.natAbs_eq_iff.mp huv with h | h <;> simp [h]
  have h2 : symplecticProd v w * symplecticProd v w = 1 := by
    rcases Int.natAbs_eq_iff.mp hvw with h | h <;> simp [h]
  have hc := congrArg (fun z : ℤ × ℤ ↦ (symplecticProd u v * symplecticProd v w) • z)
    (symplecticProd_cramer u v w)
  simp only [smul_add, smul_smul] at hc
  rw [show symplecticProd u v * symplecticProd v w * symplecticProd v w = symplecticProd u v by
      rw [mul_assoc, h2, mul_one],
    show symplecticProd u v * symplecticProd v w * symplecticProd u v = symplecticProd v w by
      rw [mul_comm (symplecticProd u v), mul_assoc, h1, mul_one]] at hc
  simpa only [orlikRaymondSelfInt_def] using hc

/-- When `|det(u, v)| = 1` and `|det(v, w)| = 1`, `orlikRaymondSelfInt u v w = 0` holds if and
only if `symplecticProd u w = 0`. -/
theorem orlikRaymondSelfInt_eq_zero_iff {u v w : ℤ × ℤ}
    (huv : (symplecticProd u v).natAbs = 1) (hvw : (symplecticProd v w).natAbs = 1) :
    orlikRaymondSelfInt u v w = 0 ↔ symplecticProd u w = 0 := by
  have h1 : symplecticProd u v ≠ 0 := by intro h; simp [h] at huv
  have h2 : symplecticProd v w ≠ 0 := by intro h; simp [h] at hvw
  rw [orlikRaymondSelfInt_def, mul_eq_zero, mul_eq_zero]
  simp [h1, h2]

/-- **Barycentric subdivision signed proportionality**: when `|det(u, v)| = 1`, `|det(v, w)| = 1`,
and `orlikRaymondSelfInt u v w = 0`, `w = -(symplecticProd u v * symplecticProd v w) • u`. -/
theorem eq_neg_mul_smul_of_orlikRaymondSelfInt_eq_zero {u v w : ℤ × ℤ}
    (huv : (symplecticProd u v).natAbs = 1) (hvw : (symplecticProd v w).natAbs = 1)
    (h0 : orlikRaymondSelfInt u v w = 0) :
    w = -(symplecticProd u v * symplecticProd v w) • u := by
  have hrel := orlikRaymondSelfInt_linear_relation huv hvw
  rw [h0, zero_smul] at hrel
  have hvw_sq : symplecticProd v w * symplecticProd v w = 1 := by
    rcases Int.natAbs_eq_iff.mp hvw with h | h <;> simp [h]
  have hsub : symplecticProd v w • w = -(symplecticProd u v • u) := eq_neg_of_add_eq_zero_right hrel
  have hmul := congrArg (fun z : ℤ × ℤ ↦ symplecticProd v w • z) hsub
  simp only [smul_smul, hvw_sq, one_smul, smul_neg] at hmul
  exact hmul.trans (by rw [neg_smul, mul_comm])

/-- **Equal-isotropy rule**: when `|det(u, v)| = 1`, `|det(v, w)| = 1`, and
`orlikRaymondSelfInt u v w = 0`, the flanking rays `u` and `w` represent the same unoriented
isotropy slope (`u = w ∨ u = -w`). -/
theorem eq_or_eq_neg_of_orlikRaymondSelfInt_eq_zero {u v w : ℤ × ℤ}
    (huv : (symplecticProd u v).natAbs = 1) (hvw : (symplecticProd v w).natAbs = 1)
    (h0 : orlikRaymondSelfInt u v w = 0) :
    u = w ∨ u = -w := by
  have hw := eq_neg_mul_smul_of_orlikRaymondSelfInt_eq_zero huv hvw h0
  rcases Int.natAbs_eq_iff.mp huv with h1 | h1 <;>
    rcases Int.natAbs_eq_iff.mp hvw with h2 | h2
  · rw [h1, h2] at hw; right; simp [hw]
  · rw [h1, h2] at hw; left; simp [hw]
  · rw [h1, h2] at hw; left; simp [hw]
  · rw [h1, h2] at hw; right; simp [hw]

/-- **Hirzebruch surface `𝔽₂` moment-polygon example**: the cyclic edge-isotropy tuple
`[(1, -1), (0, 1), (1, -1), (2, -1)]` has unimodular adjacent pairings and Orlik–Raymond
self-intersections `-2, 0, 2, 0`, whose cyclic monodromy `pinwheelMonodromy [-2, 0, 2, 0]` is `1`.
-/
theorem orlikRaymondSelfInt_hirzebruch_two :
    (symplecticProd (1, -1) (0, 1)).natAbs = 1 ∧
    (symplecticProd (0, 1) (1, -1)).natAbs = 1 ∧
    (symplecticProd (1, -1) (2, -1)).natAbs = 1 ∧
    (symplecticProd (2, -1) (1, -1)).natAbs = 1 ∧
    orlikRaymondSelfInt (2, -1) (1, -1) (0, 1) = -2 ∧
    orlikRaymondSelfInt (1, -1) (0, 1) (1, -1) = 0 ∧
    orlikRaymondSelfInt (0, 1) (1, -1) (2, -1) = 2 ∧
    orlikRaymondSelfInt (1, -1) (2, -1) (1, -1) = 0 ∧
    pinwheelMonodromy [-2, 0, 2, 0] = 1 := by
  refine ⟨by simp [symplecticProd_def], by simp [symplecticProd_def],
    by simp [symplecticProd_def], by simp [symplecticProd_def],
    by simp [orlikRaymondSelfInt_def, symplecticProd_def],
    by simp [orlikRaymondSelfInt_def, symplecticProd_def],
    by simp [orlikRaymondSelfInt_def, symplecticProd_def],
    by simp [orlikRaymondSelfInt_def, symplecticProd_def], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pinwheelMonodromy_cons, Matrix.mul_apply, Fin.sum_univ_two]

end TauCeti
