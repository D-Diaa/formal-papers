module

public import PaperLib.AlgebraicGeometry.CalabiYau.Monodromy.Symplectic
public import PaperLib.AlgebraicGeometry.CalabiYau.Quintic.HodgeWall
public import TauCeti.Geometry.Hodge.PeriodDomain

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Canonical Limiting Hodge Filtrations and Nilpotent-Orbit Period-Domain Bridge

Canonical Green–Griffiths–Kerr (GGK) limiting Hodge filtration period matrices, gauge
normalization, twisted nilpotent-orbit pure weight-`3` Hodge structures, Hodge–Riemann
polarization positivity for `3 * |π.im| < a ^ 2 * b * y ^ 3`, the bridge to
`TauCeti.Hodge.PeriodDomain.Point` and `LinearMap.BilinForm.gradedWeilForm`, and positive/negative
Calabi–Yau witnesses.

## Main declarations

- `periodMatrix`, `normPeriodMatrix`, `normPeriodVec`, `scaledNormMonodromyExp_mul_periodMatrix`:
  unnormalized and normalized GGK limiting Hodge filtration period matrices and gauge cancellation.
- `cyLatticeToRational`, `cyLatticeToComplex`, `isBaseChange_cyLatticeToRational`,
  `isBaseChange_cyLatticeToComplex`, `nilpotentOrbitV3`, `nilpotentOrbitU2`, `nilpotentOrbitW2`,
  `nilpotentOrbitFiltration`, `nilpotentOrbitHodgeStructure`,
  `isPolarization_nilpotentOrbitHodgeStructure`, `hodgeNumber_nilpotentOrbitHodgeStructure`,
  `nilpotentOrbitPeriodPoint`: canonical lattice base changes, twisted filtration, and polarized
  period-domain point for `3 * |π.im| < a ^ 2 * b * y ^ 3`.
- `gradedWeilForm_neg_cySymplecticForm_eval`, `mirrorQuintic_isIntegralGGKTuple_and_isMUM`,
  `example_integralGGKTuple_and_periodPoint`, `not_isIntegralGGKTuple_one_one_zero_zero`,
  `not_isMUM_zero_and_not_sp_one`: graded Weil form bridge and positive/negative witnesses.
-/

@[expose] public section

open Matrix IsBaseChange
open scoped ComplexOrder

namespace AlgebraicGeometry

private theorem mem_span_triple_orbit_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b c x : M} : x ∈ Submodule.span R ({a, b, c} : Set M) ↔
      ∃ c0 c1 c2 : R, c0 • a + c1 • b + c2 • c = x := by
  rw [Submodule.mem_span_insert]
  exact ⟨fun ⟨c0, _, hy, h⟩ ↦ let ⟨c1, c2, hy'⟩ := Submodule.mem_span_pair.mp hy
      ⟨c0, c1, c2, by subst h; subst hy'; abel⟩,
    fun ⟨c0, c1, c2, h⟩ ↦
      ⟨c0, c1 • b + c2 • c, Submodule.mem_span_pair.mpr ⟨c1, c2, rfl⟩, by subst h; abel⟩⟩

/-! ### 4. Canonical LHF Period Matrices, `PeriodDomain.Point` Bridge, and Witnesses -/
section CanonicalLHF

/-- The unnormalized GGK limiting Hodge filtration period matrix. -/
def periodMatrix {R : Type*} [Field R] (a b e f π₂ π₁ π₀ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => π₂ | 1, 1 => 1
    | 2, 0 => π₁ | 2, 1 => (b / a) * π₂ + e / a | 2, 2 => 1
    | 3, 0 => π₀ | 3, 1 => (e / a) * π₂ + f / a - π₁ | 3, 2 => -π₂ | 3, 3 => 1 | _, _ => 0

/-- The normalized GGK limiting Hodge filtration period matrix (`π₂ = 0`, `π₁ = f / (2a)`). -/
def normPeriodMatrix {R : Type*} [Field R] (a e f π : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => f / (2 * a) | 2, 1 => e / a | 2, 2 => 1
    | 3, 0 => π | 3, 1 => f / (2 * a) | 3, 3 => 1 | _, _ => 0

/-- Explicit matrix-entry formula for `normPeriodMatrix a e f π`. -/
theorem normPeriodMatrix_def {R : Type*} [Field R] (a e f π : R) :
    normPeriodMatrix a e f π = Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => f / (2 * a) | 2, 1 => e / a | 2, 2 => 1
      | 3, 0 => π | 3, 1 => f / (2 * a) | 3, 3 => 1 | _, _ => 0 := rfl

/-- The normalized limiting `F^3_∞` generator `(1, 0, f / (2a), π)`. -/
def normPeriodVec {R : Type*} [Field R] (a f π : R) : Fin 4 → R :=
  fun i : Fin 4 ↦ match i.1 with | 0 => 1 | 1 => 0 | 2 => f / (2 * a) | _ => π

/-- Explicit coordinate formula for `normPeriodVec a f π`. -/
theorem normPeriodVec_def {R : Type*} [Field R] (a f π : R) :
    normPeriodVec a f π = fun i : Fin 4 ↦ match i.1 with
      | 0 => 1 | 1 => 0 | 2 => f / (2 * a) | _ => π := rfl

/-- `normPeriodVec a f π` equals the zeroth column of `normPeriodMatrix a e f π`. -/
theorem normPeriodVec_eq_col_zero {R : Type*} [Field R] (a e f π : R) :
    normPeriodVec a f π = fun i ↦ normPeriodMatrix a e f π i 0 := by ext i; fin_cases i <;> rfl

/-- The first two columns of `normPeriodMatrix a e f π` are orthogonal under
`cySymplecticForm K`. -/
theorem cySymplecticForm_normPeriodMatrix_cols {K : Type*} [Field K] (a e f π : K) :
    cySymplecticForm K (fun i ↦ normPeriodMatrix a e f π i 0)
      (fun i ↦ normPeriodMatrix a e f π i 1) = 0 := by simp [normPeriodMatrix]

/-- Left multiplication by `exp(-(π₂ / a) • N)` cancels `π₂` and transforms `periodMatrix` into
`normPeriodMatrix` under the second Hodge–Riemann relation. -/
theorem scaledNormMonodromyExp_mul_periodMatrix {K : Type*} [Field K] [CharZero K]
    {a b e f π₂ π₁ π₀ : K} (ha : a ≠ 0)
    (hHR : π₁ = b / (2 * a) * π₂ ^ 2 + e / a * π₂ + f / (2 * a)) :
    scaledNormMonodromyExp (-(π₂ / a)) a b e f * periodMatrix a b e f π₂ π₁ π₀ =
      normPeriodMatrix a e f
        (π₀ - f / a * π₂ + π₁ * π₂ - e / a * π₂ ^ 2 - b / (3 * a) * π₂ ^ 3) := by
  have h3 : (3 : Fin 4).1 = 3 := rfl
  have h12 : (algebraMap ℚ K (1 / 2)) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have h16 : (algebraMap ℚ K (1 / 6)) = 1 / 6 := by rw [map_div₀, map_one, map_ofNat]
  subst hHR; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    (simp only [scaledNormMonodromyExp_def, periodMatrix, normPeriodMatrix, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3]; try rw [h12]; try rw [h16]
     field_simp [ha]; ring)

/-- Coordinatewise inclusion `Fin 4 → ℤ` into `Fin 4 → ℚ`. -/
def cyLatticeToRational : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℚ) := (Algebra.linearMap ℤ ℚ).compLeft (Fin 4)

/-- Coordinatewise inclusion `Fin 4 → ℤ` into `Fin 4 → ℂ`. -/
def cyLatticeToComplex : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℂ) := (Algebra.linearMap ℤ ℂ).compLeft (Fin 4)

/-- Coordinate evaluation of `cyLatticeToRational`. -/
@[simp] theorem cyLatticeToRational_apply (x : Fin 4 → ℤ) (i : Fin 4) :
    cyLatticeToRational x i = (x i : ℚ) := rfl

/-- Coordinate evaluation of `cyLatticeToComplex`. -/
@[simp] theorem cyLatticeToComplex_apply (x : Fin 4 → ℤ) (i : Fin 4) :
    cyLatticeToComplex x i = (x i : ℂ) := rfl

/-- `cyLatticeToRational` is a `ℚ`-base change of `Fin 4 → ℤ`. -/
theorem isBaseChange_cyLatticeToRational : IsBaseChange ℚ cyLatticeToRational :=
  IsBaseChange.finitePow (Fin 4) (IsBaseChange.linearMap ℤ ℚ)

/-- `cyLatticeToComplex` is a `ℂ`-base change of `Fin 4 → ℤ`. -/
theorem isBaseChange_cyLatticeToComplex : IsBaseChange ℂ cyLatticeToComplex :=
  IsBaseChange.finitePow (Fin 4) (IsBaseChange.linearMap ℤ ℂ)

/-- Lattice conjugation on `Fin 4 → ℂ` for `isBaseChange_cyLatticeToComplex` is coordinatewise
complex conjugation `star`. -/
@[simp] theorem latticeConj_cyIsBaseChangeComplex (z : Fin 4 → ℂ) :
    TauCeti.Hodge.latticeConj isBaseChange_cyLatticeToComplex z = star z := by
  rw [← TauCeti.Hodge.latticeConj_unique isBaseChange_cyLatticeToComplex
    (starLinearEquiv ℂ (A := Fin 4 → ℂ)).toLinearMap]
  · rfl
  · intro x; ext i; simp

/-- Complexification of `-cySymplecticForm ℤ` along `isBaseChange_cyLatticeToComplex` equals
`-cySymplecticForm ℂ`. -/
@[simp] theorem bilinForm_neg_cySymplecticForm :
    IsBaseChange.bilinForm isBaseChange_cyLatticeToComplex (-cySymplecticForm ℤ) =
      -cySymplecticForm ℂ :=
  (IsBaseChange.bilinForm_unique isBaseChange_cyLatticeToComplex (-cySymplecticForm ℤ)
    (-cySymplecticForm ℂ) fun x y ↦ by simp).symm

/-- The twisted `F^3` generator `v₃(y) = exp(i y N) * normPeriodVec a f π`. -/
noncomputable def nilpotentOrbitV3 (a b e f : ℚ) (π : ℂ) (y : ℝ) : Fin 4 → ℂ :=
  scaledNormMonodromyExp (Complex.I * (y : ℂ)) (a : ℂ) (b : ℂ) (e : ℂ) (f : ℂ) *ᵥ
    normPeriodVec (a : ℂ) (f : ℂ) π

/-- The twisted second column `u₂(y) = exp(i y N) * (col 1 of normPeriodMatrix)`. -/
noncomputable def nilpotentOrbitU2 (a b e f : ℚ) (π : ℂ) (y : ℝ) : Fin 4 → ℂ :=
  scaledNormMonodromyExp (Complex.I * (y : ℂ)) (a : ℂ) (b : ℂ) (e : ℂ) (f : ℂ) *ᵥ
    (fun i ↦ normPeriodMatrix (a : ℂ) (e : ℂ) (f : ℂ) π i 1)

/-- The `H^{2,1}` generator `w₂(y) ∈ F^2` orthogonal to `star v₃(y)`. -/
noncomputable def nilpotentOrbitW2 (a b e f : ℚ) (π : ℂ) (y : ℝ) : Fin 4 → ℂ :=
  nilpotentOrbitU2 a b e f π y -
    (cySymplecticForm ℂ (nilpotentOrbitU2 a b e f π y) (star (nilpotentOrbitV3 a b e f π y)) /
      cySymplecticForm ℂ (nilpotentOrbitV3 a b e f π y) (star (nilpotentOrbitV3 a b e f π y))) •
      nilpotentOrbitV3 a b e f π y

private theorem cy_star_form (u v : Fin 4 → ℂ) :
    star (cySymplecticForm ℂ u v) = cySymplecticForm ℂ (star u) (star v) := by
  simp [cySymplecticForm_apply]

private theorem nilpotentOrbit_W2_pairings {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b) (π : ℂ)
    {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) :
    let v3 := nilpotentOrbitV3 a b e f π y; let w2 := nilpotentOrbitW2 a b e f π y
    let D : ℝ := 2 * π.im + (4 / 3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3
    let N : ℝ := (2 / 3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3 - 2 * π.im
    0 < D ∧ 0 < N ∧ cySymplecticForm ℂ v3 w2 = 0 ∧ cySymplecticForm ℂ w2 (star v3) = 0 ∧
    cySymplecticForm ℂ v3 (star w2) = 0 ∧ cySymplecticForm ℂ v3 (star v3) = -Complex.I * (D : ℂ) ∧
    cySymplecticForm ℂ w2 (star w2) = Complex.I * (((2 * (b : ℝ) * y * N / D : ℝ) : ℂ)) := by
  intro v3 w2 D N
  have haC : (a : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have hbR : 0 < (b : ℝ) := Rat.cast_pos.mpr hb
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hconj_pi : (starRingEnd ℂ) π = π - 2 * Complex.I * (π.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hconj_rat : ∀ q : ℚ, (starRingEnd ℂ) (q : ℂ) = (q : ℂ) := fun q ↦ by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  have habs := abs_lt.mp (show |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3 / 3 by linarith)
  have hpos_term : 0 < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3 := by positivity
  have hD : 0 < D := by dsimp [D]; linarith
  have hN : 0 < N := by dsimp [N]; linarith
  have hDne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
  have hv0 : v3 0 = 1 := by simp [v3, nilpotentOrbitV3, scaledNormMonodromyExp_def, normPeriodVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv1 : v3 1 = Complex.I * (a : ℂ) * (y : ℂ) := by simp [v3, nilpotentOrbitV3,
    scaledNormMonodromyExp_def, normPeriodVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hv2 : v3 2 = (f : ℂ) / (2 * (a : ℂ)) + Complex.I * (e : ℂ) * (y : ℂ) -
      (1 / 2 : ℂ) * (a : ℂ) * (b : ℂ) * (y : ℂ) ^ 2 := by
    simp [v3, nilpotentOrbitV3, scaledNormMonodromyExp_def, normPeriodVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]; ring_nf; simp [Complex.I_sq]; ring
  have hv3 : v3 3 = π + (1 / 2 : ℂ) * Complex.I * (f : ℂ) * (y : ℂ) +
      (1 / 6 : ℂ) * Complex.I * (a : ℂ) ^ 2 * (b : ℂ) * (y : ℂ) ^ 3 := by
    simp [v3, nilpotentOrbitV3, scaledNormMonodromyExp_def, normPeriodVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]; field_simp [haC]; ring_nf; simp [hI3]
  set u2 := nilpotentOrbitU2 a b e f π y
  have hu0 : u2 0 = 0 := by simp [u2, nilpotentOrbitU2, scaledNormMonodromyExp_def,
    normPeriodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hu1 : u2 1 = 1 := by simp [u2, nilpotentOrbitU2, scaledNormMonodromyExp_def,
    normPeriodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hu2 : u2 2 = (e : ℂ) / (a : ℂ) + Complex.I * (b : ℂ) * (y : ℂ) := by
    simp [u2, nilpotentOrbitU2, scaledNormMonodromyExp_def, normPeriodMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]; ring
  have hu3 : u2 3 = (f : ℂ) / (2 * (a : ℂ)) + (1 / 2 : ℂ) * (a : ℂ) * (b : ℂ) * (y : ℂ) ^ 2 := by
    simp [u2, nilpotentOrbitU2, scaledNormMonodromyExp_def, normPeriodMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]; field_simp [haC]; ring_nf; simp [Complex.I_sq]
  have hvu : cySymplecticForm ℂ v3 u2 = 0 := by
    rw [cySymplecticForm_apply, hv0, hv1, hv2, hv3, hu0, hu1, hu2, hu3]
    field_simp [haC]; ring_nf; simp [Complex.I_sq]
  have hvv : cySymplecticForm ℂ v3 (star v3) = -Complex.I * (D : ℂ) := by
    dsimp only [D]; rw [cySymplecticForm_apply, Pi.star_apply, Pi.star_apply, Pi.star_apply,
      Pi.star_apply, hv0, hv1, hv2, hv3]
    simp only [star_one, star_add, star_sub, star_mul, star_div₀, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_pow, map_ofNat, hconj_rat, hconj_pi]
    push_cast; field_simp [haC]; ring_nf
  have huv : cySymplecticForm ℂ u2 (star v3) = ((-2 * (a : ℝ) * (b : ℝ) * y ^ 2 : ℝ) : ℂ) := by
    rw [cySymplecticForm_apply, Pi.star_apply, Pi.star_apply, Pi.star_apply, Pi.star_apply,
      hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]
    simp only [star_one, star_add, star_sub, star_mul, star_div₀, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_pow, map_ofNat, hconj_rat]
    push_cast; field_simp [haC]; ring_nf; simp [Complex.I_sq]; ring
  have huu : cySymplecticForm ℂ u2 (star u2) = -Complex.I * (((2 * (b : ℝ) * y : ℝ) : ℂ)) := by
    rw [cySymplecticForm_apply, Pi.star_apply, Pi.star_apply, Pi.star_apply, Pi.star_apply,
      hu0, hu1, hu2, hu3]
    simp only [star_zero, star_one, star_add, star_mul, star_div₀, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_pow, map_ofNat, hconj_rat]; push_cast; ring
  have hvv_ne : cySymplecticForm ℂ v3 (star v3) ≠ 0 := by
    rw [hvv]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hDne
  have hvw : cySymplecticForm ℂ v3 w2 = 0 := by
    dsimp [w2, nilpotentOrbitW2]
    rw [map_sub, map_smul, hvu, isAlt_cySymplecticForm ℂ v3, smul_zero, sub_zero]
  have hwv : cySymplecticForm ℂ w2 (star v3) = 0 := by
    dsimp [w2, nilpotentOrbitW2]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hvv_ne, sub_self]
  have hvw_star : cySymplecticForm ℂ v3 (star w2) = 0 := by
    rw [cySymplecticForm_skew, ← star_star v3, ← cy_star_form, hwv, star_zero, neg_zero]
  have hvu_star : cySymplecticForm ℂ v3 (star u2) = ((2 * (a : ℝ) * (b : ℝ) * y ^ 2 : ℝ) : ℂ) := by
    rw [cySymplecticForm_skew, ← star_star v3, ← cy_star_form, huv]; simp
  have hww : cySymplecticForm ℂ w2 (star w2) =
      Complex.I * (((2 * (b : ℝ) * y * N / D : ℝ) : ℂ)) := by
    have hsw : star w2 = star u2 - star (cySymplecticForm ℂ u2 (star v3) /
        cySymplecticForm ℂ v3 (star v3)) • star v3 := by
      dsimp only [w2, nilpotentOrbitW2]; rw [star_sub, star_smul]
    have hDN : (N : ℂ) = (2 : ℂ) * (a : ℂ) ^ 2 * (b : ℂ) * (y : ℂ) ^ 3 - (D : ℂ) := by
      dsimp [D, N]; push_cast; ring
    rw [hsw, map_sub, map_smul, hwv, smul_zero, sub_zero]; dsimp only [w2, nilpotentOrbitW2]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, huu, hvu_star,
      huv, hvv]; push_cast; rw [hDN]; field_simp [Complex.I_ne_zero, hDne]
    ring_nf; simp only [Complex.I_sq]; ring
  exact ⟨hD, hN, hvw, hwv, hvw_star, hvv, hww⟩

private theorem nilpotentOrbit_basis_props {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b) (π : ℂ)
    {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) :
    let v3 := nilpotentOrbitV3 a b e f π y; let w2 := nilpotentOrbitW2 a b e f π y
    (∀ c0 c1 c2 c3 : ℂ, c0 • v3 + c1 • w2 + c2 • star w2 + c3 • star v3 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∧
    (∀ x : Fin 4 → ℂ, ∃ c0 c1 c2 c3 : ℂ,
      x = c0 • v3 + c1 • w2 + c2 • star w2 + c3 • star v3) := by
  intro v3 w2
  obtain ⟨hD, hN, hvw, hwv, hvw_star, hvv, hww⟩ :=
    nilpotentOrbit_W2_pairings (e := e) (f := f) ha hb π hy hbound
  change cySymplecticForm ℂ v3 w2 = 0 at hvw
  change cySymplecticForm ℂ w2 (star v3) = 0 at hwv
  change cySymplecticForm ℂ v3 (star w2) = 0 at hvw_star
  have hbR : 0 < (b : ℝ) := Rat.cast_pos.mpr hb
  have h03 : cySymplecticForm ℂ v3 (star v3) ≠ 0 := by
    rw [hvv]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hD))
  have h12 : cySymplecticForm ℂ w2 (star w2) ≠ 0 := by
    rw [hww]; exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity)))
  have h23 : cySymplecticForm ℂ (star w2) (star v3) = 0 := by
    rw [← cy_star_form, cySymplecticForm_skew, hvw, neg_zero, star_zero]
  let basis4 : Fin 4 → (Fin 4 → ℂ) := ![v3, w2, star w2, star v3]
  have hlin : LinearIndependent ℂ basis4 := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hpair : ∀ z, g 0 * cySymplecticForm ℂ v3 z + g 1 * cySymplecticForm ℂ w2 z +
        g 2 * cySymplecticForm ℂ (star w2) z + g 3 * cySymplecticForm ℂ (star v3) z = 0 := fun z ↦
      by simpa [Fin.sum_univ_four, basis4, add_assoc] using
        congrArg (fun u ↦ cySymplecticForm ℂ u z) hg
    have h0 : g 0 = 0 := (mul_eq_zero.mp <| by
      simpa only [hwv, h23, isAlt_cySymplecticForm ℂ (star v3), mul_zero, add_zero] using
        hpair (star v3)).resolve_right h03
    have h3 : g 3 = 0 := (mul_eq_zero.mp <| by
      simpa only [isAlt_cySymplecticForm ℂ v3, cySymplecticForm_skew v3 w2, hvw,
        cySymplecticForm_skew v3 (star w2), hvw_star, neg_zero, mul_zero, zero_add] using
        hpair v3).resolve_right (by rw [cySymplecticForm_skew]; exact neg_ne_zero.mpr h03)
    have h1 : g 1 = 0 := (mul_eq_zero.mp <| by
      simpa only [hvw_star, isAlt_cySymplecticForm ℂ (star w2),
        cySymplecticForm_skew (star w2) (star v3), h23, neg_zero, mul_zero, zero_add,
        add_zero] using hpair (star w2)).resolve_right h12
    have h2 : g 2 = 0 := (mul_eq_zero.mp <| by
      simpa only [hvw, isAlt_cySymplecticForm ℂ w2, cySymplecticForm_skew w2 (star v3), hwv,
        neg_zero, mul_zero, zero_add, add_zero] using hpair w2).resolve_right
      (by rw [cySymplecticForm_skew]; exact neg_ne_zero.mpr h12)
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℂ (Set.range basis4) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by simp)
  refine ⟨fun c0 c1 c2 c3 hc ↦ ?_, fun x ↦ ?_⟩
  · have hall := Fintype.linearIndependent_iff.mp hlin ![c0, c1, c2, c3]
      (by simpa [Fin.sum_univ_four, basis4, add_assoc] using hc)
    exact ⟨hall 0, hall 1, hall 2, hall 3⟩
  · obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan ▸ Submodule.mem_top (x := x))
    exact ⟨c 0, c 1, c 2, c 3, by simpa [Fin.sum_univ_four, basis4, add_assoc] using hc.symm⟩

/-- The nilpotent-orbit Hodge filtration `F^p(exp(i y N) • F_∞)` on `Fin 4 → ℂ`. -/
noncomputable def nilpotentOrbitFiltration (a b e f : ℚ) (π : ℂ) (y : ℝ) (p : ℤ) :
    Submodule ℂ (Fin 4 → ℂ) :=
  if p ≤ 0 then ⊤
  else if p = 1 then Submodule.span ℂ {nilpotentOrbitV3 a b e f π y, nilpotentOrbitW2 a b e f π y,
      star (nilpotentOrbitW2 a b e f π y)}
  else if p = 2 then Submodule.span ℂ {nilpotentOrbitV3 a b e f π y, nilpotentOrbitW2 a b e f π y}
  else if p = 3 then Submodule.span ℂ {nilpotentOrbitV3 a b e f π y}
  else ⊥

/-- `nilpotentOrbitFiltration` equals `⊤` for `p ≤ 0`. -/
@[simp] theorem nilpotentOrbitFiltration_of_le_zero {a b e f : ℚ} {π : ℂ} {y : ℝ} {p : ℤ}
    (hp : p ≤ 0) : nilpotentOrbitFiltration a b e f π y p = ⊤ := by
  simp [nilpotentOrbitFiltration, hp]

/-- `nilpotentOrbitFiltration` equals `⊥` for `4 ≤ p`. -/
@[simp] theorem nilpotentOrbitFiltration_of_four_le {a b e f : ℚ} {π : ℂ} {y : ℝ} {p : ℤ}
    (hp : 4 ≤ p) : nilpotentOrbitFiltration a b e f π y p = ⊥ := by
  simp [nilpotentOrbitFiltration, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega,
    show p ≠ 2 by omega, show p ≠ 3 by omega]

private theorem map_conj_span_eq {S : Set (Fin 4 → ℂ)} :
    (Submodule.span ℂ S).map
        (TauCeti.Hodge.latticeConjugation isBaseChange_cyLatticeToComplex).toEquiv.toLinearMap =
      Submodule.span ℂ (star '' S) := by
  rw [TauCeti.Hodge.latticeConjugation_toLinearMap]
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr fun x hx ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap, latticeConj_cyIsBaseChangeComplex]
      exact Submodule.subset_span ⟨x, hx, rfl⟩))
    (Submodule.span_le.mpr fun _ ⟨x, hx, hx'⟩ ↦
      hx' ▸ ⟨x, Submodule.subset_span hx, latticeConj_cyIsBaseChangeComplex x⟩)

/-- The pure weight-`3` `TauCeti.Hodge.HodgeStructure` of `exp(i y N) • F_∞` whenever `a ≠ 0`,
`0 < b`, `0 < y`, and `3 * |π.im| < a ^ 2 * b * y ^ 3`. -/
noncomputable def nilpotentOrbitHodgeStructure {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b) (π : ℂ)
    {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) :
    TauCeti.Hodge.HodgeStructure isBaseChange_cyLatticeToComplex 3 where
  F := nilpotentOrbitFiltration a b e f π y
  F_antitone := fun p q hpq ↦ by
    dsimp only [nilpotentOrbitFiltration]; split_ifs <;> try exact le_top
    all_goals first | exact bot_le | exact le_rfl | omega |
      (apply Submodule.span_mono; intro z hz; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz ⊢; rcases hz with rfl | rfl <;> simp)
  F_top := ⟨0, nilpotentOrbitFiltration_of_le_zero le_rfl⟩
  opposed p := by
    set v3 := nilpotentOrbitV3 a b e f π y; set w2 := nilpotentOrbitW2 a b e f π y
    obtain ⟨huniq, hdecomp⟩ := nilpotentOrbit_basis_props (e := e) (f := f) ha hb π hy hbound
    have mkCompl : ∀ (p1 p2 : Submodule ℂ (Fin 4 → ℂ)),
        (∀ x ∈ p1, x ∈ p2 → x = 0) → (∀ x, ∃ a ∈ p1, ∃ b ∈ p2, a + b = x) → IsCompl p1 p2 :=
      fun p1 p2 hd hc ↦ ⟨Submodule.disjoint_def.mpr hd, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦
        let ⟨a, ha1, b, hb2, hab⟩ := hc x; hab ▸ Submodule.add_mem_sup ha1 hb2)⟩
    by_cases hp0 : p ≤ 0
    · rw [nilpotentOrbitFiltration_of_le_zero hp0, nilpotentOrbitFiltration_of_four_le (by omega),
        Submodule.map_bot]; exact isCompl_top_bot
    by_cases hp4 : 4 ≤ p
    · rw [nilpotentOrbitFiltration_of_four_le hp4, nilpotentOrbitFiltration_of_le_zero (by omega),
        Submodule.map_top, LinearEquiv.range]; exact isCompl_bot_top
    rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl
    · rw [show nilpotentOrbitFiltration a b e f π y 1 = Submodule.span ℂ {v3, w2, star w2} by
            simp [nilpotentOrbitFiltration, v3, w2],
          show nilpotentOrbitFiltration a b e f π y (3 + 1 - 1) = Submodule.span ℂ {v3} by
            simp [nilpotentOrbitFiltration, v3],
          map_conj_span_eq, Set.image_singleton]
      exact mkCompl _ _ (fun x hx1 hx2 ↦ by
          obtain ⟨c0, c1, c2, rfl⟩ := mem_span_triple_orbit_iff.mp hx1
          obtain ⟨c3, hc3⟩ := Submodule.mem_span_singleton.mp hx2
          have h0 := huniq c0 c1 c2 (-c3) (by rw [neg_smul]; linear_combination -hc3)
          simp [h0.1, h0.2.1, h0.2.2.1])
        (fun x ↦ let ⟨c0, c1, c2, c3, hx⟩ := hdecomp x
          ⟨c0 • v3 + c1 • w2 + c2 • star w2, mem_span_triple_orbit_iff.mpr ⟨c0, c1, c2, rfl⟩,
            c3 • star v3, Submodule.mem_span_singleton.mpr ⟨c3, rfl⟩, hx.symm⟩)
    · simp only [nilpotentOrbitFiltration, show ¬ (2 : ℤ) ≤ 0 by omega, show (2 : ℤ) ≠ 1 by omega,
        show (3 + 1 - 2 : ℤ) = 2 by omega, ↓reduceIte, map_conj_span_eq, Set.image_pair]
      exact mkCompl _ _ (fun x hx1 hx2 ↦ by
          obtain ⟨c0, c1, rfl⟩ := Submodule.mem_span_pair.mp hx1
          obtain ⟨c3, c2, hc⟩ := Submodule.mem_span_pair.mp hx2
          have h0 := huniq c0 c1 (-c2) (-c3) (by rw [neg_smul, neg_smul]; linear_combination -hc)
          simp [h0.1, h0.2.1])
        (fun x ↦ let ⟨c0, c1, c2, c3, hx⟩ := hdecomp x
          ⟨c0 • v3 + c1 • w2, Submodule.mem_span_pair.mpr ⟨c0, c1, rfl⟩,
            c3 • star v3 + c2 • star w2, Submodule.mem_span_pair.mpr ⟨c3, c2, rfl⟩,
            by rw [hx]; abel⟩)
    · simp only [nilpotentOrbitFiltration, show ¬ (3 : ℤ) ≤ 0 by omega, show (3 : ℤ) ≠ 1 by omega,
        show (3 : ℤ) ≠ 2 by omega, show (3 + 1 - 3 : ℤ) = 1 by omega, show ¬ (1 : ℤ) ≤ 0 by omega,
        ↓reduceIte, map_conj_span_eq, Set.image_insert_eq, Set.image_singleton, star_star]
      exact mkCompl _ _ (fun x hx1 hx2 ↦ by
          obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.mp hx1
          obtain ⟨c3, c2, c1, hc⟩ := mem_span_triple_orbit_iff.mp hx2
          have h0 := huniq c0 (-c1) (-c2) (-c3)
            (by rw [neg_smul, neg_smul, neg_smul]; linear_combination -hc)
          simp [h0.1])
        (fun x ↦ let ⟨c0, c1, c2, c3, hx⟩ := hdecomp x
          ⟨c0 • v3, Submodule.mem_span_singleton.mpr ⟨c0, rfl⟩,
            c3 • star v3 + c2 • star w2 + c1 • w2,
            mem_span_triple_orbit_iff.mpr ⟨c3, c2, c1, rfl⟩, by rw [hx]; abel⟩)

/-- Explicit Hodge components `H^{p, 3 - p}` of `nilpotentOrbitHodgeStructure`. -/
theorem nilpotentOrbitHodgeStructure_piece {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b) (π : ℂ)
    {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) :
    let hs := nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound
    hs.piece 3 = Submodule.span ℂ {nilpotentOrbitV3 a b e f π y} ∧
    hs.piece 2 = Submodule.span ℂ {nilpotentOrbitW2 a b e f π y} ∧
    hs.piece 1 = Submodule.span ℂ {star (nilpotentOrbitW2 a b e f π y)} ∧
    hs.piece 0 = Submodule.span ℂ {star (nilpotentOrbitV3 a b e f π y)} ∧
    ∀ p : ℤ, p ∉ Set.Icc (0 : ℤ) 3 → hs.piece p = ⊥ := by
  intro hs; set v3 := nilpotentOrbitV3 a b e f π y; set w2 := nilpotentOrbitW2 a b e f π y
  obtain ⟨huniq, _⟩ := nilpotentOrbit_basis_props (e := e) (f := f) ha hb π hy hbound
  have hp3 : hs.piece 3 = Submodule.span ℂ {v3} := by
    rw [TauCeti.Hodge.HodgeStructureOn.piece_def, TauCeti.Hodge.HodgeStructureOn.conjF_def]
    change nilpotentOrbitFiltration a b e f π y 3 ⊓
      (nilpotentOrbitFiltration a b e f π y 0).map _ = _
    rw [nilpotentOrbitFiltration_of_le_zero le_rfl, Submodule.map_top, LinearEquiv.range,
      inf_top_eq]; simp [nilpotentOrbitFiltration, v3]
  have hp2 : hs.piece 2 = Submodule.span ℂ {w2} := by
    rw [TauCeti.Hodge.HodgeStructureOn.piece_def, TauCeti.Hodge.HodgeStructureOn.conjF_def]
    change nilpotentOrbitFiltration a b e f π y 2 ⊓
      (nilpotentOrbitFiltration a b e f π y 1).map _ = _
    simp only [nilpotentOrbitFiltration, show ¬ (2 : ℤ) ≤ 0 by omega, show (2 : ℤ) ≠ 1 by omega,
      show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, map_conj_span_eq, Set.image_insert_eq,
      Set.image_singleton, star_star]
    refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Submodule.subset_span (by simp [w2]), Submodule.subset_span (by simp [w2])⟩)
    rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩
    obtain ⟨c0, c1, rfl⟩ := Submodule.mem_span_pair.mp hx1
    obtain ⟨c3, c2, d1, hc⟩ := mem_span_triple_orbit_iff.mp hx2
    have h0 := huniq c0 (c1 - d1) (-c2) (-c3)
      (by rw [sub_smul, neg_smul, neg_smul]; linear_combination -hc)
    rw [h0.1, zero_smul, zero_add]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine ⟨hp3, hp2, ?_, ?_, fun p hp ↦ ?_⟩
  · have hsym := hs.conj_piece 2; rw [show (3 : ℤ) - 2 = 1 by norm_num] at hsym
    rw [← hsym, hp2, map_conj_span_eq, Set.image_singleton]
  · have hsym := hs.conj_piece 3; rw [show (3 : ℤ) - 3 = 0 by norm_num] at hsym
    rw [← hsym, hp3, map_conj_span_eq, Set.image_singleton]
  · rw [TauCeti.Hodge.HodgeStructureOn.piece_def, TauCeti.Hodge.HodgeStructureOn.conjF_def]
    rw [Set.mem_Icc] at hp
    by_cases hgt : 3 < p
    · change nilpotentOrbitFiltration a b e f π y p ⊓ _ = ⊥
      rw [nilpotentOrbitFiltration_of_four_le (by omega), bot_inf_eq]
    · change _ ⊓ (nilpotentOrbitFiltration a b e f π y (3 - p)).map _ = ⊥
      rw [nilpotentOrbitFiltration_of_four_le (by omega), Submodule.map_bot, inf_bot_eq]

private theorem hodge_positivity_of_imag_pairing {u : Fin 4 → ℂ} {s : ℝ} {ε : ℂ} {c : ℂ}
    (hc : c ≠ 0) (hs : 0 < s) (hε : ε * ε = -1)
    (hpair : cySymplecticForm ℂ u (star u) = ε * (s : ℂ)) :
    0 < ε * (-cySymplecticForm ℂ (c • u) (star (c • u))) := by
  have hval : ε * (-cySymplecticForm ℂ (c • u) (star (c • u))) =
      ((Complex.normSq c * s : ℝ) : ℂ) := by
    rw [star_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hpair,
      Complex.ofReal_mul]
    calc ε * -(star c * (c * (ε * (s : ℂ)))) = -(ε * ε) * (c * star c) * (s : ℂ) := by ring
      _ = (Complex.normSq c : ℂ) * (s : ℂ) := by rw [hε, Complex.star_def, Complex.mul_conj]; ring
  rw [hval, Complex.zero_lt_real]; exact mul_pos (Complex.normSq_pos.mpr hc) hs

/-- `-cySymplecticForm ℤ` polarizes `nilpotentOrbitHodgeStructure` whenever `a ≠ 0`, `0 < b`,
`0 < y`, and `3 * |π.im| < a ^ 2 * b * y ^ 3`. -/
theorem isPolarization_nilpotentOrbitHodgeStructure {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b)
    (π : ℂ) {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) :
    TauCeti.Hodge.IsPolarization isBaseChange_cyLatticeToComplex
      (nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound)
      (-cySymplecticForm ℤ) := by
  obtain ⟨hD, hN, hvw, _, hvw_star, hvv, hww⟩ :=
    nilpotentOrbit_W2_pairings (e := e) (f := f) ha hb π hy hbound
  obtain ⟨hp3, hp2, hp1, hp0, hpout⟩ :=
    nilpotentOrbitHodgeStructure_piece (e := e) (f := f) ha hb π hy hbound
  set hs := nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound
  set v3 := nilpotentOrbitV3 a b e f π y; set w2 := nilpotentOrbitW2 a b e f π y
  change cySymplecticForm ℂ v3 w2 = 0 at hvw
  change cySymplecticForm ℂ v3 (star w2) = 0 at hvw_star
  have hbR : 0 < (b : ℝ) := Rat.cast_pos.mpr hb
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
  have hnegI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, hI2]
  have hwpos : 0 < 2 * (b : ℝ) * y *
      ((2 / 3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3 - 2 * π.im) /
      (2 * π.im + (4 / 3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) := by positivity
  refine ⟨fun u v ↦ by
      rw [show (Int.negOnePow 3 : ℤ) = -1 by decide]; simp [cySymplecticForm_skew u v],
    ⟨fun u hu ↦ (nondegenerate_cySymplecticForm ℤ).1 u fun v ↦ neg_eq_zero.mp (hu v),
      fun u hu ↦ (nondegenerate_cySymplecticForm ℤ).2 u fun v ↦ neg_eq_zero.mp (hu v)⟩, ?_, ?_⟩
  · intro p u hu v hv
    rw [bilinForm_neg_cySymplecticForm, LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero]
    by_cases hp0' : p ≤ 0
    · rw [show hs.F (3 + 1 - p) = ⊥ from nilpotentOrbitFiltration_of_four_le (by omega),
        Submodule.mem_bot] at hv; simp [hv]
    by_cases hp4' : 4 ≤ p
    · rw [show hs.F p = ⊥ from nilpotentOrbitFiltration_of_four_le hp4', Submodule.mem_bot] at hu
      simp [hu]
    have hwv3 : cySymplecticForm ℂ w2 v3 = 0 := by rw [cySymplecticForm_skew, hvw, neg_zero]
    have hswv3 : cySymplecticForm ℂ (star w2) v3 = 0 := by
      rw [cySymplecticForm_skew, hvw_star, neg_zero]
    rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl
    · obtain ⟨c0, c1, c2, rfl⟩ := mem_span_triple_orbit_iff.mp
        (show u ∈ Submodule.span ℂ {v3, w2, star w2} by
          simpa [hs, nilpotentOrbitHodgeStructure, nilpotentOrbitFiltration, v3, w2] using hu)
      obtain ⟨d0, rfl⟩ := Submodule.mem_span_singleton.mp (show v ∈ Submodule.span ℂ {v3} by
        simpa [hs, nilpotentOrbitHodgeStructure, nilpotentOrbitFiltration, v3] using hv)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        isAlt_cySymplecticForm ℂ v3, hwv3, hswv3, mul_zero, add_zero]
    · obtain ⟨c0, c1, rfl⟩ := Submodule.mem_span_pair.mp (show u ∈ Submodule.span ℂ {v3, w2} by
        simpa [hs, nilpotentOrbitHodgeStructure, nilpotentOrbitFiltration, v3, w2] using hu)
      obtain ⟨d0, d1, rfl⟩ := Submodule.mem_span_pair.mp (show v ∈ Submodule.span ℂ {v3, w2} by
        simpa [hs, nilpotentOrbitHodgeStructure, nilpotentOrbitFiltration, v3, w2] using hv)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        isAlt_cySymplecticForm ℂ v3, isAlt_cySymplecticForm ℂ w2, hvw, hwv3, mul_zero, add_zero]
    · obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.mp (show u ∈ Submodule.span ℂ {v3} by
        simpa [hs, nilpotentOrbitHodgeStructure, nilpotentOrbitFiltration, v3] using hu)
      obtain ⟨d0, d1, d2, rfl⟩ := mem_span_triple_orbit_iff.mp
        (show v ∈ Submodule.span ℂ {v3, w2, star w2} by
          simpa [hs, nilpotentOrbitHodgeStructure, nilpotentOrbitFiltration, v3, w2] using hv)
      simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
        isAlt_cySymplecticForm ℂ v3, hvw, hvw_star, mul_zero, add_zero]
  · intro p x hx hxne
    rw [bilinForm_neg_cySymplecticForm, latticeConj_cyIsBaseChangeComplex,
      LinearMap.neg_apply, LinearMap.neg_apply]
    by_cases hp_mem : p ∈ Set.Icc (0 : ℤ) 3
    · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by rw [Set.mem_Icc] at hp_mem; omega) with
        rfl | rfl | rfl | rfl
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hp0 ▸ hx)
        rw [show Complex.I ^ (2 * (0 : ℤ) - 3) = Complex.I by
          rw [show (2 * (0 : ℤ) - 3 : ℤ) = -3 by norm_num, zpow_neg, zpow_ofNat,
            show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
            inv_neg, Complex.inv_I, neg_neg]]
        exact hodge_positivity_of_imag_pairing (fun h ↦ hxne (by simp [h])) hD hI2
          (by rw [star_star, cySymplecticForm_skew, hvv]; ring)
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hp1 ▸ hx)
        rw [show Complex.I ^ (2 * (1 : ℤ) - 3) = -Complex.I by
          rw [show (2 * (1 : ℤ) - 3 : ℤ) = -1 by norm_num, zpow_neg_one, Complex.inv_I]]
        exact hodge_positivity_of_imag_pairing (fun h ↦ hxne (by simp [h])) hwpos hnegI2
          (by rw [star_star, cySymplecticForm_skew, hww]; ring)
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hp2 ▸ hx)
        rw [show Complex.I ^ (2 * (2 : ℤ) - 3) = Complex.I by
          rw [show (2 * (2 : ℤ) - 3 : ℤ) = 1 by norm_num, zpow_one]]
        exact hodge_positivity_of_imag_pairing (fun h ↦ hxne (by simp [h])) hwpos hI2 hww
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hp3 ▸ hx)
        rw [show Complex.I ^ (2 * (3 : ℤ) - 3) = -Complex.I by
          rw [show (2 * (3 : ℤ) - 3 : ℤ) = 3 by norm_num, zpow_ofNat, pow_succ, Complex.I_sq]
          ring]
        exact hodge_positivity_of_imag_pairing (fun h ↦ hxne (by simp [h])) hD hnegI2 hvv
    · rw [hpout p hp_mem, Submodule.mem_bot] at hx; exact absurd hx hxne

/-- The Hodge numbers of `nilpotentOrbitHodgeStructure` match `calabiYauWeightThreeNumbers 1`. -/
theorem hodgeNumber_nilpotentOrbitHodgeStructure {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b) (π : ℂ)
    {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) (p : ℤ) :
    (nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound).hodgeNumber p =
      calabiYauWeightThreeNumbers 1 p := by
  obtain ⟨hp3, hp2, hp1, hp0, hpout⟩ :=
    nilpotentOrbitHodgeStructure_piece (e := e) (f := f) ha hb π hy hbound
  obtain ⟨hD, hN, _, _, _, hvv, hww⟩ :=
    nilpotentOrbit_W2_pairings (e := e) (f := f) ha hb π hy hbound
  have hbR : 0 < (b : ℝ) := Rat.cast_pos.mpr hb
  have hv3_ne : nilpotentOrbitV3 a b e f π y ≠ 0 := fun h0 ↦
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (ne_of_gt hD))
      (by rw [← hvv, h0, map_zero, LinearMap.zero_apply])
  have hw2_ne : nilpotentOrbitW2 a b e f π y ≠ 0 := fun h0 ↦ by
    have hwpos : 0 < 2 * (b : ℝ) * y *
        ((2 / 3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3 - 2 * π.im) /
        (2 * π.im + (4 / 3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) := by positivity
    have hzero : cySymplecticForm ℂ (nilpotentOrbitW2 a b e f π y)
        (star (nilpotentOrbitW2 a b e f π y)) = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
    rw [hww] at hzero
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hwpos)) hzero
  rw [TauCeti.Hodge.HodgeStructureOn.hodgeNumber_def]
  by_cases hp_mem : p ∈ Set.Icc (0 : ℤ) 3
  · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by rw [Set.mem_Icc] at hp_mem; omega) with
      rfl | rfl | rfl | rfl
    · rw [hp0, finrank_span_singleton (star_ne_zero.mpr hv3_ne)]; simp
    · rw [hp1, finrank_span_singleton (star_ne_zero.mpr hw2_ne)]; simp
    · rw [hp2, finrank_span_singleton hw2_ne]; simp
    · rw [hp3, finrank_span_singleton hv3_ne]; simp
  · rw [hpout p hp_mem, finrank_bot, calabiYauWeightThreeNumbers_def]
    rw [Set.mem_Icc] at hp_mem; split_ifs <;> omega

/-- **Nilpotent-orbit point in `TauCeti.Hodge.PeriodDomain.Point`** for `exp(i y N) • F_∞` with
polarizing form `-cySymplecticForm ℤ` and Hodge type `calabiYauWeightThreeHodgeType 1`. -/
noncomputable def nilpotentOrbitPeriodPoint {a b e f : ℚ} (ha : a ≠ 0) (hb : 0 < b) (π : ℂ)
    {y : ℝ} (hy : 0 < y) (hbound : 3 * |π.im| < (a : ℝ) ^ 2 * (b : ℝ) * y ^ 3) :
    TauCeti.Hodge.PeriodDomain.Point isBaseChange_cyLatticeToComplex 3 (-cySymplecticForm ℤ)
      (calabiYauWeightThreeHodgeType 1) where
  hs := nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound
  htype_weight := rfl
  pol := isPolarization_nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound
  hodge_numbers := hodgeNumber_nilpotentOrbitHodgeStructure (e := e) (f := f) ha hb π hy hbound

/-- Bridge to `LinearMap.BilinForm.gradedWeilForm` in `PolarizationsLimitingMixed`. -/
theorem gradedWeilForm_neg_cySymplecticForm_eval {a b e f : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let N := Matrix.toLin' (normMonodromyLog a b e f); let W := cyWeightFiltration ℚ
    let hN_W : ∀ k : ℤ, (W k).map N ≤ W (k - 2) :=
      (isMonodromyWeightFiltration_normMonodromyLog (e := e) (f := f) ha hb).map_le
    let hOrth : (-cySymplecticForm ℚ).IsWeightOrthogonal W 3 :=
      LinearMap.BilinForm.isWeightOrthogonal_iff.mpr fun k l hkl u hu v hv ↦ by
        simp [(LinearMap.BilinForm.isWeightOrthogonal_iff.mp
          (isWeightOrthogonal_cySymplecticForm ℚ)) k l hkl u hu v hv]
    let e3 : W (3 + (3 : ℕ)) := ⟨cyBasisVec ℚ 3, by simp [W]⟩
    let e2 : W (3 + (1 : ℕ)) := ⟨cyBasisVec ℚ 2, (mem_cyWeightFiltration_iff _ _).mpr (by simp)⟩
    (-cySymplecticForm ℚ).gradedWeilForm N W hN_W hOrth 3
        (Submodule.Quotient.mk e3) (Submodule.Quotient.mk e3) = a ^ 2 * b ∧
      (-1 : ℚ) ^ 1 * (-cySymplecticForm ℚ).gradedWeilForm N W hN_W hOrth 1
        (Submodule.Quotient.mk e2) (Submodule.Quotient.mk e2) = b := by
  intro N W hN_W hOrth e3 e2; refine ⟨?_, ?_⟩
  · rw [LinearMap.BilinForm.gradedWeilForm_mk_mk]
    change -cySymplecticForm ℚ (cyBasisVec ℚ 3)
      (((Matrix.toLin' (normMonodromyLog a b e f)) ^ 3) (cyBasisVec ℚ 3)) = a ^ 2 * b
    rw [← Matrix.toLin'_pow, normMonodromyLog_cube]; simp [Matrix.mulVec, dotProduct]
  · rw [LinearMap.BilinForm.gradedWeilForm_mk_mk]
    change (-1 : ℚ) ^ 1 * (-cySymplecticForm ℚ (cyBasisVec ℚ 2)
      (((Matrix.toLin' (normMonodromyLog a b e f)) ^ 1) (cyBasisVec ℚ 2))) = b
    rw [pow_one, pow_one]; simp [Matrix.mulVec, dotProduct, normMonodromyLog_def]

/-- Mirror quintic witness: `(-1, 5, 11/2, -25/6)` is integral and maximally unipotent. -/
theorem mirrorQuintic_isIntegralGGKTuple_and_isMUM :
    IsIntegralGGKTuple (-1) 5 (11 / 2) (-25 / 6) ∧
      IsMUM (normMonodromyLog (-1 : ℚ) 5 (11 / 2) (-25 / 6)) :=
  ⟨⟨⟨-1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨-5, by norm_num⟩⟩,
    (isMUM_normMonodromyLog_iff _ _ _ _).mpr (by norm_num)⟩

/-- Positive integral MUM witness `(1, 6, 3, -1)` and active `PeriodDomain.Point` witness. -/
theorem example_integralGGKTuple_and_periodPoint :
    IsIntegralGGKTuple 1 6 3 (-1) ∧ IsMUM (normMonodromyLog (1 : ℚ) 6 3 (-1)) ∧
      Nonempty (TauCeti.Hodge.PeriodDomain.Point isBaseChange_cyLatticeToComplex 3
        (-cySymplecticForm ℤ) (calabiYauWeightThreeHodgeType 1)) :=
  ⟨⟨⟨1, by norm_num⟩, ⟨6, by norm_num⟩, ⟨6, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-2, by norm_num⟩⟩,
    (isMUM_normMonodromyLog_iff _ _ _ _).mpr (by norm_num),
    ⟨nilpotentOrbitPeriodPoint (a := 1) (b := 6) (e := 3) (f := -1)
      (by norm_num) (by norm_num) 0 (y := 1) (by norm_num) (by norm_num)⟩⟩

/-- Negative witness: `(1, 1, 0, 0)` fails `IsIntegralGGKTuple` (`1/2 ∉ ℤ`). -/
theorem not_isIntegralGGKTuple_one_one_zero_zero : ¬ IsIntegralGGKTuple 1 1 0 0 := by
  rintro ⟨-, -, ⟨m, hm⟩, -, -⟩
  have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 * m : ℚ) = 1 by linarith)
  omega

/-- Negative witness: `0` is not `IsMUM` and `1` is not in `sp(4, ℚ)`. -/
theorem not_isMUM_zero_and_not_sp_one :
    ¬ IsMUM (0 : Matrix (Fin 4) (Fin 4) ℚ) ∧
      ¬ IsInSymplecticLieAlgebra ℚ (1 : Matrix (Fin 4) (Fin 4) ℚ) :=
  ⟨fun h ↦ h.2.1 (by norm_num), fun h ↦ by
    rw [isInSymplecticLieAlgebra_iff] at h
    have h03 := congrFun (congrFun h 0) 3; simp [cySymplecticMatrix_def] at h03⟩

end CanonicalLHF
end AlgebraicGeometry
