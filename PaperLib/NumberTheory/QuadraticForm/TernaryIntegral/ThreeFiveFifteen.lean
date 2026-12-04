/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QuadraticForm.TernaryIntegral.Basic

import PaperLib.NumberTheory.QuadraticForm.TernaryIntegral.GenusLocalGlobal
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Reduction
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Determinant-225 Two-Class Genus of `3x² + 5y² + 15z²`

This module classifies the genus of the diagonal integral ternary quadratic form
`diagThreeFiveFifteenForm` (`3x² + 5y² + 15z²`, whose halved Gram matrix has determinant `225`,
giving ternary form discriminant `900` and even-lattice determinant `1800`), showing that it has
class number `2` represented by `diagThreeFiveFifteenForm` and `genusMateForm`
(`2x² + 8y² + 15z² - 2xy`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Invariants, genus equivalence, and non-equivalence**:
   `diagThreeFiveFifteenForm` and `genusMateForm` are primitive positive definite forms of
   discriminant `900`, divisor `60`, and level `60` that lie in the same genus
   (`diagThreeFiveFifteenForm_sameGenus_genusMateForm`) yet are inequivalent over `ℤ`
   (`not_diagThreeFiveFifteenForm_equiv_genusMateForm`).
2. **Exhaustiveness via Minkowski reduction**:
   Using `SameGenus.exists_eq_smul` to halve the Gram form, local `3`-adic and `5`-adic
   obstructions, an elementary `a b c ≤ 4 det H` Minkowski-reduction bound, and classification of
   the resulting determinant-`225` reduced matrices,
   `TernaryIntegral.equiv_diagThreeFiveFifteen_or_genusMate_of_sameGenus` proves that every form in
   the genus of `3x² + 5y² + 15z²` is equivalent to `diagThreeFiveFifteenForm` or `genusMateForm`.
   Combining this with the primitive genus local–global principle yields
   `TernaryIntegral.diagThreeFiveFifteen_or_genusMate_primitive_eval_eq`.

## Main definitions

* `TernaryIntegral.diagThreeFiveFifteenForm`: the diagonal ternary form `3x² + 5y² + 15z²`.
* `TernaryIntegral.genusMateForm`: the genus companion `2x² + 8y² + 15z² - 2xy`.

## Main results

* `TernaryIntegral.diagThreeFiveFifteenForm_sameGenus_genusMateForm`,
  `TernaryIntegral.not_diagThreeFiveFifteenForm_equiv_genusMateForm`: `SameGenus` and
  `GL_3(ℤ)`-inequivalence of `diagThreeFiveFifteenForm` and `genusMateForm`.
* `TernaryIntegral.equiv_diagThreeFiveFifteen_or_genusMate_of_sameGenus`: two-class genus
  exhaustion.
* `TernaryIntegral.diagThreeFiveFifteen_or_genusMate_primitive_eval_eq`: local-to-global primitive
  representation by `3x² + 5y² + 15z²` or `2x² + 8y² + 15z² - 2xy`.

## References

* L. E. Dickson, "Integers represented by positive ternary quadratic forms",
  *Bulletin of the American Mathematical Society* **33** (1927), 63–70,
  DOI `10.1090/s0002-9904-1927-04312-9`.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer-Verlag, Berlin, 1973,
  DOI `10.1007/978-3-662-41922-9`.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge University Press, 1993,
  DOI `10.1017/cbo9780511666155`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Springer-Verlag, New York, 1999, DOI `10.1007/978-1-4757-6568-7`.

## Tags

quadratic form, ternary quadratic form, genus, Minkowski reduction, class number
-/

public section

open Matrix Module
open scoped Matrix

namespace TernaryIntegral

/-- The diagonal ternary form `3 x^2 + 5 y^2 + 15 z^2 = (3, 5, 15, 0, 0, 0)`. -/
@[expose] def diagThreeFiveFifteenForm : TernaryForm := ⟨3, 5, 15, 0, 0, 0⟩

/-- Definitional unfolding of `diagThreeFiveFifteenForm`. -/
theorem diagThreeFiveFifteenForm_def :
    diagThreeFiveFifteenForm = ⟨3, 5, 15, 0, 0, 0⟩ := rfl

/-- Coordinate evaluation of `diagThreeFiveFifteenForm` over any commutative ring. -/
@[simp, grind =]
theorem diagThreeFiveFifteenForm_evalOver {R : Type*} [CommRing R] (v : Fin 3 → R) :
    diagThreeFiveFifteenForm.evalOver v = 3 * v 0 ^ 2 + 5 * v 1 ^ 2 + 15 * v 2 ^ 2 := by
  trans ((3 : ℤ) : R) * v 0 ^ 2 + ((5 : ℤ) : R) * v 1 ^ 2 + ((15 : ℤ) : R) * v 2 ^ 2 +
      ((0 : ℤ) : R) * v 1 * v 2 + ((0 : ℤ) : R) * v 0 * v 2 + ((0 : ℤ) : R) * v 0 * v 1
  · rfl
  · push_cast; ring

/-- The non-diagonal genus mate `2 x^2 + 8 y^2 + 15 z^2 - 2 x y = (2, 8, 15, 0, 0, -2)`. -/
@[expose] def genusMateForm : TernaryForm := ⟨2, 8, 15, 0, 0, -2⟩

/-- Definitional unfolding of `genusMateForm`. -/
theorem genusMateForm_def : genusMateForm = ⟨2, 8, 15, 0, 0, -2⟩ := rfl

/-- Coordinate evaluation of `genusMateForm` over any commutative ring. -/
@[simp, grind =]
theorem genusMateForm_evalOver {R : Type*} [CommRing R] (v : Fin 3 → R) :
    genusMateForm.evalOver v = 2 * v 0 ^ 2 + 8 * v 1 ^ 2 + 15 * v 2 ^ 2 - 2 * v 0 * v 1 := by
  trans ((2 : ℤ) : R) * v 0 ^ 2 + ((8 : ℤ) : R) * v 1 ^ 2 + ((15 : ℤ) : R) * v 2 ^ 2 +
      ((0 : ℤ) : R) * v 1 * v 2 + ((0 : ℤ) : R) * v 0 * v 2 + ((-2 : ℤ) : R) * v 0 * v 1
  · rfl
  · push_cast; ring

/-- `diagThreeFiveFifteenForm` has discriminant `900`. -/
theorem diagThreeFiveFifteenForm_discriminant :
    diagThreeFiveFifteenForm.discriminant = 900 := by decide

/-- `diagThreeFiveFifteenForm` has divisor `60`. -/
theorem diagThreeFiveFifteenForm_divisor : diagThreeFiveFifteenForm.divisor = 60 := by decide

/-- `diagThreeFiveFifteenForm` has level `60`. -/
theorem diagThreeFiveFifteenForm_level : diagThreeFiveFifteenForm.level = 60 := by decide

/-- `diagThreeFiveFifteenForm` is positive definite. -/
theorem diagThreeFiveFifteenForm_isPosDef : diagThreeFiveFifteenForm.IsPosDef :=
  (TernaryForm.isPosDef_iff_sylvester _).mpr (by decide)

/-- `diagThreeFiveFifteenForm` is primitive. -/
theorem diagThreeFiveFifteenForm_isPrimitive : diagThreeFiveFifteenForm.IsPrimitive := by
  rw [TernaryForm.isPrimitive_iff]; decide

/-- `genusMateForm` has discriminant `900`. -/
theorem genusMateForm_discriminant : genusMateForm.discriminant = 900 := by decide

/-- `genusMateForm` has divisor `60`. -/
theorem genusMateForm_divisor : genusMateForm.divisor = 60 := by decide

/-- `genusMateForm` has level `60`. -/
theorem genusMateForm_level : genusMateForm.level = 60 := by decide

/-- `genusMateForm` is positive definite. -/
theorem genusMateForm_isPosDef : genusMateForm.IsPosDef :=
  (TernaryForm.isPosDef_iff_sylvester _).mpr (by decide)

/-- `genusMateForm` is primitive. -/
theorem genusMateForm_isPrimitive : genusMateForm.IsPrimitive := by
  rw [TernaryForm.isPrimitive_iff]; decide

private lemma congr_diag_three_five_fifteen_of_inv_three {R : Type*} [CommRing R] (t : R)
    (ht : 3 * t = 1) :
    let U : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => t | 0, 1 => -1 | 0, 2 => -5 * t
      | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 1
      | 2, 0 => -t | 2, 1 => 0 | 2, 2 => -t
    IsUnit U.det ∧
      Uᵀ * diagThreeFiveFifteenForm.gramMatrix.map (Int.cast : ℤ → R) * U =
        genusMateForm.gramMatrix.map (Int.cast : ℤ → R) := by
  intro U
  have hdet_eq : U.det = 6 * t ^ 2 + t := by
    rw [Matrix.det_fin_three]
    simp only [U, Matrix.of_apply]
    ring
  have hdet : U.det = 1 := by linear_combination hdet_eq + (2 * t + 1) * ht
  refine ⟨hdet ▸ isUnit_one, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.map_apply, TernaryForm.gramMatrix_apply, diagThreeFiveFifteenForm, genusMateForm,
      Int.cast_ofNat, Int.cast_zero, Int.cast_neg, mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination (12 * t + 4) * ht
  · linear_combination -2 * ht
  · ring
  · linear_combination -2 * ht
  · ring
  · linear_combination 10 * ht
  · ring
  · linear_combination 10 * ht
  · linear_combination (60 * t + 20) * ht

/-- `diagThreeFiveFifteenForm` and `genusMateForm` lie in the same genus. -/
theorem diagThreeFiveFifteenForm_sameGenus_genusMateForm :
    diagThreeFiveFifteenForm.SameGenus genusMateForm := by
  refine (TernaryForm.sameGenus_iff).mpr ⟨?_, fun p _ ↦ ?_⟩
  · obtain ⟨hdet, hM⟩ := congr_diag_three_five_fifteen_of_inv_three (3⁻¹ : ℝ) (by norm_num)
    exact ⟨_, hdet, hM⟩
  · by_cases hp : p = 3
    · subst hp
      let u : ℤ_[3]ˣ := (PadicInt.isUnit_two (p := 3) (by decide)).unit
      let h : ℤ_[3] := (u⁻¹ : ℤ_[3]ˣ).val
      have h2 : (2 : ℤ_[3]) * h = 1 := by simp [h, u]
      let V : Matrix (Fin 3) (Fin 3) ℤ_[3] := Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => h | 0, 1 => -3 * h | 0, 2 => 0
        | 1, 0 => h | 1, 1 => h | 1, 2 => 0
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
      have hdet_eq : V.det = (2 * h) ^ 2 := by
        rw [Matrix.det_fin_three]
        simp only [V, Matrix.of_apply]
        ring
      have hdet : V.det = 1 := by rw [hdet_eq, h2, one_pow]
      refine ⟨V, hdet ▸ isUnit_one, ?_⟩
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.map_apply, TernaryForm.gramMatrix_apply,
          diagThreeFiveFifteenForm, genusMateForm, Int.cast_ofNat, Int.cast_zero, Int.cast_neg,
          mul_zero, zero_mul, add_zero, zero_add]
      · linear_combination (4 : ℤ_[3]) * (2 * h + 1) * h2
      · linear_combination (-2 : ℤ_[3]) * (2 * h + 1) * h2
      · linear_combination (-2 : ℤ_[3]) * (2 * h + 1) * h2
      · linear_combination (16 : ℤ_[3]) * (2 * h + 1) * h2
      · ring
    · let u : ℤ_[p]ˣ := (PadicInt.isUnit_natCast_of_coprime
        ((Nat.coprime_primes Fact.out Nat.prime_three).mpr hp)).unit
      let t : ℤ_[p] := (u⁻¹ : ℤ_[p]ˣ).val
      have ht : (3 : ℤ_[p]) * t = 1 := by simp [t, u]
      obtain ⟨hdet, hM⟩ := congr_diag_three_five_fifteen_of_inv_three t ht
      exact ⟨_, hdet, hM⟩

/-- `diagThreeFiveFifteenForm` and `genusMateForm` are not `GL_3(ℤ)`-equivalent. -/
theorem not_diagThreeFiveFifteenForm_equiv_genusMateForm :
    ¬ diagThreeFiveFifteenForm.Equiv genusMateForm := by
  rintro ⟨U, _, hM⟩
  have h00 := congrFun (congrFun hM 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    TernaryForm.gramMatrix_apply, diagThreeFiveFifteenForm, genusMateForm] at h00
  have hval : 3 * U 0 0 ^ 2 + 5 * U 1 0 ^ 2 + 15 * U 2 0 ^ 2 = 2 := by linarith
  have hw2_0 : U 2 0 = 0 := by nlinarith [sq_nonneg (U 0 0), sq_nonneg (U 1 0), sq_nonneg (U 2 0)]
  have hw1_0 : U 1 0 = 0 := by nlinarith [sq_nonneg (U 0 0), sq_nonneg (U 1 0), hw2_0]
  have hw0_bd : -1 ≤ U 0 0 ∧ U 0 0 ≤ 1 :=
    ⟨by nlinarith [hw1_0, hw2_0], by nlinarith [hw1_0, hw2_0]⟩
  rcases hw0_bd with ⟨_, _⟩
  interval_cases U 0 0 <;> omega

private def halfThreeFiveFifteenMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 3 | 1, 1 => 5 | 2, 2 => 15 | _, _ => 0

private lemma halfThreeFiveFifteenMatrix_isSymm : halfThreeFiveFifteenMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private noncomputable abbrev halfThreeFiveFifteenLattice :
    TauCeti.IntegralLattice (Fin 3 → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 3))
    halfThreeFiveFifteenMatrix halfThreeFiveFifteenMatrix_isSymm

private lemma two_smul_halfThreeFiveFifteenLattice :
    (2 : ℤ) • halfThreeFiveFifteenLattice = diagThreeFiveFifteenForm.toIntegralLattice := by
  apply TauCeti.IntegralLattice.ext
  · ext x
    rw [TauCeti.IntegralLattice.smul_carrier,
      TauCeti.IntegralLattice.mem_ofGramMatrix_basisFun_carrier_iff]
    constructor
    · intro hx
      let v : Fin 3 → ℤ := fun i ↦ (hx i).choose
      have hv (i : Fin 3) : (v i : ℚ) = x i := (hx i).choose_spec
      have hx_eq : (diagThreeFiveFifteenForm.carrierEquiv v : Fin 3 → ℚ) = x := by
        ext i
        rw [TernaryForm.coe_carrierEquiv_apply, hv i]
      rw [← hx_eq]
      exact (diagThreeFiveFifteenForm.carrierEquiv v).2
    · intro hx i
      let w : diagThreeFiveFifteenForm.toIntegralLattice := ⟨x, hx⟩
      let v : Fin 3 → ℤ := diagThreeFiveFifteenForm.carrierEquiv.symm w
      refine ⟨v i, ?_⟩
      have hvw : (diagThreeFiveFifteenForm.carrierEquiv v : Fin 3 → ℚ) = x := by
        change (diagThreeFiveFifteenForm.carrierEquiv
          (diagThreeFiveFifteenForm.carrierEquiv.symm w) : Fin 3 → ℚ) = x
        rw [diagThreeFiveFifteenForm.carrierEquiv.apply_symm_apply]
      rw [← hvw, TernaryForm.coe_carrierEquiv_apply]
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    rw [TauCeti.IntegralLattice.smul_form, LinearMap.smul_apply, LinearMap.smul_apply,
      Int.cast_ofNat, smul_eq_mul]
    have hpol (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) (hBs : B.IsSymm) :
        2 * B x y = B (x + y) (x + y) - B x x - B y y := by
      simp only [map_add, LinearMap.add_apply, hBs.eq y x]
      ring
    have hnormL₁ (z : Fin 3 → ℚ) :
        halfThreeFiveFifteenLattice.form z z = 3 * z 0 ^ 2 + 5 * z 1 ^ 2 + 15 * z 2 ^ 2 := by
      rw [halfThreeFiveFifteenLattice, TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_apply]
      simp only [Fin.sum_univ_three, halfThreeFiveFifteenMatrix, Matrix.of_apply]
      ring
    have hnormD (z : Fin 3 → ℚ) :
        diagThreeFiveFifteenForm.toIntegralLattice.form z z =
          2 * (3 * z 0 ^ 2 + 5 * z 1 ^ 2 + 15 * z 2 ^ 2) := by
      rw [← TauCeti.IntegralLattice.norm_apply,
        diagThreeFiveFifteenForm.toIntegralLattice_norm_rat, TernaryForm.evalRat_apply]
      simp only [diagThreeFiveFifteenForm]
      push_cast
      ring
    apply mul_left_cancel₀ (two_ne_zero (α := ℚ))
    have hpolL := hpol halfThreeFiveFifteenLattice.form halfThreeFiveFifteenLattice.isSymm
    have hpolD := hpol diagThreeFiveFifteenForm.toIntegralLattice.form
      diagThreeFiveFifteenForm.toIntegralLattice.isSymm
    rw [hnormL₁, hnormL₁, hnormL₁] at hpolL
    rw [hnormD, hnormD, hnormD] at hpolD
    linear_combination 2 * hpolL - hpolD

private lemma isPosDef_halfThreeFiveFifteenLattice : halfThreeFiveFifteenLattice.IsPosDef := by
  have h2pos := (TernaryForm.isPosDef_iff_toIntegralLattice _).mp
    diagThreeFiveFifteenForm_isPosDef
  rw [← two_smul_halfThreeFiveFifteenLattice, TauCeti.IntegralLattice.isPosDef_iff] at h2pos
  rw [TauCeti.IntegralLattice.isPosDef_iff]
  intro v hv
  have h := h2pos v hv
  change 0 < (2 : ℚ) * halfThreeFiveFifteenLattice.form v v at h
  linarith

private lemma isMinkowskiReduced_reindex {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} {n m : ℕ} (hnm : n = m)
    {b : Module.Basis (Fin n) ℤ L} (hb : L.IsMinkowskiReduced b) :
    L.IsMinkowskiReduced (b.reindex (finCongr hnm)) := by
  rw [TauCeti.IntegralLattice.isMinkowskiReduced_def]
  intro i e he
  let e' : Module.Basis (Fin n) ℤ L := e.reindex (finCongr hnm).symm
  have he' : ∀ j < (finCongr hnm).symm i, e' j = b j := fun j hj ↦ by
    have hj' : (finCongr hnm) j < i := hj
    simpa [e'] using he ((finCongr hnm) j) hj'
  simpa [e'] using hb.integralNorm_le e' he'

private lemma zmod35_facts :
    (3 : ZMod 3) = 0 ∧ (5 : ZMod 3) = 2 ∧ (15 : ZMod 3) = 0 ∧ (5 : ZMod 5) = 0 ∧
    (15 : ZMod 5) = 0 ∧ (∀ u : ZMod 3, (1 : ZMod 3) ≠ 2 * u ^ 2) ∧
    (∀ u : ZMod 5, (1 : ZMod 5) ≠ 3 * u ^ 2) ∧
    (∀ u : ZMod 5, (4 : ZMod 5) ≠ 3 * u ^ 2) := by decide

private lemma half_norm_mod_obstruction {M : TauCeti.IntegralLattice (Fin 3 → ℚ)}
    (hgen : halfThreeFiveFifteenLattice.SameGenus M) (x : M) :
    M.integralNorm x % 3 ≠ 1 ∧ M.integralNorm x % 5 ≠ 1 ∧ M.integralNorm x % 5 ≠ 4 := by
  let b₁ := TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 3))
    halfThreeFiveFifteenMatrix halfThreeFiveFifteenMatrix_isSymm
  have hform_eq (p : ℕ) [Fact p.Prime] :
      ∃ c : Fin 3 → ℤ_[p], (M.integralNorm x : ℤ_[p]) =
        3 * c 0 ^ 2 + 5 * c 1 ^ 2 + 15 * c 2 ^ 2 := by
    obtain ⟨e⟩ := (hgen.localIntegralForm_equivalent p).symm
    let y : halfThreeFiveFifteenLattice.LocalCarrier p := e ((1 : ℤ_[p]) ⊗ₜ[ℤ] x)
    let c : Fin 3 → ℤ_[p] := fun i ↦ (b₁.baseChange ℤ_[p]).repr y i
    refine ⟨c, ?_⟩
    have hy : y = ∑ i : Fin 3, c i • (b₁.baseChange ℤ_[p]) i :=
      ((b₁.baseChange ℤ_[p]).sum_repr y).symm
    have he_val : halfThreeFiveFifteenLattice.localIntegralForm p y y =
        (M.integralNorm x : ℤ_[p]) := by
      rw [show y = e ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) from rfl, e.map_app,
        TauCeti.IntegralLattice.localIntegralForm_tmul, TauCeti.IntegralLattice.integralNorm_apply]
      simp
    rw [← he_val]; conv_lhs => rw [hy]
    simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Module.Basis.baseChange_apply, TauCeti.IntegralLattice.localIntegralForm_tmul]
    dsimp only [halfThreeFiveFifteenLattice, b₁]
    simp_rw [TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply]
    dsimp only [halfThreeFiveFifteenMatrix, Matrix.of_apply]
    push_cast; ring
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨z33, z35, z315, z55, z515, hne3, hne51, hne54⟩ := zmod35_facts
  have hz3 : ∃ u : ZMod 3, ((M.integralNorm x : ℤ) : ZMod 3) = 2 * u ^ 2 := by
    obtain ⟨c, hc⟩ := hform_eq 3
    refine ⟨PadicInt.toZMod (c 1), ?_⟩
    have hc' := congrArg (PadicInt.toZMod (p := 3)) hc
    simp only [map_intCast, map_add, map_mul, map_pow, map_ofNat] at hc'
    rw [hc', z33, z35, z315]; ring
  have hz5 : ∃ u : ZMod 5, ((M.integralNorm x : ℤ) : ZMod 5) = 3 * u ^ 2 := by
    obtain ⟨c, hc⟩ := hform_eq 5
    refine ⟨PadicInt.toZMod (c 0), ?_⟩
    have hc' := congrArg (PadicInt.toZMod (p := 5)) hc
    simp only [map_intCast, map_add, map_mul, map_pow, map_ofNat] at hc'
    rw [hc', z55, z515]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hmod
    obtain ⟨u, hu⟩ := hz3
    have h1 : ((M.integralNorm x : ℤ) : ZMod 3) = 1 := by
      rw [← ZMod.intCast_mod (M.integralNorm x) 3]; simp [hmod]
    exact hne3 u (h1.symm.trans hu)
  · intro hmod
    obtain ⟨u, hu⟩ := hz5
    have h1 : ((M.integralNorm x : ℤ) : ZMod 5) = 1 := by
      rw [← ZMod.intCast_mod (M.integralNorm x) 5]; simp [hmod]
    exact hne51 u (h1.symm.trans hu)
  · intro hmod
    obtain ⟨u, hu⟩ := hz5
    have h4 : ((M.integralNorm x : ℤ) : ZMod 5) = 4 := by
      rw [← ZMod.intCast_mod (M.integralNorm x) 5]; simp [hmod]
    exact hne54 u (h4.symm.trans hu)

private lemma exists_neg_signs_of_mul_neg {d e f : ℤ} (hdef : d * e * f < 0) :
    ∃ s₀ s₁ : ℤ, (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧
      s₀ * e = -|e| ∧ s₁ * f = -|f| ∧ s₀ * s₁ * d = -|d| := by
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at hdef
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hdef
  let s₀ : ℤ := if 0 < e then -1 else 1
  let s₁ : ℤ := if 0 < f then -1 else 1
  refine ⟨s₀, s₁, by dsimp [s₀]; split_ifs <;> simp, by dsimp [s₁]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · dsimp only [s₀]; split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  · dsimp only [s₁]; split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  · have h1e : s₀ * |e| = -e := by
      dsimp only [s₀]; split_ifs with h'
      · rw [abs_of_pos h']; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h') he0)]; ring
    have h2f : s₁ * |f| = -f := by
      dsimp only [s₁]; split_ifs with h'
      · rw [abs_of_pos h']; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h') hf0)]; ring
    have hneg : s₀ * s₁ * d * |e| * |f| = -(|d| * |e| * |f|) := by
      calc s₀ * s₁ * d * |e| * |f| = (s₀ * |e|) * (s₁ * |f|) * d := by ring
        _ = (-e) * (-f) * d := by rw [h1e, h2f]
        _ = d * e * f := by ring
        _ = -|d * e * f| := (abs_of_neg hdef).symm ▸ (neg_neg _).symm
        _ = -(|d| * |e| * |f|) := by simp only [abs_mul]
    have hef_pos : 0 < |e| * |f| := mul_pos (abs_pos.mpr he0) (abs_pos.mpr hf0)
    exact mul_right_cancel₀ hef_pos.ne' (by linear_combination hneg)

private lemma seeber_four_mul_det_bound {a b c d e f det : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : 2 * |d| ≤ a) (he : 2 * |e| ≤ a) (hf : 2 * |f| ≤ b)
    (hdet : det = a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2)
    (hcomb : ∀ s₀ s₁ : ℤ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
      0 ≤ a + b + 2 * s₀ * s₁ * d + 2 * s₀ * e + 2 * s₁ * f) :
    a * b * c ≤ 4 * det ∧ 3 * a * b * (b - a) ≤ 4 * det := by
  have hc_pos : 0 ≤ c := by omega
  have hb_pos : 0 ≤ b := by omega
  have ha_pos : 0 ≤ a := by omega
  have hx : 4 * d ^ 2 ≤ a ^ 2 := by
    have := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |d|) hd; nlinarith [sq_abs d]
  have hy : 4 * e ^ 2 ≤ a ^ 2 := by
    have := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |e|) he; nlinarith [sq_abs e]
  have hz : 4 * f ^ 2 ≤ b ^ 2 := by
    have := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |f|) hf; nlinarith [sq_abs f]
  have hab_sq : a ^ 2 ≤ a * b := by nlinarith
  -- Step 1: Establish the Seeber-type product bound `a * b * c ≤ 4 * det`.
  have h1 : 4 * c * d ^ 2 ≤ a * b * c := by
    have h1a : c * (4 * d ^ 2) ≤ c * a ^ 2 := mul_le_mul_of_nonneg_left hx hc_pos
    have h1b : c * a ^ 2 ≤ c * (a * b) := mul_le_mul_of_nonneg_left hab_sq hc_pos; linarith
  have h2 : 4 * a * f ^ 2 ≤ a * b * c := by
    have h2a : a * (4 * f ^ 2) ≤ a * b ^ 2 := mul_le_mul_of_nonneg_left hz ha_pos
    have h2b : a * b ^ 2 ≤ a * (b * c) := mul_le_mul_of_nonneg_left (by nlinarith) ha_pos; linarith
  have h3 : 4 * b * e ^ 2 ≤ a * b * c := by
    have h3a : b * (4 * e ^ 2) ≤ b * a ^ 2 := mul_le_mul_of_nonneg_left hy hb_pos
    have h3b : b * a ^ 2 ≤ b * (a * c) := mul_le_mul_of_nonneg_left (by nlinarith) hb_pos; linarith
  have hprod_le : a * b * c ≤ 4 * det := by
    by_cases hdef : 0 ≤ d * e * f
    · nlinarith
    · push Not at hdef
      obtain ⟨s₀, s₁, hs₀, hs₁, hse, hsf, hsd⟩ := exists_neg_signs_of_mul_neg hdef
      have hsum_raw := hcomb s₀ s₁ hs₀ hs₁
      have hsum : 0 ≤ a + b - 2 * |d| - 2 * |e| - 2 * |f| := by
        linarith [hsum_raw, show 2 * s₀ * s₁ * d = 2 * (s₀ * s₁ * d) by ring, hsd,
          show 2 * s₀ * e = 2 * (s₀ * e) by ring, hse,
          show 2 * s₁ * f = 2 * (s₁ * f) by ring, hsf]
      have hbx : b * (2 * |d|) ^ 2 ≤ a * b * (2 * |d|) := by
        have := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ b * (2 * |d|)); linarith
      have hby : b * (2 * |e|) ^ 2 ≤ a * b * (2 * |e|) := by
        have := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ b * (2 * |e|)); linarith
      have haz : a * (2 * |f|) ^ 2 ≤ a * b * (2 * |f|) := by
        have := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ a * (2 * |f|)); linarith
      have hsum_xyz : b * (2 * |d|) ^ 2 + b * (2 * |e|) ^ 2 + a * (2 * |f|) ^ 2 ≤
          2 * a * b ^ 2 := by
        have hlin : a * b * (2 * |d| + 2 * |e| + 2 * |f|) ≤ a * b * (a + b) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2ab : a * b * (a + b) ≤ 2 * a * b ^ 2 := by nlinarith
        linarith
      have hxyz : (2 * |d|) * (2 * |e|) * (2 * |f|) ≤ a * b ^ 2 := by
        have hxy' : (2 * |d|) * (2 * |e|) ≤ a * a :=
          mul_le_mul hd he (by positivity) (by positivity)
        have hmul := mul_le_mul hxy' hf (by positivity) (by positivity)
        linarith [hmul, show (a * a) * b = a * b ^ 2 + a * b * (a - b) by ring,
          show a * b * (a - b) ≤ 0 by nlinarith]
      have hcx : (a * b - (2 * |d|) ^ 2) * (c - b) ≥ 0 := by
        have hsub : 0 ≤ a * b - (2 * |d|) ^ 2 := by rw [mul_pow, sq_abs]; linarith only [hab_sq, hx]
        exact mul_nonneg hsub (by omega)
      have hcx_exp : c * (2 * |d|) ^ 2 - b * (2 * |d|) ^ 2 ≤ a * b * c - a * b ^ 2 := by
        linarith only [hcx]
      have h8def : -8 * d * e * f = (2 * |d|) * (2 * |e|) * (2 * |f|) := by
        calc -8 * d * e * f = 8 * (-(d * e * f)) := by ring
          _ = 8 * |d * e * f| := by rw [abs_of_neg hdef]
          _ = (2 * |d|) * (2 * |e|) * (2 * |f|) := by rw [abs_mul, abs_mul]; ring
      have h4det : 4 * det = 4 * a * b * c -
          (c * (2 * |d|) ^ 2 + b * (2 * |e|) ^ 2 + a * (2 * |f|) ^ 2 +
            (2 * |d|) * (2 * |e|) * (2 * |f|)) := by
        calc 4 * det = 4 * a * b * c + 8 * d * e * f - 4 * a * f ^ 2 - 4 * b * e ^ 2 -
              4 * c * d ^ 2 := by rw [hdet]; ring
          _ = 4 * a * b * c - (c * (2 * |d|) ^ 2 + b * (2 * |e|) ^ 2 + a * (2 * |f|) ^ 2 +
              (2 * |d|) * (2 * |e|) * (2 * |f|)) := by
            rw [← h8def, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring
      have hdiff_nn : a * b ^ 2 ≤ a * b * c := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbc hb_pos) ha_pos
      linarith only [h4det, hcx_exp, hsum_xyz, hxyz, hdiff_nn]
  -- Step 2: Establish the gap bound `3 * a * b * (b - a) ≤ 4 * det`.
  refine ⟨hprod_le, ?_⟩
  have hbc' : (4 * a * b - 4 * d ^ 2) * b ≤ (4 * a * b - 4 * d ^ 2) * c := by
    have hab_nn : 0 ≤ a * b := mul_nonneg ha_pos hb_pos
    exact mul_le_mul_of_nonneg_left hbc (by linarith only [hab_sq, hx, hab_nn])
  have h4 : 4 * det ≥ 4 * a * b ^ 2 - 4 * d ^ 2 * b + 8 * d * e * f - 4 * a * f ^ 2 -
      4 * b * e ^ 2 := by linarith only [hdet, hbc']
  have h8 : -8 * d * e * f ≤ a ^ 2 * b := by
    have h8abs : |8 * d * e * f| ≤ a ^ 2 * b := by
      have h0 : |8 * d * e * f| = (2 * |d|) * (2 * |e|) * (2 * |f|) := by
        rw [abs_mul, abs_mul, abs_mul]; norm_num; ring
      rw [h0]
      have hmul := mul_le_mul (mul_le_mul hd he (by positivity) (by positivity)) hf (by positivity)
        (by positivity)
      linarith only [hmul, show (a * a) * b = a ^ 2 * b by ring]
    linarith only [neg_le_abs (8 * d * e * f), h8abs]
  have h4db : 4 * d ^ 2 * b ≤ a ^ 2 * b := mul_le_mul_of_nonneg_right hx hb_pos
  have h4af : 4 * a * f ^ 2 ≤ a * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left hz ha_pos; linarith only [this]
  have h4be : 4 * b * e ^ 2 ≤ a ^ 2 * b := by
    have := mul_le_mul_of_nonneg_left hy hb_pos; linarith only [this]
  linarith only [h4, h8, h4db, h4af, h4be]

private def okMod35 (n : ℤ) : Prop := n % 3 ≠ 1 ∧ n % 5 ≠ 1 ∧ n % 5 ≠ 4

private lemma okMod35_iff {n : ℤ} :
    okMod35 n ↔ n % 15 = 0 ∨ n % 15 = 2 ∨ n % 15 = 3 ∨ n % 15 = 5 ∨ n % 15 = 8 ∨
      n % 15 = 12 := by simp only [okMod35]; omega

private lemma mod35_two (b d : ℤ) (hb2 : 2 ≤ b) (hb13 : b ≤ 13) (hd : -2 ≤ 2 * d ∧ 2 * d ≤ 2)
    (hb : okMod35 b) (hp : okMod35 (2 + b + 2 * d)) (hm : okMod35 (2 + b - 2 * d)) :
    (b = 3 ∧ d = 0) ∨ (b = 8 ∧ d = -1) ∨ (b = 8 ∧ d = 1) := by
  have hd_bd : -1 ≤ d ∧ d ≤ 1 := by omega
  rcases hd_bd with ⟨_, _⟩; rw [okMod35_iff] at hb hp hm
  interval_cases b <;> interval_cases d <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
      exact Or.inr (Or.inr ⟨rfl, rfl⟩) | (exfalso; omega)

private lemma mod35_three (b d : ℤ) (hb3 : 3 ≤ b) (hb11 : b ≤ 11) (hd : -3 ≤ 2 * d ∧ 2 * d ≤ 3)
    (hb : okMod35 b) (hp : okMod35 (3 + b + 2 * d)) (hm : okMod35 (3 + b - 2 * d)) :
    b = 5 ∧ d = 0 := by
  have hd_bd : -1 ≤ d ∧ d ≤ 1 := by omega
  rcases hd_bd with ⟨_, _⟩; rw [okMod35_iff] at hb hp hm
  interval_cases b <;> interval_cases d <;> first | exact ⟨rfl, rfl⟩ | (exfalso; omega)

private lemma mod35_five (b d : ℤ) (hb5 : 5 ≤ b) (hb10 : b ≤ 10) (hd : -5 ≤ 2 * d ∧ 2 * d ≤ 5)
    (hb : okMod35 b) (hp : okMod35 (5 + b + 2 * d)) (hm : okMod35 (5 + b - 2 * d)) :
    b = 5 ∧ (d = -1 ∨ d = 1) := by
  have hd_bd : -2 ≤ d ∧ d ≤ 2 := by omega
  rcases hd_bd with ⟨_, _⟩; rw [okMod35_iff] at hb hp hm
  interval_cases b <;> interval_cases d <;>
    first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩ | (exfalso; omega)

private lemma mod35_eight (b d : ℤ) (hb8 : 8 ≤ b) (hb10 : b ≤ 10) (hd : -8 ≤ 2 * d ∧ 2 * d ≤ 8)
    (hb : okMod35 b) (hp : okMod35 (8 + b + 2 * d)) (hm : okMod35 (8 + b - 2 * d)) :
    b = 8 ∧ (d = -2 ∨ d = 2) := by
  have hd_bd : -4 ≤ d ∧ d ≤ 4 := by omega
  rcases hd_bd with ⟨_, _⟩; rw [okMod35_iff] at hb hp hm
  interval_cases b <;> interval_cases d <;>
    first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩ | (exfalso; omega)

private lemma mod15_case_2_8 {e f c s : ℤ} (he1 : -1 ≤ e) (he2 : e ≤ 1)
    (hf1 : -4 ≤ f) (hf2 : f ≤ 4) (hs : s = 1 ∨ s = -1)
    (h : 15 * c = 225 + 2 * s * e * f + 2 * f ^ 2 + 8 * e ^ 2) : e = 0 ∧ f = 0 := by
  rcases hs with rfl | rfl <;> interval_cases e <;> interval_cases f <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; omega)

private lemma classify_reduced_det_225 {a b c d e f : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : 2 * |d| ≤ a) (he : 2 * |e| ≤ a) (hf : 2 * |f| ≤ b)
    (hdet : a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = 225)
    (hcomb : ∀ s₀ s₁ : ℤ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
      0 ≤ a + b + 2 * s₀ * s₁ * d + 2 * s₀ * e + 2 * s₁ * f)
    (hm_a : okMod35 a) (hm_b : okMod35 b)
    (hm_abp : okMod35 (a + b + 2 * d)) (hm_abm : okMod35 (a + b - 2 * d))
    (hm_bcp : okMod35 (b + c + 2 * f)) :
    (a = 3 ∧ b = 5 ∧ c = 15 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∨
    (a = 2 ∧ b = 8 ∧ c = 15 ∧ d = -1 ∧ e = 0 ∧ f = 0) ∨
    (a = 2 ∧ b = 8 ∧ c = 15 ∧ d = 1 ∧ e = 0 ∧ f = 0) := by
  obtain ⟨habc, hdiff⟩ := seeber_four_mul_det_bound ha hab hbc hd he hf hdet.symm hcomb
  have ha_le : a ≤ 9 := by
    by_contra h; have h10 : 10 ≤ a := by omega
    have h100 : 100 ≤ a * b := by nlinarith only [h10, hab]
    have : 1000 ≤ a * b * c := by nlinarith only [h100, h10, hab, hbc]
    omega
  have hd_bd : -a ≤ 2 * d ∧ 2 * d ≤ a := abs_le.mp (by simpa [abs_mul] using hd)
  have he_bd : -a ≤ 2 * e ∧ 2 * e ≤ a := abs_le.mp (by simpa [abs_mul] using he)
  have hf_bd : -b ≤ 2 * f ∧ 2 * f ≤ b := abs_le.mp (by simpa [abs_mul] using hf)
  have ha_cases : a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 8 := by rw [okMod35_iff] at hm_a; omega
  rcases ha_cases with rfl | rfl | rfl | rfl
  · -- Case `a = 2`.
    have hb_le : b ≤ 13 := by
      by_contra h; have h14 : 14 ≤ b := by omega
      have : 3 * 2 * 14 * (14 - 2) ≤ 3 * 2 * b * (b - 2) := by nlinarith only [h14]
      linarith only [hdiff, this]
    rcases mod35_two b d hab hb_le hd_bd hm_b hm_abp hm_abm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have he_cases : e = -1 ∨ e = 0 ∨ e = 1 := by omega
      have hf_cases : f = -1 ∨ f = 0 ∨ f = 1 := by omega
      obtain ⟨rfl, rfl⟩ : c = 38 ∧ f = 0 := by
        rcases he_cases with rfl | rfl | rfl <;> rcases hf_cases with rfl | rfl | rfl <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [okMod35_iff] at hm_bcp; omega
    · have h15 : 15 * c = 225 + 2 * 1 * e * f + 2 * f ^ 2 + 8 * e ^ 2 := by
        linear_combination hdet
      obtain ⟨rfl, rfl⟩ := mod15_case_2_8 (by omega) (by omega) (by omega) (by omega)
        (Or.inl rfl) h15
      right; left; exact ⟨rfl, rfl, by omega, rfl, rfl, rfl⟩
    · have h15 : 15 * c = 225 + 2 * (-1) * e * f + 2 * f ^ 2 + 8 * e ^ 2 := by
        linear_combination hdet
      obtain ⟨rfl, rfl⟩ := mod15_case_2_8 (by omega) (by omega) (by omega) (by omega)
        (Or.inr rfl) h15
      right; right; exact ⟨rfl, rfl, by omega, rfl, rfl, rfl⟩
  · -- Case `a = 3`.
    have hb_le : b ≤ 11 := by
      by_contra h; have h12 : 12 ≤ b := by omega
      have : 3 * 3 * 12 * (12 - 3) ≤ 3 * 3 * b * (b - 3) := by nlinarith only [h12]
      linarith only [hdiff, this]
    obtain ⟨rfl, rfl⟩ := mod35_three b d hab hb_le hd_bd hm_b hm_abp hm_abm
    have h15 : 15 * c = 225 + 3 * f ^ 2 + 5 * e ^ 2 := by linear_combination hdet
    have he_cases : e = -1 ∨ e = 0 ∨ e = 1 := by omega
    have he0 : e = 0 := by
      rcases he_cases with rfl | rfl | rfl
      · exfalso; have h3f : 3 ∣ 3 * f ^ 2 := dvd_mul_right 3 _; omega
      · rfl
      · exfalso; have h3f : 3 ∣ 3 * f ^ 2 := dvd_mul_right 3 _; omega
    subst he0
    have hf_cases : f = -2 ∨ f = -1 ∨ f = 0 ∨ f = 1 ∨ f = 2 := by omega
    have hf0 : f = 0 := by
      rcases hf_cases with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; omega)
    subst hf0; left; exact ⟨rfl, rfl, by omega, rfl, rfl, rfl⟩
  · -- Case `a = 5`.
    have hb_le : b ≤ 10 := by
      by_contra h; have h11 : 11 ≤ b := by omega
      have : 3 * 5 * 11 * (11 - 5) ≤ 3 * 5 * b * (b - 5) := by nlinarith only [h11]
      linarith only [hdiff, this]
    rcases mod35_five b d hab hb_le hd_bd hm_b hm_abp hm_abm with ⟨rfl, rfl | rfl⟩
    · have hid : 24 * c = 1 + (e + f) ^ 2 + 4 * (56 + e ^ 2 + f ^ 2) := by
        linear_combination hdet
      have hsq := Int.sq_emod_four (e + f); omega
    · have hid : 24 * c = 1 + (e - f) ^ 2 + 4 * (56 + e ^ 2 + f ^ 2) := by
        linear_combination hdet
      have hsq := Int.sq_emod_four (e - f); omega
  · -- Case `a = 8`.
    have hb_le : b ≤ 10 := by
      by_contra h; have h11 : 11 ≤ b := by omega
      have : 8 * 11 * 11 ≤ 8 * b * c := by nlinarith only [h11, hbc]
      linarith only [habc, this]
    rcases mod35_eight b d hab hb_le hd_bd hm_b hm_abp hm_abm with ⟨rfl, rfl | rfl⟩
    · have hid : 60 * c = 225 + 4 * e * f + 8 * f ^ 2 + 8 * e ^ 2 := by
        linear_combination hdet
      have h4 : 60 * c = 225 + 4 * (e * f + 2 * f ^ 2 + 2 * e ^ 2) := by linarith only [hid]
      omega
    · have hid : 60 * c = 225 - 4 * e * f + 8 * f ^ 2 + 8 * e ^ 2 := by
        linear_combination hdet
      have h4 : 60 * c = 225 + 4 * (-e * f + 2 * f ^ 2 + 2 * e ^ 2) := by linarith only [hid]
      omega

private lemma eq_symm3_of_entries {H : Matrix (Fin 3) (Fin 3) ℤ} (hHs : H.IsSymm)
    {a b c d : ℤ} (h00 : H 0 0 = a) (h11 : H 1 1 = b) (h22 : H 2 2 = c)
    (h01 : H 0 1 = d) (h02 : H 0 2 = 0) (h12 : H 1 2 = 0) :
    H = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => a | 0, 1 => d | 1, 0 => d | 1, 1 => b | 2, 2 => c | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h11 | exact h22 | exact h01 | exact h02 | exact h12 |
      exact (hHs.apply 0 1).trans h01 | exact (hHs.apply 0 2).trans h02 |
      exact (hHs.apply 1 2).trans h12

/-- Every integral ternary quadratic form in the genus of `3x^2 + 5y^2 + 15z^2` is
`GL_3(ℤ)`-equivalent to `diagThreeFiveFifteenForm` or `genusMateForm`. -/
theorem equiv_diagThreeFiveFifteen_or_genusMate_of_sameGenus (g : TernaryForm)
    (hg : diagThreeFiveFifteenForm.SameGenus g) :
    g.Equiv diagThreeFiveFifteenForm ∨ g.Equiv genusMateForm := by
  -- Step 1: Halve the even lattice of `g` via scaling-invariant genus transfer.
  have hgen_scaled : ((2 : ℤ) • halfThreeFiveFifteenLattice).SameGenus g.toIntegralLattice := by
    rw [two_smul_halfThreeFiveFifteenLattice]
    exact (diagThreeFiveFifteenForm.sameGenus_iff_toIntegralLattice g).mp hg
  obtain ⟨M, hMg, hL₁'M⟩ := hgen_scaled.exists_eq_smul (by decide : (2 : ℤ) ≠ 0)
  have hM_pos : M.IsPosDef := hL₁'M.isPosDef_iff.mp isPosDef_halfThreeFiveFifteenLattice
  have hfin : Module.finrank ℤ M = 3 := by
    rw [M.finrank_carrier, Module.finrank_fin_fun]
  have hdetM : M.determinant = 225 := by
    rw [← hL₁'M.determinant_eq, halfThreeFiveFifteenLattice,
      TauCeti.IntegralLattice.determinant_ofGramMatrix]
    decide
  -- Step 2: Choose a Minkowski-reduced basis of `M` and extract its Gram inequalities.
  obtain ⟨b₀, hb₀⟩ := hM_pos.isPosSemidef.exists_isMinkowskiReduced
  let b : Module.Basis (Fin 3) ℤ M := b₀.reindex (finCongr hfin)
  have hb : M.IsMinkowskiReduced b := isMinkowskiReduced_reindex hfin hb₀
  let H : Matrix (Fin 3) (Fin 3) ℤ := M.gramMatrix b
  have hHs : H.IsSymm := M.isSymm_gramMatrix b
  have hHdet : H.det = 225 := by
    rw [← TauCeti.IntegralLattice.gramDet_def, ← M.determinant_eq_gramDet b, hdetM]
  let a := H 0 0; let b_ := H 1 1; let c := H 2 2
  let d := H 0 1; let e := H 0 2; let f := H 1 2
  have ha : 1 ≤ a := by
    dsimp only [a, H]
    rw [TauCeti.IntegralLattice.gramMatrix_apply, ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hM_pos.posDef_integralNorm (b 0) (b.ne_zero 0)
  have hmono := hb.monotone_integralNorm
  have hab : a ≤ b_ := by
    dsimp only [a, b_, H]
    simp only [TauCeti.IntegralLattice.gramMatrix_apply,
      ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hmono (by decide : (0 : Fin 3) ≤ 1)
  have hbc : b_ ≤ c := by
    dsimp only [b_, c, H]
    simp only [TauCeti.IntegralLattice.gramMatrix_apply,
      ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hmono (by decide : (1 : Fin 3) ≤ 2)
  have hd : 2 * |d| ≤ a := by
    dsimp only [a, d, H]
    simp only [TauCeti.IntegralLattice.gramMatrix_apply,
      ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hb.two_mul_abs_integralForm_le (by decide : (0 : Fin 3) ≠ 1)
  have he : 2 * |e| ≤ a := by
    dsimp only [a, e, H]
    simp only [TauCeti.IntegralLattice.gramMatrix_apply,
      ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hb.two_mul_abs_integralForm_le (by decide : (0 : Fin 3) ≠ 2)
  have hf : 2 * |f| ≤ b_ := by
    dsimp only [b_, f, H]
    simp only [TauCeti.IntegralLattice.gramMatrix_apply,
      ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hb.two_mul_abs_integralForm_le (by decide : (1 : Fin 3) ≠ 2)
  have hdet_eq : a * b_ * c + 2 * d * e * f - a * f ^ 2 - b_ * e ^ 2 - c * d ^ 2 = 225 := by
    have h3 := Matrix.det_fin_three H
    rw [hHdet, hHs.apply 0 1, hHs.apply 0 2, hHs.apply 1 2] at h3
    dsimp only [a, b_, c, d, e, f]
    linear_combination -h3
  have hcomb : ∀ s₀ s₁ : ℤ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
      0 ≤ a + b_ + 2 * s₀ * s₁ * d + 2 * s₀ * e + 2 * s₁ * f := by
    intro s₀ s₁ hs₀ hs₁
    have hcoord : b.coord 2 (s₀ • b 0 + s₁ • b 1) = 0 := by
      simp [Module.Basis.coord_apply, Module.Basis.repr_self]
    have hle := hb.integralNorm_le_integralNorm_add 2 hcoord
    have hs₀2 : s₀ ^ 2 = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
    have hs₁2 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hexp : M.integralNorm (b 2 + (s₀ • b 0 + s₁ • b 1)) =
        c + a + b_ + 2 * s₀ * s₁ * d + 2 * s₀ * e + 2 * s₁ * f := by
      simp only [TauCeti.IntegralLattice.integralNorm_add,
        TauCeti.IntegralLattice.integralNorm_zsmul, map_add, map_zsmul, LinearMap.smul_apply,
        smul_eq_mul, M.isSymm_integralForm.eq (b 2) (b 0),
        M.isSymm_integralForm.eq (b 2) (b 1)]
      dsimp only [a, b_, c, d, e, f, H]
      simp only [TauCeti.IntegralLattice.gramMatrix_apply,
        TauCeti.IntegralLattice.integralNorm_apply]
      rw [hs₀2, hs₁2]
      ring
    rw [TauCeti.IntegralLattice.integralNorm_apply, ← TauCeti.IntegralLattice.gramMatrix_apply]
      at hle
    change c ≤ _ at hle
    linarith [hle, hexp]
  -- Step 3: Apply the 3-adic and 5-adic norm obstructions and classify the reduced Gram matrix.
  have hmod (x : M) : okMod35 (M.integralNorm x) := half_norm_mod_obstruction hL₁'M x
  have hm_a : okMod35 a := by
    dsimp only [a, H]
    rw [TauCeti.IntegralLattice.gramMatrix_apply, ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hmod (b 0)
  have hm_b : okMod35 b_ := by
    dsimp only [b_, H]
    rw [TauCeti.IntegralLattice.gramMatrix_apply, ← TauCeti.IntegralLattice.integralNorm_apply]
    exact hmod (b 1)
  have hnorm_sum2 (i j : Fin 3) (s : ℤ) :
      M.integralNorm (b i + s • b j) =
        M.integralNorm (b i) + s ^ 2 * M.integralNorm (b j) +
          2 * s * M.integralForm (b i) (b j) := by
    rw [TauCeti.IntegralLattice.integralNorm_add, TauCeti.IntegralLattice.integralNorm_zsmul,
      map_zsmul, smul_eq_mul]
    ring
  have hm_abp : okMod35 (a + b_ + 2 * d) := by
    have h := hmod (b 0 + (1 : ℤ) • b 1)
    rw [hnorm_sum2 0 1 1] at h
    simpa [a, b_, d, H, TauCeti.IntegralLattice.gramMatrix_apply,
      TauCeti.IntegralLattice.integralNorm_apply] using h
  have hm_abm : okMod35 (a + b_ - 2 * d) := by
    have h := hmod (b 0 + (-1 : ℤ) • b 1)
    rw [hnorm_sum2 0 1 (-1)] at h
    simpa [a, b_, d, H, TauCeti.IntegralLattice.gramMatrix_apply,
      TauCeti.IntegralLattice.integralNorm_apply, sub_eq_add_neg] using h
  have hm_bcp : okMod35 (b_ + c + 2 * f) := by
    have h := hmod (b 1 + (1 : ℤ) • b 2)
    rw [hnorm_sum2 1 2 1] at h
    simpa [b_, c, f, H, TauCeti.IntegralLattice.gramMatrix_apply,
      TauCeti.IntegralLattice.integralNorm_apply] using h
  have hclass := classify_reduced_det_225 ha hab hbc hd he hf hdet_eq hcomb hm_a hm_b
    hm_abp hm_abm hm_bcp
  -- Step 4: Match the doubled Gram matrix to `diagThreeFiveFifteenForm` or `genusMateForm`.
  have hM_gram : ((2 : ℤ) • M).gramMatrix b = (2 : ℤ) • H := M.gramMatrix_smul 2 b
  rw [TernaryForm.equiv_iff_nonempty_isometry, TernaryForm.equiv_iff_nonempty_isometry, hMg]
  rcases hclass with ⟨ha3, hb5, hc15, hd0, he0, hf0⟩ |
    ⟨ha2, hb8, hc15, hd1, he0, hf0⟩ |
    ⟨ha2, hb8, hc15, hd1, he0, hf0⟩
  · left
    have hH := eq_symm3_of_entries hHs ha3 hb5 hc15 hd0 he0 hf0
    have hgram : ((2 : ℤ) • M).gramMatrix b =
        diagThreeFiveFifteenForm.toIntegralLattice.gramMatrix
          diagThreeFiveFifteenForm.toIntegralLatticeBasis := by
      rw [hM_gram, hH, TernaryForm.gramMatrix_toIntegralLatticeBasis]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagThreeFiveFifteenForm, TernaryForm.gramMatrix_apply]
    exact ⟨TauCeti.IntegralLattice.Isometry.ofGramMatrixEq b
      diagThreeFiveFifteenForm.toIntegralLatticeBasis hgram⟩
  · right
    have hH := eq_symm3_of_entries hHs ha2 hb8 hc15 hd1 he0 hf0
    have hgram : ((2 : ℤ) • M).gramMatrix b =
        genusMateForm.toIntegralLattice.gramMatrix genusMateForm.toIntegralLatticeBasis := by
      rw [hM_gram, hH, TernaryForm.gramMatrix_toIntegralLatticeBasis]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [genusMateForm, TernaryForm.gramMatrix_apply]
    exact ⟨TauCeti.IntegralLattice.Isometry.ofGramMatrixEq b
      genusMateForm.toIntegralLatticeBasis hgram⟩
  · right
    let b' : Module.Basis (Fin 3) ℤ ↥((2 : ℤ) • M) := b.unitsSMul ![1, -1, 1]
    let s : Fin 3 → ℤ := ![1, -1, 1]
    have hb'_eq (i : Fin 3) : b' i = s i • b i := by
      fin_cases i <;> simp [b', s, Module.Basis.unitsSMul_apply, Units.smul_def]
    have hH := eq_symm3_of_entries hHs ha2 hb8 hc15 hd1 he0 hf0
    have hgram : ((2 : ℤ) • M).gramMatrix b' =
        genusMateForm.toIntegralLattice.gramMatrix genusMateForm.toIntegralLatticeBasis := by
      rw [TernaryForm.gramMatrix_toIntegralLatticeBasis]
      ext i j
      have hentry : ((2 : ℤ) • M).gramMatrix b' i j = s i * s j * ((2 : ℤ) • H) i j := by
        rw [← hM_gram, TauCeti.IntegralLattice.gramMatrix_apply,
          TauCeti.IntegralLattice.gramMatrix_apply, hb'_eq i, hb'_eq j, map_zsmul, map_zsmul,
          LinearMap.smul_apply]
        simp only [zsmul_eq_mul, Int.cast_id]; ring
      rw [hentry, hH]
      fin_cases i <;> fin_cases j <;> simp [s, genusMateForm, TernaryForm.gramMatrix_apply]
    exact ⟨TauCeti.IntegralLattice.Isometry.ofGramMatrixEq b'
      genusMateForm.toIntegralLatticeBasis hgram⟩

/-- Every positive integer `m` primitively represented over `ℤ_[p]` for every prime `p` by
`diagThreeFiveFifteenForm` (`3x^2 + 5y^2 + 15z^2`) is primitively represented over `ℤ` by either
`diagThreeFiveFifteenForm` or `genusMateForm` (`2x^2 + 8y^2 + 15z^2 - 2xy`). -/
theorem diagThreeFiveFifteen_or_genusMate_primitive_eval_eq {m : ℤ} (hm : 0 < m)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ v : Fin 3 → ℤ_[p],
      diagThreeFiveFifteenForm.evalOver v = (m : ℤ_[p]) ∧
      (IsUnit (v 0) ∨ IsUnit (v 1) ∨ IsUnit (v 2))) :
    (∃ w : Fin 3 → ℤ, diagThreeFiveFifteenForm.eval w = m ∧
      Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1) ∨
    (∃ w : Fin 3 → ℤ, genusMateForm.eval w = m ∧
      Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1) := by
  have hreal : ∃ v : Fin 3 → ℝ, diagThreeFiveFifteenForm.evalReal v = (m : ℝ) := by
    refine ⟨![Real.sqrt ((m : ℝ) / 3), 0, 0], ?_⟩
    rw [TernaryForm.evalReal_apply]
    simp only [diagThreeFiveFifteenForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨g, hgen, hw⟩ := diagThreeFiveFifteenForm.exists_sameGenus_primitive_eval_eq
    (by rw [diagThreeFiveFifteenForm_discriminant]; decide) hm.ne' hreal hloc
  rcases equiv_diagThreeFiveFifteen_or_genusMate_of_sameGenus g hgen with heq | heq
  · exact Or.inl (heq.exists_primitive_eval_eq hw)
  · exact Or.inr (heq.exists_primitive_eval_eq hw)

end TernaryIntegral
