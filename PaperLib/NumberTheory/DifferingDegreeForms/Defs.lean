module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonsingular Integer Forms, Two-Form Exponential Sums, and Torus Orthogonality

This module develops the foundational algebraic and harmonic-analytic objects for systems of two
homogeneous integer forms $F, G \in \mathbb{Z}[X_0, \dots, X_{n-1}]$ of differing degrees studied
via the two-dimensional Hardy--Littlewood circle method:

- Nonsingular homogeneous integer forms `MvPolynomial.IsNonsingularIntForm`, integer diagonal forms
  `MvPolynomial.diagonalIntForm`, the nonsingularity characterization for diagonal forms, and
  explicit positive and negative witnesses.
- The standard additive character `UnitAddCircle.stdExp` on $\mathbb{R}/\mathbb{Z}$, its group
  homomorphism laws, continuity, and character orthogonality with respect to Haar probability
  measure (`UnitAddCircle.integral_stdExp_zsmul`).
- Integer coordinate boxes `CircleMethod.intBoxFinset` and `CircleMethod.symmIntBox`, two-form
  exponential sums `CircleMethod.pairBoxExpSum` and `CircleMethod.pairExpSum`, the joint integer
  zero-counting function `CircleMethod.jointZeroCount`, and the two-dimensional torus orthogonality
  identity `CircleMethod.jointZeroCount_eq_integral_pairExpSum`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `MvPolynomial.IsNonsingularIntForm`, `MvPolynomial.IsNonsingularIntForm.ne_zero`,
  `MvPolynomial.IsNonsingularIntForm.totalDegree_eq`,
  `MvPolynomial.IsNonsingularIntForm.isAbsolutelyIrreducible_rat`: nonsingular homogeneous integer
  forms and their nonvanishing, total degree, and geometric irreducibility for $n \ge 3$.
- `MvPolynomial.diagonalIntForm`, `MvPolynomial.isNonsingularIntForm_diagonalIntForm`,
  `MvPolynomial.isNonsingularIntForm_diagonalIntForm_iff`,
  `MvPolynomial.isNonsingularIntForm_sum_pow`,
  `MvPolynomial.not_isNonsingularIntForm_X_zero_sq_fin_two`: integer diagonal forms, sharp
  nonsingularity criteria, and positive/singular witnesses.
- `UnitAddCircle.stdExp`, `UnitAddCircle.stdExp_coe`, `UnitAddCircle.continuous_stdExp`,
  `UnitAddCircle.integral_stdExp_zsmul`: additive character on `UnitAddCircle` and $1$-dimensional
  character orthogonality.
- `CircleMethod.intBoxFinset`, `CircleMethod.symmIntBox`, `CircleMethod.pairBoxExpSum`,
  `CircleMethod.pairExpSum`, `CircleMethod.jointZeroCount`,
  `CircleMethod.jointZeroCount_eq_integral_pairExpSum`: integer boxes, two-form exponential sums,
  and two-dimensional torus orthogonality.
-/

public section

open Finset MeasureTheory

namespace MvPolynomial

/-! ### Nonsingular homogeneous integer forms and diagonal forms -/

/-- A polynomial `G ∈ ℤ[X_0, …, X_{n-1}]` is a *nonsingular integer form of degree `d`* if it is
homogeneous of degree `d` and its scalar extension to `ℚ` defines a nonsingular geometric cone away
from the origin (`MvPolynomial.HasNonsingularCone`). -/
class IsNonsingularIntForm {n : ℕ} (d : ℕ) (G : MvPolynomial (Fin n) ℤ) : Prop where
  /-- `G` is homogeneous of degree `d`. -/
  isHomogeneous : G.IsHomogeneous d
  /-- The rational scalar extension of `G` has a nonsingular geometric cone away from `0`. -/
  hasNonsingularCone_rat : (G.map (Int.castRingHom ℚ)).HasNonsingularCone

/-- Definitional unfolding of `MvPolynomial.IsNonsingularIntForm`. -/
theorem isNonsingularIntForm_def {n : ℕ} (d : ℕ) (G : MvPolynomial (Fin n) ℤ) :
    G.IsNonsingularIntForm d ↔
      G.IsHomogeneous d ∧ (G.map (Int.castRingHom ℚ)).HasNonsingularCone :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Simplification characterization of `MvPolynomial.IsNonsingularIntForm`. -/
@[simp, grind =]
theorem isNonsingularIntForm_iff {n : ℕ} {d : ℕ} {G : MvPolynomial (Fin n) ℤ} :
    G.IsNonsingularIntForm d ↔
      G.IsHomogeneous d ∧ (G.map (Int.castRingHom ℚ)).HasNonsingularCone :=
  isNonsingularIntForm_def d G

/-- Every nonsingular integer form of degree `d ≥ 1` in `n ≥ 1` variables is nonzero. -/
theorem IsNonsingularIntForm.ne_zero {n d : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d)
    {G : MvPolynomial (Fin n) ℤ} [hG : G.IsNonsingularIntForm d] : G ≠ 0 := by
  intro h0
  let v : Fin n → AlgebraicClosure ℚ := fun _ ↦ 1
  have hv : v ≠ 0 := fun hv0 ↦
    one_ne_zero (congrFun hv0 ⟨0, hn⟩ : (1 : AlgebraicClosure ℚ) = 0)
  have hcone := hG.hasNonsingularCone_rat
  rw [h0, map_zero] at hcone
  obtain ⟨i, hi⟩ := hcone.exists_aeval_pderiv_ne_zero (AlgebraicClosure ℚ) v hv (map_zero _)
  exact hi (by simp)

/-- Every nonsingular integer form of degree `d ≥ 1` in `n ≥ 1` variables has total degree `d`. -/
theorem IsNonsingularIntForm.totalDegree_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : MvPolynomial (Fin n) ℤ} [hG : G.IsNonsingularIntForm d] : G.totalDegree = d :=
  hG.isHomogeneous.totalDegree (hG.ne_zero hn hd)

/-- A nonsingular integer form of degree `d ≥ 1` in `n + 1 ≥ 3` variables (`2 ≤ n`) is absolutely
irreducible after scalar extension to `ℚ`. -/
theorem IsNonsingularIntForm.isAbsolutelyIrreducible_rat {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {G : MvPolynomial (Fin (n + 1)) ℤ} [hG : G.IsNonsingularIntForm d] :
    (G.map (Int.castRingHom ℚ)).IsAbsolutelyIrreducible := by
  have := hG.hasNonsingularCone_rat
  exact HasNonsingularCone.isAbsolutelyIrreducible hn hd (hG.isHomogeneous.map _)

/-- The homogeneous integer diagonal form `∑ i : Fin n, C (c i) * X i ^ k` of degree `k` with
integer coefficient vector `c : Fin n → ℤ`. -/
noncomputable def diagonalIntForm (n k : ℕ) (c : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, C (c i) * X i ^ k

/-- Definitional unfolding of `MvPolynomial.diagonalIntForm`. -/
theorem diagonalIntForm_def (n k : ℕ) (c : Fin n → ℤ) :
    diagonalIntForm n k c = ∑ i : Fin n, C (c i) * X i ^ k := by rfl

/-- Bridge from `MvPolynomial.diagonalIntForm` to `MvPolynomial.diagonalForm`. -/
theorem diagonalIntForm_eq_diagonalForm (n k : ℕ) (c : Fin n → ℤ) :
    diagonalIntForm n k c = diagonalForm c k := by rfl

/-- Pointwise integer evaluation of `MvPolynomial.diagonalIntForm`. -/
@[simp, grind =]
theorem eval_diagonalIntForm (n k : ℕ) (c x : Fin n → ℤ) :
    eval x (diagonalIntForm n k c) = ∑ i : Fin n, c i * x i ^ k := by
  simp [diagonalIntForm_def]

/-- Algebra evaluation of `MvPolynomial.diagonalIntForm`. -/
@[simp, grind =]
theorem aeval_diagonalIntForm {R : Type*} [CommSemiring R] [Algebra ℤ R] (n k : ℕ)
    (c : Fin n → ℤ) (v : Fin n → R) :
    aeval v (diagonalIntForm n k c) = ∑ i : Fin n, algebraMap ℤ R (c i) * v i ^ k := by
  rw [diagonalIntForm_eq_diagonalForm, aeval_diagonalForm]

/-- Partial derivative of `MvPolynomial.diagonalIntForm` with respect to coordinate `i`. -/
@[simp, grind =]
theorem pderiv_diagonalIntForm (n k : ℕ) (c : Fin n → ℤ) (i : Fin n) :
    pderiv i (diagonalIntForm n k c) = C (c i * (k : ℤ)) * X i ^ (k - 1) :=
  pderiv_diagonalForm c k i

/-- Every integer diagonal form `diagonalIntForm n k c` is homogeneous of degree `k`. -/
theorem isHomogeneous_diagonalIntForm (n k : ℕ) (c : Fin n → ℤ) :
    (diagonalIntForm n k c).IsHomogeneous k :=
  isHomogeneous_diagonalForm c k

/-- Scalar extension of `diagonalIntForm n k c` to `ℚ` agrees with `diagonalForm` for the cast
coefficient vector `fun i ↦ (c i : ℚ)`. -/
theorem map_diagonalIntForm_eq_diagonalForm (n k : ℕ) (c : Fin n → ℤ) :
    (diagonalIntForm n k c).map (Int.castRingHom ℚ) = diagonalForm (fun i ↦ (c i : ℚ)) k := by
  rw [diagonalIntForm_eq_diagonalForm, map_diagonalForm]
  rfl

/-- For `k ≥ 1`, any integer diagonal form `diagonalIntForm n k c` with all coefficients `c i ≠ 0`
is a nonsingular integer form of degree `k`. -/
theorem isNonsingularIntForm_diagonalIntForm {n k : ℕ} (hk : 1 ≤ k) {c : Fin n → ℤ}
    (hc : ∀ i, c i ≠ 0) : (diagonalIntForm n k c).IsNonsingularIntForm k where
  isHomogeneous := isHomogeneous_diagonalIntForm n k c
  hasNonsingularCone_rat := by
    rw [map_diagonalIntForm_eq_diagonalForm]
    exact hasNonsingularCone_diagonalForm (Nat.cast_ne_zero.mpr (by omega))
      (fun i ↦ Int.cast_ne_zero.mpr (hc i))

/-- For degree `k ≥ 2`, the integer diagonal form `diagonalIntForm n k c` is nonsingular of degree
`k` if and only if every coefficient `c i` is nonzero. -/
theorem isNonsingularIntForm_diagonalIntForm_iff {n k : ℕ} (hk : 2 ≤ k) {c : Fin n → ℤ} :
    (diagonalIntForm n k c).IsNonsingularIntForm k ↔ ∀ i : Fin n, c i ≠ 0 := by
  refine ⟨fun h i₀ hci₀ ↦ ?_, isNonsingularIntForm_diagonalIntForm (by omega)⟩
  let v : Fin n → AlgebraicClosure ℚ := Pi.single i₀ 1
  have hv : v ≠ 0 := fun hv0 ↦
    (one_ne_zero : (1 : AlgebraicClosure ℚ) ≠ 0) (by simpa [v] using congrFun hv0 i₀)
  have hval : aeval v ((diagonalIntForm n k c).map (Int.castRingHom ℚ)) = 0 := by
    rw [map_diagonalIntForm_eq_diagonalForm, aeval_diagonalForm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [hci₀]
    · simp [v, Pi.single_eq_of_ne hi, zero_pow (by omega : k ≠ 0)]
  obtain ⟨j, hj⟩ :=
    h.hasNonsingularCone_rat.exists_aeval_pderiv_ne_zero (AlgebraicClosure ℚ) v hv hval
  apply hj
  rw [map_diagonalIntForm_eq_diagonalForm, pderiv_diagonalForm, map_mul, aeval_C, map_pow, aeval_X]
  rcases eq_or_ne j i₀ with rfl | hj0
  · simp [hci₀]
  · simp [v, Pi.single_eq_of_ne hj0, zero_pow (by omega : k - 1 ≠ 0)]

/-- Positive witness: for every `n : ℕ` and `k ≥ 1`, the sum of `k`-th powers
`∑ i : Fin n, X i ^ k` (`diagonalIntForm n k (fun _ ↦ 1)`) is a nonsingular integer form of
degree `k`. -/
theorem isNonsingularIntForm_sum_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (diagonalIntForm n k (fun _ ↦ 1)).IsNonsingularIntForm k :=
  isNonsingularIntForm_diagonalIntForm hk (fun _ ↦ one_ne_zero)

/-- Negative witness: the bivariate monomial `(X 0 ^ 2 : MvPolynomial (Fin 2) ℤ)` is homogeneous of
degree `2` and nonzero, yet is not a nonsingular integer form of degree `2` because `v = ![0, 1]`
annihilates both `X 0 ^ 2` and all its partial derivatives. -/
theorem not_isNonsingularIntForm_X_zero_sq_fin_two :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 ∧
      (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
      ¬ (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).IsNonsingularIntForm 2 := by
  have hdiag : (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = diagonalIntForm 2 2 ![1, 0] := by
    rw [diagonalIntForm_def, Fin.sum_univ_two]
    simp
  refine ⟨isHomogeneous_X_pow 0 2, pow_ne_zero 2 (X_ne_zero 0), ?_⟩
  rw [hdiag, isNonsingularIntForm_diagonalIntForm_iff (by omega)]
  intro hall
  exact hall (1 : Fin 2) rfl

end MvPolynomial

namespace UnitAddCircle

/-! ### Standard additive character and character orthogonality on `UnitAddCircle` -/

/-- The standard additive character `e(α) = exp(2πiα)` on `UnitAddCircle = ℝ / ℤ`, lifted from
`CircleMethod.stdExp` along `CircleMethod.stdExp_periodic`. -/
noncomputable def stdExp : UnitAddCircle → ℂ :=
  Function.Periodic.lift CircleMethod.stdExp_periodic

/-- Definitional unfolding of `UnitAddCircle.stdExp`. -/
theorem stdExp_def :
    UnitAddCircle.stdExp = Function.Periodic.lift CircleMethod.stdExp_periodic := by rfl

/-- Evaluation of `UnitAddCircle.stdExp` on a coerced real number `x : ℝ`. -/
@[simp, grind =]
theorem stdExp_coe (x : ℝ) : UnitAddCircle.stdExp (x : UnitAddCircle) = CircleMethod.stdExp x :=
  Function.Periodic.lift_coe CircleMethod.stdExp_periodic x

/-- Evaluation `e(0) = 1` on `UnitAddCircle`. -/
@[simp, grind =]
theorem stdExp_zero : UnitAddCircle.stdExp 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, stdExp_coe, CircleMethod.stdExp_zero]

/-- Additivity `e(α + β) = e(α) * e(β)` on `UnitAddCircle`. -/
theorem stdExp_add (α β : UnitAddCircle) :
    UnitAddCircle.stdExp (α + β) = UnitAddCircle.stdExp α * UnitAddCircle.stdExp β := by
  induction α using QuotientAddGroup.induction_on with | H x =>
  induction β using QuotientAddGroup.induction_on with | H y =>
  rw [← QuotientAddGroup.mk_add, stdExp_coe, stdExp_coe, stdExp_coe, CircleMethod.stdExp_add]

/-- Negation law `e(-α) = (e(α))⁻¹` on `UnitAddCircle`. -/
theorem stdExp_neg (α : UnitAddCircle) :
    UnitAddCircle.stdExp (-α) = (UnitAddCircle.stdExp α)⁻¹ := by
  induction α using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_neg, stdExp_coe, stdExp_coe, CircleMethod.stdExp_neg]

/-- Subtraction law `e(α - β) = e(α) / e(β)` on `UnitAddCircle`. -/
theorem stdExp_sub (α β : UnitAddCircle) :
    UnitAddCircle.stdExp (α - β) = UnitAddCircle.stdExp α / UnitAddCircle.stdExp β := by
  induction α using QuotientAddGroup.induction_on with | H x =>
  induction β using QuotientAddGroup.induction_on with | H y =>
  rw [← QuotientAddGroup.mk_sub, stdExp_coe, stdExp_coe, stdExp_coe, CircleMethod.stdExp_sub]

/-- Natural-multiple law `e(n • α) = e(α) ^ n` on `UnitAddCircle`. -/
theorem stdExp_nsmul (n : ℕ) (α : UnitAddCircle) :
    UnitAddCircle.stdExp (n • α) = UnitAddCircle.stdExp α ^ n := by
  induction α using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, stdExp_coe, stdExp_coe,
    CircleMethod.stdExp_nat_mul]

/-- Integer-multiple law `e(m • α) = e(α) ^ m` on `UnitAddCircle`. -/
theorem stdExp_zsmul (m : ℤ) (α : UnitAddCircle) :
    UnitAddCircle.stdExp (m • α) = UnitAddCircle.stdExp α ^ m := by
  induction α using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, stdExp_coe, stdExp_coe,
    CircleMethod.stdExp_int_mul]

/-- Unit modulus `‖e(α)‖ = 1` on `UnitAddCircle`. -/
@[simp, grind =]
theorem norm_stdExp (α : UnitAddCircle) : ‖UnitAddCircle.stdExp α‖ = 1 := by
  induction α using QuotientAddGroup.induction_on with | H x =>
  rw [stdExp_coe, CircleMethod.norm_stdExp]

/-- Continuity of `UnitAddCircle.stdExp`. -/
@[fun_prop]
theorem continuous_stdExp : Continuous UnitAddCircle.stdExp :=
  CircleMethod.continuous_stdExp.quotient_lift _

/-- Character orthogonality on `UnitAddCircle`: for every integer `m : ℤ`,
`∫ α : UnitAddCircle, e(m • α) = 1` if `m = 0` and `0` otherwise. -/
theorem integral_stdExp_zsmul (m : ℤ) :
    (∫ α : UnitAddCircle, UnitAddCircle.stdExp (m • α)) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [hm, ↓reduceIte]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let c : UnitAddCircle := ((1 / (2 * (m : ℝ)) : ℝ) : UnitAddCircle)
    have hmc : UnitAddCircle.stdExp (m • c) = -1 := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, stdExp_coe, CircleMethod.stdExp_def]
      have hexp : (2 * (Real.pi : ℂ) * Complex.I * ↑((m : ℝ) * (1 / (2 * (m : ℝ))))) =
          Real.pi * Complex.I := by
        push_cast
        field_simp
      rw [hexp, Complex.exp_pi_mul_I]
    refine integral_eq_zero_of_add_right_eq_neg (g := c) fun α ↦ ?_
    rw [zsmul_add, stdExp_add, hmc, mul_neg_one]

end UnitAddCircle

namespace CircleMethod

/-! ### Integer coordinate boxes, two-form exponential sums, and 2D torus orthogonality -/

/-- The finite integer coordinate box `∏ i : Fin n, [A i, B i] ∩ ℤ`. -/
def intBoxFinset (n : ℕ) (A B : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ Icc (A i) (B i)

/-- Definitional unfolding of `CircleMethod.intBoxFinset`. -/
theorem intBoxFinset_def (n : ℕ) (A B : Fin n → ℤ) :
    intBoxFinset n A B = Fintype.piFinset fun i ↦ Icc (A i) (B i) := by rfl

/-- Membership in `CircleMethod.intBoxFinset n A B` holds if and only if each coordinate `x i` lies
in `[A i, B i]`. -/
@[simp, grind =]
theorem mem_intBoxFinset_iff {n : ℕ} {A B x : Fin n → ℤ} :
    x ∈ intBoxFinset n A B ↔ ∀ i : Fin n, A i ≤ x i ∧ x i ≤ B i := by
  simp [intBoxFinset_def, Fintype.mem_piFinset, mem_Icc]

/-- Whenever `0 ≤ X` and every coordinate interval `[A i, B i]` lies inside `[-X, X]`, the box
`intBoxFinset n A B` has cardinality at most `(2 * ⌊X⌋₊ + 1) ^ n`. -/
theorem card_intBoxFinset_le {n : ℕ} {A B : Fin n → ℤ} {X : ℝ} (hX : 0 ≤ X)
    (hAB : ∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) :
    #(intBoxFinset n A B) ≤ (2 * ⌊X⌋₊ + 1) ^ n := by
  have hsub : intBoxFinset n A B ⊆
      Fintype.piFinset fun _ : Fin n ↦ Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ) := by
    intro x hx
    rw [mem_intBoxFinset_iff] at hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_Icc]
    have hfl : (⌊X⌋₊ : ℤ) = ⌊X⌋ := Int.natCast_floor_eq_floor hX
    have hlo : -(⌊X⌋ : ℤ) ≤ x i := by
      rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]
      exact (hAB i).1.trans (Int.cast_le.mpr (hx i).1)
    have hhi : x i ≤ ⌊X⌋ :=
      Int.le_floor.mpr ((Int.cast_le.mpr (hx i).2).trans (hAB i).2)
    omega
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  exact Nat.pow_le_pow_left (by omega) n

/-- The symmetric integer box `[-X, X]^n ∩ ℤ^n`, realized as
`intBoxFinset n (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋)`. -/
noncomputable def symmIntBox (n : ℕ) (X : ℝ) : Finset (Fin n → ℤ) :=
  intBoxFinset n (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋)

/-- Definitional unfolding of `CircleMethod.symmIntBox`. -/
theorem symmIntBox_def (n : ℕ) (X : ℝ) :
    symmIntBox n X = intBoxFinset n (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋) := by rfl

/-- Membership in `CircleMethod.symmIntBox n X` holds if and only if `|(x i : ℝ)| ≤ X` for every
coordinate `i : Fin n` (unconditionally for all `n : ℕ` and `X : ℝ`). -/
@[simp, grind =]
theorem mem_symmIntBox_iff {n : ℕ} {X : ℝ} {x : Fin n → ℤ} :
    x ∈ symmIntBox n X ↔ ∀ i : Fin n, |(x i : ℝ)| ≤ X := by
  rw [symmIntBox_def, mem_intBoxFinset_iff]
  refine forall_congr' fun i ↦ ?_
  rw [neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, neg_le, abs_le]

/-- When `1 ≤ n` and `X < 0`, the symmetric integer box `symmIntBox n X` is empty. -/
theorem symmIntBox_eq_empty_of_neg {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (hX : X < 0) :
    symmIntBox n X = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have h0 := (mem_symmIntBox_iff.mp hx) ⟨0, hn⟩
  linarith [abs_nonneg (x ⟨0, hn⟩ : ℝ)]

/-- When `0 ≤ X`, `symmIntBox n X` has cardinality `(2 * ⌊X⌋₊ + 1) ^ n`. -/
theorem card_symmIntBox_of_nonneg (n : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    #(symmIntBox n X) = (2 * ⌊X⌋₊ + 1) ^ n := by
  rw [symmIntBox_def, intBoxFinset_def, Fintype.card_piFinset_const, Int.card_Icc,
    ← Int.natCast_floor_eq_floor hX]
  congr 1
  omega

/-- Two-form exponential sum
`S_{F, G}(A, B; α) = ∑ x ∈ intBoxFinset n A B, e(F(x) • α.1 + G(x) • α.2)` over a general integer
box `∏ i, [A i, B i]` at `α : UnitAddCircle × UnitAddCircle`. -/
noncomputable def pairBoxExpSum {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (A B : Fin n → ℤ)
    (α : UnitAddCircle × UnitAddCircle) : ℂ :=
  ∑ x ∈ intBoxFinset n A B,
    UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2)

/-- Definitional unfolding of `CircleMethod.pairBoxExpSum`. -/
theorem pairBoxExpSum_def {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (A B : Fin n → ℤ)
    (α : UnitAddCircle × UnitAddCircle) :
    pairBoxExpSum F G A B α =
      ∑ x ∈ intBoxFinset n A B,
        UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2) := by rfl

/-- Evaluation of `CircleMethod.pairBoxExpSum` on real frequencies `(α₁, α₂) : ℝ × ℝ` coerced to
`UnitAddCircle × UnitAddCircle`. -/
theorem pairBoxExpSum_coe {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (A B : Fin n → ℤ)
    (α₁ α₂ : ℝ) :
    pairBoxExpSum F G A B ((α₁ : UnitAddCircle), (α₂ : UnitAddCircle)) =
      ∑ x ∈ intBoxFinset n A B,
        CircleMethod.stdExp (α₁ * (MvPolynomial.eval x F : ℝ) +
          α₂ * (MvPolynomial.eval x G : ℝ)) := by
  rw [pairBoxExpSum_def]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
    UnitAddCircle.stdExp_coe]
  simp only [zsmul_eq_mul]
  congr 1
  ring

/-- Continuity of `CircleMethod.pairBoxExpSum F G A B` on `UnitAddCircle × UnitAddCircle`. -/
@[fun_prop]
theorem continuous_pairBoxExpSum {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (A B : Fin n → ℤ) :
    Continuous (pairBoxExpSum F G A B) := by
  rw [show pairBoxExpSum F G A B = fun α : UnitAddCircle × UnitAddCircle ↦
    ∑ x ∈ intBoxFinset n A B,
      UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2) from
    funext (pairBoxExpSum_def F G A B)]
  fun_prop

/-- Trivial triangle-inequality bound `‖pairBoxExpSum F G A B α‖ ≤ #(intBoxFinset n A B)`. -/
theorem norm_pairBoxExpSum_le_card {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (A B : Fin n → ℤ)
    (α : UnitAddCircle × UnitAddCircle) :
    ‖pairBoxExpSum F G A B α‖ ≤ (#(intBoxFinset n A B) : ℝ) :=
  (norm_sum_le _ _).trans_eq (by simp)

/-- Symmetric-box two-form exponential sum `S(X; α)` over `[-X, X]^n ∩ ℤ^n`. -/
noncomputable def pairExpSum {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ)
    (α : UnitAddCircle × UnitAddCircle) : ℂ :=
  pairBoxExpSum F G (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋) α

/-- Definitional unfolding of `CircleMethod.pairExpSum`. -/
theorem pairExpSum_def {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ)
    (α : UnitAddCircle × UnitAddCircle) :
    pairExpSum F G X α = pairBoxExpSum F G (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋) α := by rfl

/-- Expression of `CircleMethod.pairExpSum` as a sum over `CircleMethod.symmIntBox n X`. -/
theorem pairExpSum_eq_sum_symmIntBox {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ)
    (α : UnitAddCircle × UnitAddCircle) :
    pairExpSum F G X α =
      ∑ x ∈ symmIntBox n X,
        UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2) := by rfl

/-- Continuity of `CircleMethod.pairExpSum F G X` on `UnitAddCircle × UnitAddCircle`. -/
@[fun_prop]
theorem continuous_pairExpSum {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ) :
    Continuous (pairExpSum F G X) :=
  continuous_pairBoxExpSum F G (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋)

/-- Number of joint integer zeros `x ∈ [-X, X]^n ∩ ℤ^n` satisfying `F(x) = 0` and `G(x) = 0`. -/
noncomputable def jointZeroCount {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ) : ℕ :=
  #((symmIntBox n X).filter fun x ↦ MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0)

/-- Definitional unfolding of `CircleMethod.jointZeroCount`. -/
theorem jointZeroCount_def {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ) :
    jointZeroCount F G X =
      #((symmIntBox n X).filter fun x ↦ MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0) := by
  rfl

/-- Two-dimensional torus orthogonality identity: integrating `pairExpSum F G X` over the compact
probability torus `UnitAddCircle × UnitAddCircle` recovers `jointZeroCount F G X`. -/
theorem jointZeroCount_eq_integral_pairExpSum {n : ℕ} (F G : MvPolynomial (Fin n) ℤ) (X : ℝ) :
    (jointZeroCount F G X : ℂ) = ∫ α : UnitAddCircle × UnitAddCircle, pairExpSum F G X α := by
  have hcont : ∀ x ∈ symmIntBox n X, Continuous (fun α : UnitAddCircle × UnitAddCircle ↦
      UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2)) :=
    fun _ _ ↦ by fun_prop
  have hint : ∀ x ∈ symmIntBox n X, Integrable (fun α : UnitAddCircle × UnitAddCircle ↦
      UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2)) :=
    fun x hx ↦ (hcont x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ x : Fin n → ℤ,
      (∫ α : UnitAddCircle × UnitAddCircle,
          UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2)) =
        if MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0 then 1 else 0 := by
    intro x
    simp_rw [UnitAddCircle.stdExp_add]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun y ↦ UnitAddCircle.stdExp (MvPolynomial.eval x F • y))
        (fun y ↦ UnitAddCircle.stdExp (MvPolynomial.eval x G • y)),
      UnitAddCircle.integral_stdExp_zsmul, UnitAddCircle.integral_stdExp_zsmul]
    by_cases hFx : MvPolynomial.eval x F = 0 <;> by_cases hGx : MvPolynomial.eval x G = 0 <;>
      simp [hFx, hGx]
  calc
    (jointZeroCount F G X : ℂ) =
        ∑ x ∈ symmIntBox n X,
          (if MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0 then (1 : ℂ) else 0) := by
      rw [jointZeroCount_def, sum_boole]
    _ = ∑ x ∈ symmIntBox n X, ∫ α : UnitAddCircle × UnitAddCircle,
          UnitAddCircle.stdExp (MvPolynomial.eval x F • α.1 + MvPolynomial.eval x G • α.2) :=
        sum_congr rfl fun x _ ↦ (hterm x).symm
    _ = ∫ α : UnitAddCircle × UnitAddCircle, pairExpSum F G X α := by
        simp_rw [pairExpSum_eq_sum_symmIntBox]
        exact (integral_finsetSum _ hint).symm

end CircleMethod
