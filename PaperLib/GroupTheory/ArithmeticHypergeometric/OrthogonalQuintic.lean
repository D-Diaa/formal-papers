module

public import PaperLib.GroupTheory.SpecificGroups.HypergeometricGroup
public import PaperLib.GroupTheory.ArithmeticHypergeometric.Defs
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

import PaperLib.LinearAlgebra.Matrix.CompanionInvariantSubspace
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Definite Orthogonal Arithmeticity and Quintic Mirror Symplectic Polarization

Finiteness, automatic form-arithmeticity, and Minkowski torsion divisibility for definite integral
orthogonal groups; the rank-`2` hexagonal reflection hypergeometric witness; and the unimodular
symplectic polarization, Darboux isomorphism to `Sp_4(ℤ)`, and mod-`5` cyclic collapse of the Dwork
quintic mirror fourfold monodromy group:

- **Definite integral quadratic forms**: on finite `α`, `Q : Matrix α α ℤ` is positive definite iff
  `Q.map (Int.cast : ℤ → ℝ)` is (`Matrix.posDef_map_intCast_real_iff`); when `Q.PosDef`, every
  `Matrix.quadraticSublevelSet Q C` is finite (`Matrix.PosDef.finite_quadraticSublevelSet`,
  separated by `Matrix.infinite_quadraticSublevelSet_JFin_one_zero`), `formIsometrySubgroup Q` is
  finite, and every `Γ ≤ formIsometrySubgroup Q` is finite, form-arithmetic, and has cardinality
  dividing `Nat.card (GL α (ZMod m))` for `m ≥ 3`.
- **Hexagonal witness**: for `f = Polynomial.cyclotomic 3 ℤ` and `g = X ^ 2 - 1`, `(f, g)` is
  coprime over `ℚ` with opposite reciprocity signs (`±1`), preserving
  `Matrix.hexagonalCartanForm = CartanMatrix.A 2`; `leveltOne` is a reflection of determinant `-1`,
  and `hypergeometricGroup 1 f g` is the `A_2` Weyl group of order `6` (index `2` in
  `formIsometrySubgroup hexagonalCartanForm` of order `12`), form-arithmetic yet non-arithmetic.
- **Quintic mirror polarization**: for `f = (X - 1 : ℤ[X]) ^ 4` and `g = cyclotomic 5 ℤ`,
  `hypergeometricGroup 3 f g` preserves `Matrix.quinticMirrorForm` (unique up to `ℚ`-scalars),
  `Matrix.quinticDarbouxGL⁻¹` conjugates `formIsometrySubgroup quinticMirrorForm` onto
  `TauCeti.GLSymplecticFin 2 ℤ`, and mod `5` `hypergeometricGroup 3 f g` is cyclic of order `5`.

## Main declarations

- `Matrix.posDef_map_intCast_real_iff`, `Matrix.quadraticSublevelSet`,
  `Matrix.PosDef.finite_quadraticSublevelSet`, `Matrix.infinite_quadraticSublevelSet_JFin_one_zero`,
  `Matrix.PosDef.finite_formIsometrySubgroup`, `Matrix.PosDef.finite_of_le_formIsometrySubgroup`,
  `Matrix.PosDef.isFormArithmetic_of_le_formIsometrySubgroup`,
  `Matrix.PosDef.card_dvd_card_zmod_of_le_formIsometrySubgroup`.
- `Matrix.hexagonalCartanForm`, `Matrix.hexagonalCartanForm_eq_cartanMatrix_A_two`,
  `Matrix.posDef_hexagonalCartanForm`, `Matrix.isCoprime_hexagonal_rat`,
  `Matrix.hypergeometricGroup_hexagonal_le_formIsometrySubgroup`, `Matrix.coe_leveltOne_hexagonal`,
  `Matrix.det_leveltOne_hexagonal`, `Matrix.leveltOne_hexagonal_sq`,
  `Matrix.finite_hypergeometricGroup_hexagonal`,
  `Matrix.isFormArithmetic_hypergeometricGroup_hexagonal`,
  `Matrix.natCard_formIsometrySubgroup_hexagonalCartanForm`,
  `Matrix.natCard_hypergeometricGroup_hexagonal`,
  `Matrix.index_hypergeometricGroup_hexagonal_subgroupOf`,
  `Matrix.neg_one_notMem_hypergeometricGroup_hexagonal`,
  `Matrix.not_isArithmeticSubgroup_hypergeometricGroup_hexagonal`.
- `Matrix.quinticMirrorForm`, `Matrix.quinticDarbouxGL`, `Matrix.quinticMirrorFormIsometryMulEquiv`,
  `Matrix.hypergeometricGroup_quinticMirror_le_formIsometrySubgroup`,
  `Matrix.existsUnique_quinticMirrorForm_rat`,
  `Matrix.transpose_quinticDarbouxGL_mul_quinticMirrorForm_mul`,
  `Matrix.map_conj_quinticDarbouxGL_inv_formIsometrySubgroup`,
  `Matrix.map_conj_quinticDarbouxGL_inv_hypergeometricGroup_quinticMirror_le`,
  `Matrix.coe_leveltOne_quinticMirror`,
  `Matrix.leveltOne_quinticMirror_mem_principalCongruenceSubgroupZMod`,
  `Matrix.map_zmod_five_leveltOne_quinticMirror`,
  `Matrix.map_zmod_five_companionGL_quinticMirror_eq`,
  `Matrix.map_zmod_five_hypergeometricGroup_quinticMirror_eq_zpowers`,
  `Matrix.isCyclic_map_zmod_five_hypergeometricGroup_quinticMirror`,
  `Matrix.orderOf_map_zmod_five_companionGL_cyclotomic_five`,
  `Matrix.natCard_map_zmod_five_hypergeometricGroup_quinticMirror`.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial Matrix

namespace Matrix

/-! ### Definite integral quadratic forms and orthogonal arithmeticity -/

section PosDefReal

variable {α : Type*} [Finite α]

/-- An integer Gram matrix `Q : Matrix α α ℤ` on a finite index type is positive definite over `ℤ`
if and only if its real cast `Q.map (Int.cast : ℤ → ℝ)` is positive definite over `ℝ`. -/
theorem posDef_map_intCast_real_iff {Q : Matrix α α ℤ} :
    (Q.map (Int.cast : ℤ → ℝ)).PosDef ↔ Q.PosDef := by
  rw [show Q.map (Int.cast : ℤ → ℝ) = (Q.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) by
    ext i j; simp, TauCeti.Matrix.posDef_map_ratCast_iff, TauCeti.Matrix.posDef_map_intCast_iff]

end PosDefReal

section QuadraticSublevelSet

variable {α : Type*} [Fintype α]

/-- The integral quadratic sublevel set `{z : α → ℤ | z ⬝ᵥ (Q *ᵥ z) ≤ C}` associated to an integer
Gram matrix `Q : Matrix α α ℤ` and bound `C : ℤ`. -/
def quadraticSublevelSet (Q : Matrix α α ℤ) (C : ℤ) : Set (α → ℤ) :=
  {z : α → ℤ | z ⬝ᵥ (Q *ᵥ z) ≤ C}

/-- Definitional unfolding of `Matrix.quadraticSublevelSet`. -/
lemma quadraticSublevelSet_def (Q : Matrix α α ℤ) (C : ℤ) :
    Q.quadraticSublevelSet C = {z : α → ℤ | z ⬝ᵥ (Q *ᵥ z) ≤ C} := (rfl)

/-- Membership characterization for `Matrix.quadraticSublevelSet`. -/
@[simp, grind =]
theorem mem_quadraticSublevelSet_iff {Q : Matrix α α ℤ} {C : ℤ} {z : α → ℤ} :
    z ∈ Q.quadraticSublevelSet C ↔ z ⬝ᵥ (Q *ᵥ z) ≤ C := (Iff.rfl)

/-- For any positive definite integer matrix `Q : Matrix α α ℤ` and integer bound `C : ℤ`, the
integral quadratic sublevel set `Q.quadraticSublevelSet C` is finite. -/
theorem PosDef.finite_quadraticSublevelSet {Q : Matrix α α ℤ} (hQ : Q.PosDef) (C : ℤ) :
    (Q.quadraticSublevelSet C).Finite := by
  classical
  rw [show Q.quadraticSublevelSet C = {z : α → ℤ | Q.toQuadraticForm' z ≤ C} by
    ext z; rw [mem_quadraticSublevelSet_iff, Set.mem_ofPred_eq, Matrix.toQuadraticForm'_apply]]
  exact hQ.toQuadraticForm'.finite_setOf_apply_le C

end QuadraticSublevelSet

/-- Without positive definiteness, `(TauCeti.JFin 1 ℤ).quadraticSublevelSet 0` is infinite. -/
theorem infinite_quadraticSublevelSet_JFin_one_zero :
    ((TauCeti.JFin 1 ℤ).quadraticSublevelSet 0).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ (![n, 0] : Fin (1 + 1) → ℤ))
    (fun _ _ hmn ↦ congrFun hmn 0) fun n ↦ by
      rw [mem_quadraticSublevelSet_iff, TauCeti.dotProduct_JFin_mulVec_self (m := 1) (R := ℤ)]

private lemma dotProduct_col_mulVec {α R : Type*} [Fintype α] [CommRing R]
    (M Q : Matrix α α R) (j : α) :
    (fun i ↦ M i j) ⬝ᵥ (Q *ᵥ fun i ↦ M i j) = (Mᵀ * Q * M) j j := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

section DefiniteFormIsometry

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For any positive definite integer matrix `Q : Matrix α α ℤ`, the integral form-isometry
subgroup `GeneralLinearGroup.formIsometrySubgroup Q ≤ GL α ℤ` is finite. -/
theorem PosDef.finite_formIsometrySubgroup {Q : Matrix α α ℤ} (hQ : Q.PosDef) :
    Finite (GeneralLinearGroup.formIsometrySubgroup Q) := by
  have : ∀ j : α, Finite ↥(Q.quadraticSublevelSet (Q j j)) :=
    fun j ↦ (hQ.finite_quadraticSublevelSet (Q j j)).to_subtype
  refine Finite.of_injective
    (fun (g : GeneralLinearGroup.formIsometrySubgroup Q) (j : α) ↦
      (⟨fun i ↦ (g.1 : Matrix α α ℤ) i j, ?_⟩ : Q.quadraticSublevelSet (Q j j)))
    fun g₁ g₂ h ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦
      congrFun (congrArg Subtype.val (congrFun h j)) i))
  rw [mem_quadraticSublevelSet_iff, dotProduct_col_mulVec,
    GeneralLinearGroup.mem_formIsometrySubgroup_iff.mp g.2]

/-- Every subgroup `Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q` of a positive definite integer
form `Q : Matrix α α ℤ` is finite. -/
theorem PosDef.finite_of_le_formIsometrySubgroup {Q : Matrix α α ℤ} (hQ : Q.PosDef)
    {Γ : Subgroup (GL α ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q) : Finite Γ :=
  let _ := hQ.finite_formIsometrySubgroup
  Finite.of_injective (Subgroup.inclusion hΓ) (Subgroup.inclusion_injective hΓ)

/-- Every subgroup `Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q` of a positive definite integer
form `Q : Matrix α α ℤ` is automatically form-arithmetic relative to `Q`. -/
theorem PosDef.isFormArithmetic_of_le_formIsometrySubgroup {Q : Matrix α α ℤ} (hQ : Q.PosDef)
    {Γ : Subgroup (GL α ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    GeneralLinearGroup.IsFormArithmetic Q Γ :=
  let _ := hQ.finite_formIsometrySubgroup
  GeneralLinearGroup.isFormArithmetic_iff.mpr ⟨hΓ, Subgroup.finiteIndex_of_finite_quotient⟩

/-- **Minkowski divisibility**: for `Q.PosDef`, `Γ ≤ formIsometrySubgroup Q`, and `3 ≤ m`,
`Nat.card Γ` divides `Nat.card (GL α (ZMod m))`. -/
theorem PosDef.card_dvd_card_zmod_of_le_formIsometrySubgroup {Q : Matrix α α ℤ} (hQ : Q.PosDef)
    {Γ : Subgroup (GL α ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {m : ℕ} (hm : 3 ≤ m) : Nat.card Γ ∣ Nat.card (GL α (ZMod m)) :=
  let _ := hQ.finite_of_le_formIsometrySubgroup hΓ
  GeneralLinearGroup.card_subgroup_dvd_card_zmod hm Γ

end DefiniteFormIsometry

/-! ### Arithmetic hexagonal reflection hypergeometric group -/

/-- The symmetric `A_2` root-lattice Cartan matrix `[[2, -1], [-1, 2]]` over `ℤ`. -/
def hexagonalCartanForm : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]

/-- Definitional unfolding of `Matrix.hexagonalCartanForm`. -/
lemma hexagonalCartanForm_def : hexagonalCartanForm = Matrix.of ![![2, -1], ![-1, 2]] := (rfl)

/-- Coordinate evaluation of `Matrix.hexagonalCartanForm`. -/
theorem hexagonalCartanForm_apply (i j : Fin 2) :
    hexagonalCartanForm i j = Matrix.of ![![2, -1], ![-1, 2]] i j := (rfl)

/-- Every diagonal entry of `Matrix.hexagonalCartanForm` equals `2`. -/
@[simp]
theorem hexagonalCartanForm_apply_self (i : Fin 2) : hexagonalCartanForm i i = 2 := by
  fin_cases i <;> decide

/-- `Matrix.hexagonalCartanForm` coincides with Mathlib's rank-`2` type-`A` Cartan matrix
`CartanMatrix.A 2`. -/
theorem hexagonalCartanForm_eq_cartanMatrix_A_two : hexagonalCartanForm = CartanMatrix.A 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The symmetric `A_2` Cartan matrix `Matrix.hexagonalCartanForm` is positive definite over `ℤ`. -/
theorem posDef_hexagonalCartanForm : hexagonalCartanForm.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (hexagonalCartanForm *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [hexagonalCartanForm_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one]; ring
  rw [hq]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]

/-- Over `ℚ`, the third cyclotomic polynomial `cyclotomic 3 ℤ` and `X ^ 2 - 1` are coprime. -/
theorem isCoprime_hexagonal_rat :
    IsCoprime ((Polynomial.cyclotomic 3 ℤ).map (Int.castRingHom ℚ))
      ((X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  rw [Polynomial.map_cyclotomic_int, Polynomial.cyclotomic_three,
    show (X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 2 - 1 by simp]
  refine ⟨C (1 / 3 : ℚ) * (2 - X), C (1 / 3 : ℚ) * (X - 1), ?_⟩
  have hpoly : C (1 / 3 : ℚ) * (2 - X) * (X ^ 2 + X + 1) +
      C (1 / 3 : ℚ) * (X - 1) * (X ^ 2 - 1) = C (1 / 3 : ℚ) * (3 : ℚ[X]) := by ring
  rw [hpoly, show (3 : ℚ[X]) = C (3 : ℚ) by simpa using (C_eq_natCast 3).symm, ← map_mul]
  norm_num

/-- `Polynomial.cyclotomic 3 ℤ` is `(2, 1)`-sign-reciprocal over `ℤ`. -/
theorem isSignReciprocal_cyclotomic_three_int :
    (Polynomial.cyclotomic 3 ℤ).IsSignReciprocal 2 1 :=
  (by decide : Nat.totient 3 = 2) ▸
    Polynomial.isSignReciprocal_cyclotomic (R := ℤ) (by decide : 3 ≠ 1)

/-- `Polynomial.cyclotomic 3 ℤ` has constant value `eval 0 = 1`. -/
theorem eval_zero_cyclotomic_three_int : (Polynomial.cyclotomic 3 ℤ).eval 0 = 1 :=
  coeff_zero_eq_eval_zero (cyclotomic 3 ℤ) ▸ cyclotomic_coeff_zero ℤ (by decide : 1 < 3)

/-- `X ^ 2 - 1 : ℤ[X]` is `(2, -1)`-sign-reciprocal over `ℤ`. -/
theorem isSignReciprocal_X_sq_sub_one_int : (X ^ 2 - 1 : ℤ[X]).IsSignReciprocal 2 (-1) :=
  Polynomial.isSignReciprocal_X_pow_sub_one (by decide : 1 ≤ 2)

/-- `X ^ 2 - 1 : ℤ[X]` has constant value `eval 0 = -1`. -/
theorem eval_zero_X_sq_sub_one_int : (X ^ 2 - 1 : ℤ[X]).eval 0 = -1 := by norm_num

private lemma companion_cyclotomic_three_int :
    companion 2 (Polynomial.cyclotomic 3 ℤ) = Matrix.of ![![0, -1], ![1, -1]] := by
  rw [Polynomial.cyclotomic_three ℤ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [companion_apply, coeff_X_pow, coeff_X, coeff_one]

private lemma companion_X_sq_sub_one_int :
    companion 2 (X ^ 2 - 1 : ℤ[X]) = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [companion_apply, coeff_X_pow, coeff_one]

/-- The hexagonal monodromy group `hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1)` preserves
`Matrix.hexagonalCartanForm`. -/
theorem hypergeometricGroup_hexagonal_le_formIsometrySubgroup
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg ≤
      GeneralLinearGroup.formIsometrySubgroup hexagonalCartanForm := by
  rw [hypergeometricGroup_def, Subgroup.closure_le, Set.pair_subset_iff]
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_companionGL,
      companion_cyclotomic_three_int, hexagonalCartanForm_def]; decide
  · rw [SetLike.mem_coe, GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_companionGL,
      companion_X_sq_sub_one_int, hexagonalCartanForm_def]; decide

/-- Explicit matrix formula for the local monodromy generator `leveltOne` at `1` of the hexagonal
pair `(cyclotomic 3 ℤ, X ^ 2 - 1)`: `[[1, -1], [0, -1]]`. -/
theorem coe_leveltOne_hexagonal
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    (leveltOne 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, -1], ![0, -1]] := by
  rw [coe_leveltOne, companion_X_sq_sub_one_int]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [companionInv_apply, coeff_X_pow, coeff_X, coeff_one, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- For the hexagonal pair `(cyclotomic 3 ℤ, X ^ 2 - 1)`, `leveltOne` has determinant `-1`. -/
theorem det_leveltOne_hexagonal
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    (leveltOne 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg : Matrix (Fin 2) (Fin 2) ℤ).det =
      -1 :=
  det_leveltOne_of_coeff_zero_eq_neg hf hg (by
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_zero_cyclotomic_three_int,
      eval_zero_X_sq_sub_one_int, neg_neg])

/-- For the hexagonal pair `(cyclotomic 3 ℤ, X ^ 2 - 1)`, `leveltOne` is an involution
(`leveltOne ^ 2 = 1`). -/
theorem leveltOne_hexagonal_sq
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    leveltOne 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg ^ 2 = 1 :=
  leveltOne_sq_eq_one_of_coeff_zero_eq_neg hf hg (by
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_zero_cyclotomic_three_int,
      eval_zero_X_sq_sub_one_int, neg_neg])

/-- The hexagonal monodromy group `hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1)` is finite. -/
theorem finite_hypergeometricGroup_hexagonal
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    Finite (hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg) :=
  posDef_hexagonalCartanForm.finite_of_le_formIsometrySubgroup
    (hypergeometricGroup_hexagonal_le_formIsometrySubgroup hf hg)

/-- The hexagonal monodromy group `hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1)` is
form-arithmetic relative to `Matrix.hexagonalCartanForm`. -/
theorem isFormArithmetic_hypergeometricGroup_hexagonal
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    GeneralLinearGroup.IsFormArithmetic hexagonalCartanForm
      (hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg) :=
  posDef_hexagonalCartanForm.isFormArithmetic_of_le_formIsometrySubgroup
    (hypergeometricGroup_hexagonal_le_formIsometrySubgroup hf hg)

private lemma hexagonal_short_roots (z : Fin 2 → ℤ) :
    z ⬝ᵥ (hexagonalCartanForm *ᵥ z) = 2 ↔
      z = ![1, 0] ∨ z = ![-1, 0] ∨ z = ![0, 1] ∨ z = ![0, -1] ∨ z = ![1, 1] ∨ z = ![-1, -1] := by
  have hq : z ⬝ᵥ (hexagonalCartanForm *ᵥ z) = (z 0 - z 1) ^ 2 + z 0 ^ 2 + z 1 ^ 2 := by
    simp only [hexagonalCartanForm_def, dotProduct, mulVec, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one]; ring
  rw [hq]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide⟩
  have h0b : -1 ≤ z 0 ∧ z 0 ≤ 1 := ⟨by nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 1)],
    by nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 1)]⟩
  have h1b : -1 ≤ z 1 ∧ z 1 ≤ 1 := ⟨by nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 0)],
    by nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 0)]⟩
  have h0cases : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
  have h1cases : z 1 = -1 ∨ z 1 = 0 ∨ z 1 = 1 := by omega
  have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
  rw [hz]
  rcases h0cases with h0 | h0 | h0 <;> rcases h1cases with h1 | h1 | h1 <;>
    rw [h0, h1] at h ⊢ <;> first | omega | decide

private def hexagonalWeylFinset : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  { Matrix.of ![![1, 0], ![0, 1]], Matrix.of ![![0, -1], ![1, -1]],
    Matrix.of ![![-1, 1], ![-1, 0]], Matrix.of ![![0, 1], ![1, 0]],
    Matrix.of ![![-1, 0], ![-1, 1]], Matrix.of ![![1, -1], ![0, -1]] }

private def hexagonalIsometryFinset : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  hexagonalWeylFinset ∪ hexagonalWeylFinset.image (-·)

private lemma mem_hexagonalIsometryFinset_iff {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ hexagonalIsometryFinset ↔ Mᵀ * hexagonalCartanForm * M = hexagonalCartanForm := by
  refine ⟨fun hM ↦ by revert M hM; decide, fun hgM ↦ ?_⟩
  have hc0 : (fun i ↦ M i 0) ⬝ᵥ (hexagonalCartanForm *ᵥ fun i ↦ M i 0) = 2 := by
    rw [dotProduct_col_mulVec, hgM]; rfl
  have hc1 : (fun i ↦ M i 1) ⬝ᵥ (hexagonalCartanForm *ᵥ fun i ↦ M i 1) = 2 := by
    rw [dotProduct_col_mulVec, hgM]; rfl
  have h01 : (Mᵀ * hexagonalCartanForm * M) 0 1 = -1 := by rw [hgM]; rfl
  have hM_eq : M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases (hexagonal_short_roots (fun i ↦ M i 0)).mp hc0 with h0 | h0 | h0 | h0 | h0 | h0 <;>
    rcases (hexagonal_short_roots (fun i ↦ M i 1)).mp hc1 with h1 | h1 | h1 | h1 | h1 | h1
  all_goals
    rw [hM_eq, congrFun h0 0, congrFun h0 1, congrFun h1 0, congrFun h1 1] at h01 ⊢
    first | (exfalso; revert h01; decide) | decide

private lemma isUnit_det_of_mem_hexagonalIsometryFinset {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ hexagonalIsometryFinset) : IsUnit M.det := by
  rcases (by revert M hM; decide : M.det = 1 ∨ M.det = -1) with hd | hd <;>
    exact hd ▸ (by first | exact isUnit_one | exact isUnit_one.neg)

/-- The full integral orthogonal group `GeneralLinearGroup.formIsometrySubgroup hexagonalCartanForm`
of the `A_2` Cartan matrix has exact cardinality `12`. -/
theorem natCard_formIsometrySubgroup_hexagonalCartanForm :
    Nat.card (GeneralLinearGroup.formIsometrySubgroup hexagonalCartanForm) = 12 := by
  let f : GeneralLinearGroup.formIsometrySubgroup hexagonalCartanForm →
      hexagonalIsometryFinset := fun g ↦
    ⟨(g.1 : Matrix (Fin 2) (Fin 2) ℤ),
      mem_hexagonalIsometryFinset_iff.mpr (GeneralLinearGroup.mem_formIsometrySubgroup_iff.mp g.2)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun g₁ g₂ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)), fun ⟨M, hM⟩ ↦ ?_⟩
    let u : GL (Fin 2) ℤ := Matrix.nonsingInvUnit M (isUnit_det_of_mem_hexagonalIsometryFinset hM)
    have hu_coe : (u : Matrix (Fin 2) (Fin 2) ℤ) = M := rfl
    exact ⟨⟨u, GeneralLinearGroup.mem_formIsometrySubgroup_iff.mpr
      (hu_coe ▸ mem_hexagonalIsometryFinset_iff.mp hM)⟩, Subtype.ext hu_coe⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

private lemma mul_mem_hexagonalWeylFinset :
    ∀ X ∈ hexagonalWeylFinset, ∀ Y ∈ hexagonalWeylFinset, X * Y ∈ hexagonalWeylFinset := by decide

private lemma exists_right_inv_hexagonalWeylFinset :
    ∀ X ∈ hexagonalWeylFinset, ∃ N ∈ hexagonalWeylFinset, X * N = 1 := by decide

private lemma mem_hexagonal_hypergeometricGroup_iff
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) (g : GL (Fin 2) ℤ) :
    g ∈ hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg ↔
      (g : Matrix (Fin 2) (Fin 2) ℤ) ∈ hexagonalWeylFinset := by
  let a := companionGL 1 (Polynomial.cyclotomic 3 ℤ) hf
  let b := companionGL 1 (X ^ 2 - 1 : ℤ[X]) hg
  let H := hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg
  have ha : a ∈ H := companionGL_left_mem_hypergeometricGroup 1 _ _ hf hg
  have hb : b ∈ H := companionGL_right_mem_hypergeometricGroup 1 _ _ hf hg
  have haM : (a : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, -1]] := by
    rw [coe_companionGL, companion_cyclotomic_three_int]
  have haInvM : (↑a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, 1], ![-1, 0]] :=
    Units.inv_eq_of_mul_eq_one_right (by rw [haM]; decide)
  have hbM : (b : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, 1], ![1, 0]] := by
    rw [coe_companionGL, companion_X_sq_sub_one_int]
  constructor
  · intro hgH
    change g ∈ Subgroup.closure {a, b} at hgH
    induction hgH using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rw [haM]; decide
      · rw [Set.mem_singleton_iff.mp hx', hbM]; decide
    | one => rw [Units.val_one]; decide
    | mul x y _ _ ihx ihy => rw [Units.val_mul]; exact mul_mem_hexagonalWeylFinset _ ihx _ ihy
    | inv x _ ihx =>
      obtain ⟨N, hNW, hN1⟩ := exists_right_inv_hexagonalWeylFinset _ ihx
      rwa [Units.inv_eq_of_mul_eq_one_right hN1]
  · intro hgW
    simp only [hexagonalWeylFinset, Finset.mem_insert, Finset.mem_singleton] at hgW
    rcases hgW with h | h | h | h | h | h
    · exact (Units.ext (h.trans (by decide)) : g = 1) ▸ H.one_mem
    · exact (Units.ext (h.trans haM.symm) : g = a) ▸ ha
    · exact (Units.ext (h.trans haInvM.symm) : g = a⁻¹) ▸ H.inv_mem ha
    · exact (Units.ext (h.trans hbM.symm) : g = b) ▸ hb
    · exact (Units.ext (h.trans (by rw [Units.val_mul, haM, hbM]; decide)) : g = a * b) ▸
        H.mul_mem ha hb
    · exact (Units.ext (h.trans (by rw [Units.val_mul, haInvM, hbM]; decide)) : g = a⁻¹ * b) ▸
        H.mul_mem (H.inv_mem ha) hb

/-- The hexagonal monodromy group `hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1)` equals the
`A_2` Weyl subgroup of exact cardinality `6`. -/
theorem natCard_hypergeometricGroup_hexagonal
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    Nat.card (hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg) = 6 := by
  let H := hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg
  let f : H → hexagonalWeylFinset := fun x ↦
    ⟨(x.1 : Matrix (Fin 2) (Fin 2) ℤ), (mem_hexagonal_hypergeometricGroup_iff hf hg x.1).mp x.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)), fun ⟨M, hM⟩ ↦ ?_⟩
    have hM_iso : M ∈ hexagonalIsometryFinset := Finset.mem_union_left _ hM
    let u : GL (Fin 2) ℤ :=
      Matrix.nonsingInvUnit M (isUnit_det_of_mem_hexagonalIsometryFinset hM_iso)
    have hu_coe : (u : Matrix (Fin 2) (Fin 2) ℤ) = M := rfl
    exact ⟨⟨u, (mem_hexagonal_hypergeometricGroup_iff hf hg u).mpr (hu_coe.symm ▸ hM)⟩,
      Subtype.ext hu_coe⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- Inside `formIsometrySubgroup hexagonalCartanForm`, `hypergeometricGroup 1 (cyclotomic 3 ℤ)
(X ^ 2 - 1)` has exact index `2`. -/
theorem index_hypergeometricGroup_hexagonal_subgroupOf
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    ((hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg).subgroupOf
      (GeneralLinearGroup.formIsometrySubgroup hexagonalCartanForm)).index = 2 := by
  let H := hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg
  let G := GeneralLinearGroup.formIsometrySubgroup hexagonalCartanForm
  have hle : H ≤ G := hypergeometricGroup_hexagonal_le_formIsometrySubgroup hf hg
  have hmul : Nat.card ↥(H.subgroupOf G) * (H.subgroupOf G).index = Nat.card ↥G :=
    Subgroup.card_mul_index (H.subgroupOf G)
  have hcard_sub : Nat.card ↥(H.subgroupOf G) = 6 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    exact natCard_hypergeometricGroup_hexagonal hf hg
  have hcard_G : Nat.card ↥G = 12 := natCard_formIsometrySubgroup_hexagonalCartanForm
  rw [hcard_sub, hcard_G] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) hmul

/-- Central negation `-1 : GL (Fin 2) ℤ` belongs to `formIsometrySubgroup hexagonalCartanForm` but
not to `hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1)`. -/
theorem neg_one_notMem_hypergeometricGroup_hexagonal
    (hf : IsUnit ((cyclotomic 3 ℤ).coeff 0)) (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    (-1 : GL (Fin 2) ℤ) ∉ hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg := by
  rw [mem_hexagonal_hypergeometricGroup_iff]; decide

/-- The finite hexagonal monodromy group `hypergeometricGroup 1 (cyclotomic 3 ℤ) (X ^ 2 - 1)` is not
an arithmetic subgroup of ambient `GL (Fin 2) ℤ`. -/
theorem not_isArithmeticSubgroup_hypergeometricGroup_hexagonal
    (hf : IsUnit ((Polynomial.cyclotomic 3 ℤ).coeff 0))
    (hg : IsUnit ((X ^ 2 - 1 : ℤ[X]).coeff 0)) :
    ¬ GeneralLinearGroup.IsArithmeticSubgroup
        (hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg) := by
  intro harith
  let H := hypergeometricGroup 1 (Polynomial.cyclotomic 3 ℤ) (X ^ 2 - 1) hf hg
  have hne : Nat.card H ≠ 0 := by rw [natCard_hypergeometricGroup_hexagonal hf hg]; decide
  have hcomm : H.Commensurable (⊥ : Subgroup (GL (Fin 2) ℤ)) :=
    ⟨⟨by simp⟩, ⟨by rw [Subgroup.relIndex_bot_left]; exact hne⟩⟩
  exact GeneralLinearGroup.not_isArithmeticSubgroup_bot_fin_two
    (GeneralLinearGroup.IsArithmeticSubgroup.of_commensurable hcomm.symm)

/-! ### Quintic mirror symplectic polarization, Darboux isomorphism, and mod-5 collapse -/

/-- The unimodular alternating Toeplitz Gram matrix preserved by the quintic mirror group. -/
def quinticMirrorForm : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 1, -1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![1, -1, -1, 0]]

/-- Definitional unfolding of `Matrix.quinticMirrorForm`. -/
lemma quinticMirrorForm_def :
    quinticMirrorForm =
      Matrix.of ![![0, 1, 1, -1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![1, -1, -1, 0]] := (rfl)

/-- Coordinate evaluation of `Matrix.quinticMirrorForm`. -/
theorem quinticMirrorForm_apply (i j : Fin 4) :
    quinticMirrorForm i j =
      Matrix.of ![![0, 1, 1, -1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![1, -1, -1, 0]] i j := (rfl)

/-- `Matrix.quinticMirrorForm` is skew-symmetric (`quinticMirrorFormᵀ = -quinticMirrorForm`). -/
@[simp]
theorem transpose_quinticMirrorForm : quinticMirrorFormᵀ = -quinticMirrorForm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `Matrix.quinticMirrorForm` is alternating (`quinticMirrorForm i i = 0` for all `i`). -/
@[simp]
theorem quinticMirrorForm_apply_self (i : Fin 4) : quinticMirrorForm i i = 0 := by
  fin_cases i <;> decide

/-- `Matrix.quinticMirrorForm` is unimodular of determinant `1`. -/
@[simp]
theorem det_quinticMirrorForm : quinticMirrorForm.det = 1 := by decide

private lemma companion_quinticMirror_f_int :
    companion 4 ((X - 1 : ℤ[X]) ^ 4) =
      Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, 4], ![0, 1, 0, -6], ![0, 0, 1, 4]] := by
  have hf_eq : ((X - 1 : ℤ[X]) ^ 4) = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 := by ring
  rw [hf_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [companion_apply, coeff_X_pow, coeff_X, coeff_one]

private lemma companion_quinticMirror_g_int :
    companion 4 (Polynomial.cyclotomic 5 ℤ) =
      Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1]] := by
  rw [Polynomial.cyclotomic_five ℤ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [companion_apply, coeff_X_pow, coeff_X, coeff_one]

/-- The quintic mirror hypergeometric monodromy group
`hypergeometricGroup 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` preserves `Matrix.quinticMirrorForm`. -/
theorem hypergeometricGroup_quinticMirror_le_formIsometrySubgroup
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg ≤
      GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm := by
  rw [hypergeometricGroup_def, Subgroup.closure_le, Set.pair_subset_iff]
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_companionGL,
      companion_quinticMirror_f_int, quinticMirrorForm_def]; decide
  · rw [SetLike.mem_coe, GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_companionGL,
      companion_quinticMirror_g_int, quinticMirrorForm_def]; decide

private lemma map_companionGL_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (p : R[X]) (hp : IsUnit (p.coeff 0)) (hpφ : IsUnit ((p.map φ).coeff 0)) :
    GeneralLinearGroup.map φ (companionGL d p hp) = companionGL d (p.map φ) hpφ := by
  ext i j
  change φ ((companionGL d p hp : Matrix (Fin (d + 1)) (Fin (d + 1)) R) i j) =
    (companionGL d (p.map φ) hpφ : Matrix (Fin (d + 1)) (Fin (d + 1)) S) i j
  rw [coe_companionGL, coe_companionGL, companion_apply, companion_apply]; split_ifs <;> simp

/-- Explicit matrix formula for the local monodromy generator `leveltOne` at `1` of the quintic
mirror pair `((X - 1) ^ 4, cyclotomic 5 ℤ)` in `GL (Fin 4) ℤ`. -/
theorem coe_leveltOne_quinticMirror
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    (leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg :
      Matrix (Fin 4) (Fin 4) ℤ) =
      Matrix.of ![![1, 0, 0, -5], ![0, 1, 0, 5], ![0, 0, 1, -5], ![0, 0, 0, 1]] := by
  have hf_eq : ((X - 1 : ℤ[X]) ^ 4) = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 := by ring
  rw [coe_leveltOne, companion_quinticMirror_g_int]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [companionInv_apply, hf_eq, coeff_X_pow,
      coeff_X, coeff_one, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Rational uniqueness of the quintic mirror polarization**: every rational matrix preserved by
the quintic mirror monodromy group equals `c • quinticMirrorForm.map (Int.castRingHom ℚ)`. -/
theorem existsUnique_quinticMirrorForm_rat
    (hf : IsUnit ((((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ)).coeff 0))
    (hg : IsUnit (((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)).coeff 0))
    (Q : Matrix (Fin 4) (Fin 4) ℚ)
    (hQ : hypergeometricGroup 3 (((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ))
      ((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) hf hg ≤
      GeneralLinearGroup.formIsometrySubgroup Q) :
    ∃! c : ℚ, Q = c • quinticMirrorForm.map (Int.castRingHom ℚ) := by
  let Q₀ : Matrix (Fin 4) (Fin 4) ℚ := quinticMirrorForm.map (Int.castRingHom ℚ)
  have hQ₀_det : Q₀.det = 1 :=
    ((Int.castRingHom ℚ).map_det quinticMirrorForm).symm.trans (by rw [det_quinticMirrorForm]; rfl)
  let Q₀u : GL (Fin 4) ℚ := GeneralLinearGroup.mkOfDetNeZero Q₀ (by rw [hQ₀_det]; exact one_ne_zero)
  have hQ₀u_coe : (Q₀u : Matrix (Fin 4) (Fin 4) ℚ) = Q₀ := rfl
  have hf_eq : (((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ)) = (X - 1 : ℚ[X]) ^ 4 := by simp
  have hg_eq : ((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) =
      Polynomial.cyclotomic 5 ℚ := Polynomial.map_cyclotomic_int 5 ℚ
  have hfZ : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0) := isUnit_X_sub_one_pow_coeff_zero 4
  have hgZ : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0) :=
    isUnit_cyclotomic_coeff_zero (by decide)
  have hQ₀_iso : hypergeometricGroup 3 (((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ))
      ((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) hf hg ≤
      GeneralLinearGroup.formIsometrySubgroup Q₀ := by
    have hZ := hypergeometricGroup_quinticMirror_le_formIsometrySubgroup hfZ hgZ
    rw [hypergeometricGroup_def, Subgroup.closure_le, Set.pair_subset_iff] at hZ ⊢
    exact ⟨SetLike.mem_coe.mpr (map_companionGL_eq (Int.castRingHom ℚ) 3 _ hfZ hf ▸
        GeneralLinearGroup.map_mem_formIsometrySubgroup (Int.castRingHom ℚ) hZ.1),
      SetLike.mem_coe.mpr (map_companionGL_eq (Int.castRingHom ℚ) 3 _ hgZ hg ▸
        GeneralLinearGroup.map_mem_formIsometrySubgroup (Int.castRingHom ℚ) hZ.2)⟩
  let T : Matrix (Fin 4) (Fin 4) ℚ := (↑Q₀u⁻¹ : Matrix (Fin 4) (Fin 4) ℚ) * Q
  have hQ₀T : Q₀ * T = Q := by
    dsimp only [T]; rw [← Matrix.mul_assoc, ← hQ₀u_coe, Units.mul_inv, Matrix.one_mul]
  have hQ₀inv_mul : ∀ M : Matrix (Fin 4) (Fin 4) ℚ,
      (↑Q₀u⁻¹ : Matrix (Fin 4) (Fin 4) ℚ) * (Q₀ * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, ← hQ₀u_coe, Units.inv_mul, Matrix.one_mul]
  have hcomm : ∀ γ ∈ hypergeometricGroup 3 (((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ))
      ((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) hf hg,
      (γ : Matrix (Fin 4) (Fin 4) ℚ) * T = T * (γ : Matrix (Fin 4) (Fin 4) ℚ) := by
    intro γ hγ
    have h1 := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup (hQ₀_iso hγ)
    have h2 := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup (hQ hγ)
    have hcancel : Q₀ * ((γ : Matrix (Fin 4) (Fin 4) ℚ) * T) =
        Q₀ * (T * (γ : Matrix (Fin 4) (Fin 4) ℚ)) := by
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, hQ₀T, h2, ← hQ₀T, Matrix.mul_assoc]
    rw [← hQ₀inv_mul ((γ : Matrix (Fin 4) (Fin 4) ℚ) * T), hcancel, hQ₀inv_mul]
  let c : ℚ := T 3 3
  let W : Submodule ℚ (Fin 4 → ℚ) := LinearMap.ker ((T - c • 1).mulVecLin)
  have hu_mem : (![5, -5, 5, 0] : Fin 4 → ℚ) ∈ W := by
    have hh1_comm := hcomm _ (leveltOne_mem_hypergeometricGroup 3 _ _ hf hg)
    have hh1_mat : (leveltOne 3 (((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ))
        ((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) hf hg : Matrix (Fin 4) (Fin 4) ℚ) =
        Matrix.of ![![1, 0, 0, -5], ![0, 1, 0, 5], ![0, 0, 1, -5], ![0, 0, 0, 1]] := by
      have hmap_h1 : GeneralLinearGroup.map (Int.castRingHom ℚ)
          (leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hfZ hgZ) =
          leveltOne 3 _ _ hf hg := by
        rw [leveltOne_def, leveltOne_def, map_mul, map_inv,
          map_companionGL_eq (Int.castRingHom ℚ) 3 _ hfZ hf,
          map_companionGL_eq (Int.castRingHom ℚ) 3 _ hgZ hg]
      rw [← hmap_h1]; ext i j
      change (Int.castRingHom ℚ) ((leveltOne 3 _ _ hfZ hgZ : Matrix (Fin 4) (Fin 4) ℤ) i j) = _
      rw [coe_leveltOne_quinticMirror hfZ hgZ]; fin_cases i <;> fin_cases j <;> norm_num
    rw [hh1_mat] at hh1_comm
    have h33 := congrFun (congrFun hh1_comm 3) 3; have h03 := congrFun (congrFun hh1_comm 0) 3
    have h13 := congrFun (congrFun hh1_comm 1) 3; have h23 := congrFun (congrFun hh1_comm 2) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, of_apply, cons_val_zero, cons_val_one,
      cons_val_two, cons_val_three, head_cons, tail_cons] at h33 h03 h13 h23
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mulVec, dotProduct,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
        cons_val_two, cons_val_three, head_cons, tail_cons, c] <;> linarith
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hu_mem
    have h0 := congrFun hu_mem 0; norm_num at h0
  have hW_inv : ∀ γ ∈ Subgroup.closure
      ({companionGL 3 ((X - 1 : ℚ[X]) ^ 4) (hf_eq ▸ hf),
        companionGL 3 (Polynomial.cyclotomic 5 ℚ) (hg_eq ▸ hg)} : Set (GL (Fin 4) ℚ)),
      W.map (γ : Matrix (Fin 4) (Fin 4) ℚ).mulVecLin ≤ W := by
    intro γ hγ; rw [Submodule.map_le_iff_le_comap]; intro v hv
    rw [Submodule.mem_comap]; rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [mulVecLin_apply, mulVec_mulVec]
    have hγ' : γ ∈ hypergeometricGroup 3 (((X - 1 : ℤ[X]) ^ 4).map (Int.castRingHom ℚ))
        ((Polynomial.cyclotomic 5 ℤ).map (Int.castRingHom ℚ)) hf hg := by
      rw [hypergeometricGroup_def]; convert hγ using 3 <;> ext <;> simp [hf_eq]
    have hγT : (T - c • 1) * (γ : Matrix (Fin 4) (Fin 4) ℚ) =
        (γ : Matrix (Fin 4) (Fin 4) ℚ) * (T - c • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, (hcomm γ hγ').symm, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
    rw [hγT, ← mulVec_mulVec, hv, mulVec_zero]
  have hW_top : W = ⊤ :=
    (closure_companionGL_quinticMirror_rat_eq_bot_or_eq_top (hf_eq ▸ hf) (hg_eq ▸ hg) W hW_inv)
      |>.resolve_left hW_ne_bot
  have hT_eq : T = c • 1 := Matrix.ext_of_mulVec_single fun j ↦ by
    have hj : (Pi.single j 1 : Fin 4 → ℚ) ∈ W := hW_top ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero] at hj
  have hQ_eq : Q = c • Q₀ := by rw [← hQ₀T, hT_eq, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, hQ_eq, fun c' hc' ↦ ?_⟩
  have h01 : (c' • Q₀) 0 1 = (c • Q₀) 0 1 := congrFun (congrFun (hc'.symm.trans hQ_eq) 0) 1
  have hQ₀01 : Q₀ 0 1 = 1 := by dsimp only [Q₀]; rw [Matrix.map_apply]; decide
  rwa [Matrix.smul_apply, Matrix.smul_apply, hQ₀01, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    at h01

/-- Unimodular Darboux matrix in `GL (Fin 4) ℤ` carrying `quinticMirrorForm` to `JFin 2 ℤ`. -/
def quinticDarbouxGL : GL (Fin 4) ℤ where
  val := Matrix.of ![![1, 1, 0, 1], ![0, -1, -1, 1], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  inv := Matrix.of ![![1, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 1], ![0, 0, 0, 1]]
  val_inv := by decide
  inv_val := by decide

/-- Definitional unfolding of `Matrix.quinticDarbouxGL`. -/
lemma quinticDarbouxGL_def :
    quinticDarbouxGL =
      ⟨Matrix.of ![![1, 1, 0, 1], ![0, -1, -1, 1], ![0, 1, 0, 0], ![0, 0, 0, 1]],
        Matrix.of ![![1, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 1], ![0, 0, 0, 1]],
        by decide, by decide⟩ := (rfl)

/-- Explicit matrix coercion of `Matrix.quinticDarbouxGL`. -/
@[simp, grind =]
theorem coe_quinticDarbouxGL :
    (quinticDarbouxGL : Matrix (Fin 4) (Fin 4) ℤ) =
      Matrix.of ![![1, 1, 0, 1], ![0, -1, -1, 1], ![0, 1, 0, 0], ![0, 0, 0, 1]] := (rfl)

/-- Explicit matrix coercion of `quinticDarbouxGL⁻¹`. -/
theorem coe_quinticDarbouxGL_inv :
    (↑quinticDarbouxGL⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) =
      Matrix.of ![![1, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 1], ![0, 0, 0, 1]] := (rfl)

/-- `Matrix.quinticDarbouxGL` has determinant `1`. -/
theorem det_quinticDarbouxGL : (quinticDarbouxGL : Matrix (Fin 4) (Fin 4) ℤ).det = 1 := by
  rw [coe_quinticDarbouxGL]; decide

/-- Integral Darboux congruence identity:
`quinticDarbouxGLᵀ * quinticMirrorForm * quinticDarbouxGL = TauCeti.JFin 2 ℤ`. -/
theorem transpose_quinticDarbouxGL_mul_quinticMirrorForm_mul :
    (quinticDarbouxGL : Matrix (Fin 4) (Fin 4) ℤ)ᵀ * quinticMirrorForm *
      (quinticDarbouxGL : Matrix (Fin 4) (Fin 4) ℤ) = TauCeti.JFin 2 ℤ := by
  have hJ : TauCeti.JFin 2 ℤ =
      Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0]] := by
    have e : ∀ i : Fin (2 + 2),
        finSumFinEquiv.symm i = ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] i :=
      fun i ↦ by fin_cases i <;> (rw [Equiv.symm_apply_eq]; rfl)
    rw [TauCeti.JFin_eq_submatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.J, Matrix.fromBlocks]
  rw [hJ, coe_quinticDarbouxGL, quinticMirrorForm_def]; decide

/-- Inner conjugation by `quinticDarbouxGL⁻¹` maps
`GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm` onto `TauCeti.GLSymplecticFin 2 ℤ`. -/
theorem map_conj_quinticDarbouxGL_inv_formIsometrySubgroup :
    Subgroup.map (MulAut.conj quinticDarbouxGL⁻¹).toMonoidHom
        (GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm) =
      TauCeti.GLSymplecticFin 2 ℤ := by
  rw [← GeneralLinearGroup.formIsometrySubgroup_JFin_eq_GLSymplecticFin,
    ← transpose_quinticDarbouxGL_mul_quinticMirrorForm_mul,
    GeneralLinearGroup.formIsometrySubgroup_conj]
  rw [MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe, Subgroup.comap_equiv_eq_map_symm,
    show (MulAut.conj quinticDarbouxGL).symm = MulAut.conj quinticDarbouxGL⁻¹ by
      ext g; simp [MulAut.conj_symm_apply, mul_assoc]]

/-- Group isomorphism `formIsometrySubgroup quinticMirrorForm ≃* TauCeti.GLSymplecticFin 2 ℤ`
given by conjugation by `quinticDarbouxGL⁻¹`. -/
def quinticMirrorFormIsometryMulEquiv :
    GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm ≃* TauCeti.GLSymplecticFin 2 ℤ where
  toFun g := ⟨MulAut.conj quinticDarbouxGL⁻¹ g.1,
    map_conj_quinticDarbouxGL_inv_formIsometrySubgroup ▸ Subgroup.mem_map_of_mem _ g.2⟩
  invFun h := ⟨MulAut.conj quinticDarbouxGL h.1, by
    have hmem : h.1 ∈ Subgroup.map (MulAut.conj quinticDarbouxGL⁻¹).toMonoidHom
        (GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm) :=
      map_conj_quinticDarbouxGL_inv_formIsometrySubgroup.symm ▸ h.2
    obtain ⟨g, hg, hg_eq⟩ := Subgroup.mem_map.mp hmem
    have hge : MulAut.conj quinticDarbouxGL h.1 = g := by
      rw [← hg_eq, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.conj_apply]; group
    rwa [hge]⟩
  left_inv g := by ext1; simp only [MulAut.conj_apply]; group
  right_inv h := by ext1; simp only [MulAut.conj_apply]; group
  map_mul' g₁ g₂ := Subtype.ext (map_mul (MulAut.conj quinticDarbouxGL⁻¹) g₁.1 g₂.1)

/-- Underlying `GL (Fin 4) ℤ` action of `Matrix.quinticMirrorFormIsometryMulEquiv`. -/
lemma quinticMirrorFormIsometryMulEquiv_def
    (g : GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm) :
    (quinticMirrorFormIsometryMulEquiv g : GL (Fin 4) ℤ) =
      MulAut.conj quinticDarbouxGL⁻¹ (g : GL (Fin 4) ℤ) := (rfl)

/-- Forward `GL (Fin 4) ℤ` formula for `Matrix.quinticMirrorFormIsometryMulEquiv`. -/
@[simp, grind =]
theorem coe_quinticMirrorFormIsometryMulEquiv_apply
    (g : GeneralLinearGroup.formIsometrySubgroup quinticMirrorForm) :
    (quinticMirrorFormIsometryMulEquiv g : GL (Fin 4) ℤ) =
      quinticDarbouxGL⁻¹ * (g : GL (Fin 4) ℤ) * quinticDarbouxGL := (rfl)

/-- Inverse `GL (Fin 4) ℤ` formula for `Matrix.quinticMirrorFormIsometryMulEquiv`. -/
@[simp, grind =]
theorem coe_quinticMirrorFormIsometryMulEquiv_symm_apply
    (h : TauCeti.GLSymplecticFin 2 ℤ) :
    (quinticMirrorFormIsometryMulEquiv.symm h : GL (Fin 4) ℤ) =
      quinticDarbouxGL * (h : GL (Fin 4) ℤ) * quinticDarbouxGL⁻¹ := (rfl)

/-- Conjugating `hypergeometricGroup 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` by `quinticDarbouxGL⁻¹`
embeds it into `TauCeti.GLSymplecticFin 2 ℤ`. -/
theorem map_conj_quinticDarbouxGL_inv_hypergeometricGroup_quinticMirror_le
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    Subgroup.map (MulAut.conj quinticDarbouxGL⁻¹).toMonoidHom
        (hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg) ≤
      TauCeti.GLSymplecticFin 2 ℤ := by
  rw [← map_conj_quinticDarbouxGL_inv_formIsometrySubgroup]
  exact Subgroup.map_mono (hypergeometricGroup_quinticMirror_le_formIsometrySubgroup hf hg)

/-- The quintic mirror local monodromy generator `leveltOne 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` lies
in the level-`5` principal congruence subgroup `principalCongruenceSubgroupZMod (Fin 4) 5`. -/
theorem leveltOne_quinticMirror_mem_principalCongruenceSubgroupZMod
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg ∈
      GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 4) 5 := by
  rw [GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd, coe_leveltOne_quinticMirror]
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Reducing `leveltOne 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` modulo `5` gives `1` in
`GL (Fin 4) (ZMod 5)`. -/
theorem map_zmod_five_leveltOne_quinticMirror
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
        (leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg) = 1 :=
  MonoidHom.mem_ker.mp (GeneralLinearGroup.principalCongruenceSubgroupZMod_def (ι := Fin 4) 5 ▸
    leveltOne_quinticMirror_mem_principalCongruenceSubgroupZMod hf hg)

/-- Modulo `5`, the two companion generators `companionGL 3 ((X - 1) ^ 4)` and
`companionGL 3 (cyclotomic 5 ℤ)` have identical images in `GL (Fin 4) (ZMod 5)`. -/
theorem map_zmod_five_companionGL_quinticMirror_eq
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    GeneralLinearGroup.map (Int.castRingHom (ZMod 5)) (companionGL 3 ((X - 1 : ℤ[X]) ^ 4) hf) =
      GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
        (companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg) := by
  have hmul : companionGL 3 ((X - 1 : ℤ[X]) ^ 4) hf *
      leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg =
      companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg := by
    rw [leveltOne_def, mul_inv_cancel_left]
  calc GeneralLinearGroup.map (Int.castRingHom (ZMod 5)) (companionGL 3 ((X - 1 : ℤ[X]) ^ 4) hf)
      = GeneralLinearGroup.map (Int.castRingHom (ZMod 5)) (companionGL 3 ((X - 1 : ℤ[X]) ^ 4) hf) *
          GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
            (leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg) := by
        rw [map_zmod_five_leveltOne_quinticMirror, mul_one]
    _ = GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
          (companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg) := by rw [← map_mul, hmul]

/-- Modulo `5`, `hypergeometricGroup 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` collapses in
`GL (Fin 4) (ZMod 5)` to `zpowers` of the mod-`5` image of `companionGL 3 (cyclotomic 5 ℤ)`. -/
theorem map_zmod_five_hypergeometricGroup_quinticMirror_eq_zpowers
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    Subgroup.map (GeneralLinearGroup.map (Int.castRingHom (ZMod 5)))
        (hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg) =
      Subgroup.zpowers
        (GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
          (companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg)) := by
  rw [hypergeometricGroup_def, MonoidHom.map_closure, Set.image_pair,
    map_zmod_five_companionGL_quinticMirror_eq hf hg, Set.pair_eq_singleton,
    ← Subgroup.zpowers_eq_closure]

/-- The mod-`5` image of the quintic mirror monodromy group
`hypergeometricGroup 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` in `GL (Fin 4) (ZMod 5)` is cyclic. -/
theorem isCyclic_map_zmod_five_hypergeometricGroup_quinticMirror
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0))
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    IsCyclic
      ↥(Subgroup.map (GeneralLinearGroup.map (Int.castRingHom (ZMod 5)))
        (hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg)) := by
  rw [map_zmod_five_hypergeometricGroup_quinticMirror_eq_zpowers]; infer_instance

/-- In `GL (Fin 4) (ZMod 5)`, the mod-`5` reduction of `companionGL 3 (cyclotomic 5 ℤ)` has exact
multiplicative order `5`. -/
theorem orderOf_map_zmod_five_companionGL_cyclotomic_five
    (hg : IsUnit ((Polynomial.cyclotomic 5 ℤ).coeff 0)) :
    orderOf
      (GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
        (companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine orderOf_eq_prime ?_ ?_
  · have hpow : companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg ^ 5 = 1 := by
      ext1; rw [Units.val_pow_eq_pow_val, Units.val_one, coe_companionGL]
      exact companion_cyclotomic_pow_eq_one (by decide) (by decide)
    rw [← map_pow, hpow, map_one]
  · intro h1
    have hentry := congrArg (fun x : GL (Fin 4) (ZMod 5) ↦
      (x : Matrix (Fin 4) (Fin 4) (ZMod 5)) 1 0) h1
    change (Int.castRingHom (ZMod 5))
      ((companionGL 3 (Polynomial.cyclotomic 5 ℤ) hg : Matrix (Fin 4) (Fin 4) ℤ) 1 0) =
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 5)) 1 0 at hentry
    rw [coe_companionGL, companion_quinticMirror_g_int] at hentry
    revert hentry; decide

/-- The mod-`5` image of `hypergeometricGroup 3 ((X - 1) ^ 4) (cyclotomic 5 ℤ)` in
`GL (Fin 4) (ZMod 5)` has exact cardinality `5`. -/
theorem natCard_map_zmod_five_hypergeometricGroup_quinticMirror
    (hf : IsUnit (((X - 1 : ℤ[X]) ^ 4).coeff 0)) (hg : IsUnit ((cyclotomic 5 ℤ).coeff 0)) :
    Nat.card
      ↥(Subgroup.map (GeneralLinearGroup.map (Int.castRingHom (ZMod 5)))
        (hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) hf hg)) = 5 := by
  rw [map_zmod_five_hypergeometricGroup_quinticMirror_eq_zpowers, Nat.card_zpowers,
    orderOf_map_zmod_five_companionGL_cyclotomic_five hg]

end Matrix
