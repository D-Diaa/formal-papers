/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.LaurentQuotient
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Discrete-Time Behavioral Representations and Laurent Shift Operators

Reusable algebraic infrastructure for discrete-time linear shift-invariant behavioral control
systems over univariate Laurent polynomial rings `R[T;T⁻¹]` acting on trajectories
`ℤ → (ι → R)`:

1. **Shift and scalar Laurent operators**: shift automorphisms `seqShift`, `seqShiftLM`,
   `seqShiftUnit`, the algebra map `laurentOpAlgHom`, the scalar operator `laurentOp`, its
   finite-sum expansion, and Dirac-delta faithfulness (`laurentOp_eq_zero_iff`).
2. **Matrix Laurent operators, behaviors, and unimodularity**: `laurentMatrixOp`,
   `laurentMatrixOpEquiv`, reciprocal adjoint `laurentAdjointMat`, `kernelBehavior`,
   `imageBehavior`, `IsControllableBehavior`, and `IsUnimodularLaurent`.
3. **PID structure, surjectivity, and kernel dimension over a field**:
   `isPrincipalIdealRing_laurentPolynomial`, `surjective_laurentOp_of_ne_zero`,
   `kerLaurentOpEquivFin`, `finiteDimensional_ker_laurentOp`, `finrank_ker_laurentOp`, and
   `not_finite_ker_laurentOp_zero`.
4. **Smith normal form decomposition and adjoint finiteness**:
   `exists_behavioral_decomposition`, `controllable_subbehavior_le`,
   `controllable_subbehavior_unique`, `finiteDimensional_kernelBehavior_iff_injective_mulVec`,
   `finiteDimensional_kernelBehavior_of_injective_mulVec`, and
   `finiteDimensional_kernelBehavior_laurentAdjointMat_of_injective_vecMul`.
5. **Concrete witnesses over `ℝ`**: unimodular vs non-unimodular matrices, nontrivial
   autonomous-plus-controllable decomposition, and full-row-rank vs rank-deficient adjoint
   kernels.

## Main declarations

* `PaperLib.BehavioralControl.seqShift`, `PaperLib.BehavioralControl.seqShiftLM`,
  `PaperLib.BehavioralControl.seqShiftUnit`
* `PaperLib.BehavioralControl.laurentOpAlgHom`, `PaperLib.BehavioralControl.laurentOp`,
  `PaperLib.BehavioralControl.laurentOp_apply`, `PaperLib.BehavioralControl.laurentOp_eq_zero_iff`
* `PaperLib.BehavioralControl.laurentMatrixOp`, `PaperLib.BehavioralControl.laurentMatrixOpEquiv`,
  `PaperLib.BehavioralControl.laurentAdjointMat`
* `PaperLib.BehavioralControl.kernelBehavior`, `PaperLib.BehavioralControl.imageBehavior`,
  `PaperLib.BehavioralControl.IsControllableBehavior`,
  `PaperLib.BehavioralControl.IsUnimodularLaurent`,
  `PaperLib.BehavioralControl.isUnimodularLaurent_iff_exists_monomial`
* `PaperLib.BehavioralControl.isPrincipalIdealRing_laurentPolynomial`,
  `PaperLib.BehavioralControl.surjective_laurentOp_of_ne_zero`,
  `PaperLib.BehavioralControl.kerLaurentOpEquivFin`,
  `PaperLib.BehavioralControl.finiteDimensional_ker_laurentOp`,
  `PaperLib.BehavioralControl.finrank_ker_laurentOp`,
  `PaperLib.BehavioralControl.not_finite_ker_laurentOp_zero`
* `PaperLib.BehavioralControl.exists_behavioral_decomposition`,
  `PaperLib.BehavioralControl.controllable_subbehavior_le`,
  `PaperLib.BehavioralControl.controllable_subbehavior_unique`,
  `PaperLib.BehavioralControl.finiteDimensional_kernelBehavior_iff_injective_mulVec`,
  `PaperLib.BehavioralControl.finiteDimensional_kernelBehavior_of_injective_mulVec`,
 `PaperLib.BehavioralControl.finiteDimensional_kernelBehavior_laurentAdjointMat_of_injective_vecMul`
-/

public section

open scoped LaurentPolynomial Matrix

namespace PaperLib.BehavioralControl

/-! ### Shift and scalar Laurent operators -/

section ShiftOperators

/-- Shift a bi-infinite sequence `w : ℤ → V` forward by `k : ℤ`: `(seqShift k w) t = w (t + k)`. -/
def seqShift {V : Type*} (k : ℤ) (w : ℤ → V) : ℤ → V := fun t ↦ w (t + k)

/-- Definitional equation for `PaperLib.BehavioralControl.seqShift`. -/
theorem seqShift_def {V : Type*} (k : ℤ) (w : ℤ → V) : seqShift k w = fun t ↦ w (t + k) := by rfl

@[simp, grind =] theorem seqShift_apply {V : Type*} (k : ℤ) (w : ℤ → V) (t : ℤ) :
    seqShift k w t = w (t + k) := by rfl

@[simp] theorem seqShift_zero {V : Type*} (w : ℤ → V) : seqShift 0 w = w := by ext t; simp

/-- Shifting by `n` and then by `m` equals shifting by `m + n`. -/
theorem seqShift_add {V : Type*} (m n : ℤ) (w : ℤ → V) :
    seqShift m (seqShift n w) = seqShift (m + n) w := by ext t; simp [add_assoc]

@[simp] theorem seqShift_neg_add {V : Type*} (k : ℤ) (w : ℤ → V) :
    seqShift (-k) (seqShift k w) = w := by rw [seqShift_add, neg_add_cancel, seqShift_zero]

@[simp] theorem seqShift_add_neg {V : Type*} (k : ℤ) (w : ℤ → V) :
    seqShift k (seqShift (-k) w) = w := by rw [seqShift_add, add_neg_cancel, seqShift_zero]

@[simp] theorem seqShift_smul {R V : Type*} [SMul R V] (k : ℤ) (r : R) (w : ℤ → V) :
    seqShift k (r • w) = r • seqShift k w := by rfl

section ShiftLM
variable (R : Type*) [Semiring R] {V : Type*} [AddCommMonoid V] [Module R V]

/-- The `k`-step forward shift as an `R`-linear endomorphism of `ℤ → V`. -/
def seqShiftLM (k : ℤ) : Module.End R (ℤ → V) where
  toFun := seqShift k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `PaperLib.BehavioralControl.seqShiftLM`. -/
theorem seqShiftLM_def (k : ℤ) (w : ℤ → V) : seqShiftLM R k w = seqShift k w := by rfl

@[simp, grind =] theorem seqShiftLM_apply (k : ℤ) (w : ℤ → V) :
    seqShiftLM R k w = seqShift k w := by rfl

@[simp] theorem seqShiftLM_zero : seqShiftLM R (V := V) 0 = 1 := by ext w t; simp

/-- Composition of shift endomorphisms adds the shift offsets. -/
theorem seqShiftLM_add (m n : ℤ) :
    seqShiftLM R (V := V) (m + n) = seqShiftLM R m * seqShiftLM R n := by
  ext w t; simp [add_assoc]

end ShiftLM

section ShiftUnit
variable (R : Type*) [Semiring R] (V : Type*) [AddCommMonoid V] [Module R V]

/-- The unit forward shift `T` in `Module.End R (ℤ → V)`. -/
def seqShiftUnit : (Module.End R (ℤ → V))ˣ where
  val := seqShiftLM R 1
  inv := seqShiftLM R (-1)
  val_inv := by rw [← seqShiftLM_add, add_neg_cancel, seqShiftLM_zero]
  inv_val := by rw [← seqShiftLM_add, neg_add_cancel, seqShiftLM_zero]

/-- Definitional equation for `PaperLib.BehavioralControl.seqShiftUnit`. -/
theorem seqShiftUnit_def : (seqShiftUnit R V : Module.End R (ℤ → V)) = seqShiftLM R 1 := by rfl

@[simp] theorem seqShiftUnit_val :
    (seqShiftUnit R V : Module.End R (ℤ → V)) = seqShiftLM R 1 := by rfl

@[simp] theorem seqShiftUnit_inv :
    (((seqShiftUnit R V)⁻¹ : (Module.End R (ℤ → V))ˣ) : Module.End R (ℤ → V)) =
      seqShiftLM R (-1) := by rfl

@[simp] theorem seqShiftUnit_zpow_val (k : ℤ) :
    (((seqShiftUnit R V ^ k : (Module.End R (ℤ → V))ˣ) : Module.End R (ℤ → V))) =
      seqShiftLM R k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, seqShiftUnit_val, ← seqShiftLM_add]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, seqShiftUnit_inv,
      ← seqShiftLM_add]

end ShiftUnit
end ShiftOperators

section ScalarLaurentOp
section CommSemiring

/-- The `R`-algebra homomorphism `R[T;T⁻¹] →ₐ[R] Module.End R (ℤ → M)` sending `T` to the unit
forward shift operator `seqShiftUnit R M`. -/
noncomputable def laurentOpAlgHom (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    R[T;T⁻¹] →ₐ[R] Module.End R (ℤ → M) :=
  TauCeti.laurentEval (seqShiftUnit R M)

/-- Definitional equation for `PaperLib.BehavioralControl.laurentOpAlgHom`. -/
theorem laurentOpAlgHom_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    laurentOpAlgHom R M = TauCeti.laurentEval (seqShiftUnit R M) := by rfl

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The scalar Laurent shift-difference operator `p(σ) : (ℤ → M) →ₗ[R] (ℤ → M)` induced by
`p : R[T;T⁻¹]`. -/
noncomputable def laurentOp (p : R[T;T⁻¹]) : (ℤ → M) →ₗ[R] (ℤ → M) := laurentOpAlgHom R M p

/-- Definitional equation for `PaperLib.BehavioralControl.laurentOp`. -/
theorem laurentOp_def (p : R[T;T⁻¹]) : laurentOp (M := M) p = laurentOpAlgHom R M p := by rfl

/-- Multiplication of Laurent polynomials corresponds to composition of shift operators. -/
theorem laurentOp_mul (p q : R[T;T⁻¹]) (w : ℤ → M) :
    laurentOp (M := M) (p * q) w = laurentOp p (laurentOp q w) := by
  rw [laurentOp_def, laurentOp_def, laurentOp_def, map_mul, mul_apply_eq_comp]

@[simp, grind =] theorem laurentOp_C (r : R) (w : ℤ → M) :
    laurentOp (M := M) (LaurentPolynomial.C r) w = r • w := by
  rw [laurentOp_def, laurentOpAlgHom_def, AlgHom.apply_laurentPolynomial_C,
    Module.algebraMap_end_apply]

@[simp, grind =] theorem laurentOp_T (k : ℤ) (w : ℤ → M) :
    laurentOp (M := M) (LaurentPolynomial.T k : R[T;T⁻¹]) w = seqShift k w := by
  rw [laurentOp_def, laurentOpAlgHom_def, TauCeti.laurentEval_T, seqShiftUnit_zpow_val,
    seqShiftLM_apply]

@[simp] theorem laurentOp_one (w : ℤ → M) : laurentOp (M := M) (1 : R[T;T⁻¹]) w = w := by
  rw [laurentOp_def, map_one]; rfl

@[simp] theorem laurentOp_zero (w : ℤ → M) : laurentOp (M := M) (0 : R[T;T⁻¹]) w = 0 := by
  rw [laurentOp_def, map_zero, LinearMap.zero_apply]

/-- Additivity of `laurentOp` in the Laurent polynomial argument. -/
theorem laurentOp_add (p q : R[T;T⁻¹]) (w : ℤ → M) :
    laurentOp (M := M) (p + q) w = laurentOp p w + laurentOp q w := by
  rw [laurentOp_def, laurentOp_def, laurentOp_def, map_add, LinearMap.add_apply]

/-- Scalar multiplication law for `laurentOp` in the Laurent polynomial argument. -/
theorem laurentOp_smul (r : R) (p : R[T;T⁻¹]) (w : ℤ → M) :
    laurentOp (M := M) (r • p) w = r • laurentOp p w := by
  rw [laurentOp_def, laurentOp_def, map_smul, LinearMap.smul_apply]

/-- Pointwise finite-sum expansion of `laurentOp p w t`. -/
theorem laurentOp_apply (p : R[T;T⁻¹]) (w : ℤ → M) (t : ℤ) :
    laurentOp p w t = p.coeff.sum fun k c ↦ c • w (t + k) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [laurentOp_add, Pi.add_apply, hp, hq, AddMonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (h := fun k c ↦ c • w (t + k))
      (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)).symm
  | C_mul_T n a =>
    rw [laurentOp_mul, laurentOp_C, laurentOp_T, Pi.smul_apply, seqShift_apply,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single_index (h := fun k c ↦ c • w (t + k)) (zero_smul R _)).symm

end CommSemiring

section CommRing
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Subtraction law for `laurentOp` in the Laurent polynomial argument. -/
theorem laurentOp_sub (p q : R[T;T⁻¹]) (w : ℤ → M) :
    laurentOp (M := M) (p - q) w = laurentOp p w - laurentOp q w := by
  rw [laurentOp_def, laurentOp_def, laurentOp_def, map_sub, LinearMap.sub_apply]

/-- Negation law for `laurentOp` in the Laurent polynomial argument. -/
theorem laurentOp_neg (p : R[T;T⁻¹]) (w : ℤ → M) :
    laurentOp (M := M) (-p) w = -laurentOp p w := by
  rw [laurentOp_def, laurentOp_def, map_neg, LinearMap.neg_apply]

end CommRing

/-- Applying `laurentOp p` to the Dirac-delta trajectory `Pi.single 0 1` at time `t` extracts the
coefficient `p.coeff (-t)`. -/
theorem laurentOp_single_zero_apply {R : Type*} [CommSemiring R] (p : R[T;T⁻¹]) (t : ℤ) :
    laurentOp (M := R) p (Pi.single (0 : ℤ) (1 : R)) t = p.coeff (-t) := by
  rw [laurentOp_apply, Finsupp.sum]
  by_cases hmem : -t ∈ p.coeff.support
  · rw [Finset.sum_eq_single (-t)]
    · simp
    · intro k _ hk; simp [show t + k ≠ 0 by omega]
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [show t + k ≠ 0 from fun h0 ↦ hmem (by rwa [show -t = k by omega])]

/-- Faithfulness of scalar Laurent operators: `laurentOp p` vanishes on all trajectories `ℤ → R` if
and only if `p = 0`. -/
theorem laurentOp_eq_zero_iff {R : Type*} [CommSemiring R] (p : R[T;T⁻¹]) :
    (∀ w : ℤ → R, laurentOp (M := R) p w = 0) ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h w ↦ by rw [h, laurentOp_zero]⟩
  ext k
  have hk := congrFun (h (Pi.single (0 : ℤ) (1 : R))) (-k)
  rw [laurentOp_single_zero_apply, neg_neg, Pi.zero_apply] at hk
  simpa using hk

end ScalarLaurentOp

/-! ### Matrix Laurent operators, behaviors, and unimodularity -/

section MatrixOperators
section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- The `R`-linear matrix shift-difference operator associated with `H : Matrix κ ι R[T;T⁻¹]`. -/
noncomputable def laurentMatrixOp {κ ι : Type*} [Fintype ι] (H : Matrix κ ι R[T;T⁻¹]) :
    (ℤ → (ι → R)) →ₗ[R] (ℤ → (κ → R)) where
  toFun w t i := ∑ j : ι, laurentOp (H i j) (fun s ↦ w s j) t
  map_add' w₁ w₂ := by
    ext t i
    change ∑ j : ι, laurentOp (H i j) ((fun s ↦ w₁ s j) + (fun s ↦ w₂ s j)) t =
      (∑ j : ι, laurentOp (H i j) (fun s ↦ w₁ s j) t) +
        (∑ j : ι, laurentOp (H i j) (fun s ↦ w₂ s j) t)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, Pi.add_apply]
  map_smul' r w := by
    ext t i
    change ∑ j : ι, laurentOp (H i j) (r • fun s ↦ w s j) t =
      r • ∑ j : ι, laurentOp (H i j) (fun s ↦ w s j) t
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply]

/-- Definitional equation for `PaperLib.BehavioralControl.laurentMatrixOp`. -/
theorem laurentMatrixOp_def {κ ι : Type*} [Fintype ι] (H : Matrix κ ι R[T;T⁻¹])
    (w : ℤ → (ι → R)) :
    laurentMatrixOp H w = fun t i ↦ ∑ j : ι, laurentOp (H i j) (fun s ↦ w s j) t := by rfl

@[simp, grind =] theorem laurentMatrixOp_apply {κ ι : Type*} [Fintype ι]
    (H : Matrix κ ι R[T;T⁻¹]) (w : ℤ → (ι → R)) (t : ℤ) (i : κ) :
    laurentMatrixOp H w t i = ∑ j : ι, laurentOp (H i j) (fun s ↦ w s j) t := by rfl

/-- Matrix multiplication corresponds to composition of matrix Laurent operators. -/
theorem laurentMatrixOp_mul {κ μ ι : Type*} [Fintype μ] [Fintype ι]
    (A : Matrix κ μ R[T;T⁻¹]) (B : Matrix μ ι R[T;T⁻¹]) (w : ℤ → (ι → R)) :
    laurentMatrixOp (A * B) w = laurentMatrixOp A (laurentMatrixOp B w) := by
  ext t i
  simp only [laurentMatrixOp_apply, Matrix.mul_apply]
  have hsum_op (j : ι) :
      laurentOp (∑ m : μ, A i m * B m j) (fun s ↦ w s j) t =
        ∑ m : μ, laurentOp (A i m) (laurentOp (B m j) (fun s ↦ w s j)) t := by
    rw [laurentOp_def, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← laurentOp_def, laurentOp_mul]
  simp_rw [hsum_op]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (fun s ↦ ∑ j : ι, laurentOp (B m j) (fun r ↦ w r j) s) =
      ∑ j : ι, laurentOp (B m j) (fun r ↦ w r j) by ext s; simp, map_sum, Finset.sum_apply]

@[simp] theorem laurentMatrixOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℤ → (ι → R)) :
    laurentMatrixOp (1 : Matrix ι ι R[T;T⁻¹]) w = w := by
  ext t i
  rw [laurentMatrixOp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

@[simp] theorem laurentMatrixOp_zero {κ ι : Type*} [Fintype ι] (w : ℤ → (ι → R)) :
    laurentMatrixOp (0 : Matrix κ ι R[T;T⁻¹]) w = 0 := by ext t i; simp

/-- Additivity of `laurentMatrixOp` in the matrix argument. -/
theorem laurentMatrixOp_add {κ ι : Type*} [Fintype ι] (A B : Matrix κ ι R[T;T⁻¹])
    (w : ℤ → (ι → R)) :
    laurentMatrixOp (A + B) w = laurentMatrixOp A w + laurentMatrixOp B w := by
  ext t i; simp [laurentOp_add, Finset.sum_add_distrib]

/-- Scalar multiplication law for `laurentMatrixOp` in the matrix argument. -/
theorem laurentMatrixOp_smul {κ ι : Type*} [Fintype ι] (r : R) (A : Matrix κ ι R[T;T⁻¹])
    (w : ℤ → (ι → R)) :
    laurentMatrixOp (r • A) w = r • laurentMatrixOp A w := by
  ext t i; simp [laurentOp_smul, Finset.mul_sum]

/-- Every invertible square Laurent matrix induces a bijective matrix shift operator. -/
theorem laurentMatrixOp_bijective_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι R[T;T⁻¹]} (hU : IsUnit U) : Function.Bijective (laurentMatrixOp U) := by
  obtain ⟨u, rfl⟩ := hU
  exact Function.bijective_iff_has_inverse.mpr ⟨laurentMatrixOp (↑u⁻¹ : Matrix ι ι R[T;T⁻¹]),
    fun w ↦ by rw [← laurentMatrixOp_mul, Units.inv_mul, laurentMatrixOp_one],
    fun w ↦ by rw [← laurentMatrixOp_mul, Units.mul_inv, laurentMatrixOp_one]⟩

/-- The `R`-linear equivalence on trajectories induced by a unit Laurent matrix
`U : (Matrix ι ι R[T;T⁻¹])ˣ`. -/
noncomputable def laurentMatrixOpEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι R[T;T⁻¹])ˣ) : (ℤ → (ι → R)) ≃ₗ[R] (ℤ → (ι → R)) :=
  LinearEquiv.ofLinearMap (laurentMatrixOp (U : Matrix ι ι R[T;T⁻¹]))
    (laurentMatrixOp (↑U⁻¹ : Matrix ι ι R[T;T⁻¹]))
    (LinearMap.ext fun w ↦ by simp [LinearMap.comp_apply, ← laurentMatrixOp_mul])
    (LinearMap.ext fun w ↦ by simp [LinearMap.comp_apply, ← laurentMatrixOp_mul])

/-- Definitional equation for `PaperLib.BehavioralControl.laurentMatrixOpEquiv`. -/
theorem laurentMatrixOpEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι R[T;T⁻¹])ˣ) (w : ℤ → (ι → R)) :
    laurentMatrixOpEquiv U w = laurentMatrixOp (U : Matrix ι ι R[T;T⁻¹]) w := by rfl

@[simp, grind =] theorem laurentMatrixOpEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι R[T;T⁻¹])ˣ) (w : ℤ → (ι → R)) :
    laurentMatrixOpEquiv U w = laurentMatrixOp (U : Matrix ι ι R[T;T⁻¹]) w := by rfl

@[simp, grind =] theorem laurentMatrixOpEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι R[T;T⁻¹])ˣ) (w : ℤ → (ι → R)) :
    (laurentMatrixOpEquiv U).symm w = laurentMatrixOp (↑U⁻¹ : Matrix ι ι R[T;T⁻¹]) w := by rfl

/-- The reciprocal transpose (adjoint) `H*(T) = H(T⁻¹)ᵀ` of a Laurent polynomial matrix `H`. -/
noncomputable def laurentAdjointMat {κ ι : Type*} (H : Matrix κ ι R[T;T⁻¹]) :
    Matrix ι κ R[T;T⁻¹] :=
  Matrix.of fun j i ↦ LaurentPolynomial.invert (H i j)

/-- Definitional equation for `PaperLib.BehavioralControl.laurentAdjointMat`. -/
theorem laurentAdjointMat_def {κ ι : Type*} (H : Matrix κ ι R[T;T⁻¹]) :
    laurentAdjointMat H = Matrix.of fun j i ↦ LaurentPolynomial.invert (H i j) := by rfl

@[simp, grind =] theorem laurentAdjointMat_apply {κ ι : Type*} (H : Matrix κ ι R[T;T⁻¹])
    (j : ι) (i : κ) : laurentAdjointMat H j i = LaurentPolynomial.invert (H i j) := by rfl

@[simp] theorem laurentAdjointMat_adjoint {κ ι : Type*} (H : Matrix κ ι R[T;T⁻¹]) :
    laurentAdjointMat (laurentAdjointMat H) = H := by ext i j; simp

/-- The reciprocal adjoint reverses matrix multiplication. -/
theorem laurentAdjointMat_mul {κ μ ι : Type*} [Fintype μ] (A : Matrix κ μ R[T;T⁻¹])
    (B : Matrix μ ι R[T;T⁻¹]) :
    laurentAdjointMat (A * B) = laurentAdjointMat B * laurentAdjointMat A := by
  ext j i; simp [Matrix.mul_apply, map_sum, map_mul, mul_comm]

@[simp] theorem laurentAdjointMat_one {ι : Type*} [DecidableEq ι] :
    laurentAdjointMat (1 : Matrix ι ι R[T;T⁻¹]) = 1 := by
  funext j i; by_cases h : i = j <;> simp [Matrix.one_apply, h, Ne.symm]

/-- The kernel behavior `ker R(σ) ⊆ (ℤ → (ι → R))` cut out by a Laurent matrix `R_mat`. -/
noncomputable def kernelBehavior {κ ι : Type*} [Fintype ι] (R_mat : Matrix κ ι R[T;T⁻¹]) :
    Submodule R (ℤ → (ι → R)) := LinearMap.ker (laurentMatrixOp R_mat)

/-- Definitional equation for `PaperLib.BehavioralControl.kernelBehavior`. -/
theorem kernelBehavior_def {κ ι : Type*} [Fintype ι] (R_mat : Matrix κ ι R[T;T⁻¹]) :
    kernelBehavior R_mat = LinearMap.ker (laurentMatrixOp R_mat) := by rfl

/-- The image behavior `im M(σ) ⊆ (ℤ → (ι → R))` generated by a Laurent matrix `M_mat`. -/
noncomputable def imageBehavior {ι μ : Type*} [Fintype μ] (M_mat : Matrix ι μ R[T;T⁻¹]) :
    Submodule R (ℤ → (ι → R)) := LinearMap.range (laurentMatrixOp M_mat)

/-- Definitional equation for `PaperLib.BehavioralControl.imageBehavior`. -/
theorem imageBehavior_def {ι μ : Type*} [Fintype μ] (M_mat : Matrix ι μ R[T;T⁻¹]) :
    imageBehavior M_mat = LinearMap.range (laurentMatrixOp M_mat) := by rfl

@[simp, grind =] theorem mem_kernelBehavior_iff {κ ι : Type*} [Fintype ι]
    (R_mat : Matrix κ ι R[T;T⁻¹]) (w : ℤ → (ι → R)) :
    w ∈ kernelBehavior R_mat ↔ laurentMatrixOp R_mat w = 0 := Iff.rfl

@[grind =] theorem mem_imageBehavior_iff {ι μ : Type*} [Fintype μ]
    (M_mat : Matrix ι μ R[T;T⁻¹]) (w : ℤ → (ι → R)) :
    w ∈ imageBehavior M_mat ↔ ∃ ℓ : ℤ → (μ → R), laurentMatrixOp M_mat ℓ = w := Iff.rfl

/-- If `R_mat * M_mat = 0`, then `imageBehavior M_mat ≤ kernelBehavior R_mat`. -/
theorem imageBehavior_le_kernelBehavior_of_mul_eq_zero {κ ι μ : Type*} [Fintype ι] [Fintype μ]
    {R_mat : Matrix κ ι R[T;T⁻¹]} {M_mat : Matrix ι μ R[T;T⁻¹]} (h : R_mat * M_mat = 0) :
    imageBehavior M_mat ≤ kernelBehavior R_mat := by
  rintro w ⟨ℓ, rfl⟩; rw [mem_kernelBehavior_iff, ← laurentMatrixOp_mul, h, laurentMatrixOp_zero]

/-- Left multiplication by an invertible Laurent matrix leaves `kernelBehavior` unchanged. -/
theorem kernelBehavior_mul_of_isUnit {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {U : Matrix κ κ R[T;T⁻¹]} (hU : IsUnit U) (R_mat : Matrix κ ι R[T;T⁻¹]) :
    kernelBehavior (U * R_mat) = kernelBehavior R_mat := by
  ext w; rw [mem_kernelBehavior_iff, mem_kernelBehavior_iff, laurentMatrixOp_mul]
  exact ⟨fun hw ↦ (laurentMatrixOp_bijective_of_isUnit hU).1 (by simpa using hw),
    fun hw ↦ by rw [hw, map_zero]⟩

/-- Right multiplication by an invertible Laurent matrix leaves `imageBehavior` unchanged. -/
theorem imageBehavior_mul_of_isUnit {ι μ : Type*} [Fintype μ] [DecidableEq μ]
    (M_mat : Matrix ι μ R[T;T⁻¹]) {U : Matrix μ μ R[T;T⁻¹]} (hU : IsUnit U) :
    imageBehavior (M_mat * U) = imageBehavior M_mat := by
  ext w; rw [mem_imageBehavior_iff, mem_imageBehavior_iff]
  refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ⟨laurentMatrixOp U ℓ, by rwa [← laurentMatrixOp_mul]⟩, fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  obtain ⟨ℓ', rfl⟩ := (laurentMatrixOp_bijective_of_isUnit hU).2 ℓ
  exact ⟨ℓ', by rwa [laurentMatrixOp_mul]⟩

/-- An invertible square Laurent matrix has trivial kernel behavior. -/
theorem kernelBehavior_eq_bot_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι R[T;T⁻¹]} (hU : IsUnit U) : kernelBehavior U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  exact fun w hw ↦ (laurentMatrixOp_bijective_of_isUnit hU).1 (by simpa using hw)

/-- An invertible square Laurent matrix has full image behavior. -/
theorem imageBehavior_eq_top_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι R[T;T⁻¹]} (hU : IsUnit U) : imageBehavior U = ⊤ := by
  rw [Submodule.eq_top_iff']; exact fun w ↦ (laurentMatrixOp_bijective_of_isUnit hU).2 w

@[simp] theorem imageBehavior_zero {ι μ : Type*} [Fintype μ] :
    imageBehavior (0 : Matrix ι μ R[T;T⁻¹]) = ⊥ := by ext w; simp [mem_imageBehavior_iff, eq_comm]

@[simp] theorem kernelBehavior_zero {κ ι : Type*} [Fintype ι] :
    kernelBehavior (0 : Matrix κ ι R[T;T⁻¹]) = ⊤ := by ext w; simp

/-- A behavior `B : Submodule R (ℤ → (ι → R))` is controllable if it admits a finite-dimensional
Laurent image representation `B = imageBehavior M_mat`. -/
def IsControllableBehavior {ι : Type*} (B : Submodule R (ℤ → (ι → R))) : Prop :=
  ∃ (m : ℕ) (M_mat : Matrix ι (Fin m) R[T;T⁻¹]), B = imageBehavior M_mat

/-- Definitional equation for `PaperLib.BehavioralControl.IsControllableBehavior`. -/
theorem isControllableBehavior_def {ι : Type*} (B : Submodule R (ℤ → (ι → R))) :
    IsControllableBehavior B =
      ∃ (m : ℕ) (M_mat : Matrix ι (Fin m) R[T;T⁻¹]), B = imageBehavior M_mat := by rfl

@[grind =] theorem isControllableBehavior_iff {ι : Type*} (B : Submodule R (ℤ → (ι → R))) :
    IsControllableBehavior B ↔
      ∃ (m : ℕ) (M_mat : Matrix ι (Fin m) R[T;T⁻¹]), B = imageBehavior M_mat := Iff.rfl

/-- Every image behavior over a finite latent index type is controllable. -/
theorem isControllableBehavior_imageBehavior {ι μ : Type*} [Fintype μ]
    (M_mat : Matrix ι μ R[T;T⁻¹]) : IsControllableBehavior (imageBehavior M_mat) := by
  classical
  let e : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
  refine ⟨Fintype.card μ, M_mat.submatrix id e.symm, ?_⟩
  ext w; rw [mem_imageBehavior_iff, mem_imageBehavior_iff]
  constructor
  · rintro ⟨ℓ, rfl⟩
    refine ⟨fun s k ↦ ℓ s (e.symm k), ?_⟩
    ext t i; simp only [laurentMatrixOp_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm (fun j ↦ laurentOp (M_mat i j) (fun s ↦ ℓ s j) t)
  · rintro ⟨ℓ, rfl⟩
    refine ⟨fun s j ↦ ℓ s (e j), ?_⟩
    ext t i; simp only [laurentMatrixOp_apply, Matrix.submatrix_apply, id_eq]
    exact (Equiv.sum_comp e.symm (fun j ↦ laurentOp (M_mat i j) (fun s ↦ ℓ s (e j)) t)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp)

/-- The trivial zero behavior is controllable. -/
theorem isControllableBehavior_bot {ι : Type*} :
    IsControllableBehavior (⊥ : Submodule R (ℤ → (ι → R))) := ⟨0, 0, by simp⟩

/-- The image of a controllable behavior under any matrix Laurent operator is controllable. -/
theorem isControllableBehavior_map {κ ι : Type*} [Fintype ι] {B : Submodule R (ℤ → (ι → R))}
    (hB : IsControllableBehavior B) (P : Matrix κ ι R[T;T⁻¹]) :
    IsControllableBehavior (B.map (laurentMatrixOp P)) := by
  obtain ⟨m, M_mat, rfl⟩ := hB
  refine ⟨m, P * M_mat, ?_⟩
  ext w; simp only [Submodule.mem_map, mem_imageBehavior_iff]
  constructor
  · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩; exact ⟨ℓ, laurentMatrixOp_mul P M_mat ℓ⟩
  · rintro ⟨ℓ, rfl⟩
    exact ⟨laurentMatrixOp M_mat ℓ, ⟨ℓ, rfl⟩, (laurentMatrixOp_mul P M_mat ℓ).symm⟩

/-- A square `g × g` Laurent polynomial matrix is unimodular if it is a unit in the matrix ring. -/
def IsUnimodularLaurent {g : ℕ} (U : Matrix (Fin g) (Fin g) R[T;T⁻¹]) : Prop := IsUnit U

/-- Definitional equation for `PaperLib.BehavioralControl.IsUnimodularLaurent`. -/
theorem isUnimodularLaurent_def {g : ℕ} (U : Matrix (Fin g) (Fin g) R[T;T⁻¹]) :
    IsUnimodularLaurent U = IsUnit U := by rfl

@[simp, grind =] theorem isUnimodularLaurent_iff {g : ℕ} (U : Matrix (Fin g) (Fin g) R[T;T⁻¹]) :
    IsUnimodularLaurent U ↔ IsUnit U := Iff.rfl

end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]

/-- Subtraction law for `laurentMatrixOp` in the matrix argument. -/
theorem laurentMatrixOp_sub {κ ι : Type*} [Fintype ι] (A B : Matrix κ ι R[T;T⁻¹])
    (w : ℤ → (ι → R)) :
    laurentMatrixOp (A - B) w = laurentMatrixOp A w - laurentMatrixOp B w := by
  ext t i; simp [laurentOp_sub, Finset.sum_sub_distrib]

/-- Negation law for `laurentMatrixOp` in the matrix argument. -/
theorem laurentMatrixOp_neg {κ ι : Type*} [Fintype ι] (A : Matrix κ ι R[T;T⁻¹])
    (w : ℤ → (ι → R)) :
    laurentMatrixOp (-A) w = -laurentMatrixOp A w := by ext t i; simp [laurentOp_neg]

/-- Over a commutative ring, a square Laurent matrix is unimodular iff its determinant is a unit. -/
theorem isUnimodularLaurent_iff_isUnit_det {g : ℕ} (U : Matrix (Fin g) (Fin g) R[T;T⁻¹]) :
    IsUnimodularLaurent U ↔ IsUnit U.det := Matrix.isUnit_iff_isUnit_det U

/-- Over a commutative ring without zero divisors, a square Laurent matrix is unimodular iff its
determinant is a unit monomial `C c * T k`. -/
theorem isUnimodularLaurent_iff_exists_monomial [NoZeroDivisors R] {g : ℕ}
    (U : Matrix (Fin g) (Fin g) R[T;T⁻¹]) :
    IsUnimodularLaurent U ↔
      ∃ c : R, IsUnit c ∧ ∃ k : ℤ, U.det = LaurentPolynomial.C c * LaurentPolynomial.T k := by
  rw [isUnimodularLaurent_iff_isUnit_det, LaurentPolynomial.isUnit_iff]
  exact ⟨fun ⟨c, hc, k, h⟩ ↦ ⟨c, hc, k, h.symm⟩, fun ⟨c, hc, k, h⟩ ↦ ⟨c, hc, k, h.symm⟩⟩

end CommRing
end MatrixOperators

/-! ### PID structure, scalar surjectivity, and kernel dimension over a field -/

section FieldScalarOps

/-- Over a field `K`, the Laurent polynomial ring `K[T;T⁻¹]` is a principal ideal ring. -/
theorem isPrincipalIdealRing_laurentPolynomial (K : Type*) [Field K] :
    IsPrincipalIdealRing K[T;T⁻¹] :=
  IsLocalization.isPrincipalIdealRing (Submonoid.powers (Polynomial.X : Polynomial K)) K[T;T⁻¹]

private lemma laurentOp_eq_sum_range {K : Type*} [Field K] {g : K[T;T⁻¹]} {d : ℕ}
    (hlo : ∀ m : ℤ, m < 0 → g.coeff m = 0) (hhi : ∀ m : ℤ, (d : ℤ) < m → g.coeff m = 0)
    (w : ℤ → K) (t : ℤ) :
    laurentOp (M := K) g w t = ∑ k ∈ Finset.range (d + 1), g.coeff (k : ℤ) * w (t + k) := by
  rw [laurentOp_apply, Finsupp.sum]
  have hsub : g.coeff.support ⊆ (Finset.range (d + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    intro m hm
    have hne := Finsupp.mem_support_iff.mp hm
    have hm0 : 0 ≤ m := by by_contra hlt; exact hne (hlo m (lt_of_not_ge hlt))
    have hmd : m ≤ (d : ℤ) := by by_contra hgt; exact hne (hhi m (lt_of_not_ge hgt))
    exact Finset.mem_map.mpr ⟨m.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hm0⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_map]; rfl
  · intro m _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]

private lemma exists_unique_recurrence_solution {K : Type*} [Field K] {g : K[T;T⁻¹]} {d : ℕ}
    (h0 : g.coeff 0 ≠ 0) (hd : g.coeff (d : ℤ) ≠ 0)
    (hlo : ∀ m : ℤ, m < 0 → g.coeff m = 0) (hhi : ∀ m : ℤ, (d : ℤ) < m → g.coeff m = 0)
    (y : ℤ → K) (c : Fin d → K) :
    ∃! w : ℤ → K, (∀ i : Fin d, w (i : ℤ) = c i) ∧ laurentOp (M := K) g w = y := by
  let wFwd : ℕ → K := Nat.lt_wfRel.wf.fix fun n ih ↦
    if hn : n < d then c ⟨n, hn⟩
    else (g.coeff (d : ℤ))⁻¹ *
      (y (n - d : ℕ) - ∑ k : Fin d, g.coeff (k : ℤ) *
        ih ((n - d) + k) (show (n - d) + k < n by omega))
  have hwFwd_lt (n : ℕ) (hn : n < d) : wFwd n = c ⟨n, hn⟩ := by
    rw [show wFwd n = _ from WellFounded.fix_eq _ _ n]; simp [hn]
  have hwFwd_ge (n : ℕ) (hn : d ≤ n) :
      wFwd n = (g.coeff (d : ℤ))⁻¹ *
        (y (n - d : ℕ) - ∑ k : Fin d, g.coeff (k : ℤ) * wFwd ((n - d) + k)) := by
    rw [show wFwd n = _ from WellFounded.fix_eq _ _ n]
    simp only [Nat.not_lt.mpr hn, ↓reduceDIte]; rfl
  let wNeg : ℕ → K := Nat.lt_wfRel.wf.fix fun m ih ↦
    (g.coeff 0)⁻¹ *
      (y (-(m + 1 : ℤ)) -
        ∑ k : Fin d, g.coeff ((k : ℕ) + 1 : ℤ) *
          if hk : m ≤ (k : ℕ) then wFwd ((k : ℕ) - m)
          else ih (m - (k : ℕ) - 1) (show m - (k : ℕ) - 1 < m by omega))
  have hwNeg_eq (m : ℕ) :
      wNeg m = (g.coeff 0)⁻¹ *
        (y (-(m + 1 : ℤ)) -
          ∑ k : Fin d, g.coeff ((k : ℕ) + 1 : ℤ) *
            if m ≤ (k : ℕ) then wFwd ((k : ℕ) - m) else wNeg (m - (k : ℕ) - 1)) := by
    rw [show wNeg m = _ from WellFounded.fix_eq _ _ m]; rfl
  let w : ℤ → K := fun t ↦ if 0 ≤ t then wFwd t.toNat else wNeg ((-t - 1).toNat)
  have hw_nonneg (n : ℕ) : w (n : ℤ) = wFwd n := by simp [w]
  have hw_neg (m : ℕ) : w (-(m + 1 : ℤ)) = wNeg m := by
    simp only [w, show ¬ (0 : ℤ) ≤ -(m + 1 : ℤ) by omega, ↓reduceIte]; congr 1; omega
  have hw_sol : laurentOp (M := K) g w = y := by
    ext t; rw [laurentOp_eq_sum_range hlo hhi]
    by_cases ht : 0 ≤ t
    · lift t to ℕ using ht
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
      have hterm (k : Fin d) : w ((t : ℤ) + (k : ℕ)) = wFwd (t + k) := by
        simpa [Nat.cast_add] using hw_nonneg (t + k)
      have hlast : w ((t : ℤ) + (d : ℕ)) = wFwd (t + d) := by
        simpa [Nat.cast_add] using hw_nonneg (t + d)
      simp_rw [hterm, hlast]
      rw [hwFwd_ge (t + d) (Nat.le_add_left d t), Nat.add_sub_cancel, mul_inv_cancel_left₀ hd]
      ring
    · push Not at ht
      let m : ℕ := (-t - 1).toNat
      rw [show t = -(m + 1 : ℤ) by omega, Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
      have h0_term : w (-(m + 1 : ℤ) + ((0 : ℕ) : ℤ)) = wNeg m := by simpa using hw_neg m
      have hpos (k : Fin d) :
          w (-(m + 1 : ℤ) + (((k : ℕ) + 1 : ℕ) : ℤ)) =
            if m ≤ (k : ℕ) then wFwd ((k : ℕ) - m) else wNeg (m - (k : ℕ) - 1) := by
        split_ifs with hk
        · rw [show -(m + 1 : ℤ) + (((k : ℕ) + 1 : ℕ) : ℤ) = (((k : ℕ) - m : ℕ) : ℤ) by omega,
            hw_nonneg]
        · rw [show -(m + 1 : ℤ) + (((k : ℕ) + 1 : ℕ) : ℤ) = -((m - (k : ℕ) - 1 : ℕ) + 1 : ℤ)
            by omega, hw_neg]
      simp_rw [hpos, h0_term]
      rw [Nat.cast_zero, hwNeg_eq m, mul_inv_cancel_left₀ h0]
      simp only [Nat.cast_add, Nat.cast_one]; ring
  refine ⟨w, ⟨fun i ↦ by rw [hw_nonneg, hwFwd_lt i i.isLt], hw_sol⟩, ?_⟩
  rintro w' ⟨hw'_init, hw'_sol⟩
  have hu_op : laurentOp (M := K) g (w' - w) = 0 := by rw [map_sub, hw'_sol, hw_sol, sub_self]
  have hu_nonneg : ∀ n : ℕ, (w' - w) (n : ℤ) = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < d
      · simp [hw'_init ⟨n, hn⟩, hw_nonneg, hwFwd_lt n hn]
      · have hstep := congrFun hu_op ((n - d : ℕ) : ℤ)
        rw [laurentOp_eq_sum_range hlo hhi, Finset.sum_range_succ, Pi.zero_apply] at hstep
        have hsum0 :
            ∑ k ∈ Finset.range d, g.coeff (k : ℤ) * (w' - w) (((n - d : ℕ) : ℤ) + (k : ℤ)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hklt := Finset.mem_range.mp hk
            rw [show ((n - d : ℕ) : ℤ) + (k : ℤ) = (((n - d) + k : ℕ) : ℤ) by omega,
              ih ((n - d) + k) (by omega), mul_zero]
        rw [hsum0, zero_add, show ((n - d : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) by omega] at hstep
        exact (mul_eq_zero.mp hstep).resolve_left hd
  have hu_neg : ∀ m : ℕ, (w' - w) (-(m + 1 : ℤ)) = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hstep := congrFun hu_op (-(m + 1 : ℤ))
      rw [laurentOp_eq_sum_range hlo hhi, Finset.sum_range_succ', Pi.zero_apply] at hstep
      have hsum0 :
          ∑ k ∈ Finset.range d,
            g.coeff (((k + 1 : ℕ) : ℤ)) * (w' - w) (-(m + 1 : ℤ) + ((k + 1 : ℕ) : ℤ)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hmk : m ≤ k
          · rw [show -(m + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k - m : ℕ) : ℤ) by omega,
              hu_nonneg (k - m), mul_zero]
          · rw [show -(m + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = -((m - k - 1 : ℕ) + 1 : ℤ) by omega,
              ih (m - k - 1) (by omega), mul_zero]
      rw [hsum0, zero_add, Nat.cast_zero, add_zero] at hstep
      exact (mul_eq_zero.mp hstep).resolve_left h0
  ext t; refine sub_eq_zero.mp ?_
  by_cases ht : 0 ≤ t
  · lift t to ℕ using ht; exact hu_nonneg t
  · push Not at ht
    rw [show t = -(((-t - 1).toNat : ℕ) + 1 : ℤ) by omega]; exact hu_neg (-t - 1).toNat

private lemma normalized_laurent_spec {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    let g := f * LaurentPolynomial.T (-PaperLib.LaurentPolynomial.minExp f)
    g.coeff 0 ≠ 0 ∧ g.coeff (PaperLib.LaurentPolynomial.expSpan f : ℤ) ≠ 0 ∧
      (∀ m : ℤ, m < 0 → g.coeff m = 0) ∧
      (∀ m : ℤ, (PaperLib.LaurentPolynomial.expSpan f : ℤ) < m → g.coeff m = 0) := by
  intro g
  have hcoeff (m : ℤ) : g.coeff m = f.coeff (m + PaperLib.LaurentPolynomial.minExp f) := by
    rw [show g = LaurentPolynomial.T (-PaperLib.LaurentPolynomial.minExp f) * f by rw [mul_comm],
      LaurentPolynomial.coeff_T_mul, sub_neg_eq_add]
  refine ⟨?_, ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hcoeff, zero_add]; exact LaurentPolynomial.coeff_minExp_ne_zero hf
  · rw [hcoeff, PaperLib.LaurentPolynomial.coe_expSpan, sub_add_cancel]
    exact PaperLib.LaurentPolynomial.coeff_maxExp_ne_zero hf
  · rw [hcoeff]; exact LaurentPolynomial.coeff_eq_zero_of_lt_minExp f (by omega)
  · rw [hcoeff]; have hspan := PaperLib.LaurentPolynomial.coe_expSpan f
    exact PaperLib.LaurentPolynomial.coeff_eq_zero_of_maxExp_lt f (by omega)

/-- Over a field `K`, every nonzero scalar Laurent shift operator `laurentOp f` is surjective on
`ℤ → K`. -/
theorem surjective_laurentOp_of_ne_zero {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    Function.Surjective (laurentOp (M := K) f) := by
  obtain ⟨h0, hd, hlo, hhi⟩ := normalized_laurent_spec hf
  intro y
  obtain ⟨w, ⟨_, hw⟩, _⟩ := exists_unique_recurrence_solution h0 hd hlo hhi y 0
  exact ⟨seqShift (-PaperLib.LaurentPolynomial.minExp f) w,
    by rw [← laurentOp_T (R := K), ← laurentOp_mul, hw]⟩

/-- Initial-window evaluation on `ker (laurentOp f)` is bijective onto `Fin (expSpan f) → K` for
every nonzero `f : K[T;T⁻¹]`. -/
theorem bijective_evalWindow_ker_laurentOp {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    Function.Bijective
      (fun (w : LinearMap.ker (laurentOp (M := K) f))
        (i : Fin (PaperLib.LaurentPolynomial.expSpan f)) ↦ w.val (i : ℤ)) := by
  have hker_eq (w : ℤ → K) :
      laurentOp (M := K) (f * LaurentPolynomial.T (-PaperLib.LaurentPolynomial.minExp f)) w = 0 ↔
        laurentOp (M := K) f w = 0 := by
    rw [mul_comm, laurentOp_mul, laurentOp_T]
    have hshift0 : seqShift (PaperLib.LaurentPolynomial.minExp f) (0 : ℤ → K) = 0 := rfl
    exact ⟨fun h ↦ by
        simpa [hshift0] using congrArg (seqShift (PaperLib.LaurentPolynomial.minExp f)) h,
      fun h ↦ by rw [h]; rfl⟩
  obtain ⟨h0, hd, hlo, hhi⟩ := normalized_laurent_spec hf
  refine ⟨fun w₁ w₂ h ↦ Subtype.ext ?_, fun c ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ := exists_unique_recurrence_solution h0 hd hlo hhi 0
      (fun i : Fin (PaperLib.LaurentPolynomial.expSpan f) ↦ w₁.val (i : ℤ))
    exact (huniq w₁.val ⟨fun _ ↦ rfl, (hker_eq w₁.val).mpr w₁.property⟩).trans
      (huniq w₂.val ⟨fun i ↦ (congrFun h i).symm, (hker_eq w₂.val).mpr w₂.property⟩).symm
  · obtain ⟨w, ⟨hinit, hsol⟩, _⟩ := exists_unique_recurrence_solution h0 hd hlo hhi 0 c
    exact ⟨⟨w, (hker_eq w).mp hsol⟩, funext hinit⟩

/-- Explicit `K`-linear isomorphism identifying the kernel of a nonzero scalar Laurent operator
`laurentOp f` with initial-window values `Fin (expSpan f) → K`. -/
noncomputable def kerLaurentOpEquivFin {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    LinearMap.ker (laurentOp (M := K) f) ≃ₗ[K]
      (Fin (PaperLib.LaurentPolynomial.expSpan f) → K) :=
  let evalWin : LinearMap.ker (laurentOp (M := K) f) →ₗ[K]
      (Fin (PaperLib.LaurentPolynomial.expSpan f) → K) :=
    { toFun := fun w i ↦ w.val (i : ℤ), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofBijective evalWin (bijective_evalWindow_ker_laurentOp hf)

@[simp] theorem kerLaurentOpEquivFin_apply {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0)
    (w : LinearMap.ker (laurentOp (M := K) f))
    (i : Fin (PaperLib.LaurentPolynomial.expSpan f)) :
    kerLaurentOpEquivFin hf w i = w.val (i : ℤ) := by rfl

/-- Over a field `K`, the kernel of any nonzero scalar Laurent operator is finite-dimensional. -/
theorem finiteDimensional_ker_laurentOp {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    Module.Finite K (LinearMap.ker (laurentOp (M := K) f)) :=
  Module.Finite.equiv (kerLaurentOpEquivFin hf).symm

/-- Over a field `K`, the dimension of `ker (laurentOp f)` equals
`PaperLib.LaurentPolynomial.expSpan f` for every nonzero `f : K[T;T⁻¹]`. -/
theorem finrank_ker_laurentOp {K : Type*} [Field K] {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker (laurentOp (M := K) f)) =
      PaperLib.LaurentPolynomial.expSpan f := by
  rw [(kerLaurentOpEquivFin hf).finrank_eq, Module.finrank_fin_fun]

private lemma not_finite_int_fun (K : Type*) [Field K] : ¬ Module.Finite K (ℤ → K) := by
  intro hfin
  let φ : Polynomial K →ₗ[K] (ℤ → K) :=
    { toFun := fun p t ↦ if 0 ≤ t then p.coeff t.toNat else 0
      map_add' := fun p q ↦ by ext t; by_cases ht : 0 ≤ t <;> simp [ht]
      map_smul' := fun r p ↦ by ext t; by_cases ht : 0 ≤ t <;> simp [ht] }
  exact Polynomial.not_finite (Module.Finite.of_injective φ fun p q hpq ↦ by
    ext n; simpa [φ] using congrFun hpq (n : ℤ))

/-- Over a field `K`, the kernel of the zero Laurent operator is infinite-dimensional. -/
theorem not_finite_ker_laurentOp_zero {K : Type*} [Field K] :
    ¬ Module.Finite K (LinearMap.ker (laurentOp (M := K) (0 : K[T;T⁻¹]))) := by
  intro hfin
  have hker : LinearMap.ker (laurentOp (M := K) (0 : K[T;T⁻¹])) = ⊤ := by ext w; simp
  have : Module.Finite K (⊤ : Submodule K (ℤ → K)) := hker ▸ hfin
  exact not_finite_int_fun K (Module.Finite.equiv Submodule.topEquiv)

end FieldScalarOps

/-! ### Smith normal form behavioral decomposition and adjoint finiteness -/

section BehavioralDecomposition

private lemma module_finite_submodule_map {K V W : Type*} [Field K] [AddCommGroup V]
    [AddCommGroup W] [Module K V] [Module K W] (f : V →ₗ[K] W) (p : Submodule K V)
    [Module.Finite K p] : Module.Finite K (p.map f) :=
  Module.Finite.of_surjective (f.submoduleMap p) fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩

private lemma kernelBehavior_map_equiv_of_snf {K : Type*} [Field K] {g q : ℕ}
    {R_mat D : Matrix (Fin g) (Fin q) K[T;T⁻¹]}
    {U : GL (Fin g) K[T;T⁻¹]} {V : GL (Fin q) K[T;T⁻¹]}
    (hSNF : (U : Matrix (Fin g) (Fin g) K[T;T⁻¹]) * R_mat *
      (V : Matrix (Fin q) (Fin q) K[T;T⁻¹]) = D) :
    (kernelBehavior D).map (laurentMatrixOpEquiv V).toLinearMap = kernelBehavior R_mat := by
  ext w; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_kernelBehavior_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [laurentMatrixOpEquiv_apply]
    have hU : laurentMatrixOp (U : Matrix (Fin g) (Fin g) K[T;T⁻¹])
        (laurentMatrixOp R_mat (laurentMatrixOp (V : Matrix (Fin q) (Fin q) K[T;T⁻¹]) z)) = 0 := by
      rw [← laurentMatrixOp_mul (U : Matrix (Fin g) (Fin g) K[T;T⁻¹]), ← laurentMatrixOp_mul,
        hSNF, hz]
    exact (laurentMatrixOp_bijective_of_isUnit U.isUnit).1 (by simpa using hU)
  · intro hw
    refine ⟨(laurentMatrixOpEquiv V).symm w, ?_, (laurentMatrixOpEquiv V).apply_symm_apply w⟩
    rw [← hSNF, laurentMatrixOp_mul, laurentMatrixOp_mul, laurentMatrixOpEquiv_symm_apply,
      ← laurentMatrixOp_mul (V : Matrix (Fin q) (Fin q) K[T;T⁻¹]), Units.mul_inv,
      laurentMatrixOp_one, hw, map_zero]

private lemma mem_kernelBehavior_rectDiagonal_iff {K : Type*} [Field K] {g q r : ℕ}
    (hrg : r ≤ g) (hrq : r ≤ q) (a : Fin r → K[T;T⁻¹]) (z : ℤ → (Fin q → K)) :
    z ∈ kernelBehavior (Matrix.rectDiagonal g q a) ↔
      ∀ i : Fin r, laurentOp (M := K) (a i) (fun s ↦ z s (Fin.castLE hrq i)) = 0 := by
  rw [mem_kernelBehavior_iff]
  constructor
  · intro hz i; ext t
    have hi := congrFun (congrFun hz t) (Fin.castLE hrg i)
    rw [laurentMatrixOp_apply, Pi.zero_apply, Finset.sum_eq_single (Fin.castLE hrq i)] at hi
    · rwa [Matrix.rectDiagonal_apply_same g q a (Fin.castLE hrg i) (Fin.castLE hrq i) rfl i.isLt]
        at hi
    · intro j _ hj
      rw [Matrix.rectDiagonal_apply_ne g q a (fun h ↦ hj (Fin.ext h.symm)), laurentOp_zero,
        Pi.zero_apply]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · intro h; ext t i; rw [laurentMatrixOp_apply, Pi.zero_apply]
    by_cases hi : (i : ℕ) < r
    · rw [Finset.sum_eq_single (⟨i, lt_of_lt_of_le hi hrq⟩ : Fin q)]
      · rw [Matrix.rectDiagonal_apply_same g q a i ⟨i, lt_of_lt_of_le hi hrq⟩ rfl hi]
        exact congrFun (h ⟨i, hi⟩) t
      · intro j _ hj
        rw [Matrix.rectDiagonal_apply_ne g q a (fun heq ↦ hj (Fin.ext heq.symm)), laurentOp_zero,
          Pi.zero_apply]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Matrix.rectDiagonal_apply_of_ge g q a (Nat.le_of_not_lt hi), laurentOp_zero,
          Pi.zero_apply]

private noncomputable def rectDiagAutSubmodule {K : Type*} [Field K] {q r : ℕ} (hrq : r ≤ q)
    (a : Fin r → K[T;T⁻¹]) : Submodule K (ℤ → (Fin q → K)) where
  carrier := { z |
    (∀ i : Fin r, laurentOp (M := K) (a i) (fun s ↦ z s (Fin.castLE hrq i)) = 0) ∧
    (∀ j : Fin q, r ≤ (j : ℕ) → ∀ s : ℤ, z s j = 0) }
  add_mem' {z₁ z₂} hz₁ hz₂ :=
    ⟨fun i ↦ by
      change laurentOp (M := K) (a i)
        ((fun s ↦ z₁ s (Fin.castLE hrq i)) + (fun s ↦ z₂ s (Fin.castLE hrq i))) = 0
      rw [map_add, hz₁.1 i, hz₂.1 i, add_zero],
    fun j hj s ↦ by simp [hz₁.2 j hj s, hz₂.2 j hj s]⟩
  zero_mem' := ⟨fun i ↦ by change laurentOp (M := K) (a i) 0 = 0; simp, fun _ _ _ ↦ rfl⟩
  smul_mem' c {z} hz :=
    ⟨fun i ↦ by
      change laurentOp (M := K) (a i) (c • fun s ↦ z s (Fin.castLE hrq i)) = 0
      rw [map_smul, hz.1 i, smul_zero],
    fun j hj s ↦ by simp [hz.2 j hj s]⟩

private noncomputable def rectDiagContrSubmodule (K : Type*) [Field K] (q r : ℕ) :
    Submodule K (ℤ → (Fin q → K)) where
  carrier := { z | ∀ j : Fin q, (j : ℕ) < r → ∀ s : ℤ, z s j = 0 }
  add_mem' {z₁ z₂} hz₁ hz₂ j hj s := by simp [hz₁ j hj s, hz₂ j hj s]
  zero_mem' _ _ _ := rfl
  smul_mem' c {z} hz j hj s := by simp [hz j hj s]

private lemma rectDiagAutSubmodule_finite {K : Type*} [Field K] {q r : ℕ} (hrq : r ≤ q)
    {a : Fin r → K[T;T⁻¹]} (ha : ∀ i : Fin r, a i ≠ 0) :
    Module.Finite K (rectDiagAutSubmodule hrq a) := by
  let φ : rectDiagAutSubmodule hrq a →ₗ[K]
      (∀ i : Fin r, LinearMap.ker (laurentOp (M := K) (a i))) :=
    { toFun := fun z i ↦ ⟨fun s ↦ z.val s (Fin.castLE hrq i), z.property.1 i⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective φ := fun z₁ z₂ h ↦ Subtype.ext <| by
    ext s j
    by_cases hj : (j : ℕ) < r
    · exact congrFun (congrArg Subtype.val (congrFun h ⟨j, hj⟩)) s
    · rw [z₁.property.2 j (Nat.le_of_not_lt hj) s, z₂.property.2 j (Nat.le_of_not_lt hj) s]
  have : ∀ i : Fin r, Module.Finite K (LinearMap.ker (laurentOp (M := K) (a i))) :=
    fun i ↦ finiteDimensional_ker_laurentOp (ha i)
  exact Module.Finite.of_injective φ hinj

private lemma rectDiagContrSubmodule_controllable (K : Type*) [Field K] {q r : ℕ} (hrq : r ≤ q) :
    IsControllableBehavior (rectDiagContrSubmodule K q r) := by
  let E : Matrix (Fin q) (Fin (q - r)) K[T;T⁻¹] :=
    Matrix.of fun j k ↦ if (j : ℕ) = r + (k : ℕ) then 1 else 0
  refine ⟨q - r, E, ?_⟩
  ext z; rw [mem_imageBehavior_iff]
  change (∀ j : Fin q, (j : ℕ) < r → ∀ s : ℤ, z s j = 0) ↔ _
  constructor
  · intro hz; refine ⟨fun s k ↦ z s ⟨r + (k : ℕ), by omega⟩, ?_⟩
    ext t j; rw [laurentMatrixOp_apply]
    by_cases hj : (j : ℕ) < r
    · rw [hz j hj t]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [E, show (j : ℕ) ≠ r + (k : ℕ) by omega]
    · have hk_lt : (j : ℕ) - r < q - r := by omega
      rw [Finset.sum_eq_single (⟨(j : ℕ) - r, hk_lt⟩ : Fin (q - r))]
      · have heq : (j : ℕ) = r + ((⟨(j : ℕ) - r, hk_lt⟩ : Fin (q - r)) : ℕ) := by dsimp; omega
        rw [show E j ⟨(j : ℕ) - r, hk_lt⟩ = 1 by dsimp [E]; exact ite_eq_left heq, laurentOp_one]
        congr 1; exact Fin.ext heq.symm
      · intro k _ hk
        simp [E, show (j : ℕ) ≠ r + (k : ℕ) by intro h; exact hk (Fin.ext (by dsimp; omega))]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · rintro ⟨ℓ, rfl⟩ j hj t; rw [laurentMatrixOp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [E, show (j : ℕ) ≠ r + (k : ℕ) by omega]

private lemma rectDiag_decomposition {K : Type*} [Field K] {g q r : ℕ}
    (hrg : r ≤ g) (hrq : r ≤ q) (a : Fin r → K[T;T⁻¹]) :
    rectDiagAutSubmodule hrq a ⊔ rectDiagContrSubmodule K q r =
      kernelBehavior (Matrix.rectDiagonal g q a) ∧
    rectDiagAutSubmodule hrq a ⊓ rectDiagContrSubmodule K q r = ⊥ := by
  constructor
  · apply le_antisymm
    · refine sup_le (fun z hz ↦ (mem_kernelBehavior_rectDiagonal_iff hrg hrq a z).mpr hz.1)
        fun z hz ↦ (mem_kernelBehavior_rectDiagonal_iff hrg hrq a z).mpr fun i ↦ ?_
      rw [show (fun s ↦ z s (Fin.castLE hrq i)) = 0 by ext s; exact hz _ i.isLt s, map_zero]
    · intro z hz
      rw [mem_kernelBehavior_rectDiagonal_iff hrg hrq a z] at hz
      let z₁ : ℤ → (Fin q → K) := fun s j ↦ if (j : ℕ) < r then z s j else 0
      let z₂ : ℤ → (Fin q → K) := fun s j ↦ if (j : ℕ) < r then 0 else z s j
      have hz₁ : z₁ ∈ rectDiagAutSubmodule hrq a :=
        ⟨fun i ↦ by rw [show (fun s ↦ z₁ s (Fin.castLE hrq i)) = fun s ↦ z s (Fin.castLE hrq i)
          by ext s; simp [z₁, i.isLt], hz i], fun j hj s ↦ by simp [z₁, Nat.not_lt.mpr hj]⟩
      have hz₂ : z₂ ∈ rectDiagContrSubmodule K q r := fun j hj s ↦ by simp [z₂, hj]
      rw [show z = z₁ + z₂ by ext s j; by_cases hj : (j : ℕ) < r <;> simp [z₁, z₂, hj]]
      exact Submodule.add_mem_sup hz₁ hz₂
  · rw [Submodule.eq_bot_iff]; intro z ⟨hz₁, hz₂⟩; ext s j
    by_cases hj : (j : ℕ) < r
    · exact hz₂ j hj s
    · exact hz₁.2 j (Nat.le_of_not_lt hj) s

private lemma controllable_le_rectDiagContrSubmodule {K : Type*} [Field K] {g q r : ℕ}
    (hrg : r ≤ g) (hrq : r ≤ q) {a : Fin r → K[T;T⁻¹]} (ha : ∀ i : Fin r, a i ≠ 0)
    {B' : Submodule K (ℤ → (Fin q → K))} (hB' : B' ≤ kernelBehavior (Matrix.rectDiagonal g q a))
    (hc : IsControllableBehavior B') :
    B' ≤ rectDiagContrSubmodule K q r := by
  obtain ⟨m, M_mat, rfl⟩ := hc
  have hM_zero (i : Fin r) (k : Fin m) : M_mat (Fin.castLE hrq i) k = 0 := by
    have hprod_zero : a i * M_mat (Fin.castLE hrq i) k = 0 := by
      rw [← laurentOp_eq_zero_iff]; intro w
      let ℓ : ℤ → (Fin m → K) := fun s j ↦ if j = k then w s else 0
      have hrow := (mem_kernelBehavior_rectDiagonal_iff hrg hrq a _).mp (hB' ⟨ℓ, rfl⟩) i
      have hcoord :
          (fun s ↦ laurentMatrixOp M_mat ℓ s (Fin.castLE hrq i)) =
            laurentOp (M_mat (Fin.castLE hrq i) k) w := by
        ext s; rw [laurentMatrixOp_apply, Finset.sum_eq_single k]
        · rw [show (fun r' ↦ ℓ r' k) = w by ext r'; simp [ℓ]]
        · intro j _ hjk
          rw [show (fun r' ↦ ℓ r' j) = 0 by ext r'; simp [ℓ, hjk], map_zero, Pi.zero_apply]
        · exact fun hmem_k ↦ False.elim (hmem_k (Finset.mem_univ _))
      rw [laurentOp_mul, ← hcoord, hrow]
    exact (mul_eq_zero.mp hprod_zero).resolve_left (ha i)
  rintro _ ⟨ℓ, rfl⟩ j hj t; rw [laurentMatrixOp_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [show j = Fin.castLE hrq ⟨j, hj⟩ from rfl, hM_zero ⟨j, hj⟩ k, laurentOp_zero, Pi.zero_apply]

private lemma rectDiagContrSubmodule_le_of_sup_eq {K : Type*} [Field K] {g q r : ℕ}
    (hrg : r ≤ g) (hrq : r ≤ q) {a : Fin r → K[T;T⁻¹]} (ha : ∀ i : Fin r, a i ≠ 0)
    {A₁ C₁ : Submodule K (ℤ → (Fin q → K))}
    (hsup : A₁ ⊔ C₁ = kernelBehavior (Matrix.rectDiagonal g q a))
    (hfin : Module.Finite K A₁) (hc : IsControllableBehavior C₁) :
    rectDiagContrSubmodule K q r ≤ C₁ := by
  have hC₁_le := controllable_le_rectDiagContrSubmodule hrg hrq ha (le_sup_right.trans_eq hsup) hc
  obtain ⟨m, M_mat, rfl⟩ := hc
  let π : (ℤ → (Fin q → K)) →ₗ[K] (ℤ → (Fin (q - r) → K)) :=
    { toFun := fun z t k ↦ z t ⟨r + (k : ℕ), by omega⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let M_bot : Matrix (Fin (q - r)) (Fin m) K[T;T⁻¹] :=
    Matrix.of fun k j ↦ M_mat ⟨r + (k : ℕ), by omega⟩ j
  have hπ_img : (imageBehavior M_mat).map π = imageBehavior M_bot := by
    ext y; simp only [Submodule.mem_map, mem_imageBehavior_iff]
    constructor
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩; exact ⟨ℓ, by ext t k; simp [π, M_bot]⟩
    · rintro ⟨ℓ, rfl⟩; exact ⟨laurentMatrixOp M_mat ℓ, ⟨ℓ, rfl⟩, by ext t k; simp [π, M_bot]⟩
  have hπ_top : A₁.map π ⊔ imageBehavior M_bot = ⊤ := by
    rw [← hπ_img, ← Submodule.map_sup, hsup, Submodule.eq_top_iff']; intro y
    let z : ℤ → (Fin q → K) := fun t j ↦
      if hj : (j : ℕ) < r then 0 else y t ⟨(j : ℕ) - r, by omega⟩
    have hz_mem : z ∈ kernelBehavior (Matrix.rectDiagonal g q a) :=
      (mem_kernelBehavior_rectDiagonal_iff hrg hrq a z).mpr fun i ↦ by
        rw [show (fun s ↦ z s (Fin.castLE hrq i)) = 0 by ext s; simp [z, i.isLt], map_zero]
    refine ⟨z, hz_mem, ?_⟩
    ext t k
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, z, show ¬ r + (k : ℕ) < r by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have : IsPrincipalIdealRing K[T;T⁻¹] := isPrincipalIdealRing_laurentPolynomial K
  obtain ⟨r', hr'1, hr'2, U', V', b, hb_ne, hSNF'⟩ := Matrix.exists_mul_mul_eq_rectDiagonal M_bot
  have himg_eq :
      (imageBehavior M_bot).map (laurentMatrixOpEquiv U').toLinearMap =
        imageBehavior (Matrix.rectDiagonal (q - r) m b) := by
    rw [← hSNF', imageBehavior_mul_of_isUnit _ V'.isUnit]
    ext y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, laurentMatrixOpEquiv_apply,
      mem_imageBehavior_iff]
    constructor
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩; exact ⟨ℓ, laurentMatrixOp_mul _ M_bot ℓ⟩
    · rintro ⟨ℓ, rfl⟩
      exact ⟨laurentMatrixOp M_bot ℓ, ⟨ℓ, rfl⟩, (laurentMatrixOp_mul _ M_bot ℓ).symm⟩
  have hr'_eq : r' = q - r := by
    by_contra hne
    have hlt : r' < q - r := lt_of_le_of_ne hr'1 hne
    let coord : (ℤ → (Fin (q - r) → K)) →ₗ[K] (ℤ → K) :=
      { toFun := fun y t ↦ y t ⟨r', hlt⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcoord_img : (imageBehavior (Matrix.rectDiagonal (q - r) m b)).map coord = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨_, ⟨ℓ, rfl⟩, rfl⟩; ext t
      simp only [coord, LinearMap.coe_mk, AddHom.coe_mk, laurentMatrixOp_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Matrix.rectDiagonal_apply_of_ge (q - r) m b le_rfl, laurentOp_zero, Pi.zero_apply]
    have htop_coord :
        ((A₁.map π).map (laurentMatrixOpEquiv U').toLinearMap).map coord = ⊤ := by
      have htop_U : (A₁.map π).map (laurentMatrixOpEquiv U').toLinearMap ⊔
          imageBehavior (Matrix.rectDiagonal (q - r) m b) = ⊤ := by
        rw [← himg_eq, ← Submodule.map_sup, hπ_top, Submodule.map_top, LinearEquiv.range]
      have h1 := congrArg (Submodule.map coord) htop_U
      rwa [Submodule.map_sup, hcoord_img, sup_bot_eq, Submodule.map_top,
        LinearMap.range_eq_top.mpr fun f ↦ ⟨fun t _ ↦ f t, rfl⟩] at h1
    have : Module.Finite K (A₁.map π) := module_finite_submodule_map π A₁
    have : Module.Finite K ((A₁.map π).map (laurentMatrixOpEquiv U').toLinearMap) :=
      module_finite_submodule_map _ _
    have hfin_top := module_finite_submodule_map coord
      ((A₁.map π).map (laurentMatrixOpEquiv U').toLinearMap)
    rw [htop_coord] at hfin_top
    exact not_finite_int_fun K (Module.Finite.equiv Submodule.topEquiv)
  subst hr'_eq
  have hD_top : imageBehavior (Matrix.rectDiagonal (q - r) m b) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    choose u hu using
      fun k : Fin (q - r) ↦ surjective_laurentOp_of_ne_zero (hb_ne k) (fun t ↦ y t k)
    refine ⟨fun t j ↦ if hj : (j : ℕ) < q - r then u ⟨j, hj⟩ t else 0, ?_⟩
    ext t k; rw [laurentMatrixOp_apply, Finset.sum_eq_single (Fin.castLE hr'2 k)]
    · rw [Matrix.rectDiagonal_apply_same (q - r) m b k (Fin.castLE hr'2 k) rfl k.isLt,
        show (fun s ↦
          if hj : ((Fin.castLE hr'2 k : Fin m) : ℕ) < q - r then u ⟨_, hj⟩ s else 0) = u k by
          ext s; simp [k.isLt], hu k]
    · intro j _ hj
      rw [Matrix.rectDiagonal_apply_ne (q - r) m b (fun h ↦ hj (Fin.ext h.symm)), laurentOp_zero,
        Pi.zero_apply]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hMbot_top : imageBehavior M_bot = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    have hmem : laurentMatrixOpEquiv U' y ∈
        (imageBehavior M_bot).map (laurentMatrixOpEquiv U').toLinearMap := by
      rw [himg_eq, hD_top]; trivial
    obtain ⟨y', hy', heq⟩ := hmem
    rwa [(laurentMatrixOpEquiv U').injective heq] at hy'
  intro z hz
  obtain ⟨z', hz', hπz'⟩ : π z ∈ (imageBehavior M_mat).map π := by rw [hπ_img, hMbot_top]; trivial
  suffices z = z' by rwa [this]
  ext t j
  by_cases hj : (j : ℕ) < r
  · rw [hz j hj t, hC₁_le hz' j hj t]
  · have hk : (j : ℕ) - r < q - r := by omega
    have hfin : (⟨r + ((⟨(j : ℕ) - r, hk⟩ : Fin (q - r)) : ℕ), by omega⟩ : Fin q) = j :=
      Fin.ext (by dsimp; omega)
    simpa [π, hfin] using (congrFun (congrFun hπz' t) ⟨(j : ℕ) - r, hk⟩).symm

/-- **Behavioral decomposition into autonomous and controllable subbehaviors.** Over any field `K`,
every kernel behavior `kernelBehavior R_mat` splits as a direct sum `B_aut ⊕ B_contr` where `B_aut`
is finite-dimensional over `K` and `B_contr` is controllable. -/
theorem exists_behavioral_decomposition {K : Type*} [Field K] {g q : ℕ}
    (R_mat : Matrix (Fin g) (Fin q) K[T;T⁻¹]) :
    ∃ (B_aut B_contr : Submodule K (ℤ → (Fin q → K))),
      B_aut ≤ kernelBehavior R_mat ∧ B_contr ≤ kernelBehavior R_mat ∧
      B_aut ⊔ B_contr = kernelBehavior R_mat ∧ B_aut ⊓ B_contr = ⊥ ∧
      Module.Finite K B_aut ∧ IsControllableBehavior B_contr := by
  have : IsPrincipalIdealRing K[T;T⁻¹] := isPrincipalIdealRing_laurentPolynomial K
  obtain ⟨r, hrg, hrq, U, V, a, ha_ne, hSNF⟩ := Matrix.exists_mul_mul_eq_rectDiagonal R_mat
  let e := laurentMatrixOpEquiv V
  obtain ⟨hsupD, hinfD⟩ := rectDiag_decomposition hrg hrq a
  let B_aut := (rectDiagAutSubmodule hrq a).map e.toLinearMap
  let B_contr := (rectDiagContrSubmodule K q r).map e.toLinearMap
  have hsup : B_aut ⊔ B_contr = kernelBehavior R_mat := by
    rw [← Submodule.map_sup, hsupD, kernelBehavior_map_equiv_of_snf hSNF]
  have hinf : B_aut ⊓ B_contr = ⊥ := by
    rw [← Submodule.map_inf _ e.injective, hinfD, Submodule.map_bot]
  have : Module.Finite K (rectDiagAutSubmodule hrq a) := rectDiagAutSubmodule_finite hrq ha_ne
  exact ⟨B_aut, B_contr, le_sup_left.trans_eq hsup, le_sup_right.trans_eq hsup, hsup, hinf,
    module_finite_submodule_map e.toLinearMap _,
    isControllableBehavior_map (rectDiagContrSubmodule_controllable K hrq) _⟩

/-- **Maximality of the controllable factor.** If `B_aut ⊔ B_contr = kernelBehavior R_mat` with
`Module.Finite K B_aut` and `IsControllableBehavior B_contr`, then every controllable subbehavior
`B' ≤ kernelBehavior R_mat` satisfies `B' ≤ B_contr`. -/
theorem controllable_subbehavior_le {K : Type*} [Field K] {g q : ℕ}
    {R_mat : Matrix (Fin g) (Fin q) K[T;T⁻¹]}
    {B_aut B_contr B' : Submodule K (ℤ → (Fin q → K))}
    (hsup : B_aut ⊔ B_contr = kernelBehavior R_mat)
    (hfin : Module.Finite K B_aut) (hcontr : IsControllableBehavior B_contr)
    (hB' : B' ≤ kernelBehavior R_mat) (hB'_contr : IsControllableBehavior B') :
    B' ≤ B_contr := by
  have : IsPrincipalIdealRing K[T;T⁻¹] := isPrincipalIdealRing_laurentPolynomial K
  obtain ⟨r, hrg, hrq, U, V, a, ha_ne, hSNF⟩ := Matrix.exists_mul_mul_eq_rectDiagonal R_mat
  let e := laurentMatrixOpEquiv V
  have hker_symm : (kernelBehavior R_mat).map e.symm.toLinearMap =
      kernelBehavior (Matrix.rectDiagonal g q a) := by
    rw [← kernelBehavior_map_equiv_of_snf hSNF]
    ext z; constructor
    · rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
      have heq : e.symm (laurentMatrixOpEquiv V z') = z' := e.symm_apply_apply z'
      change e.symm (laurentMatrixOpEquiv V z') ∈ kernelBehavior (Matrix.rectDiagonal g q a)
      rwa [heq]
    · exact fun hz ↦ ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
  have hsupD : B_aut.map e.symm.toLinearMap ⊔ B_contr.map e.symm.toLinearMap =
      kernelBehavior (Matrix.rectDiagonal g q a) := by rw [← Submodule.map_sup, hsup, hker_symm]
  have hle1 : B'.map e.symm.toLinearMap ≤ rectDiagContrSubmodule K q r :=
    controllable_le_rectDiagContrSubmodule hrg hrq ha_ne (hker_symm ▸ Submodule.map_mono hB')
      (isControllableBehavior_map hB'_contr _)
  have hle2 : rectDiagContrSubmodule K q r ≤ B_contr.map e.symm.toLinearMap :=
    rectDiagContrSubmodule_le_of_sup_eq hrg hrq ha_ne hsupD
      (module_finite_submodule_map e.symm.toLinearMap B_aut)
      (isControllableBehavior_map hcontr _)
  intro w hw
  obtain ⟨w', hw', heqw⟩ := hle2 (hle1 ⟨w, hw, rfl⟩)
  rwa [e.symm.injective heqw] at hw'

/-- **Uniqueness of the controllable factor.** Any two autonomous-plus-controllable decompositions
of `kernelBehavior R_mat` have the exact same controllable subbehavior. -/
theorem controllable_subbehavior_unique {K : Type*} [Field K] {g q : ℕ}
    {R_mat : Matrix (Fin g) (Fin q) K[T;T⁻¹]}
    {B_aut₁ B_contr₁ B_aut₂ B_contr₂ : Submodule K (ℤ → (Fin q → K))}
    (hsup₁ : B_aut₁ ⊔ B_contr₁ = kernelBehavior R_mat)
    (hfin₁ : Module.Finite K B_aut₁) (hcontr₁ : IsControllableBehavior B_contr₁)
    (hsup₂ : B_aut₂ ⊔ B_contr₂ = kernelBehavior R_mat)
    (hfin₂ : Module.Finite K B_aut₂) (hcontr₂ : IsControllableBehavior B_contr₂) :
    B_contr₁ = B_contr₂ :=
  le_antisymm
    (controllable_subbehavior_le hsup₂ hfin₂ hcontr₂ (le_sup_right.trans_eq hsup₁) hcontr₁)
    (controllable_subbehavior_le hsup₁ hfin₁ hcontr₁ (le_sup_right.trans_eq hsup₂) hcontr₂)

/-- Over a field `K`, `kernelBehavior R_mat` is finite-dimensional if and only if `R_mat.mulVec` is
injective (i.e., `R_mat` has full column rank over `K[T;T⁻¹]`). -/
theorem finiteDimensional_kernelBehavior_iff_injective_mulVec {K : Type*} [Field K] {g q : ℕ}
    (R_mat : Matrix (Fin g) (Fin q) K[T;T⁻¹]) :
    Module.Finite K (kernelBehavior R_mat) ↔ Function.Injective R_mat.mulVec := by
  have : IsPrincipalIdealRing K[T;T⁻¹] := isPrincipalIdealRing_laurentPolynomial K
  obtain ⟨r, hrg, hrq, U, V, a, ha_ne, hSNF⟩ := Matrix.exists_mul_mul_eq_rectDiagonal R_mat
  let e := laurentMatrixOpEquiv V
  have hker_eq := kernelBehavior_map_equiv_of_snf hSNF
  have hr_iff : r = q ↔ Function.Injective R_mat.mulVec := by
    constructor
    · rintro rfl v₁ v₂ hmul
      have hD : (Matrix.rectDiagonal g r a).mulVec
          ((↑V⁻¹ : Matrix (Fin r) (Fin r) K[T;T⁻¹]).mulVec (v₁ - v₂)) = 0 := by
        rw [← hSNF, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hmul, sub_self, Matrix.mulVec_zero]
      have hVinv : (↑V⁻¹ : Matrix (Fin r) (Fin r) K[T;T⁻¹]).mulVec (v₁ - v₂) = 0 := by
        funext j
        have hj := congrFun hD (Fin.castLE hrg j)
        rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨j.isLt, j.isLt⟩, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left (ha_ne j)
      have hv := congrArg (V : Matrix (Fin r) (Fin r) K[T;T⁻¹]).mulVec hVinv
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at hv
      exact sub_eq_zero.mp hv
    · intro hinj; by_contra hne
      have hlt : r < q := lt_of_le_of_ne hrq hne
      let v : Fin q → K[T;T⁻¹] := Pi.single ⟨r, hlt⟩ 1
      have hDv : (Matrix.rectDiagonal g q a).mulVec v = 0 := by
        funext i; rw [Matrix.rectDiagonal_mulVec_apply, Pi.zero_apply]
        split_ifs with h
        · simp [v, show (⟨i, h.2⟩ : Fin q) ≠ ⟨r, hlt⟩ from
            fun heq ↦ Nat.ne_of_lt h.1 (congrArg Fin.val heq)]
        · rfl
      have hRu : R_mat.mulVec ((V : Matrix (Fin q) (Fin q) K[T;T⁻¹]).mulVec v) = 0 := by
        have hU : (U : Matrix (Fin g) (Fin g) K[T;T⁻¹]).mulVec
            (R_mat.mulVec ((V : Matrix (Fin q) (Fin q) K[T;T⁻¹]).mulVec v)) = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSNF, hDv]
        have h1 := congrArg (↑U⁻¹ : Matrix (Fin g) (Fin g) K[T;T⁻¹]).mulVec hU
        rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have hv0 := congrArg (↑V⁻¹ : Matrix (Fin q) (Fin q) K[T;T⁻¹]).mulVec
        (hinj (hRu.trans (Matrix.mulVec_zero R_mat).symm))
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
      exact one_ne_zero (by simpa [v] using congrFun hv0 ⟨r, hlt⟩ : (1 : K[T;T⁻¹]) = 0)
  rw [← hr_iff]
  constructor
  · intro hfin; by_contra hne
    have hlt : r < q := lt_of_le_of_ne hrq hne
    let emb : (ℤ → K) →ₗ[K] kernelBehavior (Matrix.rectDiagonal g q a) :=
      { toFun := fun f ↦
          ⟨fun s j ↦ if j = ⟨r, hlt⟩ then f s else 0,
            (mem_kernelBehavior_rectDiagonal_iff hrg hrq a _).mpr fun i ↦ by
              have hne_i : Fin.castLE hrq i ≠ ⟨r, hlt⟩ :=
                fun h ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val h)
              rw [show (fun s ↦ if Fin.castLE hrq i = ⟨r, hlt⟩ then f s else 0) = 0 by
                ext s; simp [hne_i], map_zero]⟩
        map_add' := fun _ _ ↦ Subtype.ext <| by ext s j; by_cases h : j = ⟨r, hlt⟩ <;> simp [h]
        map_smul' := fun _ _ ↦ Subtype.ext <| by ext s j; by_cases h : j = ⟨r, hlt⟩ <;> simp [h] }
    have : Module.Finite K ((kernelBehavior (Matrix.rectDiagonal g q a)).map e.toLinearMap) :=
      hker_eq.symm ▸ hfin
    have : Module.Finite K (kernelBehavior (Matrix.rectDiagonal g q a)) :=
      Module.Finite.of_injective (e.toLinearMap.submoduleMap _)
        fun _ _ hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy))
    exact not_finite_int_fun K (Module.Finite.of_injective emb fun f₁ f₂ h ↦ by
      ext s; simpa [emb] using congrFun (congrFun (congrArg Subtype.val h) s) ⟨r, hlt⟩)
  · rintro rfl
    have hD_eq : kernelBehavior (Matrix.rectDiagonal g r a) = rectDiagAutSubmodule le_rfl a := by
      obtain ⟨hsupD, _⟩ := rectDiag_decomposition hrg le_rfl a
      have hC_bot : rectDiagContrSubmodule K r r = ⊥ := by
        rw [Submodule.eq_bot_iff]; exact fun z hz ↦ by ext s j; exact hz j j.isLt s
      rw [← hsupD, hC_bot, sup_bot_eq]
    have : Module.Finite K (kernelBehavior (Matrix.rectDiagonal g r a)) :=
      hD_eq ▸ rectDiagAutSubmodule_finite le_rfl ha_ne
    rw [← hker_eq]; exact module_finite_submodule_map e.toLinearMap _

/-- Over a field `K`, if `R_mat.mulVec` is injective, then `kernelBehavior R_mat` is
finite-dimensional. -/
theorem finiteDimensional_kernelBehavior_of_injective_mulVec {K : Type*} [Field K] {g q : ℕ}
    {R_mat : Matrix (Fin g) (Fin q) K[T;T⁻¹]} (hR : Function.Injective R_mat.mulVec) :
    Module.Finite K (kernelBehavior R_mat) :=
  (finiteDimensional_kernelBehavior_iff_injective_mulVec R_mat).mpr hR

/-- For any matrix `H` over `R[T;T⁻¹]`, `(laurentAdjointMat H).mulVec` is injective if and only if
`H.vecMul` is injective. -/
theorem injective_mulVec_laurentAdjointMat_iff {R : Type*} [CommSemiring R] {κ ι : Type*}
    [Fintype κ] (H : Matrix κ ι R[T;T⁻¹]) :
    Function.Injective (laurentAdjointMat H).mulVec ↔ Function.Injective H.vecMul := by
  have hformula (v : κ → R[T;T⁻¹]) (j : ι) :
      ((laurentAdjointMat H).mulVec v) j =
        LaurentPolynomial.invert (((LaurentPolynomial.invert ∘ v) ᵥ* H) j) := by
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, laurentAdjointMat_apply, map_sum,
      map_mul, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LaurentPolynomial.involutive_invert, mul_comm]
  have hcomp (u : κ → R[T;T⁻¹]) : LaurentPolynomial.invert ∘ (LaurentPolynomial.invert ∘ u) = u :=
    funext fun i ↦ LaurentPolynomial.involutive_invert (u i)
  constructor
  · intro hinj u₁ u₂ hu; change u₁ ᵥ* H = u₂ ᵥ* H at hu
    have h1 : (laurentAdjointMat H).mulVec (LaurentPolynomial.invert ∘ u₁) =
        (laurentAdjointMat H).mulVec (LaurentPolynomial.invert ∘ u₂) :=
      funext fun j ↦ by rw [hformula, hformula, hcomp, hcomp, hu]
    exact funext fun i ↦ LaurentPolynomial.invert.injective (congrFun (hinj h1) i)
  · intro hinj v₁ v₂ hv
    have hvec : (LaurentPolynomial.invert ∘ v₁) ᵥ* H = (LaurentPolynomial.invert ∘ v₂) ᵥ* H :=
      funext fun j ↦ LaurentPolynomial.invert.injective (by rw [← hformula, ← hformula, hv])
    exact funext fun i ↦ LaurentPolynomial.invert.injective (congrFun (hinj hvec) i)

/-- Over a field `K`, if `H.vecMul` is injective (i.e., `H` has full row rank over `K[T;T⁻¹]`),
then the adjoint kernel behavior `kernelBehavior (laurentAdjointMat H)` is finite-dimensional. -/
theorem finiteDimensional_kernelBehavior_laurentAdjointMat_of_injective_vecMul {K : Type*}
    [Field K] {g q : ℕ} {H : Matrix (Fin g) (Fin q) K[T;T⁻¹]}
    (hH : Function.Injective H.vecMul) :
    Module.Finite K (kernelBehavior (laurentAdjointMat H)) :=
  finiteDimensional_kernelBehavior_of_injective_mulVec
    ((injective_mulVec_laurentAdjointMat_iff H).mpr hH)

end BehavioralDecomposition

/-! ### Concrete non-vacuity and sharpness witnesses over `ℝ` -/

section Witnesses

/-- Positive unimodular witness over `ℝ`: the `1 × 1` shift matrix `[T]` is unimodular. -/
private theorem isUnimodularLaurent_witness_T_real :
    IsUnimodularLaurent
      (Matrix.of ![![LaurentPolynomial.T (1 : ℤ)]] : Matrix (Fin 1) (Fin 1) ℝ[T;T⁻¹]) := by
  rw [isUnimodularLaurent_iff_isUnit_det, Matrix.det_unique]; exact LaurentPolynomial.isUnit_T 1

/-- Negative unimodular witness over `ℝ`: `[T - 1]` is not unimodular. -/
private theorem not_isUnimodularLaurent_witness_T_sub_one_real :
    ¬ IsUnimodularLaurent
      (Matrix.of ![![LaurentPolynomial.T (1 : ℤ) - 1]] : Matrix (Fin 1) (Fin 1) ℝ[T;T⁻¹]) := by
  rw [isUnimodularLaurent_iff_exists_monomial, Matrix.det_unique]
  rintro ⟨c, _, k, hdet⟩
  have h1 : (LaurentPolynomial.T (1 : ℤ) - 1 : ℝ[T;T⁻¹]).coeff 1 =
      (LaurentPolynomial.C c * LaurentPolynomial.T k).coeff 1 :=
    congrArg (fun p : ℝ[T;T⁻¹] ↦ p.coeff 1) hdet
  have h0 : (LaurentPolynomial.T (1 : ℤ) - 1 : ℝ[T;T⁻¹]).coeff 0 =
      (LaurentPolynomial.C c * LaurentPolynomial.T k).coeff 0 :=
    congrArg (fun p : ℝ[T;T⁻¹] ↦ p.coeff 0) hdet
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.T_zero] at h1 h0
  rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at h1 h0
  by_cases hk : k = 1
  · subst hk; simp at h0
  · simp [hk] at h1

/-- Nontrivial decomposition witness over `ℝ`: the kernel behavior of `[T - 1, 0]` splits as a
direct sum of a nonzero finite-dimensional autonomous factor and a nonzero controllable factor. -/
private theorem behavioral_decomposition_witness_real :
    let R_mat : Matrix (Fin 1) (Fin 2) ℝ[T;T⁻¹] :=
      Matrix.of ![![LaurentPolynomial.T 1 - 1, 0]]
    ∃ (B_aut B_contr : Submodule ℝ (ℤ → (Fin 2 → ℝ))),
      B_aut ≤ kernelBehavior R_mat ∧ B_contr ≤ kernelBehavior R_mat ∧
      B_aut ⊔ B_contr = kernelBehavior R_mat ∧ B_aut ⊓ B_contr = ⊥ ∧
      Module.Finite ℝ B_aut ∧ IsControllableBehavior B_contr ∧
      B_aut ≠ ⊥ ∧ B_contr ≠ ⊥ := by
  intro R_mat
  let a : Fin 1 → ℝ[T;T⁻¹] := ![LaurentPolynomial.T 1 - 1]
  have hR_eq : R_mat = Matrix.rectDiagonal 1 2 a := by
    funext i j; fin_cases i; fin_cases j
    · symm; exact Matrix.rectDiagonal_apply_same 1 2 a 0 0 rfl (by decide)
    · symm; exact Matrix.rectDiagonal_apply_ne 1 2 a (by decide)
  have ha_ne : ∀ i : Fin 1, a i ≠ 0 := fun i ↦ by
    fin_cases i; intro h0; dsimp [a] at h0
    have hc := congrArg (fun p : ℝ[T;T⁻¹] ↦ p.coeff 1) h0
    rw [← LaurentPolynomial.T_zero, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at hc
    simp at hc
  obtain ⟨hsup, hinf⟩ := rectDiag_decomposition (g := 1) (q := 2) (r := 1) le_rfl (by decide) a
  rw [← hR_eq] at hsup
  refine ⟨rectDiagAutSubmodule (by decide) a, rectDiagContrSubmodule ℝ 2 1,
    le_sup_left.trans_eq hsup, le_sup_right.trans_eq hsup, hsup, hinf,
    rectDiagAutSubmodule_finite (by decide) ha_ne,
    rectDiagContrSubmodule_controllable ℝ (by decide), ?_, ?_⟩
  · intro hbot
    have hmem : (fun _ : ℤ ↦ ![(1 : ℝ), 0]) ∈ rectDiagAutSubmodule (q := 2) (by decide) a :=
      ⟨fun i ↦ by fin_cases i; ext t; simp [a, laurentOp_sub],
        fun j hj _ ↦ by fin_cases j <;> simp at hj ⊢⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (by simpa using congrFun (congrFun hmem 0) 0 : (1 : ℝ) = 0)
  · intro hbot
    have hmem : (fun _ : ℤ ↦ ![(0 : ℝ), 1]) ∈ rectDiagContrSubmodule ℝ 2 1 :=
      fun j hj _ ↦ by fin_cases j <;> simp at hj ⊢
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (by simpa using congrFun (congrFun hmem 0) 1 : (1 : ℝ) = 0)

/-- Negative rank-sharpness witness over `ℝ`: a `2 × 3` Laurent matrix with a zero row has an
infinite-dimensional adjoint kernel behavior. -/
private theorem not_finiteDimensional_kernelBehavior_laurentAdjointMat_witness_real :
    let H : Matrix (Fin 2) (Fin 3) ℝ[T;T⁻¹] := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
    ¬ Module.Finite ℝ (kernelBehavior (laurentAdjointMat H)) := by
  intro H
  rw [finiteDimensional_kernelBehavior_iff_injective_mulVec,
    injective_mulVec_laurentAdjointMat_iff]
  intro hinj
  have hv : (![(0 : ℝ[T;T⁻¹]), 1] ᵥ* H) = (0 ᵥ* H) := by
    funext j; fin_cases j <;> simp [H, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact one_ne_zero (by simpa using congrFun (hinj hv) 1 : (1 : ℝ[T;T⁻¹]) = 0)

/-- Positive full-row-rank witness over `ℝ`: the fat `1 × 2` Laurent matrix `[1, T]` has a
finite-dimensional adjoint kernel behavior. -/
private theorem finiteDimensional_kernelBehavior_laurentAdjointMat_witness_real :
    let H : Matrix (Fin 1) (Fin 2) ℝ[T;T⁻¹] := Matrix.of ![![1, LaurentPolynomial.T 1]]
    Module.Finite ℝ (kernelBehavior (laurentAdjointMat H)) := by
  intro H
  refine finiteDimensional_kernelBehavior_laurentAdjointMat_of_injective_vecMul fun v₁ v₂ hv ↦ ?_
  funext i; fin_cases i
  simpa [H, Matrix.vecMul, dotProduct] using congrFun hv 0

end Witnesses

end PaperLib.BehavioralControl
