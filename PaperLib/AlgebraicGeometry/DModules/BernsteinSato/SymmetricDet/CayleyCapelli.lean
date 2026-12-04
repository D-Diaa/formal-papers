module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Existence
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# The Cayley–Capelli Identity and Upper Divisibility for Generic Symmetric Determinants

This module introduces the generic `n × n` symmetric matrix `WeylAlgebra.genericSymMatrix` over
`MvPolynomial (Sym2 (Fin n)) R`, its determinant `WeylAlgebra.genericSymDet`, the symmetric
Cayley–Capelli differential operator `WeylAlgebra.symDiffDet` in `WeylAlgebra K (Sym2 (Fin n))`,
and the target Bernstein–Sato polynomial `WeylAlgebra.symDetBPoly K n`. By induction on `n` via
bordered determinant expansion and matrix-congruence invariance, we establish the polynomial
Cayley–Capelli identity

`symDiffDet K n • f ^ (m + 1) = (symDetBPoly K n).eval (m : K) • f ^ m`

for `f = genericSymDet K n` and all `m : ℕ`, upgrade it to the parametric functional equation in
`ParametricFsModule K (Sym2 (Fin n)) (genericSymDet K n)`, and deduce the upper divisibility
`bernsteinSatoPolynomial K (Sym2 (Fin n)) (genericSymDet K n) ∣ symDetBPoly K n` over any
characteristic-zero field `K`.

## Main declarations

- `WeylAlgebra.genericSymMatrix`, `WeylAlgebra.genericSymDet`,
  `WeylAlgebra.genericSymMatrix_isSymm`, `WeylAlgebra.genericSymDet_zero`,
  `WeylAlgebra.genericSymDet_one`, `WeylAlgebra.genericSymDet_two`,
  `WeylAlgebra.genericSymDet_ne_zero`, `WeylAlgebra.aeval_genericSymDet`,
  `WeylAlgebra.eval_genericSymDet`: canonical generic symmetric matrix and determinant on
  `Sym2 (Fin n)`.
- `WeylAlgebra.ofMvPolynomialD`, `WeylAlgebra.symDiffMatrix`, `WeylAlgebra.symDiffDet`,
  `WeylAlgebra.symDiffDet_eq_sum`, `WeylAlgebra.symDiffDet_mem_parametricSubalgebra`: commutative
  differential polynomial embedding and the Cayley–Capelli differential determinant operator.
- `WeylAlgebra.symDetBPoly`, `WeylAlgebra.symDetBPoly_eq_prod_Icc`,
  `WeylAlgebra.monic_symDetBPoly`, `WeylAlgebra.natDegree_symDetBPoly`,
  `WeylAlgebra.eval_symDetBPoly_eq_zero_iff`: target monic `b`-function polynomial
  `∏_{j=1}^n (s + (j + 1) / 2)`.
- `WeylAlgebra.symDiffDet_smul_genericSymDet_pow`,
  `WeylAlgebra.mapScalars_smul_fsShiftGen_eq_of_forall_nat`,
  `WeylAlgebra.symDiffDet_smul_fsShiftGen_genericSymDet`,
  `WeylAlgebra.symDetBPoly_mem_bernsteinSatoIdeal`,
  `WeylAlgebra.bernsteinSatoPolynomial_genericSymDet_dvd`: polynomial and parametric Cayley–Capelli
  identities and upper divisibility of the Bernstein–Sato polynomial.
-/

public section

open scoped Polynomial Matrix

namespace WeylAlgebra

section GenericSymMatrix

/-- The generic `n × n` symmetric matrix with `(i, j)`-entry `MvPolynomial.X s(i, j)` over `R`. -/
noncomputable def genericSymMatrix (R : Type*) [CommSemiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin n)) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X s(i, j)

/-- Definitional expansion of `WeylAlgebra.genericSymMatrix`. -/
theorem genericSymMatrix_def (R : Type*) [CommSemiring R] (n : ℕ) :
    genericSymMatrix R n = Matrix.of fun i j ↦ MvPolynomial.X s(i, j) := by rfl

/-- Entry formula for `genericSymMatrix R n`. -/
@[simp, grind =] theorem genericSymMatrix_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (i j : Fin n) : genericSymMatrix R n i j = MvPolynomial.X s(i, j) := by rfl

/-- `genericSymMatrix R n` is symmetric. -/
theorem genericSymMatrix_isSymm (R : Type*) [CommSemiring R] (n : ℕ) :
    (genericSymMatrix R n).IsSymm := by
  ext i j; simp [Sym2.eq_swap]

/-- The determinant of the generic `n × n` symmetric matrix in `MvPolynomial (Sym2 (Fin n)) R`. -/
noncomputable def genericSymDet (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Sym2 (Fin n)) R :=
  (genericSymMatrix R n).det

/-- Definitional expansion of `WeylAlgebra.genericSymDet`. -/
theorem genericSymDet_def (R : Type*) [CommRing R] (n : ℕ) :
    genericSymDet R n = (genericSymMatrix R n).det := by rfl

/-- For `n = 0`, `genericSymDet R 0 = 1`. -/
@[simp, grind =] theorem genericSymDet_zero (R : Type*) [CommRing R] :
    genericSymDet R 0 = 1 := by
  rw [genericSymDet_def, Matrix.det_fin_zero]

/-- For `n = 1`, `genericSymDet R 1 = MvPolynomial.X s(0, 0)`. -/
@[simp, grind =] theorem genericSymDet_one (R : Type*) [CommRing R] :
    genericSymDet R 1 = MvPolynomial.X s(0, 0) := by
  rw [genericSymDet_def, Matrix.det_fin_one, genericSymMatrix_apply]

/-- For `n = 2`, `genericSymDet R 2 = X s(0, 0) * X s(1, 1) - X s(0, 1) ^ 2`. -/
theorem genericSymDet_two (R : Type*) [CommRing R] :
    genericSymDet R 2 =
      MvPolynomial.X s(0, 0) * MvPolynomial.X s(1, 1) - MvPolynomial.X s(0, 1) ^ 2 := by
  rw [genericSymDet_def, Matrix.det_fin_two]
  simp [sq, Sym2.eq_swap]

/-- Scalar-extension compatibility for `genericSymDet`. -/
theorem map_genericSymDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    MvPolynomial.map φ (genericSymDet R n) = genericSymDet S n := by
  rw [genericSymDet_def, genericSymDet_def, RingHom.map_det]
  congr 1; ext i j; simp

/-- Evaluating `genericSymDet R n` at any symmetric matrix `A` over an `R`-algebra `S` yields
`A.det`. -/
theorem aeval_genericSymDet {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) S} (hA : A.IsSymm) :
    MvPolynomial.aeval (Sym2.lift ⟨A, fun i j ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) i⟩)
      (genericSymDet R n) = A.det := by
  rw [genericSymDet_def, AlgHom.map_det]
  congr 1; ext i j; simp

/-- Evaluating `genericSymDet R n` at any symmetric matrix `A` over `R` yields `A.det`. -/
theorem eval_genericSymDet {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) :
    MvPolynomial.eval (Sym2.lift ⟨A, fun i j ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) i⟩)
      (genericSymDet R n) = A.det := by
  simpa [MvPolynomial.aeval_eq_eval] using aeval_genericSymDet (R := R) (S := R) hA

/-- Over any nontrivial commutative ring `R`, `genericSymDet R n ≠ 0`. -/
theorem genericSymDet_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    genericSymDet R n ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (MvPolynomial.eval (Sym2.lift
    ⟨(1 : Matrix (Fin n) (Fin n) R), fun i j ↦ by simp [Matrix.one_apply, eq_comm]⟩)) h0
  rw [eval_genericSymDet Matrix.isSymm_one, Matrix.det_one, map_zero] at h1
  exact one_ne_zero h1

end GenericSymMatrix

section SymDiffOperatorsAndBPoly

/-- Canonical `R`-algebra embedding `MvPolynomial σ R →ₐ[R] WeylAlgebra R σ` sending
`MvPolynomial.X i` to the differential generator `D R i`. -/
noncomputable def ofMvPolynomialD (R σ : Type*) [CommRing R] :
    MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  (fourierAlgEquiv R σ).symm.toAlgHom.comp (ofMvPolynomialX R σ)

/-- Definitional expansion of `WeylAlgebra.ofMvPolynomialD`. -/
theorem ofMvPolynomialD_def (R σ : Type*) [CommRing R] :
    ofMvPolynomialD R σ = (fourierAlgEquiv R σ).symm.toAlgHom.comp (ofMvPolynomialX R σ) := by rfl

/-- `ofMvPolynomialD R σ` maps `MvPolynomial.X i` to `D R i`. -/
@[simp, grind =] theorem ofMvPolynomialD_X (R σ : Type*) [CommRing R] (i : σ) :
    ofMvPolynomialD R σ (MvPolynomial.X i) = D R i := by
  rw [ofMvPolynomialD_def, AlgHom.comp_apply, ofMvPolynomialX_X,
    AlgEquiv.coe_toAlgHom, fourierAlgEquiv_symm_X]

/-- `ofMvPolynomialD R σ` maps `MvPolynomial.C r` to `algebraMap R (WeylAlgebra R σ) r`. -/
@[grind =] theorem ofMvPolynomialD_C (R σ : Type*) [CommRing R] (r : R) :
    ofMvPolynomialD R σ (MvPolynomial.C r) = algebraMap R (WeylAlgebra R σ) r := by
  rw [ofMvPolynomialD_def, AlgHom.comp_apply, ofMvPolynomialX_C, AlgHom.commutes]

/-- Functoriality of `ofMvPolynomialD` under scalar base change `mapScalars φ`. -/
theorem mapScalars_ofMvPolynomialD {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : MvPolynomial σ R) :
    mapScalars φ (ofMvPolynomialD R σ p) = ofMvPolynomialD S σ (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [ofMvPolynomialD_C, mapScalars_algebraMap, MvPolynomial.map_C, ofMvPolynomialD_C]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X _ i ih => rw [map_mul, map_mul, ih, ofMvPolynomialD_X, mapScalars_D,
      map_mul, MvPolynomial.map_X, map_mul, ofMvPolynomialD_X]

/-- The symmetric matrix of partial differential operators `∂_sym` in `WeylAlgebra K (Sym2 (Fin n))`
with diagonal entries `D K s(i, i)` and off-diagonal entries `(1 / 2) • D K s(i, j)`. -/
noncomputable def symDiffMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (WeylAlgebra K (Sym2 (Fin n))) :=
  Matrix.of fun i j ↦ if i = j then D K s(i, i) else ((2 : K)⁻¹ : K) • D K s(i, j)

/-- Definitional expansion of `WeylAlgebra.symDiffMatrix`. -/
theorem symDiffMatrix_def (K : Type*) [Field K] (n : ℕ) :
    symDiffMatrix K n =
      Matrix.of fun i j ↦ if i = j then D K s(i, i) else ((2 : K)⁻¹ : K) • D K s(i, j) := by rfl

/-- Diagonal entries of `symDiffMatrix K n` equal `D K s(i, i)`. -/
@[simp, grind =] theorem symDiffMatrix_apply_diag (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    symDiffMatrix K n i i = D K s(i, i) := by simp [symDiffMatrix_def]

/-- Off-diagonal entries of `symDiffMatrix K n` equal `(2 : K)⁻¹ • D K s(i, j)`. -/
theorem symDiffMatrix_apply_ne (K : Type*) [Field K] (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    symDiffMatrix K n i j = ((2 : K)⁻¹ : K) • D K s(i, j) := by simp [symDiffMatrix_def, hij]

/-- `symDiffMatrix K n` is symmetric. -/
theorem symDiffMatrix_isSymm (K : Type*) [Field K] (n : ℕ) : (symDiffMatrix K n).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symDiffMatrix_def, Matrix.of_apply, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h, Sym2.eq_swap]

/-- Any two entries of `symDiffMatrix K n` commute in `WeylAlgebra K (Sym2 (Fin n))`. -/
theorem commute_symDiffMatrix (K : Type*) [Field K] (n : ℕ) (i₁ j₁ i₂ j₂ : Fin n) :
    Commute (symDiffMatrix K n i₁ j₁) (symDiffMatrix K n i₂ j₂) := by
  rw [symDiffMatrix_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs
  · exact commute_D (k := K) _ _
  · exact (commute_D (k := K) _ _).smul_right _
  · exact (commute_D (k := K) _ _).smul_left _
  · exact ((commute_D (k := K) _ _).smul_left _).smul_right _

private noncomputable def symDiffPolyMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin n)) K) :=
  Matrix.of fun i j ↦
    if i = j then MvPolynomial.X s(i, i) else ((2 : K)⁻¹ : K) • MvPolynomial.X s(i, j)

private lemma ofMvPolynomialD_symDiffPolyMatrix (K : Type*) [Field K] (n : ℕ) (i j : Fin n) :
    ofMvPolynomialD K (Sym2 (Fin n)) (symDiffPolyMatrix K n i j) = symDiffMatrix K n i j := by
  rw [symDiffPolyMatrix, symDiffMatrix_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The Cayley–Capelli differential operator `det(∂_sym)` in `WeylAlgebra K (Sym2 (Fin n))`. -/
noncomputable def symDiffDet (K : Type*) [Field K] (n : ℕ) : WeylAlgebra K (Sym2 (Fin n)) :=
  ofMvPolynomialD K (Sym2 (Fin n)) (symDiffPolyMatrix K n).det

/-- Definitional expansion of `WeylAlgebra.symDiffDet` via `ofMvPolynomialD`. -/
theorem symDiffDet_def (K : Type*) [Field K] (n : ℕ) :
    symDiffDet K n = ofMvPolynomialD K (Sym2 (Fin n)) (Matrix.of (fun i j : Fin n ↦
      if i = j then MvPolynomial.X s(i, i) else ((2 : K)⁻¹ : K) • MvPolynomial.X s(i, j))).det := by
  rfl

/-- Explicit Leibniz expansion of `symDiffDet K n` as a signed sum of commuting products of
entries of `symDiffMatrix K n`. -/
theorem symDiffDet_eq_sum (K : Type*) [Field K] (n : ℕ) :
    symDiffDet K n =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        Finset.univ.noncommProd (fun i : Fin n ↦ symDiffMatrix K n (σ i) i)
          (fun a _ b _ _ ↦ commute_symDiffMatrix K n (σ a) a (σ b) b) := by
  rw [symDiffDet, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]; congr 1
  have hprod : ∀ s : Finset (Fin n),
      ofMvPolynomialD K (Sym2 (Fin n)) (∏ i ∈ s, symDiffPolyMatrix K n (σ i) i) =
        s.noncommProd (fun i ↦ symDiffMatrix K n (σ i) i)
          (fun a _ b _ _ ↦ commute_symDiffMatrix K n (σ a) a (σ b) b) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, map_one]; exact (Finset.noncommProd_empty _ _).symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, map_mul, ofMvPolynomialD_symDiffPolyMatrix, ih]
      exact (Finset.noncommProd_insert_of_notMem s a (fun i ↦ symDiffMatrix K n (σ i) i)
        (fun x _ y _ _ ↦ commute_symDiffMatrix K n (σ x) x (σ y) y) ha).symm
  exact hprod Finset.univ

/-- For `n = 0`, `symDiffDet K 0 = 1`. -/
@[simp, grind =] theorem symDiffDet_zero (K : Type*) [Field K] : symDiffDet K 0 = 1 := by
  rw [symDiffDet, Matrix.det_fin_zero, map_one]

/-- For `n = 1`, `symDiffDet K 1 = D K s(0, 0)`. -/
@[simp, grind =] theorem symDiffDet_one (K : Type*) [Field K] :
    symDiffDet K 1 = D K s(0, 0) := by
  rw [symDiffDet, Matrix.det_fin_one, ofMvPolynomialD_symDiffPolyMatrix, symDiffMatrix_apply_diag]

/-- For `n = 2`, `symDiffDet K 2 = D s(0,0) * D s(1,1) - ((2 : K)⁻¹ • D s(0,1)) ^ 2`. -/
theorem symDiffDet_two (K : Type*) [Field K] :
    symDiffDet K 2 =
      D K s(0, 0) * D K s(1, 1) - (((2 : K)⁻¹ : K) • D K s(0, 1)) ^ 2 := by
  rw [symDiffDet, Matrix.det_fin_two, map_sub, map_mul, map_mul]
  repeat rw [ofMvPolynomialD_symDiffPolyMatrix]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [symDiffMatrix_apply_diag, symDiffMatrix_apply_diag, symDiffMatrix_apply_ne K 2 h01,
    symDiffMatrix_apply_ne K 2 h10, show s((1 : Fin 2), 0) = s(0, 1) from Sym2.eq_swap, sq]

/-- Scalar base change sends `symDiffDet K n` to `symDiffDet L n` along any field homomorphism. -/
theorem mapScalars_symDiffDet {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ) :
    mapScalars φ (symDiffDet K n) = symDiffDet L n := by
  rw [symDiffDet, symDiffDet, mapScalars_ofMvPolynomialD, RingHom.map_det]
  congr 2; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, symDiffPolyMatrix, symDiffPolyMatrix,
    Matrix.of_apply, Matrix.of_apply]
  split_ifs
  · simp
  · rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.map_X, map_inv₀, map_ofNat]

/-- `symDiffDet (RatFunc K) n` belongs to `parametricSubalgebra K (Sym2 (Fin n))`. -/
theorem symDiffDet_mem_parametricSubalgebra (K : Type*) [Field K] (n : ℕ) :
    symDiffDet (RatFunc K) n ∈ parametricSubalgebra K (Sym2 (Fin n)) := by
  rw [parametricSubalgebra_eq_adjoin]
  exact Algebra.subset_adjoin ⟨symDiffDet K n, mapScalars_symDiffDet (algebraMap K (RatFunc K)) n⟩

/-- The target Bernstein–Sato polynomial `∏_{j=0}^{n-1} (X + (j + 2) / 2)` for the generic
`n × n` symmetric determinant. -/
noncomputable def symDetBPoly (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (((j + 2 : ℕ) : K) / 2))

/-- Definitional expansion of `WeylAlgebra.symDetBPoly`. -/
theorem symDetBPoly_def (K : Type*) [Field K] (n : ℕ) :
    symDetBPoly K n =
      ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (((j + 2 : ℕ) : K) / 2)) := by rfl

/-- For `n = 0`, `symDetBPoly K 0 = 1`. -/
@[simp, grind =] theorem symDetBPoly_zero (K : Type*) [Field K] : symDetBPoly K 0 = 1 := by
  rw [symDetBPoly_def, Finset.range_zero, Finset.prod_empty]

/-- Step formula for `symDetBPoly K (n + 1)`. -/
theorem symDetBPoly_succ (K : Type*) [Field K] (n : ℕ) :
    symDetBPoly K (n + 1) =
      symDetBPoly K n * (Polynomial.X + Polynomial.C (((n + 2 : ℕ) : K) / 2)) := by
  rw [symDetBPoly_def, Finset.prod_range_succ, symDetBPoly_def]

/-- For `n = 1` in characteristic zero, `symDetBPoly K 1 = Polynomial.X + 1`. -/
theorem symDetBPoly_one (K : Type*) [Field K] [CharZero K] :
    symDetBPoly K 1 = Polynomial.X + 1 := by
  rw [symDetBPoly_succ, symDetBPoly_zero, one_mul, Nat.zero_add,
    show ((2 : ℕ) : K) / 2 = 1 by norm_num, map_one]

/-- For `n = 2` in characteristic zero,
`symDetBPoly K 2 = (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (3 / 2))`. -/
theorem symDetBPoly_two (K : Type*) [Field K] [CharZero K] :
    symDetBPoly K 2 = (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (3 / 2 : K)) := by
  rw [symDetBPoly_succ, symDetBPoly_one]; norm_num

/-- Equivalent 1-indexed product representation `∏ j ∈ Finset.Icc 1 n, (X + C ((j + 1) / 2))`. -/
theorem symDetBPoly_eq_prod_Icc (K : Type*) [Field K] (n : ℕ) :
    symDetBPoly K n =
      ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : K) / 2)) := by
  rw [symDetBPoly_def]
  refine Finset.prod_nbij (· + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ?_) (fun j _ ↦ ?_)
  · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range] at hj ⊢
    exact ⟨j - 1, by omega, by omega⟩
  · rfl

/-- `symDetBPoly K n` is monic. -/
theorem monic_symDetBPoly (K : Type*) [Field K] (n : ℕ) : (symDetBPoly K n).Monic := by
  rw [symDetBPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _

/-- `symDetBPoly K n` has degree `n`. -/
theorem natDegree_symDetBPoly (K : Type*) [Field K] (n : ℕ) :
    (symDetBPoly K n).natDegree = n := by
  rw [symDetBPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _]
  simp

/-- Root characterization of `symDetBPoly K n`. -/
theorem eval_symDetBPoly_eq_zero_iff (K : Type*) [Field K] (n : ℕ) (a : K) :
    (symDetBPoly K n).eval a = 0 ↔ ∃ j < n, a = -(((j + 2 : ℕ) : K) / 2) := by
  rw [symDetBPoly_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    add_eq_zero_iff_eq_neg]

end SymDiffOperatorsAndBPoly

section CayleyCapelliProof

private lemma sum_sum_single {M ι₁ ι₂ : Type*} [AddCommMonoid M] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (i₀ : ι₁) (j₀ : ι₂) (f : ι₁ → ι₂ → M) :
    (∑ i : ι₁, ∑ j : ι₂, if i = i₀ ∧ j = j₀ then f i j else 0) = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp

private lemma sym2_zero_succ_eq_iff {n : ℕ} (a b : Fin n) :
    s((0 : Fin (n + 1)), a.succ) = s(0, b.succ) ↔ a = b := by
  rw [Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ Fin.succ_inj.mp h)
      (fun ⟨h, _⟩ ↦ absurd h.symm (Fin.succ_ne_zero b)),
    fun h ↦ h ▸ Or.inl ⟨rfl, rfl⟩⟩

private lemma sym2_zero_ne_succ_succ {n : ℕ} (c : Fin (n + 1)) (i j : Fin n) :
    s((0 : Fin (n + 1)), c) ≠ s(i.succ, j.succ) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact Fin.succ_ne_zero _ h0.symm

private lemma sym2_zero_zero_ne_zero_succ {n : ℕ} (i : Fin n) :
    s((0 : Fin (n + 1)), 0) ≠ s(0, i.succ) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact Fin.succ_ne_zero i h0.symm

/-- Jacobi's formula for a derivation applied to a matrix determinant:
`d M.det = ∑ i, ∑ j, M.adjugate j i * d (M i j)`. -/
theorem derivation_matrix_det {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (d : Derivation R A A) (M : Matrix ι ι A) :
    d M.det = ∑ i : ι, ∑ j : ι, M.adjugate j i * d (M i j) := by
  have hprod : ∀ (s : Finset ι) (f : ι → A),
      d (∏ i ∈ s, f i) = ∑ i ∈ s, d (f i) * ∏ j ∈ s.erase i, f j := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
        Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (∏ x ∈ s, f x) (d (f a)),
        add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (by subst h; exact hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_left_comm]
  rw [Matrix.det_apply, map_sum]
  calc
    ∑ σ : Equiv.Perm ι, d (Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i)
      = ∑ j : ι, ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
          (d (M (σ j) j) * ∏ k ∈ Finset.univ.erase j, M (σ k) k) := by
        have hs : ∀ σ : Equiv.Perm ι, d (Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i) =
            ∑ j : ι, Equiv.Perm.sign σ •
              (d (M (σ j) j) * ∏ k ∈ Finset.univ.erase j, M (σ k) k) := fun σ ↦ by
          rw [Units.smul_def, map_zsmul, hprod, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (Units.smul_def _ _).symm
        simp_rw [hs]; exact Finset.sum_comm
    _ = ∑ j : ι, (M.updateCol j (fun i ↦ d (M i j))).det := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ M.updateCol j (fun i ↦ d (M i j)) (σ k) k) (Finset.mem_univ j),
          Matrix.updateCol_self]
        congr 1; exact Finset.prod_congr rfl fun k hk ↦
          (Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)).symm
    _ = ∑ j : ι, ∑ i : ι, M.adjugate j i * d (M i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : (fun i ↦ d (M i j)) = ∑ i : ι, d (M i j) • Pi.single i (1 : A) := by
          ext i; simp [Pi.single_apply]
        have hsum : ∀ s : Finset ι, (M.updateCol j (∑ i ∈ s, d (M i j) • Pi.single i (1 : A))).det =
            ∑ i ∈ s, (M.updateCol j (d (M i j) • Pi.single i (1 : A))).det := by
          intro s; induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, Matrix.det_apply]
            exact Finset.sum_eq_zero fun σ _ ↦ by
              rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), smul_zero]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Matrix.det_updateCol_add, ih, Finset.sum_insert ha]
        rw [hcol, hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.det_updateCol_smul, mul_comm]; congr 1
        have htr : Mᵀ.adjugate i j = M.adjugate j i := by
          rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]
        have hupd : (M.updateCol j (Pi.single i (1 : A)))ᵀ = Mᵀ.updateRow j (Pi.single i 1) := by
          apply Matrix.ext; intro r c; by_cases hr : r = j <;> simp [hr]
        rw [← htr, Matrix.adjugate_apply, ← Matrix.det_transpose, hupd]
    _ = ∑ i : ι, ∑ j : ι, M.adjugate j i * d (M i j) := Finset.sum_comm

private lemma det_fin_succ_bordered {A : Type*} [CommRing A] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) :
    let Y : Matrix (Fin n) (Fin n) A := M.submatrix Fin.succ Fin.succ
    M.det = M 0 0 * Y.det - ∑ i : Fin n, ∑ j : Fin n, M i.succ 0 * Y.adjugate j i * M 0 j.succ := by
  cases n with
  | zero => simp
  | succ n =>
    intro Y
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have hY : M.submatrix Fin.succ (Fin.succAbove (0 : Fin (n + 2))) = Y := by ext i j; simp [Y]
    rw [hY, sub_eq_add_neg]; congr 1
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub := Matrix.det_succ_column_zero (M.submatrix Fin.succ j.succ.succAbove)
    rw [hsub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol0 : (M.submatrix Fin.succ j.succ.succAbove) i 0 = M i.succ 0 := by simp
    have hminor : ((M.submatrix Fin.succ j.succ.succAbove).submatrix i.succAbove Fin.succ).det =
        (Y.submatrix i.succAbove j.succAbove).det := by
      congr 1; apply Matrix.ext; intro a b
      simp only [Matrix.submatrix_apply, Y]
      congr 2; ext
      simp only [Fin.succAbove, Fin.val_succ, Fin.castSucc_lt_iff_succ_le]
      split_ifs <;> simp_all
    have hadj : (-1 : A) ^ ((i : ℕ) + (j : ℕ)) * (Y.submatrix i.succAbove j.succAbove).det =
        Y.adjugate j i := by
      rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i,
        Finset.sum_eq_single j
          (fun b _ hbj ↦ by simp [Matrix.updateRow_self, Pi.single_eq_of_ne hbj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [Matrix.updateRow_self, Matrix.submatrix_updateRow_succAbove]
    rw [hcol0, hminor, ← hadj, Fin.val_succ, pow_succ, pow_add]; ring

private noncomputable def symPderiv {K R : Type*} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (k l : Fin n) : Derivation R (MvPolynomial (Sym2 (Fin n)) R) (MvPolynomial (Sym2 (Fin n)) R) :=
  if k = l then MvPolynomial.pderiv s(k, k)
  else algebraMap K R (2 : K)⁻¹ • MvPolynomial.pderiv s(k, l)

private lemma symPderiv_eq_smul {K R : Type*} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (k l : Fin n) (p : MvPolynomial (Sym2 (Fin n)) R) :
    symPderiv (K := K) k l p =
      mapScalars (algebraMap K R) (symDiffMatrix K n k l) • p := by
  rw [symPderiv, symDiffMatrix_def, Matrix.of_apply]
  by_cases h : k = l
  · subst h; simp
  · simp only [h, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply]
    rw [show ((2 : K)⁻¹ : K) • D K s(k, l) = algebraMap K (WeylAlgebra K _) (2 : K)⁻¹ * D K s(k, l)
        from Algebra.smul_def _ _, map_mul, mapScalars_algebraMap, mapScalars_D, mul_smul,
      D_smul_mvPolynomial, Algebra.algebraMap_eq_smul_one (A := WeylAlgebra R _), smul_assoc,
      one_smul]

private lemma symPderiv_X {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R] {n : ℕ}
    (k l a b : Fin n) :
    symPderiv (K := K) k l (MvPolynomial.X s(a, b) : MvPolynomial (Sym2 (Fin n)) R) =
      algebraMap K R (2 : K)⁻¹ •
        ((if k = a ∧ l = b then (1 : MvPolynomial (Sym2 (Fin n)) R) else 0) +
         (if k = b ∧ l = a then 1 else 0)) := by
  have h2 : algebraMap K R (2 : K)⁻¹ * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap K R) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  rw [symPderiv]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    by_cases hka : k = a ∧ k = b
    · rcases hka with ⟨rfl, rfl⟩
      rw [MvPolynomial.pderiv_X_self]
      simp only [and_self, ↓reduceIte, ← two_smul R (1 : MvPolynomial (Sym2 (Fin n)) R),
        smul_smul, h2, one_smul]
    · have hne : s(a, b) ≠ s(k, k) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hka ⟨rfl, rfl⟩
      rw [MvPolynomial.pderiv_X_of_ne hne]
      simp [hka, show ¬ (k = b ∧ k = a) from fun h ↦ hka ⟨h.2, h.1⟩]
  · simp only [hkl, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply]; congr 1
    by_cases h1 : k = a ∧ l = b
    · rcases h1 with ⟨rfl, rfl⟩
      rw [MvPolynomial.pderiv_X_self]; simp [show ¬ (k = l ∧ l = k) from fun h ↦ hkl h.1]
    · by_cases h2' : k = b ∧ l = a
      · rcases h2' with ⟨rfl, rfl⟩
        rw [show s(l, k) = s(k, l) from Sym2.eq_swap, MvPolynomial.pderiv_X_self]; simp [h1]
      · have hne : s(a, b) ≠ s(k, l) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1 ⟨rfl, rfl⟩
          · exact h2' ⟨rfl, rfl⟩
        rw [MvPolynomial.pderiv_X_of_ne hne]; simp [h1, h2']

private lemma symPderiv_genericSymDet {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] {n : ℕ} (k l : Fin n) :
    symPderiv (K := K) k l (genericSymDet R n) = (genericSymMatrix R n).adjugate k l := by
  rw [genericSymDet_def, derivation_matrix_det]
  have h2 : algebraMap K R (2 : K)⁻¹ * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap K R) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hadj_eq : (genericSymMatrix R n).adjugate l k = (genericSymMatrix R n).adjugate k l := by
    have hs : (genericSymMatrix R n).adjugate.IsSymm := by
      rw [Matrix.IsSymm, Matrix.adjugate_transpose, genericSymMatrix_isSymm]
    exact congrFun (congrFun hs k) l
  have hterm : ∀ a b : Fin n,
      (genericSymMatrix R n).adjugate b a * symPderiv (K := K) k l (genericSymMatrix R n a b) =
      algebraMap K R (2 : K)⁻¹ •
        ((if a = k ∧ b = l then (genericSymMatrix R n).adjugate b a else 0) +
         (if a = l ∧ b = k then (genericSymMatrix R n).adjugate b a else 0)) := fun a b ↦ by
    rw [genericSymMatrix_apply, symPderiv_X, mul_smul_comm, mul_add]
    congr 1; congr 1
    · by_cases h : a = k ∧ b = l
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h, show ¬ (k = a ∧ l = b) from fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩]
    · by_cases h : a = l ∧ b = k
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h, show ¬ (k = b ∧ l = a) from fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [sum_sum_single k l (fun a b ↦ (genericSymMatrix R n).adjugate b a),
    sum_sum_single l k (fun a b ↦ (genericSymMatrix R n).adjugate b a),
    hadj_eq, ← two_smul R ((genericSymMatrix R n).adjugate k l), smul_smul, h2, one_smul]

private noncomputable def symCongrAlgHom {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) :
    MvPolynomial (Sym2 (Fin n)) R →ₐ[R] MvPolynomial (Sym2 (Fin n)) R :=
  MvPolynomial.aeval <| Sym2.lift ⟨fun i j ↦
      ∑ a : Fin n, ∑ b : Fin n, (g i a * g j b) • MvPolynomial.X s(a, b),
    fun i j ↦ by
      dsimp only; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_comm (g j b) (g i a), Sym2.eq_swap]⟩

private lemma symCongrAlgHom_X {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    symCongrAlgHom g (MvPolynomial.X s(i, j)) =
      ∑ a : Fin n, ∑ b : Fin n, (g i a * g j b) • MvPolynomial.X s(a, b) := by
  simp [symCongrAlgHom]

private lemma symCongrAlgHom_genericSymDet {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) :
    symCongrAlgHom g (genericSymDet R n) = g.det ^ 2 • genericSymDet R n := by
  rw [genericSymDet_def, AlgHom.map_det]
  have hmat : (symCongrAlgHom g).mapMatrix (genericSymMatrix R n) =
      MvPolynomial.C.mapMatrix g * genericSymMatrix R n * (MvPolynomial.C.mapMatrix g)ᵀ := by
    apply Matrix.ext; intro i j
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      genericSymMatrix_apply, symCongrAlgHom_X, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul]; ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det,
    MvPolynomial.smul_eq_C_mul, sq, map_mul]; ring

private lemma symPderiv_symCongrAlgHom {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (k l : Fin n)
    (p : MvPolynomial (Sym2 (Fin n)) R) :
    symPderiv (K := K) k l (symCongrAlgHom g p) =
      ∑ i : Fin n, ∑ j : Fin n, (g i k * g j l) • symCongrAlgHom g (symPderiv (K := K) i j p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp_rw [Derivation.map_algebraMap, map_zero, smul_zero, Finset.sum_const_zero]
  | add _ _ ihp ihq => simp only [map_add, ihp, ihq, smul_add, Finset.sum_add_distrib]
  | mul_X p u ih =>
    rw [map_mul, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    have hX : symPderiv (K := K) k l (symCongrAlgHom g (MvPolynomial.X u)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (g i k * g j l) • symCongrAlgHom g (symPderiv (K := K) i j (MvPolynomial.X u)) := by
      induction u using Sym2.ind with
      | _ c d =>
        have hL : symPderiv (K := K) k l (symCongrAlgHom g (MvPolynomial.X s(c, d))) =
            algebraMap K R (2 : K)⁻¹ • ((g c k * g d l) • (1 : MvPolynomial (Sym2 (Fin n)) R) +
              (g c l * g d k) • 1) := by
          rw [symCongrAlgHom_X]
          have ht : ∀ a b : Fin n,
              symPderiv (K := K) k l ((g c a * g d b) • MvPolynomial.X s(a, b)) =
              algebraMap K R (2 : K)⁻¹ •
                ((if a = k ∧ b = l then (g c a * g d b) • (1 : MvPolynomial _ R) else 0) +
                 (if a = l ∧ b = k then (g c a * g d b) • 1 else 0)) := fun a b ↦ by
            rw [Derivation.map_smul, symPderiv_X, smul_comm, smul_add]
            congr 1; congr 1
            · by_cases h : a = k ∧ b = l
              · rcases h with ⟨rfl, rfl⟩; simp
              · simp [h, show ¬ (k = a ∧ l = b) from fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩]
            · by_cases h : a = l ∧ b = k
              · rcases h with ⟨rfl, rfl⟩; simp
              · simp [h, show ¬ (k = b ∧ l = a) from fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩]
          simp_rw [map_sum, ht, ← Finset.smul_sum, Finset.sum_add_distrib]
          rw [sum_sum_single k l (fun a b ↦ (g c a * g d b) • (1 : MvPolynomial _ R)),
            sum_sum_single l k (fun a b ↦ (g c a * g d b) • (1 : MvPolynomial _ R))]
        have hR : ∑ i : Fin n, ∑ j : Fin n,
            (g i k * g j l) • symCongrAlgHom g (symPderiv (K := K) i j (MvPolynomial.X s(c, d))) =
            algebraMap K R (2 : K)⁻¹ • ((g c k * g d l) • (1 : MvPolynomial (Sym2 (Fin n)) R) +
              (g c l * g d k) • 1) := by
          have ht : ∀ i j : Fin n,
              (g i k * g j l) • symCongrAlgHom g (symPderiv (K := K) i j (MvPolynomial.X s(c, d))) =
              algebraMap K R (2 : K)⁻¹ •
                ((if i = c ∧ j = d then (g i k * g j l) • (1 : MvPolynomial _ R) else 0) +
                 (if i = d ∧ j = c then (g i k * g j l) • 1 else 0)) := fun i j ↦ by
            rw [symPderiv_X, AlgHom.map_smul_of_tower, map_add, smul_comm, smul_add]
            congr 1; congr 1 <;> split_ifs <;> simp
          simp_rw [ht, ← Finset.smul_sum, Finset.sum_add_distrib]
          rw [sum_sum_single c d (fun i j ↦ (g i k * g j l) • (1 : MvPolynomial _ R)),
            sum_sum_single d c (fun i j ↦ (g i k * g j l) • (1 : MvPolynomial _ R)),
            mul_comm (g d k) (g c l)]
        exact hL.trans hR.symm
    rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, smul_add,
      mul_smul_comm, mul_smul_comm]

private lemma symDiffDet_symCongrAlgHom {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Sym2 (Fin n)) R) :
    mapScalars (algebraMap K R) (symDiffDet K n) • symCongrAlgHom g p =
      g.det ^ 2 • symCongrAlgHom g (mapScalars (algebraMap K R) (symDiffDet K n) • p) := by
  let S : Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin n)) R) := Matrix.of fun k l ↦
    if k = l then MvPolynomial.X s(k, k) else algebraMap K R (2 : K)⁻¹ • MvPolynomial.X s(k, l)
  let T : Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin n)) R) :=
    (MvPolynomial.C.mapMatrix g)ᵀ * S * MvPolynomial.C.mapMatrix g
  have hS : mapScalars (algebraMap K R) (symDiffDet K n) =
      ofMvPolynomialD R (Sym2 (Fin n)) S.det := by
    rw [symDiffDet, mapScalars_ofMvPolynomialD, RingHom.map_det]
    congr 2; apply Matrix.ext; intro k l
    change MvPolynomial.map (algebraMap K R) (symDiffPolyMatrix K n k l) = S k l
    dsimp only [S, symDiffPolyMatrix, Matrix.of_apply]
    split_ifs <;> simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hS_smul : ∀ k l (q : MvPolynomial (Sym2 (Fin n)) R),
      ofMvPolynomialD R (Sym2 (Fin n)) (S k l) • q = symPderiv (K := K) k l q := fun k l q ↦ by
    rw [symPderiv_eq_smul]; congr 1
    by_cases h : k = l
    · subst h; simp [S]
    · rw [symDiffMatrix_apply_ne K n h]
      simp only [S, Matrix.of_apply, h, ↓reduceIte, map_smul, ofMvPolynomialD_X]
      rw [show ((2 : K)⁻¹ : K) • D K s(k, l) =
          algebraMap K (WeylAlgebra K _) (2 : K)⁻¹ * D K s(k, l) from Algebra.smul_def _ _,
        map_mul, mapScalars_algebraMap, mapScalars_D, Algebra.smul_def]
  have hT_smul : ∀ k l (q : MvPolynomial (Sym2 (Fin n)) R),
      ofMvPolynomialD R (Sym2 (Fin n)) (S k l) • symCongrAlgHom g q =
        symCongrAlgHom g (ofMvPolynomialD R (Sym2 (Fin n)) (T k l) • q) := fun k l q ↦ by
    rw [hS_smul, symPderiv_symCongrAlgHom]
    have hT_eq : T k l = ∑ i : Fin n, ∑ j : Fin n, (g i k * g j l) • S i j := by
      simp only [T, Matrix.mul_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul]; ring
    rw [hT_eq, map_sum, Finset.sum_smul, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.sum_smul, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AlgHom.map_smul_of_tower (ofMvPolynomialD R (Sym2 (Fin n))), smul_assoc,
      AlgHom.map_smul_of_tower (symCongrAlgHom g), hS_smul]
  have hDet : ofMvPolynomialD R (Sym2 (Fin n)) S.det • symCongrAlgHom g p =
      symCongrAlgHom g (ofMvPolynomialD R (Sym2 (Fin n)) T.det • p) := by
    rw [Matrix.det_apply, Matrix.det_apply, map_sum, map_sum, Finset.sum_smul, Finset.sum_smul,
      map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, smul_assoc, smul_assoc, map_zsmul]
    congr 1
    have hprod : ∀ (s : Finset (Fin n)) (q : MvPolynomial (Sym2 (Fin n)) R),
        ofMvPolynomialD R (Sym2 (Fin n)) (∏ k ∈ s, S (σ k) k) • symCongrAlgHom g q =
          symCongrAlgHom g (ofMvPolynomialD R (Sym2 (Fin n)) (∏ k ∈ s, T (σ k) k) • q) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => intro q; simp
      | @insert a s ha ih =>
        intro q
        rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, map_mul, mul_smul, mul_smul,
          ih, hT_smul]
    exact hprod Finset.univ p
  have hTdet : T.det = MvPolynomial.C (g.det ^ 2) * S.det := by
    dsimp only [T]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, sq, map_mul]; ring
  rw [hS, hDet, hTdet, map_mul, ofMvPolynomialD_C, mul_smul,
    Algebra.algebraMap_eq_smul_one (A := WeylAlgebra R _), smul_assoc, one_smul, map_smul]

private noncomputable def killBorderAlgHom (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Sym2 (Fin (n + 1))) K →ₐ[K] MvPolynomial (Sym2 (Fin (n + 1))) K :=
  MvPolynomial.aeval <| Sym2.lift ⟨fun i j ↦
      if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 0 else MvPolynomial.X s(i, j),
    fun i j ↦ by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Sym2.eq_swap]⟩

private lemma killBorderAlgHom_X_zero (K : Type*) [Field K] (n : ℕ) :
    killBorderAlgHom K n (MvPolynomial.X s(0, 0)) = MvPolynomial.X s(0, 0) := by
  simp [killBorderAlgHom]

private lemma killBorderAlgHom_X_border (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    killBorderAlgHom K n (MvPolynomial.X s(0, i.succ)) = 0 := by simp [killBorderAlgHom]

private lemma killBorderAlgHom_X_inner (K : Type*) [Field K] (n : ℕ) (i j : Fin n) :
    killBorderAlgHom K n (MvPolynomial.X s(i.succ, j.succ)) = MvPolynomial.X s(i.succ, j.succ) := by
  simp [killBorderAlgHom]

private lemma killBorderAlgHom_pderiv_comm {K : Type*} [Field K] {n : ℕ}
    {u : Sym2 (Fin (n + 1))} (hu : ∀ i : Fin n, u ≠ s(0, i.succ))
    (p : MvPolynomial (Sym2 (Fin (n + 1))) K) :
    killBorderAlgHom K n (MvPolynomial.pderiv u p) =
      MvPolynomial.pderiv u (killBorderAlgHom K n p) := by
  have hu_fix : killBorderAlgHom K n (MvPolynomial.X u) = MvPolynomial.X u := by
    induction u using Sym2.ind with
    | _ a b =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · exact killBorderAlgHom_X_zero K n
      · exact absurd rfl (hu j)
      · exact absurd Sym2.eq_swap (hu i)
      · exact killBorderAlgHom_X_inner K n i j
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p v ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    congr 1; congr 1
    by_cases hvu : v = u
    · subst hvu; rw [MvPolynomial.pderiv_X_self, map_one, hu_fix, MvPolynomial.pderiv_X_self]
    · rw [MvPolynomial.pderiv_X_of_ne hvu, map_zero]
      induction v using Sym2.ind with
      | _ a b =>
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
        · rw [killBorderAlgHom_X_zero, MvPolynomial.pderiv_X_of_ne hvu]
        · rw [killBorderAlgHom_X_border, map_zero]
        · rw [show s(i.succ, 0) = s(0, i.succ) from Sym2.eq_swap,
            killBorderAlgHom_X_border, map_zero]
        · rw [killBorderAlgHom_X_inner, MvPolynomial.pderiv_X_of_ne hvu]

private noncomputable def innerBlockAlgHom (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Sym2 (Fin n)) K →ₐ[K] MvPolynomial (Sym2 (Fin (n + 1))) K :=
  MvPolynomial.rename (Sym2.map Fin.succ)

private lemma innerBlockAlgHom_X (K : Type*) [Field K] (n : ℕ) (i j : Fin n) :
    innerBlockAlgHom K n (MvPolynomial.X s(i, j)) = MvPolynomial.X s(i.succ, j.succ) := by
  simp [innerBlockAlgHom, Sym2.map_mk]

private lemma pderiv_innerBlock_of_border {K : Type*} [Field K] {n : ℕ}
    (u : Sym2 (Fin (n + 1))) (hu : ∀ i j : Fin n, u ≠ s(i.succ, j.succ))
    (p : MvPolynomial (Sym2 (Fin n)) K) :
    MvPolynomial.pderiv u (innerBlockAlgHom K n p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [innerBlockAlgHom]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    induction v using Sym2.ind with
    | _ i j =>
      rw [innerBlockAlgHom_X, MvPolynomial.pderiv_X_of_ne (Ne.symm (hu i j)), mul_zero]

private lemma pderiv_innerBlock_inner {K : Type*} [Field K] {n : ℕ}
    (i j : Fin n) (p : MvPolynomial (Sym2 (Fin n)) K) :
    MvPolynomial.pderiv s(i.succ, j.succ) (innerBlockAlgHom K n p) =
      innerBlockAlgHom K n (MvPolynomial.pderiv s(i, j) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [innerBlockAlgHom]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, Derivation.leibniz, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    congr 1; congr 1
    induction v using Sym2.ind with
    | _ a b =>
      rw [innerBlockAlgHom_X]
      by_cases h : s(a, b) = s(i, j)
      · rw [h, MvPolynomial.pderiv_X_self, map_one]
        have hs : s(a.succ, b.succ) = s(i.succ, j.succ) := by
          simpa [Sym2.map_mk] using congrArg (Sym2.map Fin.succ) h
        rw [hs, MvPolynomial.pderiv_X_self]
      · have h' : s(a.succ, b.succ) ≠ s(i.succ, j.succ) := fun heq ↦ h <| by
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            exact Sym2.eq_iff.mpr (by simp [Fin.succ_inj.mp ha, Fin.succ_inj.mp hb])
        rw [MvPolynomial.pderiv_X_of_ne h, MvPolynomial.pderiv_X_of_ne h', map_zero]

private lemma killBorderAlgHom_innerBlock {K : Type*} [Field K] {n : ℕ}
    (p : MvPolynomial (Sym2 (Fin n)) K) :
    killBorderAlgHom K n (innerBlockAlgHom K n p) = innerBlockAlgHom K n p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [innerBlockAlgHom]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, map_mul, ih]; congr 1
    induction v using Sym2.ind with
    | _ i j => rw [innerBlockAlgHom_X, killBorderAlgHom_X_inner]

private lemma innerBlock_ofMvPolynomialD_smul {K : Type*} [Field K] {n : ℕ}
    (q p : MvPolynomial (Sym2 (Fin n)) K) :
    ofMvPolynomialD K (Sym2 (Fin (n + 1))) (innerBlockAlgHom K n q) • innerBlockAlgHom K n p =
      innerBlockAlgHom K n (ofMvPolynomialD K (Sym2 (Fin n)) q • p) := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C r =>
    simp only [innerBlockAlgHom, MvPolynomial.rename_C, ofMvPolynomialD_C,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, map_smul]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, add_smul, add_smul, map_add, ih₁, ih₂]
  | mul_X q v ih =>
    rw [mul_comm q (MvPolynomial.X v), map_mul, map_mul, map_mul, mul_smul, mul_smul, ih]
    induction v using Sym2.ind with
    | _ i j =>
      rw [innerBlockAlgHom_X, ofMvPolynomialD_X, ofMvPolynomialD_X, D_smul_mvPolynomial,
        D_smul_mvPolynomial, pderiv_innerBlock_inner]

private lemma innerBlock_ofMvPolynomialD_smul_mul_xpow {K : Type*} [Field K] {n : ℕ}
    (q : MvPolynomial (Sym2 (Fin n)) K) (m : ℕ) (p : MvPolynomial (Sym2 (Fin (n + 1))) K) :
    ofMvPolynomialD K (Sym2 (Fin (n + 1))) (innerBlockAlgHom K n q) •
        (MvPolynomial.X s(0, 0) ^ m * p) =
      MvPolynomial.X s(0, 0) ^ m *
        (ofMvPolynomialD K (Sym2 (Fin (n + 1))) (innerBlockAlgHom K n q) • p) := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C r =>
    simp only [innerBlockAlgHom, MvPolynomial.rename_C, ofMvPolynomialD_C,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, mul_smul_comm]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, add_smul, add_smul, ih₁, ih₂, mul_add]
  | mul_X q v ih =>
    rw [mul_comm q (MvPolynomial.X v), map_mul, map_mul, mul_smul, mul_smul, ih]
    induction v using Sym2.ind with
    | _ i j =>
      rw [innerBlockAlgHom_X, ofMvPolynomialD_X, D_smul_mvPolynomial, D_smul_mvPolynomial,
        Derivation.leibniz, Derivation.leibniz_pow,
        MvPolynomial.pderiv_X_of_ne (sym2_zero_ne_succ_succ 0 i j)]
      simp

private lemma killBorder_innerBlock_ofMvPolynomialD_smul {K : Type*} [Field K] {n : ℕ}
    (q : MvPolynomial (Sym2 (Fin n)) K) (p : MvPolynomial (Sym2 (Fin (n + 1))) K) :
    killBorderAlgHom K n (ofMvPolynomialD K (Sym2 (Fin (n + 1))) (innerBlockAlgHom K n q) • p) =
      ofMvPolynomialD K (Sym2 (Fin (n + 1))) (innerBlockAlgHom K n q) • killBorderAlgHom K n p := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C r =>
    simp only [innerBlockAlgHom, MvPolynomial.rename_C, ofMvPolynomialD_C,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, map_smul]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, add_smul, add_smul, map_add, ih₁, ih₂]
  | mul_X q v ih =>
    rw [mul_comm q (MvPolynomial.X v), map_mul, map_mul, mul_smul, mul_smul, ← ih]
    induction v using Sym2.ind with
    | _ i j =>
      rw [innerBlockAlgHom_X, ofMvPolynomialD_X, D_smul_mvPolynomial, D_smul_mvPolynomial]
      exact killBorderAlgHom_pderiv_comm (fun k ↦ (sym2_zero_ne_succ_succ k.succ i j).symm) _

private lemma map_adjugate_algHom {R A B ι : Type*} [CommSemiring R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Fintype ι] [DecidableEq ι]
    (φ : A →ₐ[R] B) (M : Matrix ι ι A) (i j : ι) :
    (φ.mapMatrix M).adjugate i j = φ (M.adjugate i j) := by
  have hrow : (φ.mapMatrix M).updateRow j (Pi.single i 1) =
      φ.mapMatrix (M.updateRow j (Pi.single i 1)) := by
    apply Matrix.ext; intro a b
    by_cases ha : a = j
    · subst ha; simp [Matrix.updateRow_self, Pi.single_apply]
    · simp [Matrix.updateRow_ne ha]
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, hrow]
  exact (RingHom.map_det φ.toRingHom (M.updateRow j (Pi.single i 1))).symm

private lemma killBorder_symDiffDet_smul_pow {K : Type*} [Field K] [CharZero K] (n m : ℕ)
    (ih : symDiffDet K n • (genericSymDet K n ^ (m + 1)) =
      (symDetBPoly K n).eval (m : K) • (genericSymDet K n ^ m)) :
    killBorderAlgHom K n (symDiffDet K (n + 1) • (genericSymDet K (n + 1) ^ (m + 1))) =
      killBorderAlgHom K n
        ((symDetBPoly K (n + 1)).eval (m : K) • (genericSymDet K (n + 1) ^ m)) := by
  set F : MvPolynomial (Sym2 (Fin (n + 1))) K := genericSymDet K (n + 1)
  set x : MvPolynomial (Sym2 (Fin (n + 1))) K := MvPolynomial.X s(0, 0)
  set Y : Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin (n + 1))) K) :=
    (genericSymMatrix K (n + 1)).submatrix Fin.succ Fin.succ
  have hY_eq : Y = (innerBlockAlgHom K n).mapMatrix (genericSymMatrix K n) := by
    apply Matrix.ext; intro i j; simp [Y, innerBlockAlgHom_X]
  have hYdet : Y.det = innerBlockAlgHom K n (genericSymDet K n) := by
    rw [hY_eq, ← AlgHom.map_det]; rfl
  have hYadj : ∀ i j : Fin n,
      Y.adjugate i j = innerBlockAlgHom K n ((genericSymMatrix K n).adjugate i j) := fun i j ↦ by
    rw [hY_eq, map_adjugate_algHom]
  have hY_zero : ∀ c : Fin n, ∀ p : MvPolynomial (Sym2 (Fin n)) K,
      MvPolynomial.pderiv s(0, c.succ) (innerBlockAlgHom K n p) = 0 := fun c ↦
    pderiv_innerBlock_of_border _ (sym2_zero_ne_succ_succ c.succ)
  have hF_exp : F = x * Y.det -
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.X s(0, i.succ) * Y.adjugate j i * MvPolynomial.X s(0, j.succ) := by
    have hb := det_fin_succ_bordered (genericSymMatrix K (n + 1))
    change F = genericSymMatrix K (n + 1) 0 0 * Y.det -
      ∑ i : Fin n, ∑ j : Fin n, genericSymMatrix K (n + 1) i.succ 0 * Y.adjugate j i *
        genericSymMatrix K (n + 1) 0 j.succ at hb
    rw [hb]; simp only [genericSymMatrix_apply, x]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show s(i.succ, (0 : Fin (n + 1))) = s(0, i.succ) from Sym2.eq_swap]
  have hF_kill : killBorderAlgHom K n F = x * Y.det := by
    rw [hF_exp, map_sub, map_mul, killBorderAlgHom_X_zero, hYdet, killBorderAlgHom_innerBlock,
      sub_eq_self, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ by
      rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ by
        rw [map_mul, map_mul, killBorderAlgHom_X_border, zero_mul, zero_mul]
  have hpderiv_xY : ∀ b : Fin n, MvPolynomial.pderiv s(0, b.succ) (x * Y.det) = 0 := fun b ↦ by
    rw [Derivation.leibniz, hYdet, hY_zero b,
      MvPolynomial.pderiv_X_of_ne (sym2_zero_zero_ne_zero_succ b)]; simp
  have hstep1 : ∀ b i j : Fin n, MvPolynomial.pderiv s(0, b.succ)
      (MvPolynomial.X s(0, i.succ) * Y.adjugate j i * MvPolynomial.X s(0, j.succ)) =
      (if i = b then Y.adjugate j i * MvPolynomial.X s(0, j.succ) else 0) +
      (if j = b then MvPolynomial.X s(0, i.succ) * Y.adjugate j i else 0) := fun b i j ↦ by
    have hYi : MvPolynomial.pderiv s(0, b.succ) (Y.adjugate j i) = 0 := by
      rw [hYadj]; exact hY_zero b _
    rw [Derivation.leibniz, Derivation.leibniz, hYi, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_zero, zero_add]
    by_cases hi : i = b <;> by_cases hj : j = b
    · subst hi; subst hj; simp; ring
    · subst hi
      simp [hj, MvPolynomial.pderiv_X_of_ne ((sym2_zero_succ_eq_iff j i).not.mpr hj)]; ring
    · subst hj
      simp [hi, MvPolynomial.pderiv_X_of_ne ((sym2_zero_succ_eq_iff i j).not.mpr hi)]
    · simp [hi, hj, MvPolynomial.pderiv_X_of_ne ((sym2_zero_succ_eq_iff i b).not.mpr hi),
        MvPolynomial.pderiv_X_of_ne ((sym2_zero_succ_eq_iff j b).not.mpr hj)]
  have hF_pderiv_v : ∀ a : Fin n,
      killBorderAlgHom K n (MvPolynomial.pderiv s(0, a.succ) F) = 0 := fun a ↦ by
    rw [hF_exp, map_sub, hpderiv_xY a, zero_sub, map_neg, neg_eq_zero, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ by
      rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ by
        rw [hstep1 a i j, map_add]; split_ifs <;> simp [killBorderAlgHom_X_border]
  have hF_pderiv2_v : ∀ a b : Fin n,
      killBorderAlgHom K n (MvPolynomial.pderiv s(0, a.succ) (MvPolynomial.pderiv s(0, b.succ) F)) =
        -((2 : K) • Y.adjugate a b) := fun a b ↦ by
    have hstep2 : ∀ i j : Fin n, MvPolynomial.pderiv s(0, a.succ)
        ((if i = b then Y.adjugate j i * MvPolynomial.X s(0, j.succ) else 0) +
         (if j = b then MvPolynomial.X s(0, i.succ) * Y.adjugate j i else 0)) =
        (if i = b ∧ j = a then Y.adjugate j i else 0) +
        (if i = a ∧ j = b then Y.adjugate j i else 0) := fun i j ↦ by
      have hYi : MvPolynomial.pderiv s(0, a.succ) (Y.adjugate j i) = 0 := by
        rw [hYadj]; exact hY_zero a _
      rw [map_add]; congr 1
      · by_cases hi : i = b
        · subst hi; simp only [↓reduceIte, true_and]
          rw [Derivation.leibniz, hYi, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          by_cases hj : j = a
          · subst hj; simp
          · simp [hj, MvPolynomial.pderiv_X_of_ne ((sym2_zero_succ_eq_iff j a).not.mpr hj)]
        · simp [hi]
      · by_cases hj : j = b
        · subst hj; simp only [↓reduceIte, and_true]
          rw [Derivation.leibniz, hYi, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
          by_cases hi : i = a
          · subst hi; simp
          · simp [hi, MvPolynomial.pderiv_X_of_ne ((sym2_zero_succ_eq_iff i a).not.mpr hi)]
        · simp [hj]
    have hY_symm : Y.adjugate b a = Y.adjugate a b := by
      have hs : Y.IsSymm := by apply Matrix.ext; intro r t; simp [Y, Sym2.eq_swap]
      have hadj_s : Y.adjugate.IsSymm := by rw [Matrix.IsSymm, Matrix.adjugate_transpose, hs]
      exact congrFun (congrFun hadj_s a) b
    have h1 : MvPolynomial.pderiv s(0, b.succ) F =
        -(∑ i : Fin n, ∑ j : Fin n,
          ((if i = b then Y.adjugate j i * MvPolynomial.X s(0, j.succ) else 0) +
           (if j = b then MvPolynomial.X s(0, i.succ) * Y.adjugate j i else 0))) := by
      rw [hF_exp, map_sub, hpderiv_xY b, zero_sub, map_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hstep1 b i j
    have h2 : MvPolynomial.pderiv s(0, a.succ) (MvPolynomial.pderiv s(0, b.succ) F) =
        -(∑ i : Fin n, ∑ j : Fin n,
          ((if i = b ∧ j = a then Y.adjugate j i else 0) +
           (if i = a ∧ j = b then Y.adjugate j i else 0))) := by
      rw [h1, map_neg, map_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hstep2 i j
    rw [h2, map_neg]; congr 1; simp_rw [Finset.sum_add_distrib]
    rw [sum_sum_single b a (fun i j ↦ Y.adjugate j i),
      sum_sum_single a b (fun i j ↦ Y.adjugate j i), hY_symm, map_add, hYadj,
      killBorderAlgHom_innerBlock, ← hYadj, ← two_smul K (Y.adjugate a b)]
  set dY : Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin (n + 1))) K) :=
    (symDiffPolyMatrix K (n + 1)).submatrix Fin.succ Fin.succ
  have hdY_eq : dY = (innerBlockAlgHom K n).mapMatrix (symDiffPolyMatrix K n) := by
    apply Matrix.ext; intro i j
    change symDiffPolyMatrix K (n + 1) i.succ j.succ =
      innerBlockAlgHom K n (symDiffPolyMatrix K n i j)
    dsimp only [symDiffPolyMatrix, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp [innerBlockAlgHom_X]
    · simp [h, Fin.succ_inj.not.mpr h, innerBlockAlgHom_X]
  have hdY_det : dY.det = innerBlockAlgHom K n (symDiffPolyMatrix K n).det := by
    rw [hdY_eq, ← AlgHom.map_det]
  have hdY_adj : ∀ i j : Fin n,
      dY.adjugate i j = innerBlockAlgHom K n ((symDiffPolyMatrix K n).adjugate i j) := fun i j ↦ by
    rw [hdY_eq, map_adjugate_algHom]
  have h0s : ∀ j : Fin n, symDiffPolyMatrix K (n + 1) 0 j.succ =
      ((2 : K)⁻¹ : K) • MvPolynomial.X s(0, j.succ) := fun j ↦ by
    simp [symDiffPolyMatrix, (Fin.succ_ne_zero j).symm]
  have hs0 : ∀ i : Fin n, symDiffPolyMatrix K (n + 1) i.succ 0 =
      ((2 : K)⁻¹ : K) • MvPolynomial.X s(0, i.succ) := fun i ↦ by
    simp [symDiffPolyMatrix, Fin.succ_ne_zero i, Sym2.eq_swap]
  rw [symDiffDet, det_fin_succ_bordered (symDiffPolyMatrix K (n + 1)),
    show symDiffPolyMatrix K (n + 1) 0 0 = x by simp [symDiffPolyMatrix, x],
    map_sub, map_mul, map_sum, sub_smul, mul_smul, Finset.sum_smul, map_sub, map_sum]
  have hTerm1 : killBorderAlgHom K n
      (ofMvPolynomialD K (Sym2 (Fin (n + 1))) x •
        (ofMvPolynomialD K (Sym2 (Fin (n + 1))) dY.det • F ^ (m + 1))) =
      ((m + 1 : ℕ) : K) • (x ^ m *
        innerBlockAlgHom K n (symDiffDet K n • (genericSymDet K n ^ (m + 1)))) := by
    rw [ofMvPolynomialD_X, D_smul_mvPolynomial,
      killBorderAlgHom_pderiv_comm (fun i ↦ sym2_zero_zero_ne_zero_succ i),
      hdY_det, killBorder_innerBlock_ofMvPolynomialD_smul, map_pow, hF_kill, mul_pow,
      innerBlock_ofMvPolynomialD_smul_mul_xpow, hYdet, ← map_pow,
      innerBlock_ofMvPolynomialD_smul, Derivation.leibniz, Derivation.leibniz_pow,
      Nat.add_sub_cancel, MvPolynomial.pderiv_X_self,
      pderiv_innerBlock_of_border s(0, 0) (sym2_zero_ne_succ_succ 0),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add,
      ← Nat.cast_smul_eq_nsmul K (m + 1), mul_smul_comm, mul_comm _ (x ^ m), symDiffDet]
  have hTerm2 : ∑ i : Fin n, killBorderAlgHom K n
      (ofMvPolynomialD K (Sym2 (Fin (n + 1)))
        (∑ j : Fin n, symDiffPolyMatrix K (n + 1) i.succ 0 * dY.adjugate j i *
          symDiffPolyMatrix K (n + 1) 0 j.succ) • F ^ (m + 1)) =
      -(((n : K) / 2) • (x ^ m *
        innerBlockAlgHom K n (symDiffDet K n • (genericSymDet K n ^ (m + 1))))) := by
    have hinner : ∀ i j : Fin n,
        killBorderAlgHom K n (ofMvPolynomialD K (Sym2 (Fin (n + 1)))
          (symDiffPolyMatrix K (n + 1) i.succ 0 * dY.adjugate j i *
            symDiffPolyMatrix K (n + 1) 0 j.succ) • F ^ (m + 1)) =
        -((2 : K)⁻¹ • (x ^ m * innerBlockAlgHom K n
          ((ofMvPolynomialD K (Sym2 (Fin n)) ((symDiffPolyMatrix K n).adjugate j i) *
            ofMvPolynomialD K (Sym2 (Fin n)) (symDiffPolyMatrix K n i j)) •
            (genericSymDet K n ^ (m + 1))))) := fun i j ↦ by
      have hprod_eq : symDiffPolyMatrix K (n + 1) i.succ 0 * dY.adjugate j i *
          symDiffPolyMatrix K (n + 1) 0 j.succ =
          ((2 : K)⁻¹ * (2 : K)⁻¹) • (dY.adjugate j i *
            (MvPolynomial.X s(0, i.succ) * MvPolynomial.X s(0, j.succ))) := by
        rw [hs0 i, h0s j, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
      rw [hprod_eq, AlgHom.map_smul_of_tower (ofMvPolynomialD K _), map_mul, map_mul,
        ofMvPolynomialD_X, ofMvPolynomialD_X, smul_assoc,
        AlgHom.map_smul_of_tower (killBorderAlgHom K n), hdY_adj j i]
      rw [mul_smul (ofMvPolynomialD K (Sym2 (Fin (n + 1)))
          (innerBlockAlgHom K n ((symDiffPolyMatrix K n).adjugate j i))),
        killBorder_innerBlock_ofMvPolynomialD_smul,
        mul_smul (D K s(0, i.succ)), D_smul_mvPolynomial, D_smul_mvPolynomial]
      have hdd : killBorderAlgHom K n
          (MvPolynomial.pderiv s(0, i.succ) (MvPolynomial.pderiv s(0, j.succ) (F ^ (m + 1)))) =
          -((2 : K) • (((m + 1 : ℕ) : K) •
            (x ^ m * innerBlockAlgHom K n (genericSymDet K n ^ m *
              (genericSymMatrix K n).adjugate i j)))) := by
        rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_nsmul, map_add, map_mul, map_mul,
          hF_pderiv2_v i j, hF_pderiv_v j, zero_mul, add_zero, map_pow, hF_kill, mul_pow,
          hYdet, hYadj, ← map_pow, mul_neg, mul_smul_comm, smul_neg, mul_assoc, ← map_mul,
          ← Nat.cast_smul_eq_nsmul K (m + 1), smul_comm ((m + 1 : ℕ) : K)]
      have hJac : ofMvPolynomialD K (Sym2 (Fin n)) (symDiffPolyMatrix K n i j) •
            (genericSymDet K n ^ (m + 1)) =
          ((m + 1 : ℕ) : K) • (genericSymDet K n ^ m * (genericSymMatrix K n).adjugate i j) := by
        rw [ofMvPolynomialD_symDiffPolyMatrix]
        have h1 := symPderiv_eq_smul (K := K) (R := K) i j (genericSymDet K n ^ (m + 1))
        change symPderiv (K := K) i j (genericSymDet K n ^ (m + 1)) =
          mapScalars (RingHom.id K) (symDiffMatrix K n i j) • (genericSymDet K n ^ (m + 1)) at h1
        rw [mapScalars_id, RingHom.id_apply] at h1
        rw [← h1, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
          symPderiv_genericSymDet, ← Nat.cast_smul_eq_nsmul K (m + 1)]
      rw [hdd, smul_neg, smul_neg, smul_comm (ofMvPolynomialD K _ _) (2 : K),
        smul_comm (ofMvPolynomialD K _ _) ((m + 1 : ℕ) : K), smul_smul,
        show (2 : K)⁻¹ * (2 : K)⁻¹ * 2 = (2 : K)⁻¹ by field_simp,
        innerBlock_ofMvPolynomialD_smul_mul_xpow, innerBlock_ofMvPolynomialD_smul,
        mul_smul, hJac, smul_comm (ofMvPolynomialD K (Sym2 (Fin n)) _),
        AlgHom.map_smul_of_tower (innerBlockAlgHom K n) ((m + 1 : ℕ) : K), mul_smul_comm]
    have htr : ∑ i : Fin n, ∑ j : Fin n,
        (symDiffPolyMatrix K n).adjugate j i * symDiffPolyMatrix K n i j =
        (n : K) • (symDiffPolyMatrix K n).det := by
      have hrow : ∀ i : Fin n,
          ∑ j : Fin n, (symDiffPolyMatrix K n).adjugate j i * symDiffPolyMatrix K n i j =
            (symDiffPolyMatrix K n).det := fun i ↦ by
        simpa [Matrix.mul_apply, mul_comm] using
          congrFun (congrFun (Matrix.mul_adjugate (symDiffPolyMatrix K n)) i) i
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    have hs : ∀ i : Fin n, killBorderAlgHom K n
        (ofMvPolynomialD K (Sym2 (Fin (n + 1)))
          (∑ j : Fin n, symDiffPolyMatrix K (n + 1) i.succ 0 * dY.adjugate j i *
            symDiffPolyMatrix K (n + 1) 0 j.succ) • F ^ (m + 1)) =
        ∑ j : Fin n, -((2 : K)⁻¹ • (x ^ m * innerBlockAlgHom K n
          ((ofMvPolynomialD K (Sym2 (Fin n)) ((symDiffPolyMatrix K n).adjugate j i) *
            ofMvPolynomialD K (Sym2 (Fin n)) (symDiffPolyMatrix K n i j)) •
            (genericSymDet K n ^ (m + 1))))) := fun i ↦ by
      rw [map_sum, Finset.sum_smul, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hinner i j
    simp_rw [hs, ← neg_smul, ← Finset.smul_sum, ← Finset.mul_sum, ← map_sum,
      ← Finset.sum_smul, ← map_mul, ← map_sum]
    rw [htr, AlgHom.map_smul_of_tower (ofMvPolynomialD K _), smul_assoc,
      AlgHom.map_smul_of_tower (innerBlockAlgHom K n), mul_smul_comm, smul_smul,
      show -(2 : K)⁻¹ * (n : K) = -((n : K) / 2) by ring, neg_smul, symDiffDet, neg_smul]
  rw [hTerm1, hTerm2, sub_neg_eq_add, ← add_smul, ih, map_smul, mul_smul_comm, smul_smul,
    map_smul, map_pow, map_pow, hF_kill, mul_pow, hYdet,
    symDetBPoly_succ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, mul_comm ((symDetBPoly K n).eval (m : K))]
  congr 1; push_cast; ring

/-- **Polynomial Cayley–Capelli identity**: for every characteristic-zero field `K` and `n, m : ℕ`,
`symDiffDet K n • (genericSymDet K n ^ (m + 1))` equals
`(symDetBPoly K n).eval (m : K) • (genericSymDet K n ^ m)`. -/
theorem symDiffDet_smul_genericSymDet_pow (K : Type*) [Field K] [CharZero K] (n m : ℕ) :
    symDiffDet K n • (genericSymDet K n ^ (m + 1)) =
      (symDetBPoly K n).eval (m : K) • (genericSymDet K n ^ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set P : MvPolynomial (Sym2 (Fin (n + 1))) K :=
      symDiffDet K (n + 1) • (genericSymDet K (n + 1) ^ (m + 1)) -
        (symDetBPoly K (n + 1)).eval (m : K) • (genericSymDet K (n + 1) ^ m)
    suffices hP : P = 0 from sub_eq_zero.mp hP
    have hkill : killBorderAlgHom K n P = 0 := by
      rw [map_sub, killBorder_symDiffDet_smul_pow n m ih, sub_self]
    let R := MvPolynomial (Sym2 (Fin (n + 1))) K
    let PR : MvPolynomial (Sym2 (Fin (n + 1))) R := MvPolynomial.map (algebraMap K R) P
    have hP_congr : ∀ g : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
        g.det ^ 2 • symCongrAlgHom g PR = g.det ^ (2 * (m + 1)) • PR := fun g ↦ by
      have hsmul : ∀ (w : WeylAlgebra K (Sym2 (Fin (n + 1))))
          (q : MvPolynomial (Sym2 (Fin (n + 1))) K),
          MvPolynomial.map (algebraMap K R) (w • q) =
            mapScalars (algebraMap K R) w • MvPolynomial.map (algebraMap K R) q := by
        intro w q; induction w using induction_on generalizing q with
        | halg c =>
          rw [mapScalars_algebraMap, Algebra.algebraMap_eq_smul_one (A := WeylAlgebra K _),
            Algebra.algebraMap_eq_smul_one (A := WeylAlgebra R _), smul_assoc, smul_assoc,
            one_smul, one_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
            MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq]
        | hX i => simp
        | hD i => simp [MvPolynomial.pderiv_map]
        | hadd _ _ ih₁ ih₂ => simp [add_smul, ih₁, ih₂]
        | hmul _ _ ih₁ ih₂ => simp [mul_smul, ih₁, ih₂]
      have hPR : PR =
          mapScalars (algebraMap K R) (symDiffDet K (n + 1)) • (genericSymDet R (n + 1) ^ (m + 1)) -
            algebraMap K R ((symDetBPoly K (n + 1)).eval (m : K)) •
              (genericSymDet R (n + 1) ^ m) := by
        change MvPolynomial.map (algebraMap K R) P = _
        rw [show P = symDiffDet K (n + 1) • genericSymDet K (n + 1) ^ (m + 1) -
            (symDetBPoly K (n + 1)).eval (m : K) • genericSymDet K (n + 1) ^ m from rfl,
          map_sub, hsmul, map_pow, map_genericSymDet]
        congr 1; rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_genericSymDet,
          MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
      rw [hPR, map_sub, smul_sub, smul_sub]; congr 1
      · have h1 := symDiffDet_symCongrAlgHom (K := K) g (genericSymDet R (n + 1) ^ (m + 1))
        rw [map_pow, symCongrAlgHom_genericSymDet, smul_pow, smul_comm, ← pow_mul] at h1
        exact h1.symm
      · rw [AlgHom.map_smul_of_tower, map_pow, symCongrAlgHom_genericSymDet, smul_pow,
          smul_smul, smul_smul, smul_smul, ← pow_mul, mul_comm (g.det ^ 2), mul_assoc, ← pow_add,
          mul_comm _ (g.det ^ (2 + 2 * m)), show 2 + 2 * m = 2 * (m + 1) by omega]
    let evSym : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R), A.IsSymm →
        MvPolynomial (Sym2 (Fin (n + 1))) R →ₐ[R] R := fun A hA ↦
      MvPolynomial.aeval (Sym2.lift ⟨A, fun i j ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) i⟩)
    have hev_congr : ∀ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hA : A.IsSymm) (hB : B.IsSymm),
        g * A * gᵀ = B → ∀ q, evSym A hA (symCongrAlgHom g q) = evSym B hB q := by
      intro g _ _ hA hB hAB q
      have hcomp : (evSym _ hA).comp (symCongrAlgHom g) = evSym _ hB := by
        apply MvPolynomial.algHom_ext; intro u
        induction u using Sym2.ind with
        | _ i j =>
          rw [AlgHom.comp_apply, symCongrAlgHom_X, map_sum]
          simp only [map_sum, AlgHom.map_smul_of_tower, evSym, MvPolynomial.aeval_X, Sym2.lift_mk,
            smul_eq_mul, ← hAB, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      exact AlgHom.congr_fun hcomp q
    have hev_block : ∀ {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hB : B.IsSymm),
        (∀ i : Fin n, B 0 i.succ = 0) → evSym B hB PR = 0 := fun {B} hB hB0 ↦ by
      let evK : MvPolynomial (Sym2 (Fin (n + 1))) K →ₐ[K] R :=
        ((evSym B hB).restrictScalars K).comp (MvPolynomial.mapAlgHom (Algebra.ofId K R))
      have hcomp : evK = evK.comp (killBorderAlgHom K n) := by
        apply MvPolynomial.algHom_ext; intro u
        induction u using Sym2.ind with
        | _ a b =>
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · simp [killBorderAlgHom_X_zero]
          · simp [evK, evSym, killBorderAlgHom_X_border, hB0 j]
          · rw [show s(i.succ, (0 : Fin (n + 1))) = s(0, i.succ) from Sym2.eq_swap]
            simp [evK, evSym, killBorderAlgHom_X_border, hB0 i]
          · simp [killBorderAlgHom_X_inner]
      have h1 := AlgHom.congr_fun hcomp P
      change evSym B hB PR = evK (killBorderAlgHom K n P) at h1; rw [h1, hkill, map_zero]
    let X : Matrix (Fin (n + 1)) (Fin (n + 1)) R := genericSymMatrix K (n + 1)
    let Y : Matrix (Fin n) (Fin n) R := X.submatrix Fin.succ Fin.succ
    let d : R := Y.det
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      let ev1 := MvPolynomial.eval (Sym2.lift
        ⟨(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K), fun i j ↦ by simp [Matrix.one_apply, eq_comm]⟩)
      have h1 := congrArg ev1 hd0
      have hevY : ev1 d = (1 : Matrix (Fin n) (Fin n) K).det := by
        rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro i j
        simp [ev1, Y, X, Matrix.one_apply]
      rw [hevY, Matrix.det_one, map_zero] at h1; exact one_ne_zero h1
    have hY_symm : Y.IsSymm := by apply Matrix.ext; intro i j; simp [Y, X, Sym2.eq_swap]
    have hYadj_symm : Y.adjugate.IsSymm := by
      rw [Matrix.IsSymm, Matrix.adjugate_transpose, hY_symm]
    let h : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun a b ↦
      Fin.cases (Fin.cases d (fun j ↦ ∑ k : Fin n, X 0 k.succ * Y.adjugate k j) b)
        (fun i ↦ Fin.cases 0 (fun j ↦ if i = j then d else 0) b) a
    have hh_det : h.det = d ^ (n + 1) := by
      have hh_upper : h.IsUpperTriangular := fun a b (hab : b < a) ↦ by
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
        · exact absurd hab (not_lt.mpr (Fin.zero_le b))
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · simp [h]
          · simp [h, ne_of_gt (Fin.succ_lt_succ_iff.mp hab)]
      rw [Matrix.det_of_isUpperTriangular hh_upper, Fin.prod_univ_succ]; simp [h, pow_succ']
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun a b ↦
      Fin.cases (Fin.cases (d * X.det) (fun _ ↦ 0) b)
        (fun i ↦ Fin.cases 0 (fun j ↦ d ^ 2 * Y i j) b) a
    have hB_symm : B.IsSymm := by
      apply Matrix.ext; intro a b
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩ <;> simp [B, Y, X, Sym2.eq_swap]
    have hB_prod : h * B * hᵀ = (d ^ 4) • X := by
      have hX_det : X.det = X 0 0 * d -
          ∑ i : Fin n, ∑ j : Fin n, X 0 i.succ * Y.adjugate j i * X 0 j.succ := by
        have hb := det_fin_succ_bordered X
        change X.det = X 0 0 * d - ∑ i : Fin n, ∑ j : Fin n, X i.succ 0 * Y.adjugate j i *
          X 0 j.succ at hb
        rw [hb]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [X, Sym2.eq_swap]
      have hmul_adj : ∀ k r : Fin n,
          ∑ j : Fin n, Y.adjugate k j * Y j r = if k = r then d else 0 := fun k r ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply, d] using
          congrFun (congrFun (Matrix.adjugate_mul Y) k) r
      have hY_mul_adj : ∀ i k : Fin n,
          ∑ j : Fin n, Y i j * Y.adjugate k j = if i = k then d else 0 := fun i k ↦ by
        have hsym : ∀ j : Fin n, Y.adjugate k j = Y.adjugate j k := fun j ↦
          congrFun (congrFun hYadj_symm j) k
        simpa [Matrix.mul_apply, Matrix.one_apply, d, hsym] using
          congrFun (congrFun (Matrix.mul_adjugate Y) i) k
      have hinner0 : ∀ r : Fin n,
          (∑ x : Fin n, (∑ k : Fin n, X 0 k.succ * Y.adjugate k x) * (d ^ 2 * Y x r)) =
          d ^ 3 * X 0 r.succ := fun r ↦ by
        calc
          ∑ x : Fin n, (∑ k : Fin n, X 0 k.succ * Y.adjugate k x) * (d ^ 2 * Y x r)
            = d ^ 2 * ∑ k : Fin n, X 0 k.succ * (∑ x : Fin n, Y.adjugate k x * Y x r) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
          _ = d ^ 3 * X 0 r.succ := by
              simp_rw [hmul_adj]
              rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk])
                (fun h ↦ absurd (Finset.mem_univ r) h)]; simp; ring
      apply Matrix.ext; intro a b; change (h * B * hᵀ) a b = d ^ 4 * X a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp only [Fin.sum_univ_succ, h, B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, Finset.sum_const_zero, add_zero, zero_add, hinner0, hX_det]
        have hquad : ∑ r : Fin n, d ^ 3 * X 0 r.succ * (∑ k : Fin n, X 0 k.succ * Y.adjugate k r) =
            d ^ 3 * ∑ i : Fin n, ∑ j : Fin n, X 0 i.succ * Y.adjugate j i * X 0 j.succ := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hquad]; ring
      · simp only [Fin.sum_univ_succ, h, B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, Finset.sum_const_zero, zero_add, hinner0]
        rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [Ne.symm hr])
          (fun h ↦ absurd (Finset.mem_univ j) h)]; simp; ring
      · simp only [Fin.sum_univ_succ, h, B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
        have hstep : ∀ r : Fin n,
            (∑ x : Fin n, (if i = x then d else 0) * (d ^ 2 * Y x r)) = d ^ 3 * Y i r := fun r ↦ by
          rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx])
            (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; ring
        simp_rw [hstep, Finset.mul_sum]; rw [Finset.sum_comm]
        calc
          ∑ k : Fin n, ∑ r : Fin n, d ^ 3 * Y i r * (X 0 k.succ * Y.adjugate k r)
            = d ^ 3 * ∑ k : Fin n, X 0 k.succ * ∑ r : Fin n, Y i r * Y.adjugate k r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = d ^ 4 * X i.succ 0 := by
              simp_rw [hY_mul_adj]
              rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk])
                (fun h ↦ absurd (Finset.mem_univ i) h)]
              simp [X, Sym2.eq_swap]; ring
      · simp only [Fin.sum_univ_succ, h, B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [Ne.symm hr])
            (fun h ↦ absurd (Finset.mem_univ j) h),
          Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [↓reduceIte]; change d * (d ^ 2 * X i.succ j.succ) * d = d ^ 4 * X i.succ j.succ
        ring
    have hd4X_symm : ((d ^ 4) • X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, genericSymMatrix_isSymm]
    have hev_d4X : evSym ((d ^ 4) • X) hd4X_symm PR = 0 := by
      have h1 := congrArg (evSym B hB_symm) (hP_congr h)
      rw [map_smul, map_smul, hev_block hB_symm (fun _ ↦ by simp [B]), smul_zero,
        hev_congr h hB_symm hd4X_symm hB_prod, smul_eq_mul, hh_det] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ hd_ne))
    let h2 : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (d ^ 2) • (1 : Matrix _ _ R)
    have hh2_prod : h2 * X * h2ᵀ = (d ^ 4) • X := by
      simp only [h2, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul]; congr 1; ring
    have hX_symm : X.IsSymm := genericSymMatrix_isSymm K (n + 1)
    have hev_X_PR : evSym X hX_symm PR = P := by
      let evK : MvPolynomial (Sym2 (Fin (n + 1))) K →ₐ[K] R :=
        ((evSym X hX_symm).restrictScalars K).comp (MvPolynomial.mapAlgHom (Algebra.ofId K R))
      have hcomp : evK = AlgHom.id K R := by
        apply MvPolynomial.algHom_ext; intro u
        induction u using Sym2.ind with | _ a b => simp [evK, evSym, X]; rfl
      exact AlgHom.congr_fun hcomp P
    have h2_eq := congrArg (evSym X hX_symm) (hP_congr h2)
    rw [map_smul, map_smul, hev_congr h2 hX_symm hd4X_symm hh2_prod, hev_d4X, smul_zero,
      hev_X_PR, smul_eq_mul, show h2.det = (d ^ 2) ^ (n + 1) by simp [h2, Matrix.det_one]] at h2_eq
    exact (mul_eq_zero.mp h2_eq.symm).resolve_left
      (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hd_ne)))

private lemma mvPoly_eq_zero_of_forall_nat_eval {K σ : Type*} [Field K] [CharZero K]
    (g : MvPolynomial σ K[X])
    (h : ∀ m : ℕ, MvPolynomial.map (Polynomial.aeval (m : K)).toRingHom g = 0) : g = 0 := by
  classical
  apply MvPolynomial.ext; intro α
  change g.coeff α = 0
  set c : K[X] := g.coeff α
  by_contra hc
  have hroot : ∀ m : ℕ, c.eval (m : K) = 0 := fun m ↦ by
    have hm : (MvPolynomial.map (Polynomial.aeval (m : K)).toRingHom g).coeff α = 0 := by
      rw [h m]; rfl
    rw [MvPolynomial.coeff_map] at hm; exact (Polynomial.aeval_def (m : K) c).symm.trans hm
  let s : Finset K := (Finset.range (c.natDegree + 1)).image (Nat.cast : ℕ → K)
  have hsub : s ⊆ c.roots.toFinset := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨m, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc).mpr (hroot m))
  have hcard : c.natDegree + 1 ≤ c.roots.card := calc
    c.natDegree + 1 = (Finset.range (c.natDegree + 1)).card := (Finset.card_range _).symm
    _ = s.card := (Finset.card_image_of_injective (Finset.range (c.natDegree + 1))
          Nat.cast_injective).symm
    _ ≤ c.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ c.roots.card := Multiset.toFinset_card_le _
  exact absurd (hcard.trans (Polynomial.card_roots' c)) (Nat.not_succ_le_self _)

private lemma twistedLoc_congr_val_rfl {S σ : Type*} [CommRing S] {s₁ s₂ : S} (hs : s₁ = s₂)
    {f : MvPolynomial σ S} (v : TwistedLoc S σ s₁ f) :
    (TwistedLoc.congr hs rfl v).val = v.val := by
  subst hs; rw [TwistedLoc.congr_rfl]

/-- **Polynomial-to-parametric upgrade**: over any characteristic-zero field `K` and nonzero
`f : MvPolynomial σ K`, if a constant-coefficient operator `P : WeylAlgebra K σ` satisfies
`P • f^{m + 1} = b(m) • f^m` in `MvPolynomial σ K` for every `m : ℕ`, then the corresponding
parametric functional identity holds in `ParametricFsModule K σ f`. -/
theorem mapScalars_smul_fsShiftGen_eq_of_forall_nat
    {K σ : Type*} [Field K] [CharZero K] {f : MvPolynomial σ K} (hf : f ≠ 0)
    (P : WeylAlgebra K σ) (b : K[X])
    (h : ∀ m : ℕ, P • (f ^ (m + 1)) = (b.eval (m : K)) • (f ^ m)) :
    mapScalars (algebraMap K (RatFunc K)) P • fsShiftGen K σ f =
      algebraMap K[X] (RatFunc K) b • fsGen K σ f := by
  let fP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C f
  let PP : WeylAlgebra K[X] σ := mapScalars Polynomial.C P
  let u1 : TwistedLoc K[X] σ Polynomial.X fP := ⟨algebraMap _ _ fP⟩
  let u0 : TwistedLoc K[X] σ Polynomial.X fP := ⟨1⟩
  have hpoly : PP • u1 = b • u0 := by
    let Δ : TwistedLoc K[X] σ Polynomial.X fP := PP • u1 - b • u0
    suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
    obtain ⟨⟨g, ⟨_, k, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers fP) Δ.val
    let sk : Submonoid.powers fP := ⟨fP ^ k, k, rfl⟩
    have hmk' : IsLocalization.mk' (Localization.Away fP) g sk = Δ.val := hmk
    have hg0 : g = 0 := by
      refine mvPoly_eq_zero_of_forall_nat_eval g fun m ↦ ?_
      let ev : K[X] →+* K := (Polynomial.aeval (m : K)).toRingHom
      have hev_C : ev.comp Polynomial.C = RingHom.id K :=
        RingHom.ext fun r ↦ (Polynomial.aeval (m : K)).commutes r
      have hev_fP : MvPolynomial.map ev fP = f := by
        rw [MvPolynomial.map_map, hev_C, MvPolynomial.map_id]
      have hev_X : ev Polynomial.X = (m : K) := Polynomial.aeval_X (m : K)
      let Φ : TwistedLoc K[X] σ Polynomial.X fP →+ Localization.Away f :=
        (twistedLocZeroLinearEquiv K σ f).toAddMonoidHom.comp <|
          (TwistedLoc.congr (sub_self (m : K)) rfl).toAddMonoidHom.comp <|
            (TwistedLoc.shiftPowLinearEquiv (m : K) f m).toAddMonoidHom.comp <|
              (TwistedLoc.congr hev_X hev_fP).toAddMonoidHom.comp (TwistedLoc.mapScalars ev)
      have hΦ_apply : ∀ u, Φ u = twistedLocZeroLinearEquiv K σ f
          (TwistedLoc.congr (sub_self (m : K)) rfl (TwistedLoc.shiftPowLinearEquiv (m : K) f m
            (TwistedLoc.congr hev_X hev_fP (TwistedLoc.mapScalars ev u)))) := fun _ ↦ rfl
      have hΦ_smul : ∀ (Q : WeylAlgebra K[X] σ) (u : TwistedLoc K[X] σ Polynomial.X fP),
          Φ (Q • u) = mapScalars ev Q • Φ u := fun Q u ↦ by
        rw [hΦ_apply, hΦ_apply, TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
          (TwistedLoc.shiftPowLinearEquiv (m : K) f m).map_smul, (TwistedLoc.congr _ _).map_smul,
          (twistedLocZeroLinearEquiv K σ f).map_smul]
      have hΦ_alg : ∀ p : MvPolynomial σ K[X], Φ ⟨algebraMap _ _ p⟩ =
          algebraMap (MvPolynomial σ K) (Localization.Away f) (f ^ m * MvPolynomial.map ev p) := by
        intro p
        have hmp : TwistedLoc.mapScalars ev (s := Polynomial.X) (f := fP) ⟨algebraMap _ _ p⟩ =
            ⟨algebraMap _ _ (MvPolynomial.map ev p)⟩ := by
          ext; rw [TwistedLoc.val_mapScalars]; exact IsLocalization.map_eq _ p
        rw [hΦ_apply, hmp, TwistedLoc.congr_algebraMap, twistedLocZeroLinearEquiv_apply,
          twistedLoc_congr_val_rfl, TwistedLoc.val_shiftPowLinearEquiv_apply, map_mul]
      have hΦ_Δ_zero : Φ Δ = 0 := by
        have hPP_ev : mapScalars ev PP = P := by
          rw [← RingHom.comp_apply, ← mapScalars_comp, hev_C, mapScalars_id, RingHom.id_apply]
        have hu0_eq : u0 = ⟨algebraMap (MvPolynomial σ K[X]) (Localization.Away fP) 1⟩ := by
          ext; exact (map_one _).symm
        rw [show Δ = PP • u1 - b • u0 from rfl, map_sub, hΦ_smul, hPP_ev,
          weyl_scalar_smul_eq b u0, hΦ_smul, mapScalars_algebraMap,
          show ev b = b.eval (m : K) from Polynomial.aeval_def (m : K) b,
          hΦ_alg fP, hev_fP, ← pow_succ, hu0_eq, hΦ_alg 1, map_one, mul_one,
          ← mvPolyToLocalizationLinearMap_apply (R := K) (f := f) (f ^ (m + 1)),
          ← (mvPolyToLocalizationLinearMap K f).map_smul, h m,
          mvPolyToLocalizationLinearMap_apply,
          Algebra.algebraMap_eq_smul_one (A := WeylAlgebra K _), smul_assoc, one_smul,
          Algebra.smul_def, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (Localization.Away f), sub_self]
      have hEq : ofMvPolynomialX K[X] σ (fP ^ k) • Δ = ⟨algebraMap _ _ g⟩ := TwistedLoc.ext <| by
        rw [val_ofMvPolynomialX_smul_twistedLoc, ← hmk']
        exact IsLocalization.mk'_spec' (Localization.Away fP) g sk
      have hΦ_clear : Φ ⟨algebraMap _ _ g⟩ = 0 := by rw [← hEq, hΦ_smul, hΦ_Δ_zero, smul_zero]
      rw [hΦ_alg g] at hΦ_clear
      have hmul0 : f ^ m * MvPolynomial.map ev g = 0 :=
        IsLocalization.injective (Localization.Away f)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
          (hΦ_clear.trans (map_zero _).symm)
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero m hf)
    ext; rw [TwistedLoc.val_zero, ← hmk', hg0, IsLocalization.mk'_zero]
  have hmap_f : MvPolynomial.map (algebraMap K[X] (RatFunc K)) fP =
      MvPolynomial.map (algebraMap K (RatFunc K)) f := by
    rw [MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]
  have h1 := congrArg (fun u ↦ TwistedLoc.congr RatFunc.algebraMap_X hmap_f
    (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) u)) hpoly
  have hsmul_push : ∀ (Q : WeylAlgebra K[X] σ) (u : TwistedLoc K[X] σ Polynomial.X fP),
      TwistedLoc.congr RatFunc.algebraMap_X hmap_f
        (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) (Q • u)) =
      mapScalars (algebraMap K[X] (RatFunc K)) Q •
        TwistedLoc.congr RatFunc.algebraMap_X hmap_f
          (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) u) := fun Q u ↦ by
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul]
  have hPP_push : mapScalars (algebraMap K[X] (RatFunc K)) PP =
      mapScalars (algebraMap K (RatFunc K)) P := by
    rw [← RingHom.comp_apply, ← mapScalars_comp, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]
  have hu1_push : TwistedLoc.congr RatFunc.algebraMap_X hmap_f
      (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) u1) = fsShiftGen K σ f := by
    have hp := TwistedLoc.congr_mapScalars_pow (algebraMap K[X] (RatFunc K))
      RatFunc.algebraMap_X hmap_f 1
    rw [pow_one, pow_one] at hp; exact hp.trans (fsShiftGen_def K σ f).symm
  have hu0_push : TwistedLoc.congr RatFunc.algebraMap_X hmap_f
      (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) u0) = fsGen K σ f := by
    have hp := TwistedLoc.congr_mapScalars_pow (algebraMap K[X] (RatFunc K))
      RatFunc.algebraMap_X hmap_f 0
    rw [pow_zero, pow_zero, map_one, map_one] at hp; exact hp.trans (fsGen_def K σ f).symm
  rw [hsmul_push, hPP_push, hu1_push, weyl_scalar_smul_eq b u0, hsmul_push, mapScalars_algebraMap,
    ← weyl_scalar_smul_eq, hu0_push] at h1
  exact h1

/-- **Parametric Cayley–Capelli functional equation**: over any characteristic-zero field `K` and
`n : ℕ`, `symDiffDet (RatFunc K) n • fsShiftGen = symDetBPoly K n • fsGen` in
`ParametricFsModule K (Sym2 (Fin n)) (genericSymDet K n)`. -/
theorem symDiffDet_smul_fsShiftGen_genericSymDet (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    symDiffDet (RatFunc K) n • fsShiftGen K (Sym2 (Fin n)) (genericSymDet K n) =
      algebraMap K[X] (RatFunc K) (symDetBPoly K n) •
        fsGen K (Sym2 (Fin n)) (genericSymDet K n) := by
  rw [← mapScalars_symDiffDet (algebraMap K (RatFunc K)) n]
  exact mapScalars_smul_fsShiftGen_eq_of_forall_nat (genericSymDet_ne_zero K n)
    (symDiffDet K n) (symDetBPoly K n) (symDiffDet_smul_genericSymDet_pow K n)

/-- `symDetBPoly K n` belongs to `bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n)`. -/
theorem symDetBPoly_mem_bernsteinSatoIdeal (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    symDetBPoly K n ∈ bernsteinSatoIdeal K (Sym2 (Fin n)) (genericSymDet K n) :=
  mem_bernsteinSatoIdeal_iff.mpr
    ⟨symDiffDet (RatFunc K) n, symDiffDet_mem_parametricSubalgebra K n,
      symDiffDet_smul_fsShiftGen_genericSymDet K n⟩

/-- **Upper divisibility for Kimura's theorem**: over any characteristic-zero field `K` and `n : ℕ`,
`bernsteinSatoPolynomial K (Sym2 (Fin n)) (genericSymDet K n)` divides `symDetBPoly K n`. -/
theorem bernsteinSatoPolynomial_genericSymDet_dvd (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    bernsteinSatoPolynomial K (Sym2 (Fin n)) (genericSymDet K n) ∣ symDetBPoly K n :=
  (bernsteinSatoPolynomial_dvd_iff _ _).mpr
    ⟨symDiffDet (RatFunc K) n, symDiffDet_mem_parametricSubalgebra K n,
      symDiffDet_smul_fsShiftGen_genericSymDet K n⟩

end CayleyCapelliProof

end WeylAlgebra
