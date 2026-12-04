/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.PlaceExtension
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Symmetric Powers of `2 × 2` Matrices and Binary Form Factorizations

This module provides the algebraic engine for the two-dimensional symmetric-power proof of
Roy–Thunder's Absolute Minkowski Theorem:

1. **Symmetric power matrices (`symPowMat`)**: functorial representation of `2 × 2` matrices on
   homogeneous binary forms of degree `d`, with `(symPowMat d N).det ^ 2 = (N.det ^ (d(d+1)/2)) ^ 2`
   via `2 × 2` Gaussian elimination.
2. **Adjugate action (`adj2`)**: `adj2 M = !![M 1 1, -M 1 0; -M 0 1, M 0 0]` satisfies
   `(adj2 M).det = M.det` and maps `α X₀ + β X₁` to `-(M 1 · x) X₀ + (M 0 · x) X₁` for
   `x = ![β, -α]`.
3. **Binary form splitting (`exists_binary_form_splitting`)**: every nonzero homogeneous binary
   form of degree `d ≥ 1` over a number field `K` splits over its splitting field `E / K`
   (in the same universe) into `d` nonzero linear forms.
-/

@[expose] public section

noncomputable section

open Module NumberField
open scoped NumberField Matrix Polynomial

namespace NumberField

universe u

/-! ### Index sum identities -/

/-- Sum of `i.val` over `i : Fin (d + 1)`. -/
theorem sum_fin_succ_val (d : ℕ) :
    ∑ i : Fin (d + 1), i.val = d * (d + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (d + 1), Finset.sum_range_id,
    Nat.add_sub_cancel, mul_comm]

/-- Sum of `d - i.val` over `i : Fin (d + 1)`. -/
theorem sum_fin_succ_sub_val (d : ℕ) :
    ∑ i : Fin (d + 1), (d - i.val) = d * (d + 1) / 2 := by
  have hrev : ∑ i : Fin (d + 1), (d - i.val) = ∑ i : Fin (d + 1), i.val := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective)
        (fun i : Fin (d + 1) ↦ i.val))
    simp only [Equiv.ofBijective_apply, Fin.val_rev]
    omega
  rw [hrev, sum_fin_succ_val]

/-- Real cast of `∑ i : Fin (d + 1), i.val`. -/
theorem sum_fin_succ_real_val (d : ℕ) :
    ∑ i : Fin (d + 1), (i.val : ℝ) = ((d * (d + 1) / 2 : ℕ) : ℝ) := by
  exact_mod_cast sum_fin_succ_val d

/-- Real cast of `∑ i : Fin (d + 1), (d - i.val)`. -/
theorem sum_fin_succ_real_sub_val (d : ℕ) :
    ∑ i : Fin (d + 1), ((d - i.val : ℕ) : ℝ) = ((d * (d + 1) / 2 : ℕ) : ℝ) := by
  exact_mod_cast sum_fin_succ_sub_val d

/-! ### Symmetric power of `2 × 2` matrices -/

section SymPow

/-- The binary homogeneous monomial `X 0 ^ i * X 1 ^ (d - i)`. -/
def symPowBasis (R : Type*) [CommRing R] (d : ℕ) (i : Fin (d + 1)) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (d - i.val)

variable {R : Type*} [CommRing R]

/-- The monomial exponent `i • e₀ + (d - i) • e₁` for a binary form of degree `d`. -/
def symPowMonom (d : ℕ) (i : Fin (d + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i.val + Finsupp.single 1 (d - i.val)

@[simp]
theorem symPowMonom_apply_zero (d : ℕ) (i : Fin (d + 1)) : symPowMonom d i 0 = i.val := by
  simp [symPowMonom]

@[simp]
theorem symPowMonom_apply_one (d : ℕ) (i : Fin (d + 1)) : symPowMonom d i 1 = d - i.val := by
  simp [symPowMonom]

theorem symPowMonom_injective (d : ℕ) : Function.Injective (symPowMonom d) := by
  intro i j h
  have h0 : symPowMonom d i 0 = symPowMonom d j 0 := congrFun (congrArg DFunLike.coe h) 0
  simp only [symPowMonom_apply_zero] at h0
  exact Fin.ext h0

theorem symPowBasis_def (d : ℕ) (i : Fin (d + 1)) :
    symPowBasis R d i = MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (d - i.val) := by rfl

theorem symPowBasis_eq_monomial (d : ℕ) (i : Fin (d + 1)) :
    symPowBasis R d i = MvPolynomial.monomial (symPowMonom d i) 1 := by
  rw [symPowBasis, symPowMonom, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

theorem isHomogeneous_symPowBasis (d : ℕ) (i : Fin (d + 1)) :
    (symPowBasis R d i).IsHomogeneous d := by
  rw [symPowBasis]
  convert ((MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow i.val).mul
    ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (d - i.val))
  omega

/-- The homogeneous binary form `∑ j, a j * X 0 ^ j * X 1 ^ (d - j)`. -/
def binForm (d : ℕ) (a : Fin (d + 1) → R) : MvPolynomial (Fin 2) R :=
  ∑ j : Fin (d + 1), MvPolynomial.C (a j) * symPowBasis R d j

theorem binForm_def (d : ℕ) (a : Fin (d + 1) → R) :
    binForm d a = ∑ j : Fin (d + 1), MvPolynomial.C (a j) * symPowBasis R d j := by rfl

@[simp]
theorem coeff_binForm_symPowMonom (d : ℕ) (a : Fin (d + 1) → R) (i : Fin (d + 1)) :
    (binForm d a).coeff (symPowMonom d i) = a i := by
  classical
  simp only [binForm, MvPolynomial.coeff_sum, symPowBasis_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right fun h ↦ hji (symPowMonom_injective d h)
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem isHomogeneous_binForm (d : ℕ) (a : Fin (d + 1) → R) :
    (binForm d a).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (a j)).mul
    (isHomogeneous_symPowBasis (R := R) d j)

theorem eq_binForm_of_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 2) R}
    (hP : P.IsHomogeneous d) :
    P = binForm d (fun i ↦ P.coeff (symPowMonom d i)) := by
  ext s
  by_cases hs : s 0 + s 1 = d
  · have hlt : s 0 < d + 1 := by omega
    let i : Fin (d + 1) := ⟨s 0, hlt⟩
    have hseq : s = symPowMonom d i := by
      ext k
      fin_cases k
      · simp [i, symPowMonom_apply_zero]
      · change s 1 = symPowMonom d i 1
        rw [symPowMonom_apply_one]
        change s 1 = d - s 0
        omega
    rw [hseq, coeff_binForm_symPowMonom]
  · have hdeg : ∑ k ∈ s.support, s k ≠ d := by
      have hsum : ∑ k ∈ s.support, s k = s 0 + s 1 := by
        change s.sum (fun _ n ↦ n) = s 0 + s 1
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      rw [hsum]; exact hs
    rw [hP.coeff_eq_zero hdeg, (isHomogeneous_binForm d _).coeff_eq_zero hdeg]

/-- The `R`-algebra endomorphism of `R[X₀, X₁]` induced by a `2 × 2` matrix `N`,
sending `X k ↦ ∑ l, N l k * X l`. -/
def symPowAlgHom (N : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun k : Fin 2 ↦ ∑ l : Fin 2, MvPolynomial.C (N l k) * MvPolynomial.X l

theorem symPowAlgHom_X (N : Matrix (Fin 2) (Fin 2) R) (k : Fin 2) :
    symPowAlgHom N (MvPolynomial.X k) = ∑ l : Fin 2, MvPolynomial.C (N l k) * MvPolynomial.X l :=
  MvPolynomial.aeval_X _ k

theorem symPowAlgHom_C (N : Matrix (Fin 2) (Fin 2) R) (r : R) :
    symPowAlgHom N (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

theorem symPowAlgHom_one : symPowAlgHom (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [symPowAlgHom_X, AlgHom.id_apply, Fin.sum_univ_two]
  fin_cases k <;> simp [Matrix.one_apply]

theorem symPowAlgHom_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    symPowAlgHom (M * N) = (symPowAlgHom M).comp (symPowAlgHom N) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply, symPowAlgHom_X, symPowAlgHom_X, map_sum]
  simp_rw [map_mul, symPowAlgHom_C, symPowAlgHom_X, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
  exact congrArg (· * MvPolynomial.X m)
    (congrArg MvPolynomial.C (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _))

theorem isHomogeneous_symPowAlgHom_basis (d : ℕ) (N : Matrix (Fin 2) (Fin 2) R)
    (j : Fin (d + 1)) :
    (symPowAlgHom N (symPowBasis R d j)).IsHomogeneous d := by
  have hX (k : Fin 2) : (symPowAlgHom N (MvPolynomial.X k)).IsHomogeneous 1 := by
    rw [symPowAlgHom_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (N l k)).mul
      (MvPolynomial.isHomogeneous_X R l)
  rw [symPowBasis, map_mul, map_pow, map_pow]
  convert ((hX 0).pow j.val).mul ((hX 1).pow (d - j.val))
  omega

/-- The `d`-th symmetric power matrix of a `2 × 2` matrix `N`. -/
def symPowMat (d : ℕ) (N : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦ (symPowAlgHom N (symPowBasis R d j)).coeff (symPowMonom d i)

theorem symPowAlgHom_binForm (d : ℕ) (N : Matrix (Fin 2) (Fin 2) R) (a : Fin (d + 1) → R) :
    symPowAlgHom N (binForm d a) = binForm d (symPowMat d N *ᵥ a) := by
  have hhom : (symPowAlgHom N (binForm d a)).IsHomogeneous d := by
    rw [binForm, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    rw [map_mul, symPowAlgHom_C]
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (a j)).mul
      (isHomogeneous_symPowAlgHom_basis d N j)
  rw [eq_binForm_of_isHomogeneous hhom]
  congr 1
  ext i
  rw [binForm, map_sum, MvPolynomial.coeff_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, symPowAlgHom_C, MvPolynomial.coeff_C_mul, symPowMat, Matrix.of_apply, mul_comm]

theorem symPowMat_one (d : ℕ) : symPowMat d (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  rw [symPowMat, Matrix.of_apply, symPowAlgHom_one, AlgHom.id_apply, symPowBasis_eq_monomial,
    MvPolynomial.coeff_monomial, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right fun h' ↦ h (symPowMonom_injective d h'), ite_eq_right (Ne.symm h)]

theorem symPowMat_mul (d : ℕ) (M N : Matrix (Fin 2) (Fin 2) R) :
    symPowMat d (M * N) = symPowMat d M * symPowMat d N := by
  ext i j
  have h1 := congrArg (fun P ↦ P.coeff (symPowMonom d i))
    (symPowAlgHom_binForm d (M * N) (Pi.single j 1))
  have h2 := congrArg (fun P ↦ P.coeff (symPowMonom d i))
    (by rw [symPowAlgHom_mul, AlgHom.comp_apply, symPowAlgHom_binForm, symPowAlgHom_binForm] :
      symPowAlgHom (M * N) (binForm d (Pi.single j 1)) =
        binForm d (symPowMat d M *ᵥ (symPowMat d N *ᵥ Pi.single j 1)))
  rw [coeff_binForm_symPowMonom] at h1 h2
  rw [h2, Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single, mul_one] using h1.symm

theorem symPowMat_map {S : Type*} [CommRing S] (φ : R →+* S) (d : ℕ)
    (N : Matrix (Fin 2) (Fin 2) R) :
    (symPowMat d N).map φ = symPowMat d (N.map φ) := by
  have hcomm : (MvPolynomial.map φ).comp (symPowAlgHom N).toRingHom =
      (symPowAlgHom (N.map φ)).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [symPowAlgHom]
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        symPowAlgHom_X, MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C,
        Matrix.map_apply]
  ext i j
  simp only [Matrix.map_apply, symPowMat, Matrix.of_apply, ← MvPolynomial.coeff_map]
  have h := RingHom.congr_fun hcomm (symPowBasis R d j)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  have hmap_b : MvPolynomial.map φ (symPowBasis R d j) = symPowBasis S d j := by
    simp [symPowBasis]
  rw [h, hmap_b]

/-- Determinant of `symPowMat d` on diagonal matrices. -/
private theorem det_symPowMat_diag (d : ℕ) (a b : R) :
    (symPowMat d !![a, 0; 0, b]).det = (a * b) ^ (d * (d + 1) / 2) := by
  have hdiag : symPowMat d !![a, 0; 0, b] = Matrix.diagonal (fun i : Fin (d + 1) ↦
      a ^ i.val * b ^ (d - i.val)) := by
    ext i j
    have hX0 : symPowAlgHom !![a, 0; 0, b] (MvPolynomial.X 0) =
        MvPolynomial.C a * MvPolynomial.X 0 := by
      rw [symPowAlgHom_X, Fin.sum_univ_two]; simp
    have hX1 : symPowAlgHom !![a, 0; 0, b] (MvPolynomial.X 1) =
        MvPolynomial.C b * MvPolynomial.X 1 := by
      rw [symPowAlgHom_X, Fin.sum_univ_two]; simp
    have hB : symPowAlgHom !![a, 0; 0, b] (symPowBasis R d j) =
        MvPolynomial.C (a ^ j.val * b ^ (d - j.val)) * symPowBasis R d j := by
      rw [symPowBasis, map_mul, map_pow, map_pow, hX0, hX1, mul_pow, mul_pow,
        ← map_pow, ← map_pow, map_mul]
      ring
    rw [symPowMat, Matrix.of_apply, hB, symPowBasis_eq_monomial, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right fun h' ↦ h (symPowMonom_injective d h'), ite_eq_right (Ne.symm h)]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, sum_fin_succ_val, sum_fin_succ_sub_val, mul_pow]

/-- Determinant of `symPowMat d` on upper unipotent matrices `!![1, t; 0, 1]`. -/
private theorem det_symPowMat_upper (d : ℕ) (t : R) :
    (symPowMat d !![1, t; 0, 1]).det = 1 := by
  have hX0 : symPowAlgHom !![1, t; 0, 1] (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    rw [symPowAlgHom_X, Fin.sum_univ_two]; simp
  have hX1 : symPowAlgHom !![1, t; 0, 1] (MvPolynomial.X 1) =
      MvPolynomial.C t * MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [symPowAlgHom_X, Fin.sum_univ_two]; simp
  have hexp (j : Fin (d + 1)) :
      symPowAlgHom !![1, t; 0, 1] (symPowBasis R d j) =
        ∑ r ∈ Finset.range (d - j.val + 1),
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (j.val + r) + Finsupp.single (1 : Fin 2) (d - j.val - r))
            (((d - j.val).choose r : R) * t ^ r) := by
    rw [symPowBasis, map_mul, map_pow, map_pow, hX0, hX1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial]
    have hnat : ((d - j.val).choose r : MvPolynomial (Fin 2) R) =
        MvPolynomial.C ((d - j.val).choose r : R) := by simp
    rw [hnat]
    calc MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j.val) 1 *
            (MvPolynomial.C (t ^ r) * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) r) 1 *
              MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (d - j.val - r)) 1 *
              MvPolynomial.C ((d - j.val).choose r : R))
        = (MvPolynomial.C (((d - j.val).choose r : R) * t ^ r)) *
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j.val) 1 *
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) r) 1 *
              MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (d - j.val - r)) 1) := by
          rw [map_mul]; ring
      _ = MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (j.val + r) + Finsupp.single (1 : Fin 2) (d - j.val - r))
            (((d - j.val).choose r : R) * t ^ r) := by
          rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.C_mul_monomial, ← Finsupp.single_add, mul_one, mul_one, mul_one]
  have hlt : (symPowMat d !![1, t; 0, 1]).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    rw [symPowMat, Matrix.of_apply, hexp j, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have h0 := congrFun (congrArg DFunLike.coe heq) 0
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, symPowMonom_apply_zero] at h0
    omega
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [symPowMat, Matrix.of_apply, hexp i, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left]
    · simp
    · simp [symPowMonom]
  · intro r _ hr0
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have h0 := congrFun (congrArg DFunLike.coe heq) 0
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, symPowMonom_apply_zero] at h0
    omega
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim

/-- Squared determinant of `symPowMat d` over any field `K` (proved via `2 × 2` Gaussian
elimination). -/
theorem det_symPowMat_sq {K : Type*} [Field K] (d : ℕ) (N : Matrix (Fin 2) (Fin 2) K) :
    (symPowMat d N).det ^ 2 = (N.det ^ (d * (d + 1) / 2)) ^ 2 := by
  let S : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
  have hS2 : S * S = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hSdet : (symPowMat d S).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (symPowMat_mul d S S)
    rw [hS2, symPowMat_one, Matrix.det_one, Matrix.det_mul, ← sq] at h
    exact h.symm
  have hLdet (t : K) : (symPowMat d !![1, 0; t, 1]).det ^ 2 = 1 := by
    have hEq : (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) K) = S * !![1, t; 0, 1] * S := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    rw [hEq, symPowMat_mul, symPowMat_mul, Matrix.det_mul, Matrix.det_mul, det_symPowMat_upper]
    calc ((symPowMat d S).det * 1 * (symPowMat d S).det) ^ 2
        = ((symPowMat d S).det ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hSdet, one_pow]
  have hCase1 : ∀ M : Matrix (Fin 2) (Fin 2) K, M 0 0 ≠ 0 →
      (symPowMat d M).det ^ 2 = (M.det ^ (d * (d + 1) / 2)) ^ 2 := by
    intro M h00
    let l := M 1 0 / M 0 0
    let u := M 0 1 / M 0 0
    let b := M 1 1 - M 1 0 * M 0 1 / M 0 0
    have hfac : M = !![1, 0; l, 1] * !![M 0 0, 0; 0, b] * !![1, u; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [l, u, b] <;> field_simp; ring
    have hdetM : M.det = M 0 0 * b := by
      rw [Matrix.det_fin_two]; simp only [b]; field_simp
    conv_lhs => rw [hfac]
    rw [symPowMat_mul, symPowMat_mul, Matrix.det_mul, Matrix.det_mul, det_symPowMat_upper,
      det_symPowMat_diag, mul_one, mul_pow, hLdet, one_mul, hdetM]
  by_cases h00 : N 0 0 ≠ 0
  · exact hCase1 N h00
  · push Not at h00
    by_cases h10 : N 1 0 ≠ 0
    · have hSN00 : (S * N) 0 0 ≠ 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simpa [S] using h10
      have hfac : N = S * (S * N) := by rw [← Matrix.mul_assoc, hS2, Matrix.one_mul]
      have hdetSN : (S * N).det = -N.det := by
        rw [Matrix.det_mul, Matrix.det_fin_two]; simp [S]
      conv_lhs => rw [hfac]
      rw [symPowMat_mul, Matrix.det_mul, mul_pow, hSdet, one_mul, hCase1 (S * N) hSN00,
        hdetSN, neg_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
    · push Not at h10
      have hdet0 : N.det = 0 := by rw [Matrix.det_fin_two, h00, h10]; simp
      by_cases h11 : N 1 1 ≠ 0
      · have hfac : N = !![1, N 0 1 / N 1 1; 0, 1] * !![0, 0; 0, N 1 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10]; field_simp
        rw [hdet0]
        conv_lhs => rw [hfac]
        rw [symPowMat_mul, Matrix.det_mul, det_symPowMat_upper, one_mul,
          det_symPowMat_diag, zero_mul]
      · push Not at h11
        have hfac : N = S * !![0, 0; 0, N 0 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S, h00, h10, h11]
        rw [hdet0]
        conv_lhs => rw [hfac]
        rw [symPowMat_mul, Matrix.det_mul, mul_pow, hSdet, one_mul,
          det_symPowMat_diag, zero_mul]

/-- Adjugate-transpose of a `2 × 2` matrix: `adj2 M = !![M 1 1, -M 1 0; -M 0 1, M 0 0]`.
It satisfies `(adj2 M).det = M.det`, `adj2 1 = 1`, and maps `α X₀ + β X₁` to
`-(M 1 · x) X₀ + (M 0 · x) X₁` where `x = ![β, -α]`. -/
def adj2 (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 1 0; -M 0 1, M 0 0]

theorem det_adj2 (M : Matrix (Fin 2) (Fin 2) R) : (adj2 M).det = M.det := by
  rw [adj2, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]
  ring

theorem adj2_one : adj2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2]

theorem adj2_map {S : Type*} [CommRing S] (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (adj2 M).map φ = adj2 (M.map φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2]

theorem symPowAlgHom_adj2_linear (M : Matrix (Fin 2) (Fin 2) R) (α β : R) :
    symPowAlgHom (adj2 M)
        (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1) =
      MvPolynomial.C (-(M 1 ⬝ᵥ ![β, -α])) * MvPolynomial.X 0 +
        MvPolynomial.C (M 0 ⬝ᵥ ![β, -α]) * MvPolynomial.X 1 := by
  rw [map_add, map_mul, map_mul, symPowAlgHom_C, symPowAlgHom_C,
    symPowAlgHom_X, symPowAlgHom_X, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [adj2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two,
    map_neg, map_add, map_mul]
  ring

end SymPow

/-! ### Homogenization and splitting of nonzero binary forms -/

section HomogSplit

variable {E : Type*} [Field E]

/-- Homogenization of a univariate polynomial `q` to degree `d`. -/
private def homogBin (d : ℕ) (q : E[X]) : MvPolynomial (Fin 2) E :=
  binForm d (fun i : Fin (d + 1) ↦ q.coeff i.val)

private theorem homogBin_mul {d₁ d₂ : ℕ} {q₁ q₂ : E[X]}
    (h₁ : q₁.natDegree ≤ d₁) (h₂ : q₂.natDegree ≤ d₂) :
    homogBin (d₁ + d₂) (q₁ * q₂) = homogBin d₁ q₁ * homogBin d₂ q₂ := by
  have hhom : (homogBin d₁ q₁ * homogBin d₂ q₂).IsHomogeneous (d₁ + d₂) :=
    (isHomogeneous_binForm d₁ _).mul (isHomogeneous_binForm d₂ _)
  rw [eq_binForm_of_isHomogeneous hhom]
  unfold homogBin
  congr 1
  ext i
  rw [Polynomial.coeff_mul, binForm, binForm, Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum, symPowBasis_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_monomial]
  classical
  have hcond (a : Fin (d₁ + 1)) (b : Fin (d₂ + 1)) :
      (symPowMonom d₁ a + symPowMonom d₂ b = symPowMonom (d₁ + d₂) i) ↔
        a.val + b.val = i.val := by
    constructor
    · intro heq
      have h0 := congrFun (congrArg DFunLike.coe heq) 0
      simpa [symPowMonom_apply_zero] using h0
    · intro hab
      ext k
      fin_cases k
      · simpa [symPowMonom_apply_zero] using hab
      · change (symPowMonom d₁ a + symPowMonom d₂ b) 1 = symPowMonom (d₁ + d₂) i 1
        simp only [Finsupp.add_apply, symPowMonom_apply_one]
        omega
  simp_rw [hcond]
  have hinner (a : Fin (d₁ + 1)) :
      (∑ b : Fin (d₂ + 1), if a.val + b.val = i.val then q₁.coeff a.val * q₂.coeff b.val else 0) =
        if a.val ≤ i.val then q₁.coeff a.val * q₂.coeff (i.val - a.val) else 0 := by
    split_ifs with ha
    · by_cases hle : i.val - a.val ≤ d₂
      · rw [Finset.sum_eq_single (⟨i.val - a.val, by omega⟩ : Fin (d₂ + 1))]
        · rw [ite_eq_left (by change a.val + (i.val - a.val) = i.val; omega)]
        · intro b _ hb
          rw [ite_eq_right]
          intro h; apply hb; exact Fin.ext (by change b.val = i.val - a.val; omega)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hq0 : q₂.coeff (i.val - a.val) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hq0, mul_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right]; omega
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [ite_eq_right]; omega
  simp_rw [hinner]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ q₁.coeff k * q₂.coeff l)]
  have hrange : ∑ k ∈ Finset.range (i.val + 1), q₁.coeff k * q₂.coeff (i.val - k) =
      ∑ k ∈ Finset.range (d₁ + 1),
        if k ≤ i.val then q₁.coeff k * q₂.coeff (i.val - k) else 0 := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range (d₁ + 1)).filter (· ≤ i.val) ⊆ Finset.range (i.val + 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).symm
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_range, not_and_or, not_lt, not_le] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hrange, ← Fin.sum_univ_eq_sum_range]

private theorem homogBin_one (m : ℕ) :
    homogBin m (1 : E[X]) = MvPolynomial.X 1 ^ m := by
  rw [homogBin, binForm, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [symPowBasis]
  · intro j _ hj0
    have hval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [Polynomial.coeff_one, hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem homogBin_X_sub_C (ρ : E) :
    homogBin 1 (Polynomial.X - Polynomial.C ρ) =
      MvPolynomial.C (1 : E) * MvPolynomial.X 0 + MvPolynomial.C (-ρ) * MvPolynomial.X 1 := by
  rw [homogBin, binForm, Fin.sum_univ_two]
  simp [symPowBasis, map_neg, add_comm]

/-- Any nonzero degree-`d` binary form (`d ≥ 1`) over a number field `K` factors over its
splitting field `E / K` (in the same universe) into `d` nonzero linear forms. -/
theorem exists_binary_form_splitting {K : Type u} [Field K] [NumberField K]
    {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → K} (ha : a ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (α β : Fin d → E),
      (∀ r : Fin d, ![β r, -α r] ≠ (0 : Fin 2 → E)) ∧
      binForm d (liftVec K E a) =
        ∏ r : Fin d, (MvPolynomial.C (α r) * MvPolynomial.X 0 +
          MvPolynomial.C (β r) * MvPolynomial.X 1) := by
  let p : K[X] := ∑ j : Fin (d + 1), Polynomial.C (a j) * Polynomial.X ^ j.val
  have hp_coeff (j : Fin (d + 1)) : p.coeff j.val = a j := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [ite_eq_right (fun h ↦ hkj (Fin.ext h.symm)), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hp_deg : p.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le j.val).trans (Nat.lt_succ_iff.mp j.2))
  have hp_ne : p ≠ 0 := by
    intro h0
    apply ha
    ext j
    have := congrArg (fun q : K[X] ↦ q.coeff j.val) h0
    simpa [hp_coeff j] using this
  let E : Type u := p.SplittingField
  have hNF : NumberField E := numberField_splittingField p
  let pE : E[X] := p.map (algebraMap K E)
  have hpE_ne : pE ≠ 0 := Polynomial.map_ne_zero hp_ne
  have hpE_deg : pE.natDegree ≤ d := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective]
  have hpE_splits : pE.Splits := Polynomial.SplittingField.splits p
  have hroots_card : pE.roots.card = pE.natDegree := hpE_splits.natDegree_eq_card_roots.symm
  let l : List E := pE.roots.toList
  have hl_len : l.length = pE.natDegree := by rw [Multiset.length_toList, hroots_card]
  have hpE_eq : pE = Polynomial.C pE.leadingCoeff *
      (l.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact hpE_splits.eq_prod_roots
  let c₀ : E := pE.leadingCoeff
  have hc₀ : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpE_ne
  let α₀ : Fin d → E := fun r ↦ if r.val < l.length then 1 else 0
  let β₀ : Fin d → E := fun r ↦
    if h : r.val < l.length then -(l.get ⟨r.val, h⟩) else 1
  let α : Fin d → E := fun r ↦ if r.val = 0 then c₀ * α₀ r else α₀ r
  let β : Fin d → E := fun r ↦ if r.val = 0 then c₀ * β₀ r else β₀ r
  refine ⟨E, inferInstance, hNF, inferInstance, α, β, ?_, ?_⟩
  · intro r h0
    have hβ0 : β r = 0 := by simpa using congrFun h0 0
    have hα0 : α r = 0 := by simpa using congrFun h0 1
    by_cases hr : r.val < l.length
    · have hα₀ : α₀ r = 1 := ite_eq_left hr
      by_cases h0r : r.val = 0
      · simp [α, h0r, hα₀, hc₀] at hα0
      · simp [α, h0r, hα₀] at hα0
    · have hβ₀ : β₀ r = 1 := dite_eq_right hr
      by_cases h0r : r.val = 0
      · simp [β, h0r, hβ₀, hc₀] at hβ0
      · simp [β, h0r, hβ₀] at hβ0
  · have hlist_hom : ∀ (L : List E),
        homogBin L.length (L.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod =
          ∏ r : Fin L.length,
            (MvPolynomial.C (1 : E) * MvPolynomial.X 0 +
              MvPolynomial.C (-(L.get r)) * MvPolynomial.X 1) := by
      intro L
      induction L with
      | nil =>
        simp [homogBin_one]
      | cons ρ Ls ih =>
        simp only [List.length_cons, List.map_cons, List.prod_cons]
        have hdeg1 : (Polynomial.X - Polynomial.C ρ).natDegree ≤ 1 := by simp
        have hdeg2 : (Ls.map fun ρ' ↦ Polynomial.X - Polynomial.C ρ').prod.natDegree ≤
            Ls.length :=
          (Polynomial.natDegree_list_prod_le _).trans (by simp [Function.comp_def])
        conv_lhs => rw [add_comm Ls.length 1]
        rw [homogBin_mul hdeg1 hdeg2, homogBin_X_sub_C, ih, Fin.prod_univ_succ]
        rfl
    have hbin_eq : binForm d (liftVec K E a) = homogBin d pE := by
      unfold homogBin
      congr 1
      ext j
      simp [pE, liftVec_apply, hp_coeff j]
    have hd_split : d = l.length + (d - l.length) := (Nat.add_sub_cancel' (hl_len ▸ hpE_deg)).symm
    have hdeg_l : (l.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod.natDegree ≤ l.length :=
      (Polynomial.natDegree_list_prod_le _).trans (by simp [Function.comp_def])
    have hhom_pE : homogBin d pE = MvPolynomial.C c₀ *
        ((∏ r : Fin l.length,
          (MvPolynomial.C (1 : E) * MvPolynomial.X 0 +
            MvPolynomial.C (-(l.get r)) * MvPolynomial.X 1)) *
          MvPolynomial.X 1 ^ (d - l.length)) := by
      have hC_mul : homogBin d pE = MvPolynomial.C c₀ *
          homogBin d (l.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod := by
        rw [hpE_eq]
        unfold homogBin binForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only
        rw [Polynomial.coeff_C_mul, map_mul, mul_assoc]
      rw [hC_mul]
      congr 1
      have h1 : (l.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod =
          (l.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod * 1 := (mul_one _).symm
      conv_lhs => rw [hd_split, h1]
      rw [homogBin_mul hdeg_l (by simp : (1 : E[X]).natDegree ≤ d - l.length),
        hlist_hom l, homogBin_one]
    have hprod_α₀ : (∏ r : Fin l.length,
          (MvPolynomial.C (1 : E) * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C (-(l.get r)) * MvPolynomial.X (1 : Fin 2))) *
          MvPolynomial.X (1 : Fin 2) ^ (d - l.length) =
        ∏ r : Fin d, (MvPolynomial.C (α₀ r) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (β₀ r) * MvPolynomial.X (1 : Fin 2)) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
        (fun r : Fin d ↦ r.val < l.length)
        (fun r ↦ MvPolynomial.C (α₀ r) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (β₀ r) * MvPolynomial.X (1 : Fin 2))
      rw [← hsplit]
      congr 1
      · refine Finset.prod_bij (fun r _ ↦ ⟨r.val, lt_of_lt_of_le r.2 (hl_len ▸ hpE_deg)⟩)
          ?_ ?_ ?_ ?_
        · intro r _; simp [r.2]
        · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.val, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro r _
          simp only [α₀, β₀, ite_eq_left r.2, dite_eq_left r.2]
      · have hcard : ((Finset.univ : Finset (Fin d)).filter
            (fun r : Fin d ↦ ¬ r.val < l.length)).card = d - l.length := by
          have hdisj : Disjoint
              ((Finset.univ : Finset (Fin d)).filter (fun r : Fin d ↦ r.val < l.length))
              ((Finset.univ : Finset (Fin d)).filter (fun r : Fin d ↦ ¬ r.val < l.length)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
          have hunion :
              ((Finset.univ : Finset (Fin d)).filter (fun r : Fin d ↦ r.val < l.length)) ∪
              ((Finset.univ : Finset (Fin d)).filter (fun r : Fin d ↦ ¬ r.val < l.length)) =
              Finset.univ :=
            Finset.filter_union_filter_not_eq (fun r : Fin d ↦ r.val < l.length) Finset.univ
          have hcompl := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hcompl
          have hlt_card : ((Finset.univ : Finset (Fin d)).filter
              (fun r : Fin d ↦ r.val < l.length)).card = l.length := by
            refine (Finset.card_bij
              (fun r hr ↦ (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin l.length))
              ?_ ?_ ?_).trans (Fintype.card_fin l.length)
            · intro _ _; exact Finset.mem_univ _
            · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro r _
              exact ⟨⟨r.val, lt_of_lt_of_le r.2 (hl_len ▸ hpE_deg)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩
          rw [hlt_card] at hcompl
          omega
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hnot : ¬ r.val < l.length := (Finset.mem_filter.mp hr).2
        simp [α₀, β₀, hnot]
    have hprod_c₀ : MvPolynomial.C c₀ *
          ∏ r : Fin d, (MvPolynomial.C (α₀ r) * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C (β₀ r) * MvPolynomial.X (1 : Fin 2)) =
        ∏ r : Fin d, (MvPolynomial.C (α r) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (β r) * MvPolynomial.X (1 : Fin 2)) := by
      let r0 : Fin d := ⟨0, hd⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), ← mul_assoc]
      congr 1
      · simp only [α, β, r0, ite_eq_left rfl, map_mul]
        ring
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr0 : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
        simp [α, β, hr0]
    exact hbin_eq.trans (hhom_pE.trans ((congrArg (MvPolynomial.C c₀ * ·) hprod_α₀).trans hprod_c₀))

end HomogSplit

end NumberField
