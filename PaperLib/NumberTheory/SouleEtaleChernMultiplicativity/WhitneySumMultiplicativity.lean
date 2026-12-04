module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Soulé Étale Chern Multiplicativity: Block-Diagonal Matrices and Integral Newton Identities

This module develops the block-diagonal and permutation matrix laws on `GL (Fin n) R` and
`TauCeti.AlgebraicK1 R`, concatenated `Fin (m + n)` Whitney sum multiplicativity, universal
integral Newton power-sum identities over arbitrary commutative rings `R` (with zero
denominators), dual parity cancellation, and non-vacuity/sharpness witnesses under standard Lean
axioms.

## Main declarations

1. **Block-diagonal and permutation matrices on `GL (Fin n) R` and `TauCeti.AlgebraicK1 R`**:
   - `NumberTheory.SouleEtaleChernMultiplicativity.blockDiagGL`, `coe_blockDiagGL`,
     `blockDiagGL_one`, `blockDiagGL_mul`, `mk_blockDiagGL`, `det_blockDiagGL`
   - `NumberTheory.SouleEtaleChernMultiplicativity.mk_permMatrixGL`, `det_permMatrixGL`
2. **Concatenated `Fin (m + n)` Whitney sum & formal Chern polynomial**:
   - `NumberTheory.SouleEtaleChernMultiplicativity.formalChernPoly`, `formalChernPoly_def`,
     `formalChernPoly_coeff_zero`, `formalChernPoly_coeff_succ`, `formalChernPoly_coeff_of_gt`,
     `formalChernPoly_chernClass`
   - `totalChernPoly_blockDiag_fin`, `chernClass_blockDiag_fin`,
     `formalChernPoly_blockDiag_roots`, `chernCharPow_blockDiag_fin`, `chernChar_blockDiag_fin`
3. **Integral Girard–Newton recurrence, additivity, binomial tensor law, and dual cancellation**:
   - `girardNewtonRecurrence`, `girardNewtonRecurrence_sub_eq_zero`,
     `girardNewtonRecurrence_mvPolynomial`, `girardNewtonRecurrence_eval`
   - `newtonEval_eq_chernCharPow`, `newtonEval_blockDiag_add`, `newtonEval_tensorRoots_eq`
   - `chernCharPow_tensorRoots_of_concentrated`, `newtonEval_tensorRoots_of_concentrated`,
     `chernCharPow_tensorRoots_of_vanishing_lt`, `newtonEval_tensorRoots_of_vanishing_lt`,
     `chernCharPow_tensorRoots_of_pos_concentrated`, `newtonEval_tensorRoots_of_pos_concentrated`
   - `totalChernPoly_mul_dual`, `chernClass_sumElim_neg_even`,
     `factorial_mul_chernChar_eq_newton`
4. **Non-vacuity and sharpness witnesses**:
   - `whitney_blockDiag_nontrivial_int`, `chernChar_tensorRoots_nontrivial_rat`,
     `newton_tensor_binomial_int_witness`, `concentrated_tensor_nontrivial_witness`,
     `vanishing_tail_factorial_sharp_rat`
-/

public section

open AlgebraicTopology
open scoped Polynomial

namespace NumberTheory.SouleEtaleChernMultiplicativity

/-! ### 1. Block-Diagonal and Permutation Matrices on `GL (Fin n) R` and `AlgebraicK1 R` -/

section BlockDiagAndPermGL

private lemma units_map_neg_one {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    Units.map f.toMonoidHom (-1 : Rˣ) = (-1 : Sˣ) := by
  ext
  simp

/-- The block-diagonal matrix `diag(A, B) ∈ GL (Fin (m + n)) R` formed from `A ∈ GL (Fin m) R`
and `B ∈ GL (Fin n) R`. -/
def blockDiagGL {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    GL (Fin (m + n)) R :=
  finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (A, B))

/-- Definitional expansion of `blockDiagGL`. -/
theorem blockDiagGL_def {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    blockDiagGL A B = finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (A, B)) := by rfl

/-- The matrix underlying `blockDiagGL A B` is `Matrix.fromBlocks A 0 0 B` reindexed along
`finSumFinEquiv`. -/
@[simp, grind =]
theorem coe_blockDiagGL {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    (blockDiagGL A B : Matrix (Fin (m + n)) (Fin (m + n)) R) =
      (Matrix.fromBlocks (A : Matrix (Fin m) (Fin m) R) 0 0
          (B : Matrix (Fin n) (Fin n) R)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [blockDiagGL_def, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

private lemma mk_reindexGL {R : Type*} [Ring R] {k n : ℕ} (e : Fin k ≃ Fin n)
    (g : GL (Fin k) R) :
    TauCeti.AlgebraicK1.mk R n (e.reindexGL R g) = TauCeti.AlgebraicK1.mk R k g := by
  have hkn : k = n := by simpa using Fintype.card_congr e
  subst hkn
  rw [← TauCeti.permutationGL_mul_mul_inv e g, map_mul, map_mul, map_inv, mul_right_comm,
    mul_inv_cancel, one_mul]

private lemma reindexGL_sumComm_fromBlocksGL_one_right {m n : ℕ} {R : Type*} [Ring R]
    (B : GL (Fin n) R) :
    (Equiv.sumComm (Fin n) (Fin m)).reindexGL R
        (TauCeti.fromBlocksGL (B, (1 : GL (Fin m) R))) =
      TauCeti.fromBlocksGL ((1 : GL (Fin m) R), B) := by
  ext (i | i) (j | j) <;> simp [Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

/-- In `TauCeti.AlgebraicK1 R`, the class of a block-diagonal matrix `blockDiagGL A B` equals the
product of the classes `[A]` and `[B]`. -/
theorem mk_blockDiagGL {m n : ℕ} {R : Type*} [Ring R] (A : GL (Fin m) R) (B : GL (Fin n) R) :
    TauCeti.AlgebraicK1.mk R (m + n) (blockDiagGL A B) =
      TauCeti.AlgebraicK1.mk R m A * TauCeti.AlgebraicK1.mk R n B := by
  have hsplit : (A, B) = (A, (1 : GL (Fin n) R)) * ((1 : GL (Fin m) R), B) := by
    ext <;> simp
  rw [blockDiagGL_def, hsplit, map_mul, map_mul, map_mul,
    ← TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL m n A, TauCeti.AlgebraicK1.mk_stabilizeGL]
  congr 1
  rw [← reindexGL_sumComm_fromBlocksGL_one_right B]
  let e : Fin (n + m) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have he :
      finSumFinEquiv.reindexGL R
          ((Equiv.sumComm (Fin n) (Fin m)).reindexGL R
            (TauCeti.fromBlocksGL (B, (1 : GL (Fin m) R)))) =
        e.reindexGL R (TauCeti.stabilizeGL R (Nat.le_add_right n m) B) := by
    rw [TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL]
    simp only [e, ← Equiv.reindexGL_trans_reindexGL, MulEquiv.trans_apply,
      Equiv.reindexGL_symm_apply_reindexGL]
  rw [he, mk_reindexGL, TauCeti.AlgebraicK1.mk_stabilizeGL]

/-- Determinant of a block-diagonal matrix `blockDiagGL A B`:
$\det(\mathrm{diag}(A, B)) = \det(A)\,\det(B)$. -/
@[simp, grind =]
theorem det_blockDiagGL {m n : ℕ} {R : Type*} [CommRing R] (A : GL (Fin m) R)
    (B : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.det (blockDiagGL A B) =
      Matrix.GeneralLinearGroup.det A * Matrix.GeneralLinearGroup.det B := by
  have h := congrArg (TauCeti.AlgebraicK1.det R) (mk_blockDiagGL A B)
  rwa [TauCeti.AlgebraicK1.det_mk, map_mul, TauCeti.AlgebraicK1.det_mk,
    TauCeti.AlgebraicK1.det_mk] at h

/-- Block-diagonal embedding preserves the identity matrix. -/
@[simp, grind =]
theorem blockDiagGL_one {m n : ℕ} {R : Type*} [Ring R] :
    blockDiagGL (1 : GL (Fin m) R) (1 : GL (Fin n) R) = 1 := by
  rw [blockDiagGL_def, ← Prod.one_eq_mk, map_one, map_one]

/-- Block-diagonal embedding is multiplicative on pairs of invertible matrices. -/
theorem blockDiagGL_mul {m n : ℕ} {R : Type*} [Ring R]
    (A₁ A₂ : GL (Fin m) R) (B₁ B₂ : GL (Fin n) R) :
    blockDiagGL (A₁ * A₂) (B₁ * B₂) = blockDiagGL A₁ B₁ * blockDiagGL A₂ B₂ := by
  rw [blockDiagGL_def, blockDiagGL_def, blockDiagGL_def, ← map_mul, ← map_mul, Prod.mk_mul_mk]

private lemma mk_eq_one_of_mem_elementarySubgroup {R : Type*} [Ring R] {n : ℕ} {u : GL (Fin n) R}
    (hu : u ∈ TauCeti.elementarySubgroup (Fin n) R) :
    TauCeti.AlgebraicK1.mk R n u = 1 :=
  TauCeti.AlgebraicK1.mk_eq_one_iff.mpr
    ⟨n, le_rfl, by rwa [TauCeti.stabilizeGL_refl, MonoidHom.id_apply]⟩

private lemma mk_transvectionUnit {R : Type*} [Ring R] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (r : R) :
    TauCeti.AlgebraicK1.mk R n (TauCeti.transvectionUnit hij r) = 1 :=
  mk_eq_one_of_mem_elementarySubgroup (TauCeti.transvectionUnit_mem_elementarySubgroup hij r)

private lemma permutationGL_apply {R : Type*} [Ring R] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    (TauCeti.permutationGL (k := R) (ι := Fin n) σ : Matrix (Fin n) (Fin n) R) i j =
      if i = σ j then 1 else 0 := by
  have h := TauCeti.coe_mul_permutationGL_apply (k := R) (1 : GL (Fin n) R) σ i j
  rw [one_mul] at h
  exact h.trans Matrix.one_apply

private lemma mul_left_one_add_single_apply {R : Type*} [Ring R] {n : ℕ} (p q : Fin n) (c : R)
    (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    ((1 + Matrix.single p q c) * M) a b = M a b + if a = p then c * M q b else 0 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply]
  by_cases hap : a = p
  · subst hap
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single q]
    · simp
    · intro k _ hkq
      rw [Matrix.single_apply_of_col_ne _ _ hkq.symm, zero_mul]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · simp only [hap, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.single_apply_of_row_ne (Ne.symm hap), zero_mul]

private lemma permMatrixGL_swap_decomp {R : Type*} [Ring R] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    TauCeti.transvectionUnit hij (-1 : R) * TauCeti.transvectionUnit hij.symm (1 : R) *
        TauCeti.transvectionUnit hij (-1 : R) *
        TauCeti.diagGL (Pi.mulSingle j (-1 : Rˣ)) =
      TauCeti.permutationGL (k := R) (ι := Fin n) (Equiv.swap i j) := by
  refine Units.ext (Matrix.ext fun a b ↦ ?_)
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, TauCeti.diagGL_coe,
    permutationGL_apply]
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp_rw [mul_left_one_add_single_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j
  all_goals
    subst_vars
    simp_all [Matrix.diagonal_apply, Pi.mulSingle_apply, Equiv.swap_apply_def, eq_comm]

private lemma mk_diagGL_mulSingle_neg_one {R : Type*} [Ring R] {n : ℕ} (j : Fin n) :
    TauCeti.AlgebraicK1.mk R n (TauCeti.diagGL (Pi.mulSingle j (-1 : Rˣ))) =
      TauCeti.AlgebraicK1.ofUnits R (-1) := by
  have hn : 1 ≤ n := j.pos
  let j₀ : Fin n := ⟨0, j.pos⟩
  have hconj :
      TauCeti.permutationGL (k := R) (Equiv.swap j₀ j) *
          TauCeti.diagGL (Pi.mulSingle j₀ (-1 : Rˣ)) *
          (TauCeti.permutationGL (k := R) (Equiv.swap j₀ j))⁻¹ =
        TauCeti.diagGL (Pi.mulSingle j (-1 : Rˣ)) := by
    rw [TauCeti.permutationGL_mul_diagGL_mul_inv]
    congr 1
    funext k
    by_cases hkj : k = j <;> by_cases hkj₀ : k = j₀
    all_goals
      subst_vars
      simp_all [Pi.mulSingle_apply, Equiv.swap_apply_def, eq_comm]
  have hstab :
      TauCeti.diagGL (Pi.mulSingle j₀ (-1 : Rˣ)) =
        TauCeti.stabilizeGL R hn (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : Rˣ)) := by
    ext a b
    rw [TauCeti.diagGL_apply, TauCeti.coe_stabilizeGL_apply]
    by_cases ha : (a : ℕ) < 1 <;> by_cases hb : (b : ℕ) < 1
    · have ha0 : a = j₀ := Fin.ext (Nat.lt_one_iff.mp ha)
      have hb0 : b = j₀ := Fin.ext (Nat.lt_one_iff.mp hb)
      subst ha0 hb0
      simp [ha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [ha, hb, hab]
    · have hab : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      simp [ha, hb, hab]
    · simp only [ha, hb, and_self, ↓reduceDIte, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have haj₀ : a ≠ j₀ := fun h ↦ ha (by simp [h, j₀])
        simp [Pi.mulSingle_eq_of_ne haj₀]
      · simp [hab]
  rw [← hconj, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, hstab,
    TauCeti.AlgebraicK1.mk_stabilizeGL, TauCeti.AlgebraicK1.ofUnits_apply]

/-- The class of a permutation matrix `TauCeti.permutationGL σ` in `TauCeti.AlgebraicK1 R` equals
the stabilized sign unit `sgn(σ) ∈ {±1}`. -/
theorem mk_permMatrixGL (R : Type*) [Ring R] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    TauCeti.AlgebraicK1.mk R n (TauCeti.permutationGL (k := R) (ι := Fin n) σ) =
      TauCeti.AlgebraicK1.ofUnits R
        (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul τ i j hij ih =>
    rw [map_mul, map_mul, ih, map_mul, map_mul, map_mul]
    congr 1
    rw [← permMatrixGL_swap_decomp hij, map_mul, map_mul, map_mul,
      mk_transvectionUnit, mk_transvectionUnit, one_mul, one_mul, one_mul,
      mk_diagGL_mulSingle_neg_one, Equiv.Perm.sign_swap hij, units_map_neg_one]

/-- Determinant of a permutation matrix `TauCeti.permutationGL σ`:
$\det(P_\sigma) = \mathrm{sgn}(\sigma)$. -/
@[simp, grind =]
theorem det_permMatrixGL {R : Type*} [CommRing R] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix.GeneralLinearGroup.det (TauCeti.permutationGL (k := R) (ι := Fin n) σ) =
      Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ) := by
  have h := congrArg (TauCeti.AlgebraicK1.det R) (mk_permMatrixGL R n σ)
  rwa [TauCeti.AlgebraicK1.det_mk, TauCeti.AlgebraicK1.det_ofUnits] at h

end BlockDiagAndPermGL

/-! ### 2. Concatenated `Fin (m + n)` Whitney Sum & Formal Chern Polynomial -/

section FormalChernAndBlockDiag

/-- Formal total Chern polynomial $C_c(t) = 1 + \sum_{k=0}^{n-1} c_k t^{k+1} \in A[t]$. -/
noncomputable def formalChernPoly {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A) :
    Polynomial A :=
  1 + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)

/-- Definitional expansion of `formalChernPoly`. -/
theorem formalChernPoly_def {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A) :
    formalChernPoly c = 1 + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k.val + 1) :=
  by rfl

/-- The constant coefficient of `formalChernPoly c` is `1`. -/
@[simp, grind =]
theorem formalChernPoly_coeff_zero {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A) :
    (formalChernPoly c).coeff 0 = 1 := by
  simp [formalChernPoly_def]

/-- The degree-`(k + 1)` coefficient of `formalChernPoly c` is `c k`. -/
@[simp, grind =]
theorem formalChernPoly_coeff_succ {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A)
    (k : Fin n) :
    (formalChernPoly c).coeff (k.val + 1) = c k := by
  rw [formalChernPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · exact fun m _ hmk ↦ ite_eq_right_iff.mpr fun hval ↦ (hmk (Fin.ext (by omega))).elim
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

/-- Coefficients of `formalChernPoly c` vanish in degrees strictly exceeding `n`. -/
theorem formalChernPoly_coeff_of_gt {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A)
    {m : ℕ} (hm : n < m) :
    (formalChernPoly c).coeff m = 0 := by
  rw [formalChernPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]

/-- On Chern classes of splitting roots `x : Fin n → A`, `formalChernPoly` recovers
`totalChernPoly x`. -/
theorem formalChernPoly_chernClass {A : Type*} [CommSemiring A] {n : ℕ} (x : Fin n → A) :
    formalChernPoly (fun k : Fin n ↦ chernClass x (k.val + 1)) = totalChernPoly x := by
  ext m
  cases m with
  | zero => rw [formalChernPoly_coeff_zero, ← chernClass_def, chernClass_zero]
  | succ d =>
    by_cases hd : d < n
    · exact (formalChernPoly_coeff_succ _ ⟨d, hd⟩).trans (chernClass_def x (d + 1))
    · have hgt : n < d + 1 := by omega
      rw [formalChernPoly_coeff_of_gt _ hgt, ← chernClass_def,
        chernClass_eq_zero_of_card_lt x (by simpa using hgt)]

section CommSemiringRoots

variable {R : Type*} [CommSemiring R]

/-- Whitney product formula for total Chern polynomials of concatenated `Fin` splitting roots:
$c_t(x \oplus_{\mathrm{Fin}} y) = c_t(x)\,c_t(y)$. -/
theorem totalChernPoly_blockDiag_fin {m n : ℕ} (x : Fin m → R) (y : Fin n → R) :
    totalChernPoly (Sum.elim x y ∘ finSumFinEquiv.symm) =
      totalChernPoly x * totalChernPoly y := by
  rw [totalChernPoly_comp_equiv, totalChernPoly_sumElim]

/-- Whitney sum Cauchy convolution formula for concatenated `Fin` splitting roots:
$c_k(x \oplus_{\mathrm{Fin}} y) = \sum_{a + b = k} c_a(x)\,c_b(y)$. -/
theorem chernClass_blockDiag_fin {m n : ℕ} (x : Fin m → R) (y : Fin n → R) (k : ℕ) :
    chernClass (Sum.elim x y ∘ finSumFinEquiv.symm) k =
      ∑ p ∈ Finset.antidiagonal k, chernClass x p.1 * chernClass y p.2 := by
  rw [chernClass_comp_equiv, chernClass_sumElim]

/-- Block-diagonal formal Chern polynomial factorization in the polynomial ring `R[t]`. -/
theorem formalChernPoly_blockDiag_roots {m n : ℕ} (x : Fin m → R) (y : Fin n → R) :
    formalChernPoly
        (fun k : Fin (m + n) ↦ chernClass (Sum.elim x y ∘ finSumFinEquiv.symm) (k.val + 1)) =
      formalChernPoly (fun i : Fin m ↦ chernClass x (i.val + 1)) *
        formalChernPoly (fun j : Fin n ↦ chernClass y (j.val + 1)) := by
  rw [formalChernPoly_chernClass, formalChernPoly_chernClass, formalChernPoly_chernClass,
    totalChernPoly_blockDiag_fin]

/-- Power-sum Chern character additivity on concatenated `Fin` splitting roots:
$\mathrm{ch}_k^{\mathrm{pow}}(x \oplus_{\mathrm{Fin}} y) =
\mathrm{ch}_k^{\mathrm{pow}}(x) + \mathrm{ch}_k^{\mathrm{pow}}(y)$. -/
theorem chernCharPow_blockDiag_fin {m n : ℕ} (x : Fin m → R) (y : Fin n → R) (k : ℕ) :
    chernCharPow (Sum.elim x y ∘ finSumFinEquiv.symm) k =
      chernCharPow x k + chernCharPow y k := by
  rw [chernCharPow_comp_equiv, chernCharPow_sumElim]

/-- Direct-sum additivity of the rational Chern character on concatenated `Fin` splitting roots:
$\mathrm{ch}_k(x \oplus_{\mathrm{Fin}} y) = \mathrm{ch}_k(x) + \mathrm{ch}_k(y)$. -/
theorem chernChar_blockDiag_fin [Algebra ℚ R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R)
    (k : ℕ) :
    chernChar (Sum.elim x y ∘ finSumFinEquiv.symm) k =
      chernChar x k + chernChar y k := by
  rw [chernChar_comp_equiv, chernChar_sumElim]

end CommSemiringRoots

end FormalChernAndBlockDiag

/-! ### 3. Integral Newton Polynomials, Girard–Newton, Tensor Binomial Law & Dual Cancellation -/

section IntegralNewtonAndDual

/-- Universal Girard–Newton recurrence directly in the multivariate polynomial ring
`MvPolynomial (Fin n) R` via `MvPolynomial.mul_esymm_eq_sum`, without denominators or splitting
roots. -/
theorem girardNewtonRecurrence_mvPolynomial (n i : ℕ) (R : Type*) [CommRing R] :
    ∑ j ∈ Finset.range i, (-1 : MvPolynomial (Fin n) R) ^ (i - 1 - j) *
        (if _ : j = 0 then 1 else if _ : j ≤ n then MvPolynomial.X ⟨j - 1, by omega⟩ else 0) *
        TauCeti.newtonMvPolynomial R n (i - j) =
      (i : MvPolynomial (Fin n) R) *
        (if _ : i = 0 then 1 else if _ : i ≤ n then MvPolynomial.X ⟨i - 1, by omega⟩ else 0) := by
  refine MvPolynomial.esymmAlgHom_injective R (Fintype.card_fin n).ge (Subtype.ext ?_)
  have hvar (j : ℕ) :
      MvPolynomial.aeval (fun m : Fin n ↦ MvPolynomial.esymm (Fin n) R (m.val + 1))
          (if _ : j = 0 then (1 : MvPolynomial (Fin n) R)
          else if _ : j ≤ n then MvPolynomial.X ⟨j - 1, by omega⟩ else 0) =
        MvPolynomial.esymm (Fin n) R j := by
    split_ifs with h0 hj
    · subst h0; simp
    · simp [show j - 1 + 1 = j by omega]
    · rw [map_zero, MvPolynomial.esymm,
        Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, hvar,
    TauCeti.aeval_esymm_newtonMvPolynomial]
  have hev := MvPolynomial.mul_esymm_eq_sum (σ := Fin n) (R := R) i
  rw [hev, Finset.mul_sum]
  refine Finset.sum_nbij (fun j ↦ (j, i - j)) ?_ ?_ ?_ fun j hj ↦ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), hj⟩
  · exact fun _ _ _ _ hij ↦ congrArg Prod.fst hij
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨had, hlt⟩
    rw [Finset.mem_antidiagonal] at had
    exact ⟨a.1, Finset.mem_range.mpr hlt, Prod.ext rfl (by dsimp; omega)⟩
  · rw [Finset.mem_range] at hj
    have hsign : (-1 : MvPolynomial (Fin n) R) ^ (i + 1) *
        (-1 : MvPolynomial (Fin n) R) ^ j =
        (-1 : MvPolynomial (Fin n) R) ^ (i - 1 - j) := by
      rw [← pow_add, show i + 1 + j = (i - 1 - j) + 2 * (j + 1) by omega, pow_add,
        Even.neg_one_pow ⟨j + 1, two_mul (j + 1)⟩, mul_one]
    calc (-1 : MvPolynomial (Fin n) R) ^ (i - 1 - j) *
          MvPolynomial.esymm (Fin n) R j * MvPolynomial.psum (Fin n) R (i - j)
      _ = ((-1 : MvPolynomial (Fin n) R) ^ (i + 1) * (-1 : MvPolynomial (Fin n) R) ^ j) *
            MvPolynomial.esymm (Fin n) R j * MvPolynomial.psum (Fin n) R (i - j) := by rw [hsign]
      _ = (-1 : MvPolynomial (Fin n) R) ^ (i + 1) *
          ((-1 : MvPolynomial (Fin n) R) ^ j * MvPolynomial.esymm (Fin n) R j *
            MvPolynomial.psum (Fin n) R (i - j)) := by ring

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]

/-- Integral Newton polynomial evaluation over ANY commutative ring `R` (zero denominators):
$s_k(c_1(x), \dots, c_n(x)) = \mathrm{ch}_k^{\mathrm{pow}}(x) = \sum_i x_i^k$. -/
theorem newtonEval_eq_chernCharPow {n : ℕ} (hn : Fintype.card ι = n) (x : ι → R) (k : ℕ) :
    MvPolynomial.aeval (fun j : Fin n ↦ chernClass x (j.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n k)) =
      chernCharPow x k := by
  rw [TauCeti.map_newtonMvPolynomial]
  have heq : (fun j : Fin n ↦ chernClass x (j.val + 1)) =
      fun j : Fin n ↦ (Finset.univ.val.map x).esymm (j.val + 1) := by
    ext j
    rw [Finset.esymm_map_val, chernClass_eq_sum_powersetCard]
  rw [heq, Multiset.aeval_esymm_newtonMvPolynomial _ (by simp [hn]), chernCharPow_def]
  simp [Multiset.map_map, Finset.sum_map_val]

/-- Signed Girard–Newton recurrence over any commutative ring `R` expressed on integral Newton
evaluations: $\sum_{j=0}^{i-1} (-1)^{i-1-j} c_j(x)\,s_{i-j}(c_1(x), \dots, c_n(x)) =
i\,c_i(x)$. -/
theorem girardNewtonRecurrence {n : ℕ} (hn : Fintype.card ι = n) (x : ι → R) (i : ℕ) :
    ∑ j ∈ Finset.range i, (-1 : R) ^ (i - 1 - j) * chernClass x j *
        MvPolynomial.aeval (fun m : Fin n ↦ chernClass x (m.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n (i - j))) =
      (i : R) * chernClass x i := by
  simp_rw [newtonEval_eq_chernCharPow hn x]
  exact AlgebraicTopology.sum_chernClass_mul_chernCharPow_eq x i

/-- Isolated positive-degree Girard–Newton difference identity over any commutative ring `R`:
for $i \ge 1$,
$\mathrm{ch}_i^{\mathrm{pow}}(x) - \bigl((-1)^{i-1}\,i\,c_i(x) - \sum_{j=1}^{i-1}
(-1)^j c_j(x)\,\mathrm{ch}_{i-j}^{\mathrm{pow}}(x)\bigr) = 0$. -/
theorem girardNewtonRecurrence_sub_eq_zero (x : ι → R) {i : ℕ} (hi : 1 ≤ i) :
    chernCharPow x i -
        ((-1 : R) ^ (i - 1) * (i : R) * chernClass x i -
          ∑ j ∈ Finset.Ico 1 i, (-1 : R) ^ j * chernClass x j * chernCharPow x (i - j)) =
      0 := by
  have hsum := AlgebraicTopology.sum_chernClass_mul_chernCharPow_eq x i
  have hsplit : Finset.range i = insert 0 (Finset.Ico 1 i) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  simp only [Nat.sub_zero, chernClass_zero, mul_one] at hsum
  have hmul := congrArg ((-1 : R) ^ (i - 1) * ·) hsum
  rw [mul_add, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨i - 1, two_mul (i - 1)⟩,
    one_mul, Finset.mul_sum] at hmul
  have hico :
      ∑ j ∈ Finset.Ico 1 i, (-1 : R) ^ (i - 1) *
          ((-1 : R) ^ (i - 1 - j) * chernClass x j * chernCharPow x (i - j)) =
        ∑ j ∈ Finset.Ico 1 i, (-1 : R) ^ j * chernClass x j * chernCharPow x (i - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < i := (Finset.mem_Ico.mp hj).2
    have hpow : (-1 : R) ^ (i - 1) * (-1 : R) ^ (i - 1 - j) = (-1 : R) ^ j := by
      rw [← pow_add, show i - 1 + (i - 1 - j) = j + 2 * (i - 1 - j) by omega, pow_add,
        Even.neg_one_pow ⟨i - 1 - j, two_mul (i - 1 - j)⟩, mul_one]
    calc (-1 : R) ^ (i - 1) * ((-1 : R) ^ (i - 1 - j) * chernClass x j * chernCharPow x (i - j))
      _ = ((-1 : R) ^ (i - 1) * (-1 : R) ^ (i - 1 - j)) *
            chernClass x j * chernCharPow x (i - j) := by ring
      _ = (-1 : R) ^ j * chernClass x j * chernCharPow x (i - j) := by rw [hpow]
  rw [hico] at hmul
  linear_combination hmul

/-- Girard–Newton recurrence evaluated at any tuple of formal Chern classes `c : Fin n → R`
over an arbitrary commutative ring `R`, without requiring splitting roots in `R`. -/
theorem girardNewtonRecurrence_eval {n : ℕ} (c : Fin n → R) (i : ℕ) :
    ∑ j ∈ Finset.range i, (-1 : R) ^ (i - 1 - j) *
        (if _ : j = 0 then 1 else if _ : j ≤ n then c ⟨j - 1, by omega⟩ else 0) *
        MvPolynomial.aeval c
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n (i - j))) =
      (i : R) * (if _ : i = 0 then 1 else if _ : i ≤ n then c ⟨i - 1, by omega⟩ else 0) := by
  have h := congrArg (MvPolynomial.aeval c) (girardNewtonRecurrence_mvPolynomial n i R)
  have hvar (k : ℕ) :
      MvPolynomial.aeval c
          (if _ : k = 0 then (1 : MvPolynomial (Fin n) R)
          else if _ : k ≤ n then MvPolynomial.X ⟨k - 1, by omega⟩ else 0) =
        if _ : k = 0 then 1 else if _ : k ≤ n then c ⟨k - 1, by omega⟩ else 0 := by
    split_ifs <;> simp
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, hvar] at h
  simp_rw [TauCeti.map_newtonMvPolynomial]
  exact h

/-- Integral additivity of Newton polynomial evaluations under concatenated `Fin (m + n)`
splitting roots over any commutative ring `R`:
$s_k(c(x \oplus_{\mathrm{Fin}} y)) = s_k(c(x)) + s_k(c(y))$. -/
theorem newtonEval_blockDiag_add {m n : ℕ} (x : Fin m → R) (y : Fin n → R) (k : ℕ) :
    MvPolynomial.aeval
        (fun j : Fin (m + n) ↦
          chernClass (Sum.elim x y ∘ finSumFinEquiv.symm) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (m + n) k)) =
      MvPolynomial.aeval (fun i : Fin m ↦ chernClass x (i.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m k)) +
        MvPolynomial.aeval (fun j : Fin n ↦ chernClass y (j.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n k)) := by
  rw [newtonEval_eq_chernCharPow (Fintype.card_fin (m + n)),
    newtonEval_eq_chernCharPow (Fintype.card_fin m),
    newtonEval_eq_chernCharPow (Fintype.card_fin n),
    chernCharPow_comp_equiv, chernCharPow_sumElim]

/-- Integral additivity of Newton polynomial evaluations under disjoint sums `Sum.elim x y`
for arbitrary finite index types over any commutative ring `R`. -/
theorem newtonEval_sumElim {m n : ℕ} (hm : Fintype.card ι = m) (hn : Fintype.card κ = n)
    (x : ι → R) (y : κ → R) (k : ℕ) :
    MvPolynomial.aeval (fun j : Fin (m + n) ↦ chernClass (Sum.elim x y) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (m + n) k)) =
      MvPolynomial.aeval (fun i : Fin m ↦ chernClass x (i.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m k)) +
        MvPolynomial.aeval (fun j : Fin n ↦ chernClass y (j.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n k)) := by
  rw [newtonEval_eq_chernCharPow (by simp [hm, hn]),
    newtonEval_eq_chernCharPow hm, newtonEval_eq_chernCharPow hn, chernCharPow_sumElim]

/-- Stability under zero extension (`Fin.snoc c 0`) for positive-degree integral Newton
evaluations over any commutative ring `R`. -/
theorem newtonEval_snoc_zero {n k : ℕ} (hk : 1 ≤ k) (c : Fin n → R) :
    MvPolynomial.aeval (Fin.snoc c 0)
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (n + 1) k)) =
      MvPolynomial.aeval c
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n k)) := by
  simp only [TauCeti.map_newtonMvPolynomial]
  exact TauCeti.aeval_snoc_zero_newtonMvPolynomial (by omega) c

/-- Integral tensor-product binomial multiplicativity for power-sum Chern characters
in antidiagonal form over any commutative ring `R` (valid in all characteristics, including
$p \mid k$):
$\mathrm{ch}_k^{\mathrm{pow}}(x \otimes y) = \sum_{a + b = k} \binom{k}{a}
\mathrm{ch}_a^{\mathrm{pow}}(x)\,\mathrm{ch}_b^{\mathrm{pow}}(y)$. -/
theorem chernCharPow_tensorRoots_antidiagonal (x : ι → R) (y : κ → R) (k : ℕ) :
    chernCharPow (tensorRoots x y) k =
      ∑ p ∈ Finset.antidiagonal k,
        (k.choose p.1 : R) * chernCharPow x p.1 * chernCharPow y p.2 := by
  rw [chernCharPow_tensorRoots,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (k.choose a : R) * chernCharPow x a * chernCharPow y b)]

/-- Integral tensor-product binomial multiplicativity for Newton polynomial evaluations over any
commutative ring `R` (zero denominators; valid for every prime $p$, even when $p \mid k$):
$s_k(c(x \otimes y)) = \sum_{a + b = k} \binom{k}{a} s_a(c(x))\,s_b(c(y))$. -/
theorem newtonEval_tensorRoots_eq {m n : ℕ} (hm : Fintype.card ι = m) (hn : Fintype.card κ = n)
    (x : ι → R) (y : κ → R) (k : ℕ) :
    MvPolynomial.aeval (fun j : Fin (m * n) ↦ chernClass (tensorRoots x y) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (m * n) k)) =
      ∑ p ∈ Finset.antidiagonal k,
        (k.choose p.1 : R) *
          MvPolynomial.aeval (fun a : Fin m ↦ chernClass x (a.val + 1))
            (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m p.1)) *
          MvPolynomial.aeval (fun b : Fin n ↦ chernClass y (b.val + 1))
            (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n p.2)) := by
  rw [newtonEval_eq_chernCharPow (by simp [hm, hn]), chernCharPow_tensorRoots_antidiagonal]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [newtonEval_eq_chernCharPow hm x p.1, newtonEval_eq_chernCharPow hn y p.2]

private lemma chernCharPow_tensorRoots_of_pairwise_vanish (x : ι → R) (y : κ → R)
    (i j : ℕ) (hvan : ∀ a ≤ i + j, a ≠ i → chernCharPow x a = 0 ∨ chernCharPow y (i + j - a) = 0) :
    chernCharPow (tensorRoots x y) (i + j) =
      ((i + j).choose i : R) * chernCharPow x i * chernCharPow y j := by
  rw [chernCharPow_tensorRoots, Finset.sum_eq_single i]
  · simp
  · intro a ha hai
    have ha_le : a ≤ i + j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rcases hvan a ha_le hai with hx0 | hy0
    · simp [hx0]
    · simp [hy0]
  · intro hi
    exact (hi (Finset.mem_range.mpr (by omega))).elim

/-- Single-weight / concentrated integral tensor-product binomial law on `chernCharPow`:
if $\mathrm{ch}_a^{\mathrm{pow}}(x) = 0$ for all $a \ne i$, then
$\mathrm{ch}_{i+j}^{\mathrm{pow}}(x \otimes y) = \binom{i+j}{i}
\mathrm{ch}_i^{\mathrm{pow}}(x)\,\mathrm{ch}_j^{\mathrm{pow}}(y)$. -/
theorem chernCharPow_tensorRoots_of_concentrated (x : ι → R) (y : κ → R) (i j : ℕ)
    (hx : ∀ a, a ≠ i → chernCharPow x a = 0) :
    chernCharPow (tensorRoots x y) (i + j) =
      ((i + j).choose i : R) * chernCharPow x i * chernCharPow y j :=
  chernCharPow_tensorRoots_of_pairwise_vanish x y i j fun a _ ha ↦ Or.inl (hx a ha)

/-- Right-concentrated integral tensor-product binomial law on `chernCharPow`:
if $\mathrm{ch}_b^{\mathrm{pow}}(y) = 0$ for all $b \ne j$, then
$\mathrm{ch}_{i+j}^{\mathrm{pow}}(x \otimes y) = \binom{i+j}{i}
\mathrm{ch}_i^{\mathrm{pow}}(x)\,\mathrm{ch}_j^{\mathrm{pow}}(y)$. -/
theorem chernCharPow_tensorRoots_of_concentrated_right (x : ι → R) (y : κ → R) (i j : ℕ)
    (hy : ∀ b, b ≠ j → chernCharPow y b = 0) :
    chernCharPow (tensorRoots x y) (i + j) =
      ((i + j).choose i : R) * chernCharPow x i * chernCharPow y j :=
  chernCharPow_tensorRoots_of_pairwise_vanish x y i j fun a ha_le ha ↦
    Or.inr (hy (i + j - a) (by omega))

/-- Lower-tail vanishing integral tensor-product binomial law on `chernCharPow`:
if $\mathrm{ch}_a^{\mathrm{pow}}(x) = 0$ for all $a < i$ and $\mathrm{ch}_b^{\mathrm{pow}}(y) = 0$
for all $b < j$, then
$\mathrm{ch}_{i+j}^{\mathrm{pow}}(x \otimes y) = \binom{i+j}{i}
\mathrm{ch}_i^{\mathrm{pow}}(x)\,\mathrm{ch}_j^{\mathrm{pow}}(y)$. -/
theorem chernCharPow_tensorRoots_of_vanishing_lt (x : ι → R) (y : κ → R) (i j : ℕ)
    (hx : ∀ a < i, chernCharPow x a = 0) (hy : ∀ b < j, chernCharPow y b = 0) :
    chernCharPow (tensorRoots x y) (i + j) =
      ((i + j).choose i : R) * chernCharPow x i * chernCharPow y j :=
  chernCharPow_tensorRoots_of_pairwise_vanish x y i j fun a ha_le ha ↦ by
    by_cases hlt : a < i
    · exact Or.inl (hx a hlt)
    · exact Or.inr (hy (i + j - a) (by omega))

/-- Positive-degree concentrated integral tensor-product binomial law on `chernCharPow`
(no rank-zero assumption needed): if $i, j \ge 1$, $\mathrm{ch}_a^{\mathrm{pow}}(x) = 0$ for all
$a \ge 1$ with $a \ne i$, and $\mathrm{ch}_b^{\mathrm{pow}}(y) = 0$ for all $b \ge 1$ with
$b \ne j$, then
$\mathrm{ch}_{i+j}^{\mathrm{pow}}(x \otimes y) = \binom{i+j}{i}
\mathrm{ch}_i^{\mathrm{pow}}(x)\,\mathrm{ch}_j^{\mathrm{pow}}(y)$. -/
theorem chernCharPow_tensorRoots_of_pos_concentrated (x : ι → R) (y : κ → R) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hx : ∀ a, 1 ≤ a → a ≠ i → chernCharPow x a = 0)
    (hy : ∀ b, 1 ≤ b → b ≠ j → chernCharPow y b = 0) :
    chernCharPow (tensorRoots x y) (i + j) =
      ((i + j).choose i : R) * chernCharPow x i * chernCharPow y j :=
  chernCharPow_tensorRoots_of_pairwise_vanish x y i j fun a ha_le ha ↦ by
    by_cases ha0 : a = 0
    · subst ha0
      exact Or.inr (hy (i + j) (by omega) (by omega))
    · by_cases haj : a = i + j
      · subst haj
        exact Or.inl (hx (i + j) (by omega) (by omega))
      · exact Or.inl (hx a (Nat.pos_of_ne_zero ha0) ha)

/-- Single-weight / concentrated integral tensor-product binomial law on Newton evaluations
over any commutative ring `R`. -/
theorem newtonEval_tensorRoots_of_concentrated {m n : ℕ} (hm : Fintype.card ι = m)
    (hn : Fintype.card κ = n) (x : ι → R) (y : κ → R) (i j : ℕ)
    (hx : ∀ a, a ≠ i →
      MvPolynomial.aeval (fun r : Fin m ↦ chernClass x (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m a)) = 0) :
    MvPolynomial.aeval (fun r : Fin (m * n) ↦ chernClass (tensorRoots x y) (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (m * n) (i + j))) =
      ((i + j).choose i : R) *
        MvPolynomial.aeval (fun r : Fin m ↦ chernClass x (r.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m i)) *
        MvPolynomial.aeval (fun r : Fin n ↦ chernClass y (r.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n j)) := by
  rw [newtonEval_eq_chernCharPow (by simp [hm, hn]),
    newtonEval_eq_chernCharPow hm x i, newtonEval_eq_chernCharPow hn y j]
  exact chernCharPow_tensorRoots_of_concentrated x y i j fun a ha ↦ by
    simpa only [newtonEval_eq_chernCharPow hm x a] using hx a ha

/-- Lower-tail vanishing integral tensor-product binomial law on Newton evaluations over any
commutative ring `R`. -/
theorem newtonEval_tensorRoots_of_vanishing_lt {m n : ℕ} (hm : Fintype.card ι = m)
    (hn : Fintype.card κ = n) (x : ι → R) (y : κ → R) (i j : ℕ)
    (hx : ∀ a < i,
      MvPolynomial.aeval (fun r : Fin m ↦ chernClass x (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m a)) = 0)
    (hy : ∀ b < j,
      MvPolynomial.aeval (fun r : Fin n ↦ chernClass y (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n b)) = 0) :
    MvPolynomial.aeval (fun r : Fin (m * n) ↦ chernClass (tensorRoots x y) (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (m * n) (i + j))) =
      ((i + j).choose i : R) *
        MvPolynomial.aeval (fun r : Fin m ↦ chernClass x (r.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m i)) *
        MvPolynomial.aeval (fun r : Fin n ↦ chernClass y (r.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n j)) := by
  rw [newtonEval_eq_chernCharPow (by simp [hm, hn]),
    newtonEval_eq_chernCharPow hm x i, newtonEval_eq_chernCharPow hn y j]
  refine chernCharPow_tensorRoots_of_vanishing_lt x y i j (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · simpa only [newtonEval_eq_chernCharPow hm x a] using hx a ha
  · simpa only [newtonEval_eq_chernCharPow hn y b] using hy b hb

/-- Positive-degree concentrated integral tensor-product binomial law on Newton evaluations over
any commutative ring `R`. -/
theorem newtonEval_tensorRoots_of_pos_concentrated {m n : ℕ} (hm : Fintype.card ι = m)
    (hn : Fintype.card κ = n) (x : ι → R) (y : κ → R) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hx : ∀ a, 1 ≤ a → a ≠ i →
      MvPolynomial.aeval (fun r : Fin m ↦ chernClass x (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m a)) = 0)
    (hy : ∀ b, 1 ≤ b → b ≠ j →
      MvPolynomial.aeval (fun r : Fin n ↦ chernClass y (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n b)) = 0) :
    MvPolynomial.aeval (fun r : Fin (m * n) ↦ chernClass (tensorRoots x y) (r.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ (m * n) (i + j))) =
      ((i + j).choose i : R) *
        MvPolynomial.aeval (fun r : Fin m ↦ chernClass x (r.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ m i)) *
        MvPolynomial.aeval (fun r : Fin n ↦ chernClass y (r.val + 1))
          (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n j)) := by
  rw [newtonEval_eq_chernCharPow (by simp [hm, hn]),
    newtonEval_eq_chernCharPow hm x i, newtonEval_eq_chernCharPow hn y j]
  refine chernCharPow_tensorRoots_of_pos_concentrated x y hi hj (fun a ha1 ha ↦ ?_)
    (fun b hb1 hb ↦ ?_)
  · simpa only [newtonEval_eq_chernCharPow hm x a] using hx a ha1 ha
  · simpa only [newtonEval_eq_chernCharPow hn y b] using hy b hb1 hb

/-- Whitney dual cancellation formula: over any commutative ring `R`, the product of the total
Chern polynomials of `x` and `-x` equals $c_{-(x^2)}(t^2)$. -/
theorem totalChernPoly_mul_dual (x : ι → R) :
    totalChernPoly x * totalChernPoly (-x) =
      (totalChernPoly (fun i ↦ -(x i ^ 2))).comp (Polynomial.X ^ 2) := by
  rw [totalChernPoly_def, totalChernPoly_def, totalChernPoly_def, ← Finset.prod_mul_distrib,
    Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.X_comp, Polynomial.neg_comp, Polynomial.C_neg, Polynomial.C_pow,
    Polynomial.pow_comp, Polynomial.C_comp]
  ring

/-- Even-degree Chern classes on the self-dual sum `x ⊕ (-x)` satisfy
$c_{2k}(x \oplus (-x)) = (-1)^k c_k(x^2)$. -/
theorem chernClass_sumElim_neg_even (x : ι → R) (k : ℕ) :
    chernClass (Sum.elim x (-x)) (2 * k) = (-1 : R) ^ k * chernClass (fun i ↦ x i ^ 2) k := by
  rw [AlgebraicTopology.chernClass_sumElim_neg_even, pontryaginClass_eq_chernClass_sq]

/-- Universal Newton-polynomial clearing identity: over any commutative $\mathbb{Q}$-algebra `R`,
$k!\,\mathrm{ch}_k(x)$ equals the integral Newton polynomial `TauCeti.newtonMvPolynomial ℤ n k`
evaluated at the Chern classes $c_1(x), \dots, c_n(x)$. -/
theorem factorial_mul_chernChar_eq_newton [Algebra ℚ R] {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) (k : ℕ) :
    ((k : ℕ).factorial : R) * chernChar x k =
      MvPolynomial.aeval (fun j : Fin n ↦ chernClass x (j.val + 1))
        (MvPolynomial.map (Int.castRingHom R) (TauCeti.newtonMvPolynomial ℤ n k)) := by
  rw [AlgebraicTopology.factorial_mul_chernChar, newtonEval_eq_chernCharPow hn]

end IntegralNewtonAndDual

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness over `ℤ`: concatenated splitting roots `![2]` and `![3]` satisfy
nontrivial Whitney multiplicativity ($c_2 = 6$), dual parity cancellation ($c_1(x \oplus (-x)) = 0$,
$c_2(x \oplus (-x)) = -4$), and nontrivial `det_blockDiagGL`. -/
theorem whitney_blockDiag_nontrivial_int :
    let x : Fin 1 → ℤ := ![2]
    let y : Fin 1 → ℤ := ![3]
    totalChernPoly (Sum.elim x y ∘ finSumFinEquiv.symm) =
        totalChernPoly x * totalChernPoly y ∧
      chernClass (Sum.elim x y ∘ finSumFinEquiv.symm) 2 = 6 ∧
      chernClass (Sum.elim x (-x)) 1 = 0 ∧
      chernClass (Sum.elim x (-x)) 2 = -4 ∧
      Matrix.GeneralLinearGroup.det
          (blockDiagGL (Matrix.GeneralLinearGroup.scalar (Fin 1) (1 : ℤˣ))
            (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : ℤˣ))) = (-1 : ℤˣ) := by
  refine ⟨totalChernPoly_blockDiag_fin _ _, ?_, ?_, ?_, ?_⟩
  · rw [chernClass_def, totalChernPoly_blockDiag_fin, totalChernPoly_fin_one,
      totalChernPoly_fin_one]
    simp only [Matrix.cons_val_zero]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_X]
  · exact AlgebraicTopology.chernClass_sumElim_neg_odd (![2] : Fin 1 → ℤ) 0
  · rw [chernClass_sumElim_neg_even (![2] : Fin 1 → ℤ) 1]
    simp [chernClass_one, firstChernClass_def]
  · rw [det_blockDiagGL, Matrix.GeneralLinearGroup.det_scalar,
      Matrix.GeneralLinearGroup.det_scalar]
    decide

/-- Non-vacuity witness for tensor-product Chern character multiplicativity over `ℚ`. -/
theorem chernChar_tensorRoots_nontrivial_rat :
    let x : Fin 1 → ℚ := ![2]
    let y : Fin 1 → ℚ := ![3]
    chernChar (tensorRoots x y) 2 =
        ∑ p ∈ Finset.antidiagonal 2, chernChar x p.1 * chernChar y p.2 ∧
      chernChar (tensorRoots x y) 2 = 25 / 2 := by
  refine ⟨AlgebraicTopology.chernChar_tensorRoots _ _ 2, ?_⟩
  simp [chernChar_def, chernCharPow_def, tensorRoots_def]
  norm_num

/-- Non-vacuity witness for the integral binomial tensor-product Newton law over BOTH `ℤ` and
`ZMod 2` (characteristic `p = 2` dividing `k = 2`), where `2!` is NOT invertible in `ZMod 2` yet
$s_2(c(x \otimes y)) = \sum_{a+b=2} \binom{2}{a} s_a(c(x))\,s_b(c(y))$ holds and is nontrivial
(`= 25` over `ℤ` and `= 1 ≠ 0` over `ZMod 2`). -/
theorem newton_tensor_binomial_int_witness :
    let xZ : Fin 1 → ℤ := ![2]
    let yZ : Fin 1 → ℤ := ![3]
    let x2 : Fin 1 → ZMod 2 := ![1]
    let y2 : Fin 2 → ZMod 2 := ![1, 0]
    (MvPolynomial.aeval (fun j : Fin 1 ↦ chernClass (tensorRoots xZ yZ) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom ℤ) (TauCeti.newtonMvPolynomial ℤ 1 2)) =
      ∑ p ∈ Finset.antidiagonal 2,
        ((2 : ℕ).choose p.1 : ℤ) *
          MvPolynomial.aeval (fun a : Fin 1 ↦ chernClass xZ (a.val + 1))
            (MvPolynomial.map (Int.castRingHom ℤ) (TauCeti.newtonMvPolynomial ℤ 1 p.1)) *
          MvPolynomial.aeval (fun b : Fin 1 ↦ chernClass yZ (b.val + 1))
            (MvPolynomial.map (Int.castRingHom ℤ) (TauCeti.newtonMvPolynomial ℤ 1 p.2)) ∧
      MvPolynomial.aeval (fun j : Fin 1 ↦ chernClass (tensorRoots xZ yZ) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom ℤ) (TauCeti.newtonMvPolynomial ℤ 1 2)) = 25) ∧
    (MvPolynomial.aeval (fun j : Fin 2 ↦ chernClass (tensorRoots x2 y2) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom (ZMod 2)) (TauCeti.newtonMvPolynomial ℤ 2 2)) =
      ∑ p ∈ Finset.antidiagonal 2,
        ((2 : ℕ).choose p.1 : ZMod 2) *
          MvPolynomial.aeval (fun a : Fin 1 ↦ chernClass x2 (a.val + 1))
            (MvPolynomial.map (Int.castRingHom (ZMod 2)) (TauCeti.newtonMvPolynomial ℤ 1 p.1)) *
          MvPolynomial.aeval (fun b : Fin 2 ↦ chernClass y2 (b.val + 1))
            (MvPolynomial.map (Int.castRingHom (ZMod 2)) (TauCeti.newtonMvPolynomial ℤ 2 p.2)) ∧
      MvPolynomial.aeval (fun j : Fin 2 ↦ chernClass (tensorRoots x2 y2) (j.val + 1))
        (MvPolynomial.map (Int.castRingHom (ZMod 2)) (TauCeti.newtonMvPolynomial ℤ 2 2)) = 1 ∧
      (1 : ZMod 2) ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, by decide⟩⟩
  · simpa only [Nat.mul_one] using
      newtonEval_tensorRoots_eq (Fintype.card_fin 1) (Fintype.card_fin 1)
        (![2] : Fin 1 → ℤ) (![3] : Fin 1 → ℤ) 2
  · have hZ := newtonEval_eq_chernCharPow (by simp : Fintype.card (Fin 1 × Fin 1) = 1)
      (tensorRoots (![2] : Fin 1 → ℤ) (![3] : Fin 1 → ℤ)) 2
    rw [hZ]
    simp [chernCharPow_def, tensorRoots_def]
  · simpa only [Nat.one_mul] using
      newtonEval_tensorRoots_eq (Fintype.card_fin 1) (Fintype.card_fin 2)
        (![1] : Fin 1 → ZMod 2) (![1, 0] : Fin 2 → ZMod 2) 2
  · have h2 := newtonEval_eq_chernCharPow (by simp : Fintype.card (Fin 1 × Fin 2) = 2)
      (tensorRoots (![1] : Fin 1 → ZMod 2) (![1, 0] : Fin 2 → ZMod 2)) 2
    rw [h2]
    simp only [chernCharPow_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      tensorRoots_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    decide

/-- Sharpness witness for the factorial factor `(n - 1)!` in
`AlgebraicTopology.chernClass_eq_factorial_mul_chernChar_of_vanishing`: for roots `(1, -1)` over `ℚ`
with $c_1(x) = 0$, $c_2(x) = -1$ whereas $\mathrm{ch}_2(x) = 1$, matching $(-1)^1 (1)! = -1$. -/
theorem vanishing_tail_factorial_sharp_rat :
    let x : Fin 2 → ℚ := ![1, -1]
    chernClass x 1 = 0 ∧
      chernClass x 2 = (-1 : ℚ) ^ (2 - 1) * ((2 - 1).factorial : ℚ) * chernChar x 2 ∧
      chernClass x 2 ≠ chernChar x 2 := by
  have hc1 : chernClass (![1, -1] : Fin 2 → ℚ) 1 = 0 := by
    rw [chernClass_one, firstChernClass_def, Fin.sum_univ_two]
    norm_num
  refine ⟨hc1, AlgebraicTopology.chernClass_eq_factorial_mul_chernChar_of_vanishing (by decide) _
    (fun j hj1 hj2 ↦ by
      obtain rfl : j = 1 := by omega
      exact hc1), ?_⟩
  have h2 : chernClass (![1, -1] : Fin 2 → ℚ) 2 = -1 := by
    have hcard := chernClass_card (![1, -1] : Fin 2 → ℚ)
    simp only [Fintype.card_fin] at hcard
    rw [hcard, topChernClass_def, Fin.prod_univ_two]
    norm_num
  have hch2 : chernChar (![1, -1] : Fin 2 → ℚ) 2 = 1 := by
    simp only [chernChar_def, chernCharPow_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  rw [h2, hch2]
  norm_num

/-- Non-vacuity witness for the concentrated integral tensor-product binomial law: over `ZMod 4`,
the root family `x = ![2, 0, 0, 0] : Fin 4 → ZMod 4` satisfies $\mathrm{ch}_a^{\mathrm{pow}}(x) =
0$ for every $a \ne 1$, yet $\mathrm{ch}_{1 + 0}^{\mathrm{pow}}(x \otimes ![1]) = 2 \ne 0$. -/
theorem concentrated_tensor_nontrivial_witness :
    let x : Fin 4 → ZMod 4 := ![2, 0, 0, 0]
    let y : Fin 1 → ZMod 4 := ![1]
    (∀ a, a ≠ 1 → chernCharPow x a = 0) ∧
      chernCharPow (tensorRoots x y) (1 + 0) =
        ((1 + 0 : ℕ).choose 1 : ZMod 4) * chernCharPow x 1 * chernCharPow y 0 ∧
      chernCharPow (tensorRoots x y) (1 + 0) = 2 ∧
      (2 : ZMod 4) ≠ 0 := by
  have hx : ∀ a, a ≠ 1 → chernCharPow (![2, 0, 0, 0] : Fin 4 → ZMod 4) a = 0 := by
    intro a ha
    rcases a with _ | _ | a'
    · decide
    · exact (ha rfl).elim
    · simp only [chernCharPow_def, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_pow (by omega : a' + 2 ≠ 0), add_zero]
      rw [show (2 : ZMod 4) ^ (a' + 2) = (2 : ZMod 4) ^ 2 * (2 : ZMod 4) ^ a' by ring]
      have h4 : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [h4, zero_mul]
  refine ⟨hx, chernCharPow_tensorRoots_of_concentrated _ _ 1 0 hx, ?_, by decide⟩
  decide

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
