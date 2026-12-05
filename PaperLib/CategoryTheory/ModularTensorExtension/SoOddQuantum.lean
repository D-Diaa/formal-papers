/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddSerre
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Concrete Weight Modules and Intertwiners for $U_q(\\mathfrak{so}_{2r+1})$

This file defines finite-basis weight modules `SoOddQMod` and weight-preserving intertwiners
`SoOddQHom` for $U_q(\\mathfrak{so}_{2r+1})$ over an arbitrary commutative ring $R$ with a
unit $s \\in R^\\times$, together with base change, basis transport, tensor products, and the
universal $\\mathfrak{sl}_2$-string identity.
-/

@[expose] public section

namespace CategoryTheory

open scoped Kronecker

/-! ### 4. Finite-Basis $U_q(\mathfrak{so}_{2r+1})$ Weight Modules -/

/-- A concrete finite-basis weight module for $U_q(\mathfrak{so}_{2r+1})$ over a commutative ring
$R$ with parameter unit $s \in R^\times$ ($q = s^2$). Weights are stored as doubled weights
`wt : ι → Fin r → ℤ` of uniform parity across coordinates. -/
structure SoOddQMod (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Doubled weight of each basis vector. -/
  wt : ι → Fin r → ℤ
  /-- Adjacent doubled-weight coordinates have the same parity. -/
  wt_even : ∀ x (i : Fin r) (h : i.1 + 1 < r), Even (wt x i - wt x ⟨i.1 + 1, h⟩)
  /-- Matrix of the raising Chevalley generator $E_i$ (column = input, row = output). -/
  eOp : Fin r → Matrix ι ι R
  /-- Matrix of the lowering Chevalley generator $F_i$ (column = input, row = output). -/
  fOp : Fin r → Matrix ι ι R
  /-- $E_i$ shifts doubled weight by $+2\alpha_i$. -/
  eOp_wt : ∀ i y x, eOp i y x ≠ 0 → wt y = wt x + soOddSimpleRoot r i
  /-- $F_i$ shifts doubled weight by $-2\alpha_i$. -/
  fOp_wt : ∀ i y x, fOp i y x ≠ 0 → wt y + soOddSimpleRoot r i = wt x
  /-- Denominator-free Cartan commutator $[E_i, F_j] = \delta_{ij} [\langle \alpha_i^\vee,
  \mathrm{wt} \rangle]_{q_i}$. -/
  comm_eq : ∀ i j, eOp i * fOp j - fOp j * eOp i =
    if i = j then
      Matrix.diagonal (fun x ↦ qInt (soOddQi r s i) (soOddCoroot r i (wt x)))
    else 0
  /-- Distant quantum Serre relation for $E$. -/
  e_serre0 : ∀ i j : Fin r, 2 ≤ Int.natAbs ((i.1 : ℤ) - j.1) → eOp i * eOp j = eOp j * eOp i
  /-- Distant quantum Serre relation for $F$. -/
  f_serre0 : ∀ i j : Fin r, 2 ≤ Int.natAbs ((i.1 : ℤ) - j.1) → fOp i * fOp j = fOp j * fOp i
  /-- Adjacent long-root quantum Serre relation for $E$. -/
  e_serre1 : ∀ i j : Fin r, i.1 + 1 < r → Int.natAbs ((i.1 : ℤ) - j.1) = 1 →
    eOp i * eOp i * eOp j -
      (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) • (eOp i * eOp j * eOp i) +
      eOp j * eOp i * eOp i = 0
  /-- Adjacent long-root quantum Serre relation for $F$. -/
  f_serre1 : ∀ i j : Fin r, i.1 + 1 < r → Int.natAbs ((i.1 : ℤ) - j.1) = 1 →
    fOp i * fOp i * fOp j -
      (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) • (fOp i * fOp j * fOp i) +
      fOp j * fOp i * fOp i = 0
  /-- Adjacent short-to-long quantum Serre relation for $E$. -/
  e_serre2 : ∀ i j : Fin r, i.1 + 1 = r → j.1 + 1 = i.1 →
    eOp i * eOp i * eOp i * eOp j -
      (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) • (eOp i * eOp i * eOp j * eOp i) +
      (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) • (eOp i * eOp j * eOp i * eOp i) -
      eOp j * eOp i * eOp i * eOp i = 0
  /-- Adjacent short-to-long quantum Serre relation for $F$. -/
  f_serre2 : ∀ i j : Fin r, i.1 + 1 = r → j.1 + 1 = i.1 →
    fOp i * fOp i * fOp i * fOp j -
      (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) • (fOp i * fOp i * fOp j * fOp i) +
      (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) • (fOp i * fOp j * fOp i * fOp i) -
      fOp j * fOp i * fOp i * fOp i = 0

namespace SoOddQMod

section

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Diagonal Cartan operator $K_i = q^{\text{soOddKExp}(i, \mathrm{wt})}$. -/
def kOp (M : SoOddQMod r R s ι) (i : Fin r) : Matrix ι ι R :=
  Matrix.diagonal fun x ↦ (((s ^ 2) ^ soOddKExp r i (M.wt x) : Rˣ) : R)

/-- Inverse Cartan operator $K_i^{-1} = q^{-\text{soOddKExp}(i, \mathrm{wt})}$. -/
def kInvOp (M : SoOddQMod r R s ι) (i : Fin r) : Matrix ι ι R :=
  Matrix.diagonal fun x ↦ (((s ^ 2) ^ (-soOddKExp r i (M.wt x)) : Rˣ) : R)

/-- Pivotal Cartan operator $K_{2\rho} = q^{\langle 2\rho, \mathrm{wt} \rangle}$. -/
def kTwoRhoOp (M : SoOddQMod r R s ι) : Matrix ι ι R :=
  Matrix.diagonal fun x ↦ (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (M.wt x) : Rˣ) : R)

@[simp]
lemma kOp_mul_kInvOp (M : SoOddQMod r R s ι) (i : Fin r) : M.kOp i * M.kInvOp i = 1 := by
  unfold kOp kInvOp
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  rw [← Units.val_mul]; norm_cast; simp

@[simp]
lemma kInvOp_mul_kOp (M : SoOddQMod r R s ι) (i : Fin r) : M.kInvOp i * M.kOp i = 1 := by
  unfold kOp kInvOp
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  rw [← Units.val_mul]; norm_cast; simp

lemma kOp_mul_eOp (M : SoOddQMod r R s ι) (i j : Fin r) :
    M.kOp i * M.eOp j = (((s ^ 2) ^ soOddCartan r i j : Rˣ) : R) • (M.eOp j * M.kOp i) := by
  ext y x
  simp only [kOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : M.eOp j y x = 0
  · simp [h]
  · have hwt := M.eOp_wt j y x h
    rw [hwt, soOddKExp_add]
    change (((s ^ 2) ^ (soOddKExp r i (M.wt x) + soOddCartan r i j) : Rˣ) : R) * M.eOp j y x =
      (((s ^ 2) ^ soOddCartan r i j : Rˣ) : R) *
        (M.eOp j y x * (((s ^ 2) ^ soOddKExp r i (M.wt x) : Rˣ) : R))
    rw [zpow_add, Units.val_mul]; ring

lemma kOp_mul_fOp (M : SoOddQMod r R s ι) (i j : Fin r) :
    M.kOp i * M.fOp j = (((s ^ 2) ^ (-soOddCartan r i j) : Rˣ) : R) • (M.fOp j * M.kOp i) := by
  ext y x
  simp only [kOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : M.fOp j y x = 0
  · simp [h]
  · have hwt := M.fOp_wt j y x h
    have hke : soOddKExp r i (M.wt y) + soOddCartan r i j = soOddKExp r i (M.wt x) := by
      rw [soOddCartan_def, ← soOddKExp_add, hwt]
    have hke' : soOddKExp r i (M.wt y) = soOddKExp r i (M.wt x) + (-soOddCartan r i j) := by omega
    rw [hke', zpow_add, Units.val_mul]; ring

lemma kInvOp_mul_eOp (M : SoOddQMod r R s ι) (i j : Fin r) :
    M.kInvOp i * M.eOp j =
      (((s ^ 2) ^ (-soOddCartan r i j) : Rˣ) : R) • (M.eOp j * M.kInvOp i) := by
  ext y x
  simp only [kInvOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : M.eOp j y x = 0
  · simp [h]
  · have hwt := M.eOp_wt j y x h
    rw [hwt, soOddKExp_add, neg_add]
    change (((s ^ 2) ^ (-soOddKExp r i (M.wt x) + -soOddCartan r i j) : Rˣ) : R) * M.eOp j y x =
      (((s ^ 2) ^ (-soOddCartan r i j) : Rˣ) : R) *
        (M.eOp j y x * (((s ^ 2) ^ (-soOddKExp r i (M.wt x)) : Rˣ) : R))
    rw [zpow_add, Units.val_mul]; ring

lemma kInvOp_mul_fOp (M : SoOddQMod r R s ι) (i j : Fin r) :
    M.kInvOp i * M.fOp j = (((s ^ 2) ^ soOddCartan r i j : Rˣ) : R) • (M.fOp j * M.kInvOp i) := by
  ext y x
  simp only [kInvOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : M.fOp j y x = 0
  · simp [h]
  · have hwt := M.fOp_wt j y x h
    have hke : soOddKExp r i (M.wt y) + soOddCartan r i j = soOddKExp r i (M.wt x) := by
      rw [soOddCartan_def, ← soOddKExp_add, hwt]
    have hke' : -soOddKExp r i (M.wt y) = -soOddKExp r i (M.wt x) + soOddCartan r i j := by omega
    rw [hke', zpow_add, Units.val_mul]; ring

/-- Diagonal operator acting on basis vector $x$ by $[\langle \alpha_i^\vee, \mathrm{wt}(x)
\rangle + c]_{q_i}$. -/
def qCorootDiag (M : SoOddQMod r R s ι) (i : Fin r) (c : ℤ) : Matrix ι ι R :=
  Matrix.diagonal fun x ↦ qInt (soOddQi r s i) (soOddCoroot r i (M.wt x) + c)

lemma qCorootDiag_mul_fOp (M : SoOddQMod r R s ι) (i : Fin r) (c : ℤ) :
    M.qCorootDiag i c * M.fOp i = M.fOp i * M.qCorootDiag i (c - 2) := by
  ext y x
  simp only [qCorootDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : M.fOp i y x = 0
  · simp [h]
  · have hwt := M.fOp_wt i y x h
    have hcor : soOddCoroot r i (M.wt y) + 2 = soOddCoroot r i (M.wt x) := by
      have hadd := soOddCoroot_add_of_even r i (M.wt y) (soOddSimpleRoot r i)
        (M.wt_even y i) (soOddSimpleRoot_even r i)
      rw [hwt, soOddCoroot_self] at hadd
      exact hadd.symm
    have heq : soOddCoroot r i (M.wt y) + c = soOddCoroot r i (M.wt x) + (c - 2) := by omega
    rw [heq, mul_comm]

/-- Universal $\mathfrak{sl}_2$-string identity on any $U_q(B_r)$-module:
$E_i F_i^n = F_i^n E_i + [n]_{q_i} F_i^{n-1} [\langle \alpha_i^\vee, \mathrm{wt} \rangle -
(n - 1)]_{q_i}$. -/
theorem eOp_mul_fOp_pow (M : SoOddQMod r R s ι) (i : Fin r) :
    ∀ n : ℕ, M.eOp i * M.fOp i ^ n =
      M.fOp i ^ n * M.eOp i +
        qInt (soOddQi r s i) n • (M.fOp i ^ (n - 1) * M.qCorootDiag i (1 - (n : ℤ)))
  | 0 => by simp
  | n + 1 => by
    have ih := eOp_mul_fOp_pow M i n
    have hcomm : M.eOp i * M.fOp i = M.fOp i * M.eOp i + M.qCorootDiag i 0 := by
      have h := M.comm_eq i i
      simp only [↓reduceIte] at h
      have h0 : M.qCorootDiag i 0 =
          Matrix.diagonal (fun x ↦ qInt (soOddQi r s i) (soOddCoroot r i (M.wt x))) := by
        simp [qCorootDiag]
      rw [h0, add_comm]; exact eq_add_of_sub_eq h
    cases n with
    | zero =>
      simp only [Nat.reduceAdd, pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, qInt_one,
        one_smul, sub_self]
      exact hcomm
    | succ m =>
      have hpow : M.fOp i ^ (m + 2) = M.fOp i * M.fOp i ^ (m + 1) := pow_succ' _ _
      rw [hpow, ← Matrix.mul_assoc, hcomm, Matrix.add_mul, Matrix.mul_assoc, ih]
      simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, Nat.add_sub_cancel]
      have hmove : ∀ k : ℕ, M.qCorootDiag i 0 * M.fOp i ^ k =
          M.fOp i ^ k * M.qCorootDiag i (-(2 * (k : ℤ))) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, ← Matrix.mul_assoc, ihk, Matrix.mul_assoc, qCorootDiag_mul_fOp,
            ← Matrix.mul_assoc]
          congr 2; push_cast; ring
      rw [hmove (m + 1)]
      have hpow2 : M.fOp i * M.fOp i ^ m = M.fOp i ^ (m + 1) := (pow_succ' _ _).symm
      rw [← hpow, hpow2, add_assoc]
      congr 1
      rw [← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_smul]
      congr 1
      ext x y
      simp only [qCorootDiag, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        set u : Rˣ := soOddQi r s i
        set a : ℤ := soOddCoroot r i (M.wt x)
        have hdiff : ∀ (p q_z : ℤ),
            qInt u (p + 1) * qInt u q_z - qInt u p * qInt u (q_z + 1) =
              qInt u (q_z - p) := by
          intro p q_z
          have hp := qInt_add u p 1
          have hq := qInt_add u q_z 1
          have hqp := qInt_add u q_z (-p)
          rw [qInt_one] at hp hq
          rw [qInt_neg] at hqp
          rw [hp, hq]
          have hsub : q_z + (-p) = q_z - p := by omega
          rw [hsub] at hqp
          rw [hqp]
          simp only [zpow_one]
          ring
        have hd := hdiff ((m + 1 : ℕ) : ℤ) (a - ((m + 1 : ℕ) : ℤ))
        have hidx1 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by omega
        have hidx2 : a - ((m + 1 : ℕ) : ℤ) + 1 = a + (1 - ((m + 1 : ℕ) : ℤ)) := by omega
        have hidx3 : a - ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) =
            a + -(2 * ((m + 1 : ℕ) : ℤ)) := by omega
        have hidx4 : a - ((m + 1 : ℕ) : ℤ) = a + (1 - ((m + 2 : ℕ) : ℤ)) := by omega
        rw [hidx1, hidx2, hidx3, hidx4] at hd
        linear_combination -hd
      · simp [hxy]

private lemma matrix_map_smul {m n R' : Type*} [CommRing R']
    (φ : R →+* R') (c : R) (A : Matrix m n R) :
    (c • A).map φ = φ c • A.map φ := by
  ext i j; simp

/-- Base change of a $U_q(B_r)$-module along a ring homomorphism $\varphi : R \to R'$. -/
def baseChange {R' : Type*} [CommRing R'] (φ : R →+* R') (M : SoOddQMod r R s ι) :
    SoOddQMod r R' (Units.map φ.toMonoidHom s) ι where
  wt := M.wt
  wt_even := M.wt_even
  eOp i := (M.eOp i).map φ
  fOp i := (M.fOp i).map φ
  eOp_wt i y x h := M.eOp_wt i y x (fun h0 ↦ h (by simp [h0]))
  fOp_wt i y x h := M.fOp_wt i y x (fun h0 ↦ h (by simp [h0]))
  comm_eq i j := by
    ext y x
    have h := congrArg (fun A : Matrix ι ι R ↦ φ (A y x)) (M.comm_eq i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul] at h
    change (∑ k, φ (M.eOp i y k) * φ (M.fOp j k x)) -
        (∑ k, φ (M.fOp j y k) * φ (M.eOp i k x)) = _
    rw [h]
    split_ifs with hij
    · simp only [Matrix.diagonal_apply]
      split_ifs with hxy
      · rw [qInt_map, soOddQi_map]
      · exact map_zero φ
    · simp only [Matrix.zero_apply, map_zero]
  e_serre0 i j hij := by
    have h := congrArg (Matrix.map · φ) (M.e_serre0 i j hij)
    simpa [Matrix.map_mul] using h
  f_serre0 i j hij := by
    have h := congrArg (Matrix.map · φ) (M.f_serre0 i j hij)
    simpa [Matrix.map_mul] using h
  e_serre1 i j hi hij := by
    have h := congrArg (Matrix.map · φ) (M.e_serre1 i j hi hij)
    simpa [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, matrix_map_smul, map_add,
      map_pow] using h
  f_serre1 i j hi hij := by
    have h := congrArg (Matrix.map · φ) (M.f_serre1 i j hi hij)
    simpa [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, matrix_map_smul, map_add,
      map_pow] using h
  e_serre2 i j hi hij := by
    have h := congrArg (Matrix.map · φ) (M.e_serre2 i j hi hij)
    simpa [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, matrix_map_smul, map_add,
      map_pow] using h
  f_serre2 i j hi hij := by
    have h := congrArg (Matrix.map · φ) (M.f_serre2 i j hi hij)
    simpa [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, matrix_map_smul, map_add,
      map_pow] using h

end

/-- Trivial $1$-dimensional $U_q(B_r)$-module. -/
def trivial (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) : SoOddQMod r R s PUnit.{1} where
  wt _ := 0
  wt_even _ _ _ := ⟨0, by simp⟩
  eOp _ := 0
  fOp _ := 0
  eOp_wt _ _ _ h := (h rfl).elim
  fOp_wt _ _ _ h := (h rfl).elim
  comm_eq i j := by
    split_ifs <;> ext _ _ <;> simp
  e_serre0 _ _ _ := by simp
  f_serre0 _ _ _ := by simp
  e_serre1 _ _ _ _ := by simp
  f_serre1 _ _ _ _ := by simp
  e_serre2 _ _ _ _ := by simp
  f_serre2 _ _ _ _ := by simp

section

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}

private lemma submatrix_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι ι R) (e : κ ≃ ι) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  (Matrix.submatrix_mul_equiv A B e e e).symm

private lemma submatrix_add_at {ι κ : Type*} (A B : Matrix ι ι R) (e : κ ≃ ι) :
    (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl

private lemma submatrix_sub_at {ι κ : Type*} (A B : Matrix ι ι R) (e : κ ≃ ι) :
    (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := rfl

private lemma submatrix_smul_at {ι κ : Type*} (c : R) (A : Matrix ι ι R)
    (e : κ ≃ ι) : (c • A).submatrix e e = c • A.submatrix e e := rfl

private lemma submatrix_zero_at {ι κ : Type*} (e : κ ≃ ι) :
    (0 : Matrix ι ι R).submatrix e e = 0 := rfl

/-- Transport a $U_q(B_r)$-module along a basis equivalence `e : κ ≃ ι`. -/
def ofEquiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (e : κ ≃ ι) : SoOddQMod r R s κ where
  wt x := M.wt (e x)
  wt_even x i h := M.wt_even (e x) i h
  eOp i := (M.eOp i).submatrix e e
  fOp i := (M.fOp i).submatrix e e
  eOp_wt i y x h := M.eOp_wt i (e y) (e x) h
  fOp_wt i y x h := M.fOp_wt i (e y) (e x) h
  comm_eq i j := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.comm_eq i j)
    simp only [submatrix_sub_at, submatrix_mul_self] at h
    rw [h]
    split_ifs with hij
    · ext y x; simp [Matrix.diagonal_apply]
    · ext y x; simp
  e_serre0 i j hij := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.e_serre0 i j hij)
    simp only [submatrix_mul_self] at h; exact h
  f_serre0 i j hij := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.f_serre0 i j hij)
    simp only [submatrix_mul_self] at h; exact h
  e_serre1 i j hi hij := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.e_serre1 i j hi hij)
    simp only [submatrix_add_at, submatrix_sub_at, submatrix_smul_at, submatrix_mul_self,
      submatrix_zero_at] at h
    exact h
  f_serre1 i j hi hij := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.f_serre1 i j hi hij)
    simp only [submatrix_add_at, submatrix_sub_at, submatrix_smul_at, submatrix_mul_self,
      submatrix_zero_at] at h
    exact h
  e_serre2 i j hi hij := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.e_serre2 i j hi hij)
    simp only [submatrix_add_at, submatrix_sub_at, submatrix_smul_at, submatrix_mul_self,
      submatrix_zero_at] at h
    exact h
  f_serre2 i j hi hij := by
    have h := congrArg (fun A ↦ A.submatrix e e) (M.f_serre2 i j hi hij)
    simp only [submatrix_add_at, submatrix_sub_at, submatrix_smul_at, submatrix_mul_self,
      submatrix_zero_at] at h
    exact h

private lemma sub_kronecker {l m n p : Type*}
    (A B : Matrix l m R) (C : Matrix n p R) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

private lemma kronecker_sub {l m n p : Type*}
    (A : Matrix l m R) (B C : Matrix n p R) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

/-- Tensor product of two $U_q(B_r)$-modules via the coproduct
$\Delta(E_i) = E_i \otimes K_i + 1 \otimes E_i$ and
$\Delta(F_i) = F_i \otimes 1 + K_i^{-1} \otimes F_i$. -/
def tensor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) : SoOddQMod r R s (ι × κ) where
  wt p := M.wt p.1 + N.wt p.2
  wt_even p i h := by
    obtain ⟨a, ha⟩ := M.wt_even p.1 i h
    obtain ⟨b, hb⟩ := N.wt_even p.2 i h
    exact ⟨a + b, by simp only [Pi.add_apply]; omega⟩
  eOp i := M.eOp i ⊗ₖ N.kOp i + (1 : Matrix ι ι R) ⊗ₖ N.eOp i
  fOp i := M.fOp i ⊗ₖ (1 : Matrix κ κ R) + M.kInvOp i ⊗ₖ N.fOp i
  eOp_wt i y x h := by
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, kOp,
      Matrix.diagonal_apply] at h
    by_cases h1 : y.2 = x.2
    · by_cases h2 : y.1 = x.1
      · have hne : M.eOp i y.1 x.1 * (((s ^ 2) ^ soOddKExp r i (N.wt x.2) : Rˣ) : R) +
            N.eOp i y.2 x.2 ≠ 0 := by simpa [h1, h2] using h
        have hm0 : M.eOp i y.1 x.1 = 0 := by
          by_contra hm
          have hw := M.eOp_wt i y.1 x.1 hm
          rw [h2] at hw
          have : soOddSimpleRoot r i = 0 := by
            have := congrArg (· - M.wt x.1) hw; simpa using this.symm
          exact soOddSimpleRoot_self_ne_zero r i (by rw [this]; rfl)
        rw [hm0, zero_mul, zero_add] at hne
        have hn := N.eOp_wt i y.2 x.2 hne
        rw [h2, hn, add_assoc]
      · simp only [h1, ↓reduceIte, h2, zero_mul, add_zero] at h
        have hm := M.eOp_wt i y.1 x.1 (left_ne_zero_of_mul h)
        rw [hm, h1]; abel
    · simp only [h1, ↓reduceIte, mul_zero, zero_add] at h
      by_cases h2 : y.1 = x.1
      · simp only [h2, ↓reduceIte, one_mul] at h
        have hn := N.eOp_wt i y.2 x.2 h
        rw [h2, hn, add_assoc]
      · simp [h2] at h
  fOp_wt i y x h := by
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, kInvOp,
      Matrix.diagonal_apply] at h
    by_cases h1 : y.2 = x.2
    · by_cases h2 : y.1 = x.1
      · have hne : M.fOp i y.1 x.1 +
            (((s ^ 2) ^ (-soOddKExp r i (M.wt x.1)) : Rˣ) : R) * N.fOp i y.2 x.2 ≠ 0 := by
          simpa [h1, h2] using h
        have hm0 : M.fOp i y.1 x.1 = 0 := by
          by_contra hm
          have hw := M.fOp_wt i y.1 x.1 hm
          rw [h2] at hw
          have : soOddSimpleRoot r i = 0 := by
            have := congrArg (· - M.wt x.1) hw; simpa using this
          exact soOddSimpleRoot_self_ne_zero r i (by rw [this]; rfl)
        rw [hm0, zero_add] at hne
        have hn := N.fOp_wt i y.2 x.2 (right_ne_zero_of_mul hne)
        rw [h2, add_assoc, hn]
      · simp only [h1, ↓reduceIte, mul_one, h2, zero_mul, add_zero] at h
        have hm := M.fOp_wt i y.1 x.1 h
        rw [h1, add_right_comm, hm]
    · simp only [h1, ↓reduceIte, mul_zero, zero_add] at h
      by_cases h2 : y.1 = x.1
      · simp only [h2, ↓reduceIte] at h
        have hn := N.fOp_wt i y.2 x.2 (right_ne_zero_of_mul h)
        rw [h2, add_assoc, hn]
      · simp [h2] at h
  comm_eq i j := by
    have hcross1 :
        (M.eOp i ⊗ₖ N.kOp i) * (M.kInvOp j ⊗ₖ N.fOp j) =
        (M.kInvOp j ⊗ₖ N.fOp j) * (M.eOp i ⊗ₖ N.kOp i) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have hM : M.kInvOp j * M.eOp i =
          (((s ^ 2) ^ (-soOddCartan r j i) : Rˣ) : R) • (M.eOp i * M.kInvOp j) :=
        M.kInvOp_mul_eOp j i
      have hN : N.kOp i * N.fOp j =
          (((s ^ 2) ^ (-soOddCartan r i j) : Rˣ) : R) • (N.fOp j * N.kOp i) :=
        N.kOp_mul_fOp i j
      have hsym : soOddCartan r i j = soOddCartan r j i := by
        by_cases he : i = j
        · rw [he]
        · by_cases ha : Int.natAbs ((i.1 : ℤ) - j.1) = 1
          · have ha' : Int.natAbs ((j.1 : ℤ) - i.1) = 1 := by omega
            rw [soOddCartan_adj r i j ha, soOddCartan_adj r j i ha']
          · have hf : 2 ≤ Int.natAbs ((i.1 : ℤ) - j.1) := by
              have : i.1 ≠ j.1 := fun h0 ↦ he (Fin.ext h0)
              omega
            have hf' : 2 ≤ Int.natAbs ((j.1 : ℤ) - i.1) := by omega
            rw [soOddCartan_far r i j hf, soOddCartan_far r j i hf']
      rw [hM, hN, hsym, Matrix.kronecker_smul, Matrix.smul_kronecker]
    have hcross2 :
        ((1 : Matrix ι ι R) ⊗ₖ N.eOp i) * (M.fOp j ⊗ₖ (1 : Matrix κ κ R)) =
        (M.fOp j ⊗ₖ (1 : Matrix κ κ R)) * ((1 : Matrix ι ι R) ⊗ₖ N.eOp i) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul,
        mul_one]
    have hcalc :
        (M.eOp i ⊗ₖ N.kOp i + (1 : Matrix ι ι R) ⊗ₖ N.eOp i) *
          (M.fOp j ⊗ₖ (1 : Matrix κ κ R) + M.kInvOp j ⊗ₖ N.fOp j) -
        (M.fOp j ⊗ₖ (1 : Matrix κ κ R) + M.kInvOp j ⊗ₖ N.fOp j) *
          (M.eOp i ⊗ₖ N.kOp i + (1 : Matrix ι ι R) ⊗ₖ N.eOp i) =
        (M.eOp i * M.fOp j - M.fOp j * M.eOp i) ⊗ₖ N.kOp i +
          M.kInvOp j ⊗ₖ (N.eOp i * N.fOp j - N.fOp j * N.eOp i) := by
      simp only [add_mul, mul_add, hcross1, hcross2, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        sub_kronecker, kronecker_sub]
      abel
    rw [hcalc, M.comm_eq i j, N.comm_eq i j]
    split_ifs with hij
    · subst hij
      ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      simp only [kOp, kInvOp, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      by_cases h1 : x₁ = y₁
      · by_cases h2 : x₂ = y₂
        · subst h1; subst h2
          simp only [↓reduceIte]
          rw [soOddCoroot_add_of_even r i (M.wt x₁) (N.wt x₂) (M.wt_even x₁ i) (N.wt_even x₂ i),
            qInt_add, soOddQi_zpow_coroot r s i (N.wt x₂) (N.wt_even x₂ i)]
          have hneg : soOddQi r s i ^ (-soOddCoroot r i (M.wt x₁)) =
              (s ^ 2) ^ (-soOddKExp r i (M.wt x₁)) := by
            rw [zpow_neg, zpow_neg, soOddQi_zpow_coroot r s i (M.wt x₁) (M.wt_even x₁ i)]
          rw [hneg]
        · have hne : (x₁, x₂) ≠ (y₁, y₂) := fun h ↦ h2 (Prod.mk.inj h).2
          simp [h2, hne]
      · have hne : (x₁, x₂) ≠ (y₁, y₂) := fun h ↦ h1 (Prod.mk.inj h).1
        simp [h1, hne]
    · simp
  e_serre0 i j hij := by
    apply qSerre0_add
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.e_serre0 i j hij]
      congr 1; rw [kOp, kOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext a; exact mul_comm _ _
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, N.e_serre0 i j hij]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp i j, soOddCartan_far r i j hij, zpow_zero, Units.val_one, one_smul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp j i, soOddCartan_far r j i (by omega), zpow_zero, Units.val_one, one_smul]
  f_serre0 i j hij := by
    rw [add_comm (M.fOp i ⊗ₖ 1), add_comm (M.fOp j ⊗ₖ 1)]
    apply qSerre0_add
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, N.f_serre0 i j hij]
      congr 1; rw [kInvOp, kInvOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext a; exact mul_comm _ _
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.f_serre0 i j hij]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp i j, soOddCartan_far r i j hij, zpow_zero, Units.val_one, one_smul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp j i, soOddCartan_far r j i (by omega), zpow_zero, Units.val_one, one_smul]
  e_serre1 i j hi hij := by
    apply qSerre1_add (s ^ 4)
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp i i, soOddCartan_self r i, Matrix.kronecker_smul]
      simp only [hi, ↓reduceIte]
      congr 2; rw [zpow_ofNat, ← pow_mul, ← pow_mul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp i j, soOddCartan_adj r i j hij, Matrix.kronecker_smul]
      congr 2; rw [zpow_neg, zpow_ofNat, ← pow_mul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp j i, soOddCartan_adj r j i (by omega), Matrix.kronecker_smul]
      congr 2; rw [zpow_neg, zpow_ofNat, ← pow_mul]
    · have hkcomm : N.kOp i * N.kOp j = N.kOp j * N.kOp i := by
        rw [kOp, kOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext a; exact mul_comm _ _
      have hk1 : N.kOp i * N.kOp j * N.kOp i = N.kOp i * N.kOp i * N.kOp j := by
        simp only [Matrix.mul_assoc]; rw [hkcomm]
      have hk2 : N.kOp j * N.kOp i * N.kOp i = N.kOp i * N.kOp i * N.kOp j := by
        rw [← hkcomm]; exact hk1
      simp only [← Matrix.mul_kronecker_mul, hk1, hk2, ← Matrix.smul_kronecker,
        ← sub_kronecker, ← Matrix.add_kronecker, ← inv_pow, M.e_serre1 i j hi hij,
        Matrix.zero_kronecker]
    · simp only [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.kronecker_smul,
        ← kronecker_sub, ← Matrix.kronecker_add, ← inv_pow, N.e_serre1 i j hi hij,
        Matrix.kronecker_zero]
  f_serre1 i j hi hij := by
    rw [add_comm (M.fOp i ⊗ₖ 1), add_comm (M.fOp j ⊗ₖ 1)]
    apply qSerre1_add (s ^ 4)
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp i i, soOddCartan_self r i, Matrix.smul_kronecker]
      simp only [hi, ↓reduceIte]
      congr 2; rw [zpow_ofNat, ← pow_mul, ← pow_mul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp i j, soOddCartan_adj r i j hij, Matrix.smul_kronecker]
      congr 2; rw [zpow_neg, zpow_ofNat, ← pow_mul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp j i, soOddCartan_adj r j i (by omega), Matrix.smul_kronecker]
      congr 2; rw [zpow_neg, zpow_ofNat, ← pow_mul]
    · have hkcomm : M.kInvOp i * M.kInvOp j = M.kInvOp j * M.kInvOp i := by
        rw [kInvOp, kInvOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext a; exact mul_comm _ _
      have hk1 : M.kInvOp i * M.kInvOp j * M.kInvOp i = M.kInvOp i * M.kInvOp i * M.kInvOp j := by
        simp only [Matrix.mul_assoc]; rw [hkcomm]
      have hk2 : M.kInvOp j * M.kInvOp i * M.kInvOp i = M.kInvOp i * M.kInvOp i * M.kInvOp j := by
        rw [← hkcomm]; exact hk1
      simp only [← Matrix.mul_kronecker_mul, hk1, hk2, ← Matrix.kronecker_smul,
        ← kronecker_sub, ← Matrix.kronecker_add, ← inv_pow, N.f_serre1 i j hi hij,
        Matrix.kronecker_zero]
    · simp only [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.smul_kronecker,
        ← sub_kronecker, ← Matrix.add_kronecker, ← inv_pow, M.f_serre1 i j hi hij,
        Matrix.zero_kronecker]
  e_serre2 i j hi hij := by
    have hnot : ¬ (i.1 + 1 < r) := by omega
    have hadj : Int.natAbs ((i.1 : ℤ) - j.1) = 1 := by omega
    have hadj' : Int.natAbs ((j.1 : ℤ) - i.1) = 1 := by omega
    have hs4 : ((s ^ 2) ^ 2 : Rˣ) = s ^ 4 := by rw [← pow_mul]
    have hsi4 : ((s ^ 2)⁻¹ ^ 2 : Rˣ) = s⁻¹ ^ 4 := by rw [← inv_pow, ← pow_mul, inv_pow]
    rw [← hs4, ← hsi4]
    apply qSerre2_add (s ^ 2)
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp i i, soOddCartan_self r i, Matrix.kronecker_smul]
      simp only [hnot, ↓reduceIte]
      rfl
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp i j, soOddCartan_adj r i j hadj, Matrix.kronecker_smul]
      congr 2
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        N.kOp_mul_eOp j i, soOddCartan_adj r j i hadj', Matrix.kronecker_smul]
      congr 2
    · have hkcomm : N.kOp i * N.kOp j = N.kOp j * N.kOp i := by
        rw [kOp, kOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext a; exact mul_comm _ _
      have hk3 : N.kOp i * N.kOp i * N.kOp j * N.kOp i =
          N.kOp i * N.kOp i * N.kOp i * N.kOp j := by
        simp only [Matrix.mul_assoc]; rw [hkcomm]
      have hk2 : N.kOp i * N.kOp j * N.kOp i * N.kOp i =
          N.kOp i * N.kOp i * N.kOp i * N.kOp j := by
        calc N.kOp i * N.kOp j * N.kOp i * N.kOp i
            = N.kOp i * (N.kOp j * N.kOp i) * N.kOp i := by simp [Matrix.mul_assoc]
          _ = N.kOp i * (N.kOp i * N.kOp j) * N.kOp i := by rw [← hkcomm]
          _ = N.kOp i * N.kOp i * (N.kOp j * N.kOp i) := by simp [Matrix.mul_assoc]
          _ = N.kOp i * N.kOp i * N.kOp i * N.kOp j := by rw [← hkcomm, ← Matrix.mul_assoc]
      have hk1 : N.kOp j * N.kOp i * N.kOp i * N.kOp i =
          N.kOp i * N.kOp i * N.kOp i * N.kOp j := by
        rw [← hkcomm]; exact hk2
      simp only [← Matrix.mul_kronecker_mul, hk3, hk2, hk1, ← Matrix.smul_kronecker,
        ← sub_kronecker, ← Matrix.add_kronecker, hs4, hsi4, M.e_serre2 i j hi hij,
        Matrix.zero_kronecker]
    · simp only [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.kronecker_smul, ← kronecker_sub,
        ← Matrix.kronecker_add, hs4, hsi4, N.e_serre2 i j hi hij, Matrix.kronecker_zero]
  f_serre2 i j hi hij := by
    have hnot : ¬ (i.1 + 1 < r) := by omega
    have hadj : Int.natAbs ((i.1 : ℤ) - j.1) = 1 := by omega
    have hadj' : Int.natAbs ((j.1 : ℤ) - i.1) = 1 := by omega
    have hs4 : ((s ^ 2) ^ 2 : Rˣ) = s ^ 4 := by rw [← pow_mul]
    have hsi4 : ((s ^ 2)⁻¹ ^ 2 : Rˣ) = s⁻¹ ^ 4 := by rw [← inv_pow, ← pow_mul, inv_pow]
    rw [add_comm (M.fOp i ⊗ₖ 1), add_comm (M.fOp j ⊗ₖ 1), ← hs4, ← hsi4]
    apply qSerre2_add (s ^ 2)
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp i i, soOddCartan_self r i, Matrix.smul_kronecker]
      simp only [hnot, ↓reduceIte]
      rfl
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp i j, soOddCartan_adj r i j hadj, Matrix.smul_kronecker]
      congr 2
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        M.kInvOp_mul_fOp j i, soOddCartan_adj r j i hadj', Matrix.smul_kronecker]
      congr 2
    · have hkcomm : M.kInvOp i * M.kInvOp j = M.kInvOp j * M.kInvOp i := by
        rw [kInvOp, kInvOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext a; exact mul_comm _ _
      have hk3 : M.kInvOp i * M.kInvOp i * M.kInvOp j * M.kInvOp i =
          M.kInvOp i * M.kInvOp i * M.kInvOp i * M.kInvOp j := by
        simp only [Matrix.mul_assoc]; rw [hkcomm]
      have hk2 : M.kInvOp i * M.kInvOp j * M.kInvOp i * M.kInvOp i =
          M.kInvOp i * M.kInvOp i * M.kInvOp i * M.kInvOp j := by
        calc M.kInvOp i * M.kInvOp j * M.kInvOp i * M.kInvOp i
            = M.kInvOp i * (M.kInvOp j * M.kInvOp i) * M.kInvOp i := by simp [Matrix.mul_assoc]
          _ = M.kInvOp i * (M.kInvOp i * M.kInvOp j) * M.kInvOp i := by rw [← hkcomm]
          _ = M.kInvOp i * M.kInvOp i * (M.kInvOp j * M.kInvOp i) := by simp [Matrix.mul_assoc]
          _ = M.kInvOp i * M.kInvOp i * M.kInvOp i * M.kInvOp j := by
              rw [← hkcomm, ← Matrix.mul_assoc]
      have hk1 : M.kInvOp j * M.kInvOp i * M.kInvOp i * M.kInvOp i =
          M.kInvOp i * M.kInvOp i * M.kInvOp i * M.kInvOp j := by
        rw [← hkcomm]; exact hk2
      simp only [← Matrix.mul_kronecker_mul, hk3, hk2, hk1, ← Matrix.kronecker_smul,
        ← kronecker_sub, ← Matrix.kronecker_add, hs4, hsi4, N.f_serre2 i j hi hij,
        Matrix.kronecker_zero]
    · simp only [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.smul_kronecker, ← sub_kronecker,
        ← Matrix.add_kronecker, hs4, hsi4, M.f_serre2 i j hi hij, Matrix.zero_kronecker]

@[simp]
lemma kOp_tensor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r) :
    (M.tensor N).kOp i = M.kOp i ⊗ₖ N.kOp i := by
  rw [kOp, kOp, kOp, Matrix.diagonal_kronecker_diagonal]
  congr 1; ext ⟨a₁, a₂⟩
  simp [tensor, soOddKExp_add, zpow_add]

@[simp]
lemma kInvOp_tensor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r) :
    (M.tensor N).kInvOp i = M.kInvOp i ⊗ₖ N.kInvOp i := by
  rw [kInvOp, kInvOp, kInvOp, Matrix.diagonal_kronecker_diagonal]
  congr 1; ext ⟨a₁, a₂⟩
  simp [tensor, soOddKExp_add, zpow_add, mul_comm]

@[simp]
lemma kTwoRhoOp_tensor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (M.tensor N).kTwoRhoOp = M.kTwoRhoOp ⊗ₖ N.kTwoRhoOp := by
  rw [kTwoRhoOp, kTwoRhoOp, kTwoRhoOp, Matrix.diagonal_kronecker_diagonal]
  congr 1; ext ⟨a₁, a₂⟩
  simp [tensor, soOddWeightDot_add_right, zpow_add]

end

end SoOddQMod

/-! ### 5. Weight-Preserving Intertwiners -/

/-- A weight-preserving $U_q(\mathfrak{so}_{2r+1})$-intertwiner from `M` to `N`, stored as a
matrix `toMatrix : Matrix κ ι R` (columns indexed by `ι`, rows by `κ`). -/
@[ext]
structure SoOddQHom {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) where
  /-- Underlying matrix of the linear map $M \to N$. -/
  toMatrix : Matrix κ ι R
  /-- Preserves doubled weights. -/
  wt_eq : ∀ y x, toMatrix y x ≠ 0 → N.wt y = M.wt x
  /-- Commutes with all raising generators $E_i$. -/
  comm_e : ∀ i, toMatrix * M.eOp i = N.eOp i * toMatrix
  /-- Commutes with all lowering generators $F_i$. -/
  comm_f : ∀ i, toMatrix * M.fOp i = N.fOp i * toMatrix

namespace SoOddQHom

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
variable {ι κ μ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

lemma comm_k {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) (i : Fin r) :
    f.toMatrix * M.kOp i = N.kOp i * f.toMatrix := by
  ext y x
  simp only [SoOddQMod.kOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : f.toMatrix y x = 0
  · simp [h]
  · rw [f.wt_eq y x h, mul_comm]

lemma comm_kInv {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) (i : Fin r) :
    f.toMatrix * M.kInvOp i = N.kInvOp i * f.toMatrix := by
  ext y x
  simp only [SoOddQMod.kInvOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : f.toMatrix y x = 0
  · simp [h]
  · rw [f.wt_eq y x h, mul_comm]

lemma comm_kTwoRho {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) :
    f.toMatrix * M.kTwoRhoOp = N.kTwoRhoOp * f.toMatrix := by
  ext y x
  simp only [SoOddQMod.kTwoRhoOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : f.toMatrix y x = 0
  · simp [h]
  · rw [f.wt_eq y x h, mul_comm]

/-- Identity intertwiner. -/
def id (M : SoOddQMod r R s ι) : SoOddQHom M M where
  toMatrix := 1
  wt_eq y x h := by
    by_cases he : y = x
    · rw [he]
    · simp [he] at h
  comm_e i := by simp
  comm_f i := by simp

/-- Composition of intertwiners (`f` followed by `g`, matrix product `g * f`). -/
def comp {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ} {N : SoOddQMod r R s μ}
    (g : SoOddQHom M N) (f : SoOddQHom L M) : SoOddQHom L N where
  toMatrix := g.toMatrix * f.toMatrix
  wt_eq z x h := by
    rw [Matrix.mul_apply] at h
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (g.wt_eq z y (left_ne_zero_of_mul hy)).trans (f.wt_eq y x (right_ne_zero_of_mul hy))
  comm_e i := by rw [Matrix.mul_assoc, f.comm_e i, ← Matrix.mul_assoc, g.comm_e i, Matrix.mul_assoc]
  comm_f i := by rw [Matrix.mul_assoc, f.comm_f i, ← Matrix.mul_assoc, g.comm_f i, Matrix.mul_assoc]

/-- Zero intertwiner. -/
def zero (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) : SoOddQHom M N where
  toMatrix := 0
  wt_eq _ _ h := (h rfl).elim
  comm_e _ := by simp
  comm_f _ := by simp

/-- Sum of intertwiners. -/
def add {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f g : SoOddQHom M N) :
    SoOddQHom M N where
  toMatrix := f.toMatrix + g.toMatrix
  wt_eq y x h := by
    by_cases hf : f.toMatrix y x = 0
    · apply g.wt_eq y x; simpa [hf] using h
    · exact f.wt_eq y x hf
  comm_e i := by rw [Matrix.add_mul, Matrix.mul_add, f.comm_e i, g.comm_e i]
  comm_f i := by rw [Matrix.add_mul, Matrix.mul_add, f.comm_f i, g.comm_f i]

/-- Negation of an intertwiner. -/
def neg {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) :
    SoOddQHom M N where
  toMatrix := -f.toMatrix
  wt_eq y x h := f.wt_eq y x (neg_ne_zero.mp h)
  comm_e i := by rw [Matrix.neg_mul, Matrix.mul_neg, f.comm_e i]
  comm_f i := by rw [Matrix.neg_mul, Matrix.mul_neg, f.comm_f i]

/-- Scalar multiple of an intertwiner. -/
def smul {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (c : R) (f : SoOddQHom M N) :
    SoOddQHom M N where
  toMatrix := c • f.toMatrix
  wt_eq y x h := f.wt_eq y x (right_ne_zero_of_mul h)
  comm_e i := by rw [Matrix.smul_mul, Matrix.mul_smul, f.comm_e i]
  comm_f i := by rw [Matrix.smul_mul, Matrix.mul_smul, f.comm_f i]

/-- Tensor product of intertwiners. -/
def tensorHom {M₁ : SoOddQMod r R s ι} {M₂ : SoOddQMod r R s κ}
    {N₁ : SoOddQMod r R s μ} {N₂ : SoOddQMod r R s ν}
    (f : SoOddQHom M₁ N₁) (g : SoOddQHom M₂ N₂) :
    SoOddQHom (M₁.tensor M₂) (N₁.tensor N₂) where
  toMatrix := f.toMatrix ⊗ₖ g.toMatrix
  wt_eq y x h := by
    change f.toMatrix y.1 x.1 * g.toMatrix y.2 x.2 ≠ 0 at h
    change N₁.wt y.1 + N₂.wt y.2 = M₁.wt x.1 + M₂.wt x.2
    rw [f.wt_eq y.1 x.1 (left_ne_zero_of_mul h), g.wt_eq y.2 x.2 (right_ne_zero_of_mul h)]
  comm_e i := by
    change (f.toMatrix ⊗ₖ g.toMatrix) *
        (M₁.eOp i ⊗ₖ M₂.kOp i + (1 : Matrix ι ι R) ⊗ₖ M₂.eOp i) =
      (N₁.eOp i ⊗ₖ N₂.kOp i + (1 : Matrix μ μ R) ⊗ₖ N₂.eOp i) *
        (f.toMatrix ⊗ₖ g.toMatrix)
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      f.comm_e i, g.comm_k i, g.comm_e i, Matrix.mul_one, Matrix.one_mul]
  comm_f i := by
    change (f.toMatrix ⊗ₖ g.toMatrix) *
        (M₁.fOp i ⊗ₖ (1 : Matrix κ κ R) + M₁.kInvOp i ⊗ₖ M₂.fOp i) =
      (N₁.fOp i ⊗ₖ (1 : Matrix ν ν R) + N₁.kInvOp i ⊗ₖ N₂.fOp i) *
        (f.toMatrix ⊗ₖ g.toMatrix)
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      f.comm_f i, f.comm_kInv i, g.comm_f i, Matrix.mul_one, Matrix.one_mul]

/-- Base change of an intertwiner along a ring homomorphism `φ : R →+* R'`. -/
def baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) : SoOddQHom (M.baseChange φ) (N.baseChange φ) where
  toMatrix := f.toMatrix.map φ
  wt_eq y x h := by
    change φ (f.toMatrix y x) ≠ 0 at h
    exact f.wt_eq y x (fun h0 ↦ h (by rw [h0, map_zero]))
  comm_e i := by
    ext y x
    change ∑ k : ι, φ (f.toMatrix y k) * φ (M.eOp i k x) =
      ∑ k : κ, φ (N.eOp i y k) * φ (f.toMatrix k x)
    simp only [← map_mul, ← map_sum]
    exact congrArg (fun A : Matrix κ ι R ↦ φ (A y x)) (f.comm_e i)
  comm_f i := by
    ext y x
    change ∑ k : ι, φ (f.toMatrix y k) * φ (M.fOp i k x) =
      ∑ k : κ, φ (N.fOp i y k) * φ (f.toMatrix k x)
    simp only [← map_mul, ← map_sum]
    exact congrArg (fun A : Matrix κ ι R ↦ φ (A y x)) (f.comm_f i)

/-- Permutation intertwiner from a weight-preserving basis bijection `e : ι ≃ κ` intertwining
$E_i$ and $F_i$. -/
def ofEquiv {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (e : ι ≃ κ)
    (hwt : ∀ x, N.wt (e x) = M.wt x)
    (he : ∀ i y x, N.eOp i (e y) (e x) = M.eOp i y x)
    (hf : ∀ i y x, N.fOp i (e y) (e x) = M.fOp i y x) : SoOddQHom M N where
  toMatrix := Matrix.of fun y x ↦ if y = e x then 1 else 0
  wt_eq y x h := by
    simp only [Matrix.of_apply] at h
    split_ifs at h with heq
    · rw [heq, hwt]
    · exact (h rfl).elim
  comm_e i := by
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (e.symm y)]
    · rw [Finset.sum_eq_single (e x)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        have h1 := he i (e.symm y) x
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      · intro z _ hz; simp only [hz, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      have hne : y ≠ e z := fun h0 ↦ hz (e.symm_apply_eq.mpr h0).symm
      simp only [hne, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  comm_f i := by
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (e.symm y)]
    · rw [Finset.sum_eq_single (e x)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        have h1 := hf i (e.symm y) x
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      · intro z _ hz; simp only [hz, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      have hne : y ≠ e z := fun h0 ↦ hz (e.symm_apply_eq.mpr h0).symm
      simp only [hne, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] lemma id_toMatrix (M : SoOddQMod r R s ι) : (id M).toMatrix = 1 := rfl

@[simp] lemma comp_toMatrix {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (g : SoOddQHom M N) (f : SoOddQHom L M) :
    (comp g f).toMatrix = g.toMatrix * f.toMatrix := rfl

@[simp] lemma zero_toMatrix (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (zero M N).toMatrix = 0 := rfl

@[simp] lemma add_toMatrix {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f g : SoOddQHom M N) : (add f g).toMatrix = f.toMatrix + g.toMatrix := rfl

@[simp] lemma neg_toMatrix {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) :
    (neg f).toMatrix = -f.toMatrix := rfl

@[simp] lemma smul_toMatrix {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (c : R) (f : SoOddQHom M N) : (smul c f).toMatrix = c • f.toMatrix := rfl

@[simp] lemma tensorHom_toMatrix {M₁ : SoOddQMod r R s ι} {M₂ : SoOddQMod r R s κ}
    {N₁ : SoOddQMod r R s μ} {N₂ : SoOddQMod r R s ν}
    (f : SoOddQHom M₁ N₁) (g : SoOddQHom M₂ N₂) :
    (tensorHom f g).toMatrix = f.toMatrix ⊗ₖ g.toMatrix := rfl

@[simp] lemma baseChange_toMatrix {R' : Type*} [CommRing R'] (φ : R →+* R')
    {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) :
    (baseChange φ f).toMatrix = f.toMatrix.map φ := rfl

@[simp] lemma ofEquiv_toMatrix {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (e : ι ≃ κ)
    (hwt : ∀ x, N.wt (e x) = M.wt x)
    (he : ∀ i y x, N.eOp i (e y) (e x) = M.eOp i y x)
    (hf : ∀ i y x, N.fOp i (e y) (e x) = M.fOp i y x) (y : κ) (x : ι) :
    (ofEquiv e hwt he hf).toMatrix y x = if y = e x then 1 else 0 := rfl

end SoOddQHom

section QuantumAPI

@[simp] lemma SoOddQMod.trivial_wt (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (u : PUnit.{1}) :
    (SoOddQMod.trivial r R s).wt u = 0 := rfl

@[simp] lemma SoOddQMod.trivial_eOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.trivial r R s).eOp i = 0 := rfl

@[simp] lemma SoOddQMod.trivial_fOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.trivial r R s).fOp i = 0 := rfl

@[simp] lemma SoOddQMod.trivial_kOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.trivial r R s).kOp i = 1 := by
  ext y x; rw [SoOddQMod.kOp, Matrix.diagonal_apply, Matrix.one_apply]; simp

@[simp] lemma SoOddQMod.trivial_kInvOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.trivial r R s).kInvOp i = 1 := by
  ext y x; rw [SoOddQMod.kInvOp, Matrix.diagonal_apply, Matrix.one_apply]; simp

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma SoOddQMod.kOp_apply (M : SoOddQMod r R s ι) (i : Fin r) (y x : ι) :
    M.kOp i y x = if y = x then (((s ^ 2) ^ soOddKExp r i (M.wt y) : Rˣ) : R) else 0 :=
  Matrix.diagonal_apply _ y x

lemma SoOddQMod.kInvOp_apply (M : SoOddQMod r R s ι) (i : Fin r) (y x : ι) :
    M.kInvOp i y x = if y = x then (((s ^ 2) ^ (-soOddKExp r i (M.wt y)) : Rˣ) : R) else 0 :=
  Matrix.diagonal_apply _ y x

lemma SoOddQMod.kTwoRhoOp_apply (M : SoOddQMod r R s ι) (y x : ι) :
    M.kTwoRhoOp y x =
      if y = x then (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (M.wt y) : Rˣ) : R) else 0 :=
  Matrix.diagonal_apply _ y x

@[simp] lemma SoOddQMod.ofEquiv_wt (M : SoOddQMod r R s ι) (e : κ ≃ ι) (x : κ) :
    (M.ofEquiv e).wt x = M.wt (e x) := rfl

@[simp] lemma SoOddQMod.ofEquiv_eOp (M : SoOddQMod r R s ι) (e : κ ≃ ι) (i : Fin r) :
    (M.ofEquiv e).eOp i = (M.eOp i).submatrix e e := rfl

@[simp] lemma SoOddQMod.ofEquiv_fOp (M : SoOddQMod r R s ι) (e : κ ≃ ι) (i : Fin r) :
    (M.ofEquiv e).fOp i = (M.fOp i).submatrix e e := rfl

@[simp] lemma SoOddQMod.tensor_wt (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (p : ι × κ) :
    (M.tensor N).wt p = M.wt p.1 + N.wt p.2 := rfl

@[simp] lemma SoOddQMod.tensor_eOp (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r) :
    (M.tensor N).eOp i = M.eOp i ⊗ₖ N.kOp i + (1 : Matrix ι ι R) ⊗ₖ N.eOp i := rfl

@[simp] lemma SoOddQMod.tensor_fOp (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r) :
    (M.tensor N).fOp i = M.fOp i ⊗ₖ (1 : Matrix κ κ R) + M.kInvOp i ⊗ₖ N.fOp i := rfl

lemma SoOddQMod.tensor_eOp_apply (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r)
    (y x : ι × κ) :
    (M.tensor N).eOp i y x =
      M.eOp i y.1 x.1 * N.kOp i y.2 x.2 + (if y.1 = x.1 then 1 else 0) * N.eOp i y.2 x.2 := by
  rw [SoOddQMod.tensor_eOp]
  simp [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma SoOddQMod.tensor_fOp_apply (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r)
    (y x : ι × κ) :
    (M.tensor N).fOp i y x =
      M.fOp i y.1 x.1 * (if y.2 = x.2 then 1 else 0) + M.kInvOp i y.1 x.1 * N.fOp i y.2 x.2 := by
  rw [SoOddQMod.tensor_fOp]
  simp [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma SoOddQMod.tensor_kOp_apply (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r)
    (y x : ι × κ) :
    (M.tensor N).kOp i y x = M.kOp i y.1 x.1 * N.kOp i y.2 x.2 := by
  rw [SoOddQMod.kOp_tensor]; rfl

lemma SoOddQMod.tensor_kInvOp_apply (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) (i : Fin r)
    (y x : ι × κ) :
    (M.tensor N).kInvOp i y x = M.kInvOp i y.1 x.1 * N.kInvOp i y.2 x.2 := by
  rw [SoOddQMod.kInvOp_tensor]; rfl

end QuantumAPI

end CategoryTheory
