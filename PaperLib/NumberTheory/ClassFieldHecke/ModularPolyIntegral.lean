module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant

/-!
# Primitive Determinant-$m$ Matrices, Fractional $q$-Expansions, and CM Integrality of $j$

Foundations (under standard Lean axioms) for modular polynomials and algebraic integrality of CM
values:
1. `PrimMat m`: the finite set of primitive upper-triangular $2 \times 2$ integer matrices
   $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ of determinant $m > 0$,
   left-$\mathrm{SL}_2(\mathbb{Z})$ Hermite normal form (`existsUnique_SL2Z_mul_primMat`), and
   the induced right action bijection `primMatRightEquiv hm σ : PrimMat m ≃ PrimMat m`.
2. `HasFracQExpansion S N f`: globally convergent fractional $q^{1/N}$-Laurent expansions with
   coefficients in a subalgebra `S : Subalgebra ℤ ℂ`, closed under ring operations, finite
   products, level refinement, and $1$-periodic descent (`HasFracQExpansion.of_periodic_one`),
   together with the $j$-polynomial theorem (`exists_poly_of_hasFracQExpansion_one`) and the
   general root-integrality criterion (`isIntegral_of_eval_poly_eq_zero`).
3. `isIntegral_j_of_fixed_primMat`: if a primitive $2 \times 2$ integer matrix of non-square
   determinant $m > 0$ fixes $\tau \in \mathbb{H}$, then `IsIntegral ℤ (ModularForm.j τ)`.
-/

public section

open Filter Finset Polynomial Topology UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Positive-Determinant Integer Matrices and `PrimMat m` -/

section PrimMat

/-- Coercion of a $2 \times 2$ integer matrix with positive determinant into `GL (Fin 2) ℝ`. -/
noncomputable def toGLIntMatrix {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.castRingHom ℝ)) (by
    have h : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) := by
      simp [Matrix.det_fin_two]
    rw [h]; exact_mod_cast hpos.ne')

@[simp] theorem val_toGLIntMatrix {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) :
    ((toGLIntMatrix hpos : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      M.map (Int.castRingHom ℝ) := by
  rfl

theorem det_toGLIntMatrix {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) :
    ((toGLIntMatrix hpos).det : ℝ) = (M.det : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_toGLIntMatrix]
  simp [Matrix.det_fin_two]

theorem det_toGLIntMatrix_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) :
    0 < ((toGLIntMatrix hpos).det : ℝ) := by
  rw [det_toGLIntMatrix]; exact_mod_cast hpos

theorem toGLIntMatrix_apply {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) (i j : Fin 2) :
    ((toGLIntMatrix hpos : GL (Fin 2) ℝ) i j) = (M i j : ℝ) := by
  rfl

theorem denom_toGLIntMatrix {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) (τ : ℍ) :
    UpperHalfPlane.denom (toGLIntMatrix hpos) τ = (M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, toGLIntMatrix_apply]

theorem coe_toGLIntMatrix_smul {M : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < M.det) (τ : ℍ) :
    ((toGLIntMatrix hpos • τ : ℍ) : ℂ) =
      ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_toGLIntMatrix_pos hpos)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLIntMatrix_apply]

theorem toGLIntMatrix_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : 0 < M₁.det) (h₂ : 0 < M₂.det) :
    toGLIntMatrix (M := M₁ * M₂) (by rw [Matrix.det_mul]; exact mul_pos h₁ h₂) =
      toGLIntMatrix h₁ * toGLIntMatrix h₂ := by
  rw [Units.ext_iff, Units.val_mul, val_toGLIntMatrix, val_toGLIntMatrix, val_toGLIntMatrix,
    Matrix.map_mul]

theorem toGLIntMatrix_SL (γ : SL(2, ℤ)) :
    toGLIntMatrix (M := (γ : Matrix (Fin 2) (Fin 2) ℤ)) (by rw [γ.2]; exact zero_lt_one) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  rw [Units.ext_iff, val_toGLIntMatrix, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rfl

theorem toGLIntMatrix_eq_of_eq {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} {h₁ : 0 < M₁.det}
    {h₂ : 0 < M₂.det} (h : M₁ = M₂) : toGLIntMatrix h₁ = toGLIntMatrix h₂ := by
  subst h; rfl

/-- Primitivity of a $2 \times 2$ integer matrix: no prime divides all four entries. -/
def MatrixIsPrim (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧ (p : ℤ) ∣ M 1 1)

theorem matrixIsPrim_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    MatrixIsPrim M ↔
      ∀ p : ℕ, p.Prime →
        ¬ ((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧ (p : ℤ) ∣ M 1 1) :=
  Iff.rfl

private lemma dvd_all_mul_left (A B : Matrix (Fin 2) (Fin 2) ℤ) {d : ℤ}
    (h : d ∣ B 0 0 ∧ d ∣ B 0 1 ∧ d ∣ B 1 0 ∧ d ∣ B 1 1) :
    d ∣ (A * B) 0 0 ∧ d ∣ (A * B) 0 1 ∧ d ∣ (A * B) 1 0 ∧ d ∣ (A * B) 1 1 := by
  rcases h with ⟨h00, h01, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · exact dvd_add (dvd_mul_of_dvd_right h00 _) (dvd_mul_of_dvd_right h10 _)
  · exact dvd_add (dvd_mul_of_dvd_right h01 _) (dvd_mul_of_dvd_right h11 _)
  · exact dvd_add (dvd_mul_of_dvd_right h00 _) (dvd_mul_of_dvd_right h10 _)
  · exact dvd_add (dvd_mul_of_dvd_right h01 _) (dvd_mul_of_dvd_right h11 _)

private lemma dvd_all_mul_right (A B : Matrix (Fin 2) (Fin 2) ℤ) {d : ℤ}
    (h : d ∣ A 0 0 ∧ d ∣ A 0 1 ∧ d ∣ A 1 0 ∧ d ∣ A 1 1) :
    d ∣ (A * B) 0 0 ∧ d ∣ (A * B) 0 1 ∧ d ∣ (A * B) 1 0 ∧ d ∣ (A * B) 1 1 := by
  rcases h with ⟨h00, h01, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · exact dvd_add (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
  · exact dvd_add (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
  · exact dvd_add (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_left h11 _)
  · exact dvd_add (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_left h11 _)

theorem matrixIsPrim_mul_SL_left (γ : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    MatrixIsPrim ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) ↔ MatrixIsPrim M := by
  constructor
  · intro h p hp hdiv; exact h p hp (dvd_all_mul_left (γ : Matrix (Fin 2) (Fin 2) ℤ) M hdiv)
  · intro h p hp hdiv
    have hinv := dvd_all_mul_left ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) _ hdiv
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at hinv
    exact h p hp hinv

theorem matrixIsPrim_mul_SL_right (M : Matrix (Fin 2) (Fin 2) ℤ) (σ : SL(2, ℤ)) :
    MatrixIsPrim (M * (σ : Matrix (Fin 2) (Fin 2) ℤ)) ↔ MatrixIsPrim M := by
  constructor
  · intro h p hp hdiv; exact h p hp (dvd_all_mul_right M (σ : Matrix (Fin 2) (Fin 2) ℤ) hdiv)
  · intro h p hp hdiv
    have hinv := dvd_all_mul_right _ ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) hdiv
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one] at hinv
    exact h p hp hinv

/-- Primitive upper-triangular $2 \times 2$ integer matrices
$\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ of determinant $m$. -/
@[ext] structure PrimMat (m : ℕ) where
  /-- Top-left entry $a > 0$. -/
  a : ℕ
  /-- Top-right entry $0 \le b < d$. -/
  b : ℕ
  /-- Bottom-right entry $d > 0$. -/
  d : ℕ
  /-- Determinant relation $a d = m$. -/
  mul_eq : a * d = m
  /-- Positivity of $a$. -/
  a_pos : 0 < a
  /-- Positivity of $d$. -/
  d_pos : 0 < d
  /-- Hermite normal form reduction $b < d$. -/
  b_lt : b < d
  /-- Primitivity $\gcd(a, b, d) = 1$. -/
  prim : Nat.gcd a (Nat.gcd b d) = 1

/-- The underlying $2 \times 2$ integer matrix $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ of
`T : PrimMat m`. -/
def PrimMat.toMatrix {m : ℕ} (T : PrimMat m) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(T.a : ℤ), (T.b : ℤ); 0, (T.d : ℤ)]

@[simp] theorem PrimMat.toMatrix_eq {m : ℕ} (T : PrimMat m) :
    T.toMatrix = !![(T.a : ℤ), (T.b : ℤ); 0, (T.d : ℤ)] := by
  rfl

theorem PrimMat.det_toMatrix {m : ℕ} (T : PrimMat m) : T.toMatrix.det = (m : ℤ) := by
  rw [PrimMat.toMatrix_eq, Matrix.det_fin_two_of]
  have hm : (T.a : ℤ) * (T.d : ℤ) = (m : ℤ) := by exact_mod_cast T.mul_eq
  linarith

theorem PrimMat.det_toMatrix_pos {m : ℕ} (hm : 0 < m) (T : PrimMat m) : 0 < T.toMatrix.det := by
  rw [T.det_toMatrix]; exact_mod_cast hm

/-- `DecidableEq` on `PrimMat m` via its three natural-number entries. -/
instance instDecidableEqPrimMat (m : ℕ) : DecidableEq (PrimMat m) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.a = T₂.a ∧ T₁.b = T₂.b ∧ T₁.d = T₂.d)
    ⟨fun ⟨ha, hb, hd⟩ ↦ PrimMat.ext ha hb hd, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- `Fintype` instance on `PrimMat m` via embedding into `Fin (m + 1) × Fin (m + 1) × Fin (m + 1)`.
-/
noncomputable instance instFintypePrimMat (m : ℕ) : Fintype (PrimMat m) := by
  let f : PrimMat m → Fin (m + 1) × Fin (m + 1) × Fin (m + 1) := fun T ↦
    (⟨T.a, Nat.lt_succ_of_le (by have := T.mul_eq; have := T.d_pos; nlinarith)⟩,
     ⟨T.b, Nat.lt_succ_of_le (by have := T.mul_eq; have := T.a_pos; have := T.b_lt; nlinarith)⟩,
     ⟨T.d, Nat.lt_succ_of_le (by have := T.mul_eq; have := T.a_pos; nlinarith)⟩)
  have hf : Function.Injective f := by
    intro T₁ T₂ h
    have ha : T₁.a = T₂.a := congrArg (fun x ↦ x.1.1) h
    have hb : T₁.b = T₂.b := congrArg (fun x ↦ x.2.1.1) h
    have hd : T₁.d = T₂.d := congrArg (fun x ↦ x.2.2.1) h
    exact PrimMat.ext ha hb hd
  exact Fintype.ofInjective f hf

theorem PrimMat.matrixIsPrim {m : ℕ} (T : PrimMat m) : MatrixIsPrim T.toMatrix := by
  intro p hp ⟨ha, hb, _, hd⟩
  have ha' : p ∣ T.a := Int.natCast_dvd_natCast.mp (by simpa [PrimMat.toMatrix_eq] using ha)
  have hb' : p ∣ T.b := Int.natCast_dvd_natCast.mp (by simpa [PrimMat.toMatrix_eq] using hb)
  have hd' : p ∣ T.d := Int.natCast_dvd_natCast.mp (by simpa [PrimMat.toMatrix_eq] using hd)
  have hg : p ∣ Nat.gcd T.a (Nat.gcd T.b T.d) := Nat.dvd_gcd ha' (Nat.dvd_gcd hb' hd')
  rw [T.prim] at hg
  exact hp.not_dvd_one hg

private lemma exists_SL2Z_mul_upperTri {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) :
    ∃ (γ : SL(2, ℤ)) (a b d : ℕ), a * d = m ∧ 0 < a ∧ 0 < d ∧ b < d ∧
      M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
  let A : _root_.FixedDetMatrix (Fin 2) ℤ (m : ℤ) := ⟨M, hdet⟩
  suffices h : ∃ (γ : SL(2, ℤ)) (a b d : ℕ), a * d = m ∧ 0 < a ∧ 0 < d ∧ b < d ∧
      A.1 = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] from h
  induction A using FixedDetMatrices.induction_on (Int.natCast_ne_zero.mpr hm.ne') with
  | h0 B h10 h00 h01 hlt =>
    have hdetB : B.1 0 0 * B.1 1 1 = (m : ℤ) := by
      have h := B.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h; exact h
    have h11 : 0 < B.1 1 1 := by
      by_contra hle; push Not at hle
      have hmul : B.1 0 0 * B.1 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h00.le hle
      omega
    have hblt : B.1 0 1 < B.1 1 1 := by
      rw [abs_of_nonneg h01, abs_of_pos h11] at hlt; exact hlt
    refine ⟨1, (B.1 0 0).toNat, (B.1 0 1).toNat, (B.1 1 1).toNat, ?_, by omega, by omega,
      by omega, ?_⟩
    · have ha' : ((B.1 0 0).toNat : ℤ) = B.1 0 0 := Int.toNat_of_nonneg h00.le
      have hd' : ((B.1 1 1).toNat : ℤ) = B.1 1 1 := Int.toNat_of_nonneg h11.le
      exact_mod_cast (show ((B.1 0 0).toNat : ℤ) * ((B.1 1 1).toNat : ℤ) = (m : ℤ) by
        rw [ha', hd']; exact hdetB)
    · rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00.le, h01, h11.le]
  | hS B ih =>
    rcases ih with ⟨γ, a, b, d, hmul, ha, hd, hblt, hB⟩
    refine ⟨ModularGroup.S * γ, a, b, d, hmul, ha, hd, hblt, ?_⟩
    change (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * B.1 = _
    rw [hB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  | hT B ih =>
    rcases ih with ⟨γ, a, b, d, hmul, ha, hd, hblt, hB⟩
    refine ⟨ModularGroup.T * γ, a, b, d, hmul, ha, hd, hblt, ?_⟩
    change (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * B.1 = _
    rw [hB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- Left-$\mathrm{SL}_2(\mathbb{Z})$ Hermite normal form: every primitive $2 \times 2$ integer
matrix of determinant $m > 0$ decomposes uniquely as $\gamma \cdot T$ with
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $T \in \mathrm{PrimMat}(m)$. -/
theorem existsUnique_SL2Z_mul_primMat {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) (hprim : MatrixIsPrim M) :
    ∃! T : PrimMat m, ∃ γ : SL(2, ℤ), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
  obtain ⟨γ, a, b, d, hmul, ha, hd, hblt, hM⟩ := exists_SL2Z_mul_upperTri hm M hdet
  have hprimT : MatrixIsPrim !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
    rw [← matrixIsPrim_mul_SL_left γ, ← hM]; exact hprim
  have hgcd : Nat.gcd a (Nat.gcd b d) = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hne
    have hpa : (p : ℤ) ∣ (a : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hpdiv (Nat.gcd_dvd_left _ _))
    have hpbd : p ∣ Nat.gcd b d := dvd_trans hpdiv (Nat.gcd_dvd_right _ _)
    have hpb : (p : ℤ) ∣ (b : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hpbd (Nat.gcd_dvd_left _ _))
    have hpd : (p : ℤ) ∣ (d : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hpbd (Nat.gcd_dvd_right _ _))
    exact hprimT p hp ⟨hpa, hpb, dvd_zero _, hpd⟩
  let T₀ : PrimMat m := ⟨a, b, d, hmul, ha, hd, hblt, hgcd⟩
  refine ⟨T₀, ⟨γ, hM⟩, ?_⟩
  rintro T₁ ⟨γ₁, hM₁⟩
  have heq : ((γ⁻¹ * γ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T₁.toMatrix = T₀.toMatrix := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← hM₁, hM, ← Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mul]
    rfl
  set δ : SL(2, ℤ) := γ⁻¹ * γ₁
  have h10 : δ 1 0 * (T₁.a : ℤ) = 0 := by
    have h := congrFun (congrFun heq 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, PrimMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
    exact h
  have hδ10 : δ 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right (by exact_mod_cast T₁.a_pos.ne')
  have hdetδ : δ 0 0 * δ 1 1 = 1 := by
    have h := δ.2; rw [Matrix.det_fin_two, hδ10, mul_zero, sub_zero] at h; exact h
  have h00 : δ 0 0 * (T₁.a : ℤ) = (T₀.a : ℤ) := by
    have h := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, PrimMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
    exact h
  have hδ00 : δ 0 0 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetδ with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exfalso; rw [h1] at h00; have := T₁.a_pos; have := T₀.a_pos; omega
  have hδ11 : δ 1 1 = 1 := by rw [hδ00, one_mul] at hdetδ; exact hdetδ
  have ha_eq : T₁.a = T₀.a := by rw [hδ00, one_mul] at h00; exact_mod_cast h00
  have h11 : δ 1 1 * (T₁.d : ℤ) = (T₀.d : ℤ) := by
    have h := congrFun (congrFun heq 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, PrimMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hδ10, zero_mul, zero_add] at h
    exact h
  have hd_eq : T₁.d = T₀.d := by rw [hδ11, one_mul] at h11; exact_mod_cast h11
  have h01 : (T₁.b : ℤ) + δ 0 1 * (T₁.d : ℤ) = (T₀.b : ℤ) := by
    have h := congrFun (congrFun heq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, PrimMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hδ00, one_mul] at h
    exact h
  have hb_eq : T₁.b = T₀.b := by
    have h1 := T₁.b_lt; have h0 := T₀.b_lt; rw [← hd_eq] at h0
    have hq : δ 0 1 = 0 := by nlinarith
    rw [hq, zero_mul, add_zero] at h01; exact_mod_cast h01
  exact PrimMat.ext ha_eq hb_eq hd_eq

/-- The unique `PrimMat m` left-$\mathrm{SL}_2(\mathbb{Z})$-equivalent to a primitive matrix `M`
of determinant $m > 0$. -/
noncomputable def primMatOfMatrix {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) (hprim : MatrixIsPrim M) : PrimMat m :=
  (existsUnique_SL2Z_mul_primMat hm M hdet hprim).choose

theorem exists_SL2Z_mul_primMatOfMatrix {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) (hprim : MatrixIsPrim M) :
    ∃ γ : SL(2, ℤ), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) *
      (primMatOfMatrix hm M hdet hprim).toMatrix :=
  (existsUnique_SL2Z_mul_primMat hm M hdet hprim).choose_spec.1

theorem eq_primMatOfMatrix_of_SL2Z_mul {m : ℕ} (hm : 0 < m) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = (m : ℤ)) (hprim : MatrixIsPrim M) {T : PrimMat m} {γ : SL(2, ℤ)}
    (h : M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix) :
    T = primMatOfMatrix hm M hdet hprim :=
  (existsUnique_SL2Z_mul_primMat hm M hdet hprim).choose_spec.2 T ⟨γ, h⟩

/-- Right multiplication by $\sigma \in \mathrm{SL}_2(\mathbb{Z})$ induces a bijection on
`PrimMat m`. -/
noncomputable def primMatRightEquiv {m : ℕ} (hm : 0 < m) (σ : SL(2, ℤ)) :
    PrimMat m ≃ PrimMat m where
  toFun T := primMatOfMatrix hm (T.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ))
    (by rw [Matrix.det_mul, T.det_toMatrix, σ.2, mul_one])
    ((matrixIsPrim_mul_SL_right T.toMatrix σ).mpr T.matrixIsPrim)
  invFun T := primMatOfMatrix hm (T.toMatrix * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
    (by rw [Matrix.det_mul, T.det_toMatrix, σ⁻¹.2, mul_one])
    ((matrixIsPrim_mul_SL_right T.toMatrix σ⁻¹).mpr T.matrixIsPrim)
  left_inv T := by
    let T₁ := primMatOfMatrix hm (T.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [Matrix.det_mul, T.det_toMatrix, σ.2, mul_one])
      ((matrixIsPrim_mul_SL_right T.toMatrix σ).mpr T.matrixIsPrim)
    obtain ⟨γ, hγ⟩ := exists_SL2Z_mul_primMatOfMatrix hm
      (T.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [Matrix.det_mul, T.det_toMatrix, σ.2, mul_one])
      ((matrixIsPrim_mul_SL_right T.toMatrix σ).mpr T.matrixIsPrim)
    have hmul : T₁.toMatrix * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
      have h1 := congrArg (fun X ↦ ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * X *
        ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) hγ
      have hL : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (T.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ)) *
          ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      have hR : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) * T₁.toMatrix) *
          ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          T₁.toMatrix * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [← Matrix.mul_assoc ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ),
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
          Matrix.one_mul]
      exact hR.symm.trans (h1.symm.trans hL)
    exact (eq_primMatOfMatrix_of_SL2Z_mul hm _ _ hmul).symm
  right_inv T := by
    let T₁ := primMatOfMatrix hm (T.toMatrix * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [Matrix.det_mul, T.det_toMatrix, σ⁻¹.2, mul_one])
      ((matrixIsPrim_mul_SL_right T.toMatrix σ⁻¹).mpr T.matrixIsPrim)
    obtain ⟨γ, hγ⟩ := exists_SL2Z_mul_primMatOfMatrix hm
      (T.toMatrix * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [Matrix.det_mul, T.det_toMatrix, σ⁻¹.2, mul_one])
      ((matrixIsPrim_mul_SL_right T.toMatrix σ⁻¹).mpr T.matrixIsPrim)
    have hmul : T₁.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
      have h1 := congrArg (fun X ↦ ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * X *
        (σ : Matrix (Fin 2) (Fin 2) ℤ)) hγ
      have hL : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (T.toMatrix * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
          (σ : Matrix (Fin 2) (Fin 2) ℤ) =
          ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      have hR : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) * T₁.toMatrix) *
          (σ : Matrix (Fin 2) (Fin 2) ℤ) =
          T₁.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [← Matrix.mul_assoc ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ),
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
          Matrix.one_mul]
      exact hR.symm.trans (h1.symm.trans hL)
    exact (eq_primMatOfMatrix_of_SL2Z_mul hm _ _ hmul).symm

theorem exists_SL2Z_mul_primMatRightEquiv {m : ℕ} (hm : 0 < m) (σ : SL(2, ℤ)) (T : PrimMat m) :
    ∃ γ : SL(2, ℤ), T.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * (primMatRightEquiv hm σ T).toMatrix :=
  exists_SL2Z_mul_primMatOfMatrix hm (T.toMatrix * (σ : Matrix (Fin 2) (Fin 2) ℤ))
    (by rw [Matrix.det_mul, T.det_toMatrix, σ.2, mul_one])
    ((matrixIsPrim_mul_SL_right T.toMatrix σ).mpr T.matrixIsPrim)

end PrimMat

/-! ### 2. Fractional $q$-Expansions and $j$-Polynomial Reduction -/

section FracQExpansion

/-- A complex root of unity $\exp(2\pi i k / d)$ ($d \ne 0$) is integral over $\mathbb{Z}$. -/
theorem isIntegral_exp_two_pi_I_mul_div (k : ℤ) {d : ℕ} (hd : d ≠ 0) :
    IsIntegral ℤ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (d : ℂ))) := by
  refine ⟨Polynomial.X ^ d - 1, Polynomial.monic_X_pow_sub_C 1 hd, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, ← Complex.exp_nat_mul]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [show (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (d : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp,
    Complex.exp_int_mul_two_pi_mul_I, sub_self]

/-- `HasFracQExpansion S N f` asserts that `q_N^K * f τ = ∑_{k=0}^∞ c_k q_N^k` globally on `ℍ`
for some pole order `K : ℕ` and coefficients `c_k ∈ S`, where `q_N = 𝕢 N τ = exp(2πi τ / N)`. -/
def HasFracQExpansion (S : Subalgebra ℤ ℂ) (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (K : ℕ) (c : ℕ → ℂ), (∀ k, c k ∈ S) ∧
    ∀ τ : ℍ, HasSum (fun k : ℕ ↦ c k * 𝕢 (N : ℝ) (τ : ℂ) ^ k) (𝕢 (N : ℝ) (τ : ℂ) ^ K * f τ)

theorem hasFracQExpansion_iff (S : Subalgebra ℤ ℂ) (N : ℕ) (f : ℍ → ℂ) :
    HasFracQExpansion S N f ↔
      ∃ (K : ℕ) (c : ℕ → ℂ), (∀ k, c k ∈ S) ∧
        ∀ τ : ℍ, HasSum (fun k : ℕ ↦ c k * 𝕢 (N : ℝ) (τ : ℂ) ^ k)
          (𝕢 (N : ℝ) (τ : ℂ) ^ K * f τ) :=
  Iff.rfl

private lemma hasSum_shift_mul_pow {c : ℕ → ℂ} {q s : ℂ} (d : ℕ)
    (h : HasSum (fun k : ℕ ↦ c k * q ^ k) s) :
    HasSum (fun k : ℕ ↦ (if d ≤ k then c (k - d) else 0) * q ^ k) (q ^ d * s) := by
  rw [← hasSum_nat_add_iff' d]
  have hzero : ∑ i ∈ Finset.range d, (if d ≤ i then c (i - d) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
  rw [hzero, sub_zero]
  refine (h.mul_left (q ^ d)).congr_fun fun k ↦ ?_
  rw [ite_eq_left (Nat.le_add_left d k), Nat.add_sub_cancel, pow_add]; ring

private lemma summable_norm_of_forall_hasSum {N : ℕ} (hN : 0 < N) {c : ℕ → ℂ} {g : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun k : ℕ ↦ c k * 𝕢 (N : ℝ) (τ : ℂ) ^ k) (g τ)) (τ : ℍ) :
    Summable fun k : ℕ ↦ ‖c k * 𝕢 (N : ℝ) (τ : ℂ) ^ k‖ := by
  let τ' : ℍ := ⟨(τ.im / 2 : ℝ) * Complex.I, by simp [half_pos τ.im_pos]⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k : ℕ, ‖c k * 𝕢 (N : ℝ) (τ' : ℂ) ^ k‖ ≤ C := by
    have ht := (h τ').summable.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop, norm_zero, Metric.tendsto_atTop] at ht
    obtain ⟨M, hM⟩ := ht 1 zero_lt_one
    refine ⟨max 1 ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      fun k ↦ ‖c k * 𝕢 (N : ℝ) (τ' : ℂ) ^ k‖), fun k ↦ ?_⟩
    by_cases hk : M ≤ k
    · have h1 := hM k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1.le (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (f := fun j ↦ ‖c j * 𝕢 (N : ℝ) (τ' : ℂ) ^ j‖)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  have hnorm_q : ∀ z : ℍ, ‖𝕢 (N : ℝ) (z : ℂ)‖ = Real.exp (-2 * Real.pi * z.im / (N : ℝ)) :=
    fun z ↦ by
      rw [Function.Periodic.qParam, Complex.norm_exp]
      congr 1
      have : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (N : ℂ)).re =
          -2 * Real.pi * z.im / (N : ℝ) := by
        rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
        simp [Complex.mul_re, Complex.mul_im]
      exact this
  have hratio : ‖𝕢 (N : ℝ) (τ : ℂ)‖ / ‖𝕢 (N : ℝ) (τ' : ℂ)‖ =
      Real.exp (-Real.pi * τ.im / (N : ℝ)) := by
    rw [hnorm_q τ, hnorm_q τ', ← Real.exp_sub]
    congr 1
    have hτ'im : τ'.im = τ.im / 2 := by simp [τ']
    rw [hτ'im]; ring
  set r : ℝ := Real.exp (-Real.pi * τ.im / (N : ℝ))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, τ.im_pos]) (Nat.cast_pos.mpr hN))
  refine ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hpos' : 0 < ‖𝕢 (N : ℝ) (τ' : ℂ)‖ := by rw [hnorm_q]; exact Real.exp_pos _
  have hmul_eq : ‖c k * 𝕢 (N : ℝ) (τ : ℂ) ^ k‖ =
      ‖c k * 𝕢 (N : ℝ) (τ' : ℂ) ^ k‖ * r ^ k := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← hratio, div_pow, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero k hpos'.ne')]
  rw [hmul_eq]
  exact mul_le_mul_of_nonneg_right (hC k) (pow_nonneg (Real.exp_nonneg _) k)

theorem HasFracQExpansion.const {S : Subalgebra ℤ ℂ} {N : ℕ} {a : ℂ} (ha : a ∈ S) :
    HasFracQExpansion S N (fun _ ↦ a) := by
  refine ⟨0, fun k ↦ if k = 0 then a else 0, fun k ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only; split_ifs
    · exact ha
    · exact S.zero_mem
  · rw [pow_zero, one_mul]
    exact (hasSum_ite_eq 0 a).congr_fun fun k ↦ by dsimp only; split_ifs with h <;> simp [h]

theorem HasFracQExpansion.neg {S : Subalgebra ℤ ℂ} {N : ℕ} {f : ℍ → ℂ}
    (hf : HasFracQExpansion S N f) : HasFracQExpansion S N (fun τ ↦ -f τ) := by
  rcases hf with ⟨K, c, hc, hsum⟩
  refine ⟨K, fun k ↦ -c k, fun k ↦ S.neg_mem (hc k), fun τ ↦ ?_⟩
  simpa [neg_mul, mul_neg] using (hsum τ).neg

theorem HasFracQExpansion.add {S : Subalgebra ℤ ℂ} {N : ℕ} {f g : ℍ → ℂ}
    (hf : HasFracQExpansion S N f) (hg : HasFracQExpansion S N g) :
    HasFracQExpansion S N (fun τ ↦ f τ + g τ) := by
  rcases hf with ⟨K₁, c₁, hc₁, h₁⟩
  rcases hg with ⟨K₂, c₂, hc₂, h₂⟩
  refine ⟨K₁ + K₂, fun k ↦ (if K₂ ≤ k then c₁ (k - K₂) else 0) +
      (if K₁ ≤ k then c₂ (k - K₁) else 0),
    fun k ↦ S.add_mem (by split_ifs; exacts [hc₁ _, S.zero_mem])
      (by split_ifs; exacts [hc₂ _, S.zero_mem]), fun τ ↦ ?_⟩
  have hs1 := hasSum_shift_mul_pow K₂ (h₁ τ)
  have hs2 := hasSum_shift_mul_pow K₁ (h₂ τ)
  convert hs1.add hs2 using 1
  · funext k; ring
  · rw [pow_add]; ring

theorem HasFracQExpansion.sub {S : Subalgebra ℤ ℂ} {N : ℕ} {f g : ℍ → ℂ}
    (hf : HasFracQExpansion S N f) (hg : HasFracQExpansion S N g) :
    HasFracQExpansion S N (fun τ ↦ f τ - g τ) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasFracQExpansion.mul {S : Subalgebra ℤ ℂ} {N : ℕ} (hN : 0 < N) {f g : ℍ → ℂ}
    (hf : HasFracQExpansion S N f) (hg : HasFracQExpansion S N g) :
    HasFracQExpansion S N (fun τ ↦ f τ * g τ) := by
  rcases hf with ⟨K₁, c₁, hc₁, h₁⟩
  rcases hg with ⟨K₂, c₂, hc₂, h₂⟩
  refine ⟨K₁ + K₂, fun n ↦ ∑ p ∈ HasAntidiagonal.antidiagonal n, c₁ p.1 * c₂ p.2,
    fun n ↦ S.sum_mem fun p _ ↦ S.mul_mem (hc₁ p.1) (hc₂ p.2), fun τ ↦ ?_⟩
  have hs1 := summable_norm_of_forall_hasSum hN h₁ τ
  have hs2 := summable_norm_of_forall_hasSum hN h₂ τ
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
  have hsumm := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).of_norm
  rw [(h₁ τ).tsum_eq, (h₂ τ).tsum_eq] at hprod
  have hhas : HasSum (fun n ↦ ∑ kl ∈ HasAntidiagonal.antidiagonal n,
        (c₁ kl.1 * 𝕢 (N : ℝ) (τ : ℂ) ^ kl.1) * (c₂ kl.2 * 𝕢 (N : ℝ) (τ : ℂ) ^ kl.2))
      (𝕢 (N : ℝ) (τ : ℂ) ^ (K₁ + K₂) * (f τ * g τ)) := by
    rw [show 𝕢 (N : ℝ) (τ : ℂ) ^ (K₁ + K₂) * (f τ * g τ) =
      (𝕢 (N : ℝ) (τ : ℂ) ^ K₁ * f τ) * (𝕢 (N : ℝ) (τ : ℂ) ^ K₂ * g τ) by rw [pow_add]; ring, hprod]
    exact hsumm.hasSum
  refine hhas.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

theorem HasFracQExpansion.smul_mem {S : Subalgebra ℤ ℂ} {N : ℕ} (hN : 0 < N) {a : ℂ} (ha : a ∈ S)
    {f : ℍ → ℂ} (hf : HasFracQExpansion S N f) : HasFracQExpansion S N (fun τ ↦ a * f τ) :=
  (HasFracQExpansion.const ha).mul hN hf

theorem HasFracQExpansion.refine_level {S : Subalgebra ℤ ℂ} {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {f : ℍ → ℂ} (hf : HasFracQExpansion S N f) : HasFracQExpansion S (N * r) f := by
  rcases hf with ⟨K, c, hc, hsum⟩
  refine ⟨r * K, fun k ↦ if r ∣ k then c (k / r) else 0,
    fun k ↦ by dsimp only; split_ifs; exacts [hc _, S.zero_mem], fun τ ↦ ?_⟩
  have hq : 𝕢 (N : ℝ) (τ : ℂ) = 𝕢 ((N * r : ℕ) : ℝ) (τ : ℂ) ^ r := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr hr.ne']
  rw [pow_mul, ← hq]
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ hr.ne') ?_).mp ?_
  · intro n hn
    dsimp only
    rw [ite_eq_right (show ¬ r ∣ n from fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩), zero_mul]
  · refine (hsum τ).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_right _ hr, pow_mul, hq]

/-- $1$-periodic descent: a $1$-periodic function with a `HasFracQExpansion S N` ($N > 0$) has a
width-$1$ `HasFracQExpansion S 1`. -/
theorem HasFracQExpansion.of_periodic_one {S : Subalgebra ℤ ℂ} {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hper : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) (hf : HasFracQExpansion S N f) :
    HasFracQExpansion S 1 f := by
  rcases hf with ⟨K, c, hc, hsum⟩
  let a : ℕ → ℂ := fun k ↦ if (N - 1) * K ≤ k then c (k - (N - 1) * K) else 0
  have haS : ∀ k, a k ∈ S := fun k ↦ by simp only [a]; split_ifs; exacts [hc _, S.zero_mem]
  have hN1 : (N - 1) * K + K = N * K := by
    cases N with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  have hq1 : ∀ τ : ℍ, 𝕢 (N : ℝ) (τ : ℂ) ^ N = 𝕢 (1 : ℝ) (τ : ℂ) := fun τ ↦ by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  have ha_sum : ∀ τ : ℍ, HasSum (fun k : ℕ ↦ a k * 𝕢 (N : ℝ) (τ : ℂ) ^ k)
      (𝕢 (1 : ℝ) (τ : ℂ) ^ K * f τ) := fun τ ↦ by
    have hs := hasSum_shift_mul_pow ((N - 1) * K) (hsum τ)
    rw [← mul_assoc, ← pow_add, hN1, pow_mul, hq1 τ] at hs
    exact hs
  have hf_shift : ∀ (j : ℕ) (τ : ℍ), f ((j : ℝ) +ᵥ τ) = f τ := fun j τ ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hper, ih]
  have hq1_shift : ∀ (j : ℕ) (τ : ℍ), 𝕢 (1 : ℝ) (((j : ℝ) +ᵥ τ : ℍ) : ℂ) = 𝕢 (1 : ℝ) (τ : ℂ) :=
    fun j τ ↦ by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, UpperHalfPlane.coe_vadd,
        Complex.ofReal_natCast, Complex.ofReal_one, div_one, div_one, mul_add, Complex.exp_add]
      have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) = 1 := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I j
      rw [h1, one_mul]
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
  have hqN_shift : ∀ (j : ℕ) (τ : ℍ),
      𝕢 (N : ℝ) (((j : ℝ) +ᵥ τ : ℍ) : ℂ) = ζ ^ j * 𝕢 (N : ℝ) (τ : ℂ) := fun j τ ↦ by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, UpperHalfPlane.coe_vadd,
      Complex.ofReal_natCast, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range N, (ζ ^ k) ^ j = if N ∣ k then (N : ℂ) else 0 := by
    intro k
    by_cases hdiv : N ∣ k
    · rcases hdiv with ⟨m, rfl⟩
      have hζ : ζ ^ (N * m) = 1 := by
        rw [← Complex.exp_nat_mul]
        have : ((N * m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']
        rw [this]; exact Complex.exp_nat_mul_two_pi_mul_I m
      simp [hζ]
    · rw [ite_eq_right hdiv]
      have hζne : ζ ^ k ≠ 1 := by
        intro heq
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
        rcases heq with ⟨m, hm⟩
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hkm : (k : ℂ) = (m : ℂ) * (N : ℂ) := by
          have h1 : ((k : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
              (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            linear_combination hm
          have h2 : (k : ℂ) / (N : ℂ) = (m : ℂ) := mul_right_cancel₀ hpi h1
          exact (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp h2
        have hkmZ : (k : ℤ) = m * (N : ℤ) := by exact_mod_cast hkm
        exact hdiv (Int.natCast_dvd_natCast.mp ⟨m, by linarith⟩)
      rw [geom_sum_eq hζne]
      have hζN : (ζ ^ k) ^ N = 1 := by
        rw [← pow_mul, ← Complex.exp_nat_mul]
        have : ((k * N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']
        rw [this]; exact Complex.exp_nat_mul_two_pi_mul_I k
      rw [hζN, sub_self, zero_div]
  refine ⟨K, fun m ↦ a (N * m), fun m ↦ haS (N * m), fun τ ↦ ?_⟩
  have havg : HasSum (fun k : ℕ ↦ ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (ζ ^ k) ^ j) *
        (a k * 𝕢 (N : ℝ) (τ : ℂ) ^ k))
      (𝕢 (1 : ℝ) (τ : ℂ) ^ K * f τ) := by
    have hsum_fin := hasSum_sum (s := Finset.range N) fun j _ ↦ ha_sum ((j : ℝ) +ᵥ τ)
    have hrhs : ∑ j ∈ Finset.range N, 𝕢 (1 : ℝ) (((j : ℝ) +ᵥ τ : ℍ) : ℂ) ^ K * f ((j : ℝ) +ᵥ τ) =
        (N : ℂ) * (𝕢 (1 : ℝ) (τ : ℂ) ^ K * f τ) := by
      simp only [hq1_shift, hf_shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hrhs] at hsum_fin
    have hmul := hsum_fin.mul_left (N : ℂ)⁻¹
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hqN_shift, mul_pow, ← pow_mul, mul_comm k j, pow_mul]; ring
  have hres := ((Function.Injective.hasSum_iff (mul_right_injective₀ hN.ne') (fun k hk ↦ by
    rw [hgeom k, ite_eq_right (show ¬ N ∣ k from fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩),
      mul_zero, zero_mul])).mpr havg)
  rw [Nat.cast_one]
  refine hres.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hgeom (N * m), ite_eq_left (dvd_mul_right N m),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul, pow_mul, hq1]

/-- Holomorphicity of every $X^k$-coefficient of $\prod_{i \in s} (X - C(f_i(\tau)))$. -/
theorem mdifferentiable_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) (k : ℕ) :
    MDiff (fun τ : ℍ ↦ (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    have h0 : (fun τ : ℍ ↦
        (∏ i ∈ (∅ : Finset ι), ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) =
        fun _ : ℍ ↦ (1 : ℂ[X]).coeff k := funext fun _ ↦ by simp
    rw [h0]
    exact mdifferentiable_const (c := (1 : ℂ[X]).coeff k)
  | @cons a s ha ih =>
    have hf_a : MDiff (f a) := hf a (Finset.mem_cons_self a s)
    have ih' : ∀ r, MDiff (fun τ : ℍ ↦
        (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff r) :=
      fun r ↦ ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) r
    have hcoeff : (fun τ : ℍ ↦
        (∏ i ∈ Finset.cons a s ha, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) =
        fun τ : ℍ ↦ (if k = 0 then 0 else
            (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff (k - 1)) -
          f a τ * (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k := by
      funext τ
      rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    cases k with
    | zero => exact (mdifferentiable_const (c := (0 : ℂ))).sub (hf_a.mul (ih' 0))
    | succ k => exact (ih' k).sub (hf_a.mul (ih' (k + 1)))

/-- Every $X^k$-coefficient of $\prod_{i \in s} (X - C(f_i(\tau)))$ inherits
`HasFracQExpansion S N`. -/
theorem hasFracQExpansion_coeff_prod_X_sub_C {ι : Type*} {S : Subalgebra ℤ ℂ}
    {N : ℕ} (hN : 0 < N) (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, HasFracQExpansion S N (f i)) (k : ℕ) :
    HasFracQExpansion S N
      (fun τ : ℍ ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i τ))).coeff k) := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact HasFracQExpansion.const (by
      rw [Polynomial.coeff_one]; split_ifs; exacts [S.one_mem, S.zero_mem])
  | @cons a s ha ih =>
    have hf_a := hf a (Finset.mem_cons_self a s)
    have ih' : ∀ r, HasFracQExpansion S N
        (fun τ : ℍ ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i τ))).coeff r) :=
      fun r ↦ ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) r
    have hcoeff : (fun τ : ℍ ↦
        (∏ i ∈ Finset.cons a s ha, (Polynomial.X - Polynomial.C (f i τ))).coeff k) =
        fun τ : ℍ ↦ (if k = 0 then 0 else
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i τ))).coeff (k - 1)) -
          f a τ * (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i τ))).coeff k := by
      funext τ
      rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    cases k with
    | zero => exact (HasFracQExpansion.const S.zero_mem).sub (hf_a.mul hN (ih' 0))
    | succ k => exact (ih' k).sub (hf_a.mul hN (ih' (k + 1)))

private lemma hasFracQExpansion_j_pow {S : Subalgebra ℤ ℂ} (K : ℕ) :
    ∃ c : ℕ → ℂ, (∀ k, c k ∈ S) ∧ c 0 = 1 ∧
      ∀ τ : ℍ, HasSum (fun k : ℕ ↦ c k * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
        (𝕢 (1 : ℝ) (τ : ℂ) ^ K * TauCeti.ModularForm.j τ ^ K) := by
  induction K with
  | zero =>
    refine ⟨fun k ↦ if k = 0 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs; exacts [S.one_mem, S.zero_mem],
      by simp, fun τ ↦ by
        rw [pow_zero, pow_zero, one_mul]
        exact (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun k ↦ by
          dsimp only; split_ifs with h <;> simp [h]⟩
  | succ K ih =>
    rcases ih with ⟨a, haS, ha0, ha_sum⟩
    let b : ℕ → ℂ := fun k ↦ (UpperHalfPlane.qExpansion 1
      (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * TauCeti.ModularForm.j τ)).coeff k
    have hbS : ∀ k, b k ∈ S := fun k ↦ by
      obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast k
      rw [show b k = (m : ℂ) from hm]; exact S.intCast_mem m
    have hb0 : b 0 = 1 := TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
    have hb_sum : ∀ τ : ℍ, HasSum (fun k : ℕ ↦ b k * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
        (𝕢 (1 : ℝ) (τ : ℂ) * TauCeti.ModularForm.j τ) := fun τ ↦ by
      simpa [b, smul_eq_mul] using TauCeti.ModularForm.hasSum_qExpansion_qParam_mul_j τ
    refine ⟨fun n ↦ ∑ p ∈ HasAntidiagonal.antidiagonal n, a p.1 * b p.2,
      fun n ↦ S.sum_mem fun p _ ↦ S.mul_mem (haS p.1) (hbS p.2),
      by simp [ha0, hb0], fun τ ↦ ?_⟩
    have hs1 := summable_norm_of_forall_hasSum (N := 1) one_pos
      (fun z ↦ by simpa only [Nat.cast_one] using ha_sum z) τ
    have hs2 := summable_norm_of_forall_hasSum (N := 1) one_pos
      (fun z ↦ by simpa only [Nat.cast_one] using hb_sum z) τ
    simp only [Nat.cast_one] at hs1 hs2
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
    have hsumm := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).of_norm
    rw [(ha_sum τ).tsum_eq, (hb_sum τ).tsum_eq] at hprod
    have hhas : HasSum (fun n ↦ ∑ kl ∈ HasAntidiagonal.antidiagonal n,
          (a kl.1 * 𝕢 (1 : ℝ) (τ : ℂ) ^ kl.1) * (b kl.2 * 𝕢 (1 : ℝ) (τ : ℂ) ^ kl.2))
        (𝕢 (1 : ℝ) (τ : ℂ) ^ (K + 1) * TauCeti.ModularForm.j τ ^ (K + 1)) := by
      rw [show 𝕢 (1 : ℝ) (τ : ℂ) ^ (K + 1) * TauCeti.ModularForm.j τ ^ (K + 1) =
        (𝕢 (1 : ℝ) (τ : ℂ) ^ K * TauCeti.ModularForm.j τ ^ K) *
        (𝕢 (1 : ℝ) (τ : ℂ) * TauCeti.ModularForm.j τ) by rw [pow_succ, pow_succ]; ring, hprod]
      exact hsumm.hasSum
    refine hhas.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

/-- **$S$-coefficient $j$-polynomial theorem**: every holomorphic
$\mathrm{SL}_2(\mathbb{Z})$-invariant function on $\mathbb{H}$ with a width-$1$
`HasFracQExpansion S 1` is a polynomial in `ModularForm.j` with coefficients in `S`. -/
theorem exists_poly_of_hasFracQExpansion_one {S : Subalgebra ℤ ℂ} {F : ℍ → ℂ}
    (hF : MDiff F) (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) = F τ)
    (hexp : HasFracQExpansion S 1 F) :
    ∃ P : Polynomial S,
      ∀ τ : ℍ, F τ = (P.map (algebraMap S ℂ)).eval (TauCeti.ModularForm.j τ) := by
  rcases hexp with ⟨K, c, hc, hsum⟩
  induction K generalizing F c with
  | zero =>
    have hlim : Tendsto F atImInfty (𝓝 (c 0)) := by
      have h := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos
        (fun τ ↦ by simpa [smul_eq_mul] using hsum τ)
      simpa using h
    refine ⟨Polynomial.C ⟨c 0, hc 0⟩, fun τ ↦ ?_⟩
    simp only [Polynomial.map_C, Polynomial.eval_C]
    exact TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty hF hinv hlim τ
  | succ K ih =>
    obtain ⟨d, hdS, hd0, hd_sum⟩ := hasFracQExpansion_j_pow (S := S) (K + 1)
    let G : ℍ → ℂ := fun τ ↦ F τ - c 0 * TauCeti.ModularForm.j τ ^ (K + 1)
    have hG_diff : MDiff G :=
      hF.sub (mdifferentiable_const.mul (TauCeti.ModularForm.j_mdifferentiable.pow (K + 1)))
    have hG_inv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) = G τ := fun γ τ ↦ by
      change F (γ • τ) - c 0 * TauCeti.ModularForm.j (γ • τ) ^ (K + 1) =
        F τ - c 0 * TauCeti.ModularForm.j τ ^ (K + 1)
      rw [hinv, TauCeti.ModularForm.j_smul_SL2Z]
    have hG_sum : ∀ τ : ℍ,
        HasSum (fun k : ℕ ↦ (c (k + 1) - c 0 * d (k + 1)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
          (𝕢 (1 : ℝ) (τ : ℂ) ^ K * G τ) := fun τ ↦ by
      have hsub := (hsum τ).sub ((hd_sum τ).mul_left (c 0))
      have hsub' : HasSum (fun k : ℕ ↦ (c k - c 0 * d k) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
          (𝕢 (1 : ℝ) (τ : ℂ) ^ (K + 1) * G τ) := by
        convert hsub using 1
        · funext k; simp only [Nat.cast_one]; ring
        · simp only [G, Nat.cast_one]; ring
      have hshift := (hasSum_nat_add_iff' 1).mpr hsub'
      simp only [Finset.sum_range_one, pow_zero, mul_one, hd0, sub_self, sub_zero] at hshift
      have hdiv := hshift.mul_left (𝕢 (1 : ℝ) (τ : ℂ))⁻¹
      have hq0 : 𝕢 (1 : ℝ) (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
      convert hdiv using 1
      · funext k; rw [pow_succ']; field_simp
      · rw [pow_succ']; field_simp
    obtain ⟨P₀, hP₀⟩ := ih (c := fun k ↦ c (k + 1) - c 0 * d (k + 1)) hG_diff hG_inv
      (fun k ↦ S.sub_mem (hc _) (S.mul_mem (hc 0) (hdS _)))
      (fun τ ↦ by simpa only [Nat.cast_one] using hG_sum τ)
    refine ⟨P₀ + Polynomial.C ⟨c 0, hc 0⟩ * Polynomial.X ^ (K + 1), fun τ ↦ ?_⟩
    have h1 := hP₀ τ
    simp only [G] at h1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    change F τ = (P₀.map (algebraMap S ℂ)).eval (TauCeti.ModularForm.j τ) +
      c 0 * TauCeti.ModularForm.j τ ^ (K + 1)
    linear_combination h1

/-- General root-integrality criterion: if `x : ℂ` is a root of a monic polynomial `Φ τ₀`
belonging to a holomorphic $\mathrm{SL}_2(\mathbb{Z})$-invariant polynomial family `Φ : ℍ → ℂ[X]`
whose coefficients admit `HasFracQExpansion (integralClosure ℤ ℂ) N` ($N > 0$), and
`IsIntegral ℤ (j τ₀)`, then `IsIntegral ℤ x`. -/
theorem isIntegral_of_eval_poly_eq_zero {N : ℕ} (hN : 0 < N) (Φ : ℍ → Polynomial ℂ)
    (hdiff : ∀ k : ℕ, MDiff (fun τ : ℍ ↦ (Φ τ).coeff k))
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), Φ (γ • τ) = Φ τ)
    (hexp : ∀ k : ℕ, HasFracQExpansion (integralClosure ℤ ℂ) N (fun τ : ℍ ↦ (Φ τ).coeff k))
    {τ₀ : ℍ} (hj : IsIntegral ℤ (TauCeti.ModularForm.j τ₀))
    (hmonic : (Φ τ₀).Monic) {x : ℂ} (heval : (Φ τ₀).eval x = 0) :
    IsIntegral ℤ x := by
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  have hcoeff_mem : ∀ k : ℕ, (Φ τ₀).coeff k ∈ S := fun k ↦ by
    have h1 : HasFracQExpansion S 1 (fun τ : ℍ ↦ (Φ τ).coeff k) :=
      (hexp k).of_periodic_one hN fun τ ↦ congrArg (fun p ↦ p.coeff k) (hinv ModularGroup.T τ)
    obtain ⟨P, hP⟩ := exists_poly_of_hasFracQExpansion_one (hdiff k)
      (fun γ τ ↦ congrArg (fun p ↦ p.coeff k) (hinv γ τ)) h1
    rw [hP τ₀]
    have hjS : TauCeti.ModularForm.j τ₀ ∈ S := hj
    rw [Polynomial.eval_eq_sum_range]
    exact S.sum_mem fun r _ ↦ S.mul_mem
      (by rw [Polynomial.coeff_map]; exact (P.coeff r).2) (S.pow_mem hjS r)
  let Ψ : Polynomial S :=
    ∑ k ∈ (Φ τ₀).support, Polynomial.monomial k ⟨(Φ τ₀).coeff k, hcoeff_mem k⟩
  have hmap : Ψ.map (algebraMap S ℂ) = Φ τ₀ := by
    ext k
    rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.map_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    by_cases hk : k ∈ (Φ τ₀).support
    · rw [Finset.sum_eq_single k (fun b _ hb ↦ ite_eq_right hb) (fun h ↦ absurd hk h),
        ite_eq_left rfl]
      rfl
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (show b ≠ k from fun h ↦ hk (h ▸ hb)),
        Polynomial.notMem_support_iff.mp hk]
  have hΨ_monic : Ψ.Monic :=
    (show Function.Injective (algebraMap S ℂ) from Subtype.val_injective).monic_map_iff.mpr
      (hmap.symm ▸ hmonic)
  have hxS : IsIntegral S x := ⟨Ψ, hΨ_monic, by
    rw [Polynomial.eval₂_eq_eval_map, hmap, heval]⟩
  exact isIntegral_trans (R := ℤ) (A := S) x hxS

end FracQExpansion

/-! ### 3. CM Integrality of `ModularForm.j` for Non-Square Primitive Matrices -/

section CMJIntegrality

private lemma qParam_one_primMat_smul {m : ℕ} (hm : 0 < m) (T : PrimMat m) (τ : ℍ) :
    𝕢 (1 : ℝ) ((toGLIntMatrix (T.det_toMatrix_pos hm) • τ : ℍ) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ)) *
        𝕢 (m : ℝ) (τ : ℂ) ^ (T.a ^ 2) := by
  rw [coe_toGLIntMatrix_smul, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [PrimMat.toMatrix_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_natCast, Int.cast_zero, zero_mul, zero_add, Complex.ofReal_one, div_one,
    Complex.ofReal_natCast]
  have hd0 : (T.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.d_pos.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul : (T.a : ℂ) * (T.d : ℂ) = (m : ℂ) := by exact_mod_cast T.mul_eq
  push_cast
  rw [← hmul]
  field_simp [hd0, Nat.cast_ne_zero.mpr T.a_pos.ne']
  ring

private lemma hasFracQExpansion_j_primMat {m : ℕ} (hm : 0 < m) (T : PrimMat m) :
    HasFracQExpansion (integralClosure ℤ ℂ) m
      (fun τ : ℍ ↦ TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • τ)) := by
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ))
  have hζ : ζ ∈ S := by
    change IsIntegral ℤ ζ
    simpa [ζ] using isIntegral_exp_two_pi_I_mul_div (T.b : ℤ) T.d_pos.ne'
  have hζinv_eq : ζ⁻¹ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(T.b : ℤ) : ℂ) / (T.d : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hζinv : ζ⁻¹ ∈ S := by
    change IsIntegral ℤ ζ⁻¹
    rw [hζinv_eq]
    simpa using isIntegral_exp_two_pi_I_mul_div (-(T.b : ℤ)) T.d_pos.ne'
  let cj : ℕ → ℂ := fun k ↦ (UpperHalfPlane.qExpansion 1
    (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * TauCeti.ModularForm.j τ)).coeff k
  have hcjS : ∀ k, cj k ∈ S := fun k ↦ by
    obtain ⟨r, hr⟩ := TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast k
    rw [show cj k = (r : ℂ) from hr]; exact S.intCast_mem r
  have ha2_pos : 0 < T.a ^ 2 := pow_pos T.a_pos 2
  refine ⟨T.a ^ 2, fun r ↦ if T.a ^ 2 ∣ r then cj (r / T.a ^ 2) * (ζ⁻¹ * ζ ^ (r / T.a ^ 2)) else 0,
    fun r ↦ by
      dsimp only
      split_ifs
      · exact S.mul_mem (hcjS _) (S.mul_mem hζinv (S.pow_mem hζ _))
      · exact S.zero_mem,
    fun τ ↦ ?_⟩
  have hbase := (TauCeti.ModularForm.hasSum_qExpansion_qParam_mul_j
    (toGLIntMatrix (T.det_toMatrix_pos hm) • τ)).mul_left ζ⁻¹
  rw [qParam_one_primMat_smul hm T τ, ← mul_assoc, ← mul_assoc,
    show ζ⁻¹ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ)) = 1 from
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul] at hbase
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ ha2_pos.ne') ?_).mp ?_
  · intro r hr
    dsimp only
    rw [ite_eq_right (show ¬ T.a ^ 2 ∣ r from fun ⟨k, hk⟩ ↦ hr ⟨k, hk.symm⟩), zero_mul]
  · refine hbase.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_right _ ha2_pos,
      smul_eq_mul, mul_pow, pow_mul, cj, ζ]
    ring

private lemma tendsto_im_primMat_smul {m : ℕ} (hm : 0 < m) (T : PrimMat m) :
    Tendsto (fun τ : ℍ ↦ toGLIntMatrix (T.det_toMatrix_pos hm) • τ) atImInfty atImInfty := by
  rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
  have him : (fun τ : ℍ ↦ (toGLIntMatrix (T.det_toMatrix_pos hm) • τ).im) =
      fun τ : ℍ ↦ ((T.a : ℝ) / (T.d : ℝ)) * τ.im := by
    funext τ
    have h := congrArg Complex.im (coe_toGLIntMatrix_smul (T.det_toMatrix_pos hm) τ)
    simp only [PrimMat.toMatrix_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_zero, zero_mul, zero_add] at h
    rw [show (T.d : ℂ) = ((T.d : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.add_im,
      show (T.a : ℂ) = ((T.a : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul,
      show (T.b : ℂ) = ((T.b : ℝ) : ℂ) by norm_cast, Complex.ofReal_im, add_zero] at h
    have h1 : (toGLIntMatrix (T.det_toMatrix_pos hm) • τ).im =
        (T.a : ℝ) * τ.im / (T.d : ℝ) := h
    rw [h1]; ring
  change Tendsto (fun τ : ℍ ↦ (toGLIntMatrix (T.det_toMatrix_pos hm) • τ).im) atImInfty atTop
  rw [him]
  exact Filter.Tendsto.const_mul_atTop
    (div_pos (Nat.cast_pos.mpr T.a_pos) (Nat.cast_pos.mpr T.d_pos)) Filter.tendsto_comap

private lemma qParam_pow_eq_one {m : ℕ} (hm : 0 < m) (z : ℍ) :
    𝕢 (m : ℝ) (z : ℂ) ^ m = 𝕢 (1 : ℝ) (z : ℂ) := by
  rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne']

private lemma tendsto_prod_j_sub_primMat {m : ℕ} (hm : 0 < m) (hnsq : ¬ IsSquare m) :
    ∃ (L : ℕ) (u : ℂ), u ≠ 0 ∧ u⁻¹ ∈ integralClosure ℤ ℂ ∧
      Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ L *
        ∏ T : PrimMat m, (TauCeti.ModularForm.j z -
          TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)))
        atImInfty (𝓝 u) := by
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  let uF : PrimMat m → ℂ := fun T ↦
    if m < T.a ^ 2 then
      -(Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ)))⁻¹
    else 1
  have huF_inv : ∀ T : PrimMat m, (uF T)⁻¹ ∈ S := fun T ↦ by
    dsimp only [uF]
    split_ifs
    · rw [inv_neg, inv_inv]
      exact S.neg_mem (by
        change IsIntegral ℤ _
        simpa using isIntegral_exp_two_pi_I_mul_div (T.b : ℤ) T.d_pos.ne')
    · rw [inv_one]; exact S.one_mem
  have huF_ne : ∀ T : PrimMat m, uF T ≠ 0 := fun T ↦ by
    dsimp only [uF]; split_ifs
    · exact neg_ne_zero.mpr (inv_ne_zero (Complex.exp_ne_zero _))
    · exact one_ne_zero
  have hqm0 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ)) atImInfty (𝓝 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty (Nat.cast_pos.mpr hm)
  have hfac : ∀ T : PrimMat m,
      Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ max m (T.a ^ 2) *
        (TauCeti.ModularForm.j z -
          TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)))
        atImInfty (𝓝 (uF T)) := fun T ↦ by
    have hne : T.a ^ 2 ≠ m := fun heq ↦ hnsq ⟨T.a, by linarith [sq T.a]⟩
    have h1 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ m * TauCeti.ModularForm.j z)
        atImInfty (𝓝 1) := by
      simpa [qParam_pow_eq_one hm] using TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ))
    have h2 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (T.a ^ 2) *
          TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z))
        atImInfty (𝓝 ζ⁻¹) := by
      have hcomp := (TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.comp
        (tendsto_im_primMat_smul hm T)).const_mul ζ⁻¹
      rw [mul_one] at hcomp
      refine hcomp.congr fun z ↦ ?_
      simp only [Function.comp_apply, qParam_one_primMat_smul hm T z]
      rw [← mul_assoc, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow0 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (m - T.a ^ 2)) atImInfty (𝓝 0) := by
        have h := hqm0.pow (m - T.a ^ 2)
        rw [zero_pow (Nat.sub_pos_of_lt hlt).ne'] at h
        exact h
      have hsub := h1.sub (hpow0.mul h2)
      rw [zero_mul, sub_zero] at hsub
      rw [max_eq_left hlt.le, show uF T = 1 by simp [uF, not_lt.mpr hlt.le]]
      refine hsub.congr fun z ↦ ?_
      rw [mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
    · have hpow0 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (T.a ^ 2 - m)) atImInfty (𝓝 0) := by
        have h := hqm0.pow (T.a ^ 2 - m)
        rw [zero_pow (Nat.sub_pos_of_lt hgt).ne'] at h
        exact h
      have hsub := (hpow0.mul h1).sub h2
      rw [zero_mul, zero_sub] at hsub
      rw [max_eq_right hgt.le, show uF T = -ζ⁻¹ by simp [uF, hgt, ζ]]
      refine hsub.congr fun z ↦ ?_
      rw [mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]
  refine ⟨∑ T : PrimMat m, max m (T.a ^ 2), ∏ T : PrimMat m, uF T,
    Finset.prod_ne_zero_iff.mpr fun T _ ↦ huF_ne T, ?_, ?_⟩
  · rw [show (∏ T : PrimMat m, uF T)⁻¹ = ∏ T : PrimMat m, (uF T)⁻¹ by
      simp [Finset.prod_inv_distrib]]
    exact S.prod_mem fun T _ ↦ huF_inv T
  · refine (tendsto_finsetProd Finset.univ fun T _ ↦ hfac T).congr fun z ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma leadingCoeff_eq_of_tendsto_eval_j {m L : ℕ} (hm : 0 < m) {Qℂ : Polynomial ℂ}
    {u : ℂ} (hu : u ≠ 0)
    (hlim : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ L * Qℂ.eval (TauCeti.ModularForm.j z))
      atImInfty (𝓝 u)) : Qℂ.leadingCoeff = u := by
  have hqm0 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ)) atImInfty (𝓝 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty (Nat.cast_pos.mpr hm)
  have hQne : Qℂ ≠ 0 := fun h0 ↦ hu (tendsto_nhds_unique hlim
    (by simp [h0]))
  let N : ℕ := Qℂ.natDegree
  have hQlim : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (m * N) *
      Qℂ.eval (TauCeti.ModularForm.j z)) atImInfty (𝓝 Qℂ.leadingCoeff) := by
    have hq1_zero : Tendsto (fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ)) atImInfty (𝓝 0) :=
      UpperHalfPlane.qParam_tendsto_atImInfty one_pos
    have hterm : ∀ k ∈ Finset.range (N + 1),
        Tendsto (fun z : ℍ ↦ Qℂ.coeff k * 𝕢 (1 : ℝ) (z : ℂ) ^ (N - k) *
          (𝕢 (1 : ℝ) (z : ℂ) * TauCeti.ModularForm.j z) ^ k)
          atImInfty (𝓝 (if k = N then Qℂ.leadingCoeff else 0)) := fun k hk ↦ by
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hEq : k = N
      · rw [hEq, ite_eq_left rfl]
        have ht := (TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.pow N).const_mul
          (Qℂ.coeff N)
        rw [one_pow, mul_one] at ht
        simpa only [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff] using ht
      · have hpos : 0 < N - k := Nat.sub_pos_of_lt (lt_of_le_of_ne hkN hEq)
        have h0 : Tendsto (fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ) ^ (N - k)) atImInfty (𝓝 0) := by
          have h := hq1_zero.pow (N - k)
          rw [zero_pow hpos.ne'] at h
          exact h
        have hm' := (h0.const_mul (Qℂ.coeff k)).mul
          (TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.pow k)
        rw [mul_zero, zero_mul] at hm'
        rw [ite_eq_right hEq]
        exact hm'
    have hsum := tendsto_finsetSum (Finset.range (N + 1)) hterm
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self N))] at hsum
    refine hsum.congr fun z ↦ ?_
    rw [pow_mul, qParam_pow_eq_one hm, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, show Qℂ.coeff k * 𝕢 (1 : ℝ) (z : ℂ) ^ (N - k) *
          (𝕢 (1 : ℝ) (z : ℂ) ^ k * TauCeti.ModularForm.j z ^ k) =
        (𝕢 (1 : ℝ) (z : ℂ) ^ (N - k) * 𝕢 (1 : ℝ) (z : ℂ) ^ k) *
          (Qℂ.coeff k * TauCeti.ModularForm.j z ^ k) by ring,
      ← pow_add, Nat.sub_add_cancel hkN]
  have hdeg_eq : m * N = L := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (L - m * N)) atImInfty (𝓝 0) := by
        have h := hqm0.pow (L - m * N)
        rw [zero_pow (Nat.sub_pos_of_lt hlt).ne'] at h
        exact h
      have h0' := hp.mul hQlim
      rw [zero_mul] at h0'
      have h0 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ L * Qℂ.eval (TauCeti.ModularForm.j z))
          atImInfty (𝓝 0) :=
        h0'.congr fun z ↦ by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact hu (tendsto_nhds_unique hlim h0)
    · have hp : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (m * N - L)) atImInfty (𝓝 0) := by
        have h := hqm0.pow (m * N - L)
        rw [zero_pow (Nat.sub_pos_of_lt hgt).ne'] at h
        exact h
      have h0' := hp.mul hlim
      rw [zero_mul] at h0'
      have h0 : Tendsto (fun z : ℍ ↦ 𝕢 (m : ℝ) (z : ℂ) ^ (m * N) *
          Qℂ.eval (TauCeti.ModularForm.j z)) atImInfty (𝓝 0) :=
        h0'.congr fun z ↦ by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]
      exact (Polynomial.leadingCoeff_ne_zero.mpr hQne) (tendsto_nhds_unique hQlim h0)
  rw [hdeg_eq] at hQlim
  exact tendsto_nhds_unique hQlim hlim

private lemma sl2z_smul_eq_toGL (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z :=
  rfl

private noncomputable def primMatPoly {m : ℕ} (hm : 0 < m) (z : ℍ) : Polynomial ℂ :=
  ∏ T : PrimMat m, ((Polynomial.X : ℂ[X]) -
    Polynomial.C (TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)))

private lemma primMatPoly_smul {m : ℕ} (hm : 0 < m) (σ : SL(2, ℤ)) (z : ℍ) :
    primMatPoly hm (σ • z) = primMatPoly hm z := by
  unfold primMatPoly
  refine Fintype.prod_equiv (primMatRightEquiv hm σ) _ _ fun T ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_SL2Z_mul_primMatRightEquiv hm σ T
  have hgl : toGLIntMatrix (T.det_toMatrix_pos hm) * Matrix.SpecialLinearGroup.mapGL ℝ σ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ *
        toGLIntMatrix ((primMatRightEquiv hm σ T).det_toMatrix_pos hm) := by
    rw [← toGLIntMatrix_SL σ, ← toGLIntMatrix_SL γ, ← toGLIntMatrix_mul, ← toGLIntMatrix_mul]
    exact toGLIntMatrix_eq_of_eq hγ
  have hact : toGLIntMatrix (T.det_toMatrix_pos hm) • (σ • z) =
      γ • (toGLIntMatrix ((primMatRightEquiv hm σ T).det_toMatrix_pos hm) • z) := by
    rw [sl2z_smul_eq_toGL σ z, sl2z_smul_eq_toGL γ, ← mul_smul, ← mul_smul, hgl]
  rw [hact, TauCeti.ModularForm.j_smul_SL2Z]

private lemma exists_poly_primMatPoly_coeff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∃ P : Polynomial (integralClosure ℤ ℂ),
      ∀ z : ℍ, (primMatPoly hm z).coeff k =
        (P.map (algebraMap (integralClosure ℤ ℂ) ℂ)).eval (TauCeti.ModularForm.j z) := by
  let f : PrimMat m → ℍ → ℂ :=
    fun T z ↦ TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)
  have hdiff : MDiff (fun z : ℍ ↦ (primMatPoly hm z).coeff k) :=
    mdifferentiable_coeff_prod_X_sub_C Finset.univ f
      (fun T _ ↦ TauCeti.ModularForm.j_mdifferentiable.comp
        (UpperHalfPlane.mdifferentiable_smul (det_toGLIntMatrix_pos (T.det_toMatrix_pos hm)))) k
  have hinv : ∀ (σ : SL(2, ℤ)) (z : ℍ),
      (primMatPoly hm (σ • z)).coeff k = (primMatPoly hm z).coeff k :=
    fun σ z ↦ congrArg (fun p ↦ p.coeff k) (primMatPoly_smul hm σ z)
  have hexp : HasFracQExpansion (integralClosure ℤ ℂ) 1 (fun z : ℍ ↦ (primMatPoly hm z).coeff k) :=
    (hasFracQExpansion_coeff_prod_X_sub_C hm Finset.univ f
      (fun T _ ↦ hasFracQExpansion_j_primMat hm T) k).of_periodic_one hm (hinv ModularGroup.T)
  exact exists_poly_of_hasFracQExpansion_one hdiff hinv hexp

private lemma natDegree_primMatPoly_le {m : ℕ} (hm : 0 < m) (z : ℍ) :
    (primMatPoly hm z).natDegree ≤ Fintype.card (PrimMat m) := by
  unfold primMatPoly
  have h1 := Polynomial.natDegree_prod_le (s := (Finset.univ : Finset (PrimMat m)))
    (f := fun T : PrimMat m ↦ (Polynomial.X : ℂ[X]) -
      Polynomial.C (TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)))
  have h2 : ∑ T : PrimMat m, ((Polynomial.X : ℂ[X]) -
      Polynomial.C (TauCeti.ModularForm.j
        (toGLIntMatrix (T.det_toMatrix_pos hm) • z))).natDegree =
      Fintype.card (PrimMat m) := by
    calc ∑ T : PrimMat m, ((Polynomial.X : ℂ[X]) -
            Polynomial.C (TauCeti.ModularForm.j
              (toGLIntMatrix (T.det_toMatrix_pos hm) • z))).natDegree
        = ∑ _T : PrimMat m, 1 := Finset.sum_congr rfl fun T _ ↦ Polynomial.natDegree_X_sub_C _
      _ = Fintype.card (PrimMat m) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  exact h1.trans_eq h2

private lemma eval_map_sum_mul_X_pow {S : Subalgebra ℤ ℂ} (P : ℕ → Polynomial S) (n : ℕ)
    (x : ℂ) :
    ((∑ k ∈ Finset.range n, P k * Polynomial.X ^ k).map (algebraMap S ℂ)).eval x =
      ∑ k ∈ Finset.range n, ((P k).map (algebraMap S ℂ)).eval x * x ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.map_add, Polynomial.eval_add, ih,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]

private lemma exists_poly_prod_j_sub_primMat {m : ℕ} (hm : 0 < m) :
    ∃ Q : Polynomial (integralClosure ℤ ℂ),
      ∀ z : ℍ, (Q.map (algebraMap (integralClosure ℤ ℂ) ℂ)).eval (TauCeti.ModularForm.j z) =
        ∏ T : PrimMat m, (TauCeti.ModularForm.j z -
          TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)) := by
  choose P hP using exists_poly_primMatPoly_coeff hm
  refine ⟨∑ k ∈ Finset.range (Fintype.card (PrimMat m) + 1), P k * Polynomial.X ^ k, fun z ↦ ?_⟩
  rw [eval_map_sum_mul_X_pow]
  have hev : (primMatPoly hm z).eval (TauCeti.ModularForm.j z) =
      ∑ k ∈ Finset.range (Fintype.card (PrimMat m) + 1),
        (primMatPoly hm z).coeff k * TauCeti.ModularForm.j z ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_primMatPoly_le hm z))
      (TauCeti.ModularForm.j z)
  have hprod_eval : (primMatPoly hm z).eval (TauCeti.ModularForm.j z) =
      ∏ T : PrimMat m, (TauCeti.ModularForm.j z -
        TauCeti.ModularForm.j (toGLIntMatrix (T.det_toMatrix_pos hm) • z)) := by
    simp only [primMatPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  rw [← hprod_eval, hev]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hP k z]

/-- **CM integrality of $j$**: if a primitive $2 \times 2$ integer matrix `M` of non-square
determinant $m > 0$ fixes $\tau \in \mathbb{H}$, then `IsIntegral ℤ (ModularForm.j τ)`. -/
theorem isIntegral_j_of_fixed_primMat {m : ℕ} (hm : 0 < m) (hnsq : ¬ IsSquare m)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = (m : ℤ)) (hprim : MatrixIsPrim M)
    {τ : ℍ} (hfix : toGLIntMatrix (M := M) (by rw [hdet]; exact_mod_cast hm) • τ = τ) :
    IsIntegral ℤ (TauCeti.ModularForm.j τ) := by
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  obtain ⟨Q, hQ_eval⟩ := exists_poly_prod_j_sub_primMat hm
  obtain ⟨L, u, hu_ne, hu_inv, hprod_lim⟩ := tendsto_prod_j_sub_primMat hm hnsq
  have hlc : (Q.map (algebraMap S ℂ)).leadingCoeff = u :=
    leadingCoeff_eq_of_tendsto_eval_j hm hu_ne (hprod_lim.congr fun z ↦ by rw [hQ_eval])
  let Qm : Polynomial S := Polynomial.C ⟨u⁻¹, hu_inv⟩ * Q
  have hmap : Qm.map (algebraMap S ℂ) = Polynomial.C u⁻¹ * Q.map (algebraMap S ℂ) := by
    rw [Polynomial.map_mul, Polynomial.map_C]; rfl
  have hQm_monic : Qm.Monic := by
    refine (show Function.Injective (algebraMap S ℂ) from Subtype.val_injective).monic_map_iff.mpr
      ?_
    rw [hmap, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc,
      inv_mul_cancel₀ hu_ne]
  have hQm_root : Polynomial.eval₂ (algebraMap S ℂ) (TauCeti.ModularForm.j τ) Qm = 0 := by
    rw [Polynomial.eval₂_eq_eval_map, hmap, Polynomial.eval_mul, Polynomial.eval_C, hQ_eval]
    let T₀ := primMatOfMatrix hm M hdet hprim
    obtain ⟨γ, hγ⟩ := exists_SL2Z_mul_primMatOfMatrix hm M hdet hprim
    have hT₀ : TauCeti.ModularForm.j (toGLIntMatrix (T₀.det_toMatrix_pos hm) • τ) =
        TauCeti.ModularForm.j τ := by
      have hgl : toGLIntMatrix (M := M) (by rw [hdet]; exact_mod_cast hm) =
          Matrix.SpecialLinearGroup.mapGL ℝ γ * toGLIntMatrix (T₀.det_toMatrix_pos hm) := by
        rw [← toGLIntMatrix_SL γ, ← toGLIntMatrix_mul]
        exact toGLIntMatrix_eq_of_eq hγ
      have hact : γ • (toGLIntMatrix (T₀.det_toMatrix_pos hm) • τ) = τ := by
        rw [sl2z_smul_eq_toGL γ, ← mul_smul, ← hgl, hfix]
      rw [← TauCeti.ModularForm.j_smul_SL2Z γ, hact]
    rw [Finset.prod_eq_zero (Finset.mem_univ T₀) (by rw [hT₀, sub_self]), mul_zero]
  exact isIntegral_trans (R := ℤ) (A := S) (TauCeti.ModularForm.j τ) ⟨Qm, hQm_monic, hQm_root⟩

end CMJIntegrality

end TauCeti
end
