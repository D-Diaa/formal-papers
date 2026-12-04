module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.GiventalAction
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DubrovinFrobeniusCohft
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Givental Symplectic $R$-Matrix Action, Quantization, and Conformal Dubrovin Uniqueness
Textbook foundation for Givental's twisted loop group, edge/dilaton cocycles, quantized Wick
operators, stable-graph CohFT action, Dubrovin's ODE, Dubrovin uniqueness, and Mumford's Hodge
$R$-matrix witness.
-/
@[expose] public section
open scoped Matrix
open PaperLib.AlgebraicGeometry Finset
namespace AlgebraicGeometry.ModuliCurveK3
universe u v w

/-! ### 1. Givental Upper-Triangular Twisted Loop Group and Symplectic Cocycles -/
section TwistedLoopGroup
private lemma matrix_mul_eq_one_comm {S : Type*} [CommRing S] {B : Type v} [Fintype B]
    [DecidableEq B] {A C : Matrix B B S} (h : A * C = 1) : C * A = 1 := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det C).mpr (Matrix.isUnit_det_of_left_inverse h)
  calc (u : Matrix B B S) * A
      = (u : Matrix B B S) * (A * (u : Matrix B B S)) * (↑u⁻¹ : Matrix B B S) := by
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, Units.mul_inv]
private lemma evalNegHom_involutive {R : Type u} [CommRing R] (f : PowerSeries R) :
    PowerSeries.evalNegHom (PowerSeries.evalNegHom f) = f := by
  ext n; simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  rw [← mul_assoc, ← mul_pow]; simp
private lemma map_evalNegHom_C {R : Type u} [CommRing R] {B : Type v} (M : Matrix B B R) :
    (M.map PowerSeries.C).map PowerSeries.evalNegHom = M.map PowerSeries.C := by
  ext i j n; cases n <;> simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
private lemma matrix_map_C_mul {R : Type u} [CommRing R] {B : Type v} [Fintype B]
    (M N : Matrix B B R) :
    (M * N).map (PowerSeries.C (R := R)) = M.map PowerSeries.C * N.map PowerSeries.C :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, map_sum]
private lemma matrix_map_C_one {R : Type u} [CommRing R] {B : Type v} [DecidableEq B] :
    (1 : Matrix B B R).map (PowerSeries.C (R := R)) = 1 :=
  Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
private lemma matrix_map_constantCoeff_mul {R : Type u} [CommRing R] {B : Type v} [Fintype B]
    (M N : Matrix B B (PowerSeries R)) :
    (M * N).map PowerSeries.constantCoeff =
      M.map PowerSeries.constantCoeff * N.map PowerSeries.constantCoeff := by
  ext i j; simp [Matrix.mul_apply, map_sum]
/-- **Givental upper-triangular twisted loop group element**
$R(z) = \mathrm{Id} + \sum_{k \ge 1} R_k z^k$ satisfying $R(-z)^{\mathsf{T}} \eta R(z) = \eta$. -/
@[ext] structure TwistedLoopElement (R : Type u) [CommRing R]
    (B : Type v) [Fintype B] [DecidableEq B] (η : Matrix B B R) where
  /-- Underlying formal power-series matrix $R(z) \in M_B(R\llbracket z \rrbracket)$. -/
  mat : Matrix B B (PowerSeries R)
  constantCoeff_mat : mat.map PowerSeries.constantCoeff = 1
  symplectic : (mat.map PowerSeries.evalNegHom)ᵀ * η.map PowerSeries.C * mat = η.map PowerSeries.C
namespace TwistedLoopElement
variable {R : Type u} [CommRing R] {B : Type v} [Fintype B] [DecidableEq B] {η : Matrix B B R}
/-- Explicit $\eta$-adjoint formal inverse $R^{-1}(z) = \eta^{-1} R(-z)^{\mathsf{T}} \eta$. -/
noncomputable def symplecticInv (R₀ : TwistedLoopElement R B η) : Matrix B B (PowerSeries R) :=
  η⁻¹.map PowerSeries.C * (R₀.mat.map PowerSeries.evalNegHom)ᵀ * η.map PowerSeries.C
@[simp, grind =] theorem symplecticInv_mul_mat (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) : R₀.symplecticInv * R₀.mat = 1 := by
  calc R₀.symplecticInv * R₀.mat
      = η⁻¹.map PowerSeries.C *
          ((R₀.mat.map PowerSeries.evalNegHom)ᵀ * η.map PowerSeries.C * R₀.mat) := by
        simp [symplecticInv, Matrix.mul_assoc]
    _ = 1 := by rw [R₀.symplectic, ← matrix_map_C_mul, hη.nonsing_inv_mul, matrix_map_C_one]
@[simp, grind =] theorem mat_mul_symplecticInv (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) : R₀.mat * R₀.symplecticInv = 1 :=
  matrix_mul_eq_one_comm (symplecticInv_mul_mat hη R₀)
@[simp, grind =] theorem constantCoeff_symplecticInv (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) : R₀.symplecticInv.map PowerSeries.constantCoeff = 1 := by
  have h1 := congrArg (fun M : Matrix B B (PowerSeries R) ↦ M.map PowerSeries.constantCoeff)
    (symplecticInv_mul_mat hη R₀)
  rw [matrix_map_constantCoeff_mul, R₀.constantCoeff_mat, Matrix.mul_one] at h1
  exact h1.trans (by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
theorem evalNegHom_transpose_symplecticInv (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) :
    (R₀.symplecticInv.map PowerSeries.evalNegHom)ᵀ =
      η.map PowerSeries.C * R₀.mat * η⁻¹.map PowerSeries.C := by
  have hmul : ∀ X Y : Matrix B B (PowerSeries R), (X * Y).map PowerSeries.evalNegHom =
        X.map PowerSeries.evalNegHom * Y.map PowerSeries.evalNegHom :=
    fun _ _ ↦ Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, map_sum]
  have hsym_η : (η.map (PowerSeries.C (R := R)))ᵀ = η.map PowerSeries.C :=
    Matrix.ext fun i j ↦ by simp [hη.isSymm.apply j i]
  have hsym_inv : (η⁻¹.map (PowerSeries.C (R := R)))ᵀ = η⁻¹.map PowerSeries.C :=
    Matrix.ext fun i j ↦ by simp [hη.isSymm_inv.apply j i]
  have hm2 : (R₀.mat.map PowerSeries.evalNegHom)ᵀ.map PowerSeries.evalNegHom = R₀.matᵀ :=
    Matrix.ext fun i j ↦ evalNegHom_involutive (R₀.mat j i)
  dsimp only [symplecticInv]
  rw [hmul, hmul, map_evalNegHom_C, map_evalNegHom_C, hm2, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hsym_η, hsym_inv, Matrix.mul_assoc]
noncomputable instance instOne : One (TwistedLoopElement R B η) where
  one := { mat := 1
           constantCoeff_mat := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
           symplectic := by
             have h1 : ((1 : Matrix B B (PowerSeries R)).map PowerSeries.evalNegHom)ᵀ = 1 :=
               Matrix.ext fun i j ↦ by
                 by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Eq.comm]
             rw [h1, Matrix.one_mul, Matrix.mul_one] }
noncomputable instance instInhabited : Inhabited (TwistedLoopElement R B η) := ⟨1⟩
@[simp, grind =] theorem one_mat : (1 : TwistedLoopElement R B η).mat = 1 := rfl
noncomputable instance instMul : Mul (TwistedLoopElement R B η) where
  mul R₁ R₂ := {
    mat := R₁.mat * R₂.mat
    constantCoeff_mat := by
      rw [matrix_map_constantCoeff_mul, R₁.constantCoeff_mat, R₂.constantCoeff_mat, Matrix.mul_one]
    symplectic := by
      have hmap : ((R₁.mat * R₂.mat).map PowerSeries.evalNegHom)ᵀ =
          (R₂.mat.map PowerSeries.evalNegHom)ᵀ * (R₁.mat.map PowerSeries.evalNegHom)ᵀ :=
        Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, mul_comm]
      calc ((R₁.mat * R₂.mat).map PowerSeries.evalNegHom)ᵀ * η.map PowerSeries.C *
            (R₁.mat * R₂.mat)
          = (R₂.mat.map PowerSeries.evalNegHom)ᵀ *
              ((R₁.mat.map PowerSeries.evalNegHom)ᵀ * η.map PowerSeries.C * R₁.mat) * R₂.mat := by
            rw [hmap]; simp only [Matrix.mul_assoc]
        _ = η.map PowerSeries.C := by rw [R₁.symplectic, R₂.symplectic] }
@[simp, grind =]
theorem mul_mat (R₁ R₂ : TwistedLoopElement R B η) : (R₁ * R₂).mat = R₁.mat * R₂.mat := rfl
@[simp] theorem symplecticInv_one (hη : IsPoincareMetric η) :
    (1 : TwistedLoopElement R B η).symplecticInv = 1 := by
  have h := symplecticInv_mul_mat hη (1 : TwistedLoopElement R B η)
  rwa [one_mat, Matrix.mul_one] at h
/-- Antihomomorphism law $(R_1 R_2)^{-1} = R_2^{-1} R_1^{-1}$ for `symplecticInv`. -/
theorem symplecticInv_mul (hη : IsPoincareMetric η) (R₁ R₂ : TwistedLoopElement R B η) :
    (R₁ * R₂).symplecticInv = R₂.symplecticInv * R₁.symplecticInv := by
  calc (R₁ * R₂).symplecticInv
      = (R₁ * R₂).symplecticInv * ((R₁.mat * R₂.mat) * (R₂.symplecticInv * R₁.symplecticInv)) := by
        rw [Matrix.mul_assoc R₁.mat, ← Matrix.mul_assoc R₂.mat, mat_mul_symplecticInv hη R₂,
          Matrix.one_mul, mat_mul_symplecticInv hη R₁, Matrix.mul_one]
    _ = R₂.symplecticInv * R₁.symplecticInv := by
        rw [← mul_mat, ← Matrix.mul_assoc, symplecticInv_mul_mat hη (R₁ * R₂), Matrix.one_mul]
noncomputable instance instInv [hη : Fact (IsPoincareMetric η)] :
    Inv (TwistedLoopElement R B η) where
  inv R₀ :=
    { mat := R₀.symplecticInv
      constantCoeff_mat := constantCoeff_symplecticInv hη.out R₀
      symplectic := by
        calc (R₀.symplecticInv.map PowerSeries.evalNegHom)ᵀ * η.map PowerSeries.C *
              R₀.symplecticInv
            = η.map PowerSeries.C * R₀.mat * (η⁻¹.map PowerSeries.C * η.map PowerSeries.C) *
                R₀.symplecticInv := by
              rw [evalNegHom_transpose_symplecticInv hη.out R₀]; simp only [Matrix.mul_assoc]
          _ = η.map PowerSeries.C := by
              rw [← matrix_map_C_mul, hη.out.nonsing_inv_mul, matrix_map_C_one, Matrix.mul_one,
                Matrix.mul_assoc, mat_mul_symplecticInv hη.out R₀, Matrix.mul_one] }
@[simp, grind =] theorem inv_mat [Fact (IsPoincareMetric η)] (R₀ : TwistedLoopElement R B η) :
    (R₀⁻¹).mat = R₀.symplecticInv := rfl
noncomputable instance instGroup [hη : Fact (IsPoincareMetric η)] :
    Group (TwistedLoopElement R B η) where
  mul_assoc _ _ _ := TwistedLoopElement.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := TwistedLoopElement.ext (Matrix.one_mul _)
  mul_one _ := TwistedLoopElement.ext (Matrix.mul_one _)
  inv_mul_cancel R₀ := TwistedLoopElement.ext (symplecticInv_mul_mat hη.out R₀)
/-- On the orthonormal metric $\eta = 1$, `symplecticInv` satisfies `IsSymplecticRMatrix`. -/
theorem isSymplecticRMatrix_symplecticInv (R₀ : TwistedLoopElement R B 1) :
    IsSymplecticRMatrix R₀.symplecticInv := by
  have h1 : Fact (IsPoincareMetric (1 : Matrix B B R)) := ⟨⟨Matrix.isSymm_one, by simp⟩⟩
  have hs := (R₀⁻¹).symplectic
  rw [inv_mat, matrix_map_C_one, Matrix.mul_one] at hs
  exact matrix_mul_eq_one_comm hs
end TwistedLoopElement
section Cocycles
variable {R : Type u} [CommRing R] {B : Type v} [Fintype B] [DecidableEq B]
/-- **Givental dilaton-shifted tail series** $T_R(z) = z(\mathrm{Id} - R^{-1}(z)) e_{b_0}$. -/
noncomputable def dilatonTailSeries {η : Matrix B B R} (R₀ : TwistedLoopElement R B η)
    (b₀ b : B) : PowerSeries R :=
  PowerSeries.X * ((1 : Matrix B B (PowerSeries R)) b b₀ - R₀.symplecticInv b b₀)
/-- Coefficient $T_{R, b, i} = [z^i]\, T_R(z)_b$ of `dilatonTailSeries`. -/
noncomputable def dilatonTailCoeff {η : Matrix B B R} (R₀ : TwistedLoopElement R B η) (b₀ b : B)
    (i : ℕ) : R := PowerSeries.coeff i (dilatonTailSeries R₀ b₀ b)
@[simp, grind =] theorem dilatonTailCoeff_zero {η : Matrix B B R} (R₀ : TwistedLoopElement R B η)
    (b₀ b : B) : dilatonTailCoeff R₀ b₀ b 0 = 0 := by simp [dilatonTailCoeff, dilatonTailSeries]
@[simp, grind =] theorem dilatonTailCoeff_one {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) (b₀ b : B) : dilatonTailCoeff R₀ b₀ b 1 = 0 := by
  rw [dilatonTailCoeff, dilatonTailSeries, Matrix.one_apply, show (1 : ℕ) = 0 + 1 from rfl,
    PowerSeries.coeff_succ_X_mul, map_sub]
  have hc := congrArg (fun M : Matrix B B R ↦ M b b₀) (R₀.constantCoeff_symplecticInv hη)
  by_cases hbb : b = b₀
  · subst hbb; simpa [Matrix.one_apply] using sub_eq_zero.mpr hc.symm
  · simpa [Matrix.one_apply, hbb] using sub_eq_zero.mpr hc.symm
@[simp, grind =] theorem dilatonTailCoeff_add_two {η : Matrix B B R} (R₀ : TwistedLoopElement R B η)
    (b₀ b : B) (k : ℕ) :
    dilatonTailCoeff R₀ b₀ b (k + 2) = -PowerSeries.coeff (k + 1) (R₀.symplecticInv b b₀) := by
  rw [dilatonTailCoeff, dilatonTailSeries, Matrix.one_apply, show k + 2 = (k + 1) + 1 from rfl,
    PowerSeries.coeff_succ_X_mul, map_sub]
  by_cases hbb : b = b₀ <;> simp [hbb]
@[simp, grind =] theorem dilatonTailSeries_one {η : Matrix B B R} (hη : IsPoincareMetric η)
    (b₀ b : B) : dilatonTailSeries (1 : TwistedLoopElement R B η) b₀ b = 0 := by
  simp [dilatonTailSeries, TwistedLoopElement.symplecticInv_one hη]
/-- **Twisted cocycle law for dilaton tails**:
$T_{R_1 R_2}(z) = T_{R_2}(z) + R_2^{-1}(z) T_{R_1}(z)$. -/
theorem dilatonTailSeries_mul {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₁ R₂ : TwistedLoopElement R B η) (b₀ b : B) :
    dilatonTailSeries (R₁ * R₂) b₀ b =
      dilatonTailSeries R₂ b₀ b + ∑ c : B, R₂.symplecticInv b c * dilatonTailSeries R₁ b₀ c := by
  simp only [dilatonTailSeries, TwistedLoopElement.symplecticInv_mul hη, Matrix.mul_apply]
  have hsum1 : ∑ c : B, R₂.symplecticInv b c * (1 : Matrix B B (PowerSeries R)) c b₀ =
      R₂.symplecticInv b b₀ := by
    rw [sum_eq_single b₀ (fun c _ hcb ↦ by simp [Matrix.one_apply_ne hcb])
      (fun h ↦ absurd (mem_univ b₀) h), Matrix.one_apply_eq, mul_one]
  let e1 : PowerSeries R := (1 : Matrix B B (PowerSeries R)) b b₀
  calc PowerSeries.X * (e1 - ∑ c : B, R₂.symplecticInv b c * R₁.symplecticInv c b₀)
      = PowerSeries.X * (e1 - R₂.symplecticInv b b₀) +
          PowerSeries.X * (∑ c : B, R₂.symplecticInv b c *
              (1 : Matrix B B (PowerSeries R)) c b₀ -
            ∑ c : B, R₂.symplecticInv b c * R₁.symplecticInv c b₀) := by rw [hsum1]; ring
    _ = _ := by rw [← sum_sub_distrib, mul_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
/-- **$\eta$-twisted Givental edge-bivector coefficient** $V_R^{\mu, \nu}(d_1, d_2)$. -/
noncomputable def twistedEdgeCoeff {η : Matrix B B R} (R₀ : TwistedLoopElement R B η)
    (μ ν : B) (d₁ d₂ : ℕ) : R :=
  ∑ j ∈ range (d₂ + 1), (-1 : R) ^ (j + 1) *
    ∑ α : B, ∑ β : B, PowerSeries.coeff (d₁ + j + 1) (R₀.symplecticInv μ α) * η⁻¹ α β *
      PowerSeries.coeff (d₂ - j) (R₀.symplecticInv ν β)
@[simp] theorem twistedEdgeCoeff_one_metric (R₀ : TwistedLoopElement R B 1) (μ ν : B) (d₁ d₂ : ℕ) :
    twistedEdgeCoeff R₀ μ ν d₁ d₂ =
      giventalEdgeCoeff R₀.symplecticInv μ ν d₁ d₂ := by
  rw [twistedEdgeCoeff, giventalEdgeCoeff_def, inv_one]
  refine sum_congr rfl fun j _ ↦ congrArg _ <| sum_congr rfl fun α _ ↦ ?_
  rw [sum_eq_single α (fun β _ hβα ↦ by simp [Matrix.one_apply_ne hβα.symm])
    (fun h ↦ absurd (mem_univ α) h), Matrix.one_apply_eq, mul_one]
/-- Coefficientwise $(w + z)$-multiplication operator on bivariate coefficient arrays. -/
def edgeDivStep {S : Type*} [AddCommMonoid S] (F : ℕ → ℕ → S) (m n : ℕ) : S :=
  (if 1 ≤ m then F (m - 1) n else 0) + (if 1 ≤ n then F m (n - 1) else 0)
/-- Injectivity of multiplication by $w + z$ on bivariate formal power-series arrays. -/
theorem edgeDivStep_injective {S : Type*} [AddCommGroup S] {F G : ℕ → ℕ → S}
    (h : ∀ m n : ℕ, edgeDivStep F m n = edgeDivStep G m n) : F = G := by
  let H : ℕ → ℕ → S := fun a b ↦ F a b - G a b
  have hH : ∀ m n : ℕ, edgeDivStep H m n = 0 := fun m n ↦ by
    have hmn : edgeDivStep F m n - edgeDivStep G m n = 0 := sub_eq_zero.mpr (h m n)
    dsimp only [edgeDivStep, H] at hmn ⊢
    by_cases hm : 1 ≤ m <;> by_cases hn : 1 ≤ n
    · simp only [hm, hn, ↓reduceIte] at hmn ⊢; abel_nf at hmn ⊢; exact hmn
    · simp only [hm, hn, ↓reduceIte] at hmn ⊢; abel_nf at hmn ⊢; exact hmn
    · simp only [hm, hn, ↓reduceIte] at hmn ⊢; abel_nf at hmn ⊢; exact hmn
    · simp only [hm, hn, ↓reduceIte]; abel
  have hall : ∀ a b : ℕ, H a b = 0 := by
    intro a; induction a with
    | zero => intro b; simpa [edgeDivStep] using hH 0 (b + 1)
    | succ a iha => intro b; simpa [edgeDivStep, iha (b + 1)] using hH (a + 1) (b + 1)
  funext a b; exact sub_eq_zero.mp (hall a b)
private lemma twisted_symplectic_inv_identity {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) :
    R₀.symplecticInv * η⁻¹.map PowerSeries.C * (R₀.symplecticInv.map PowerSeries.evalNegHom)ᵀ =
      η⁻¹.map PowerSeries.C := by
  calc R₀.symplecticInv * η⁻¹.map PowerSeries.C * (R₀.symplecticInv.map PowerSeries.evalNegHom)ᵀ
      = R₀.symplecticInv * (η⁻¹.map PowerSeries.C * η.map PowerSeries.C) * R₀.mat *
          η⁻¹.map PowerSeries.C := by
        rw [R₀.evalNegHom_transpose_symplecticInv hη]; simp only [Matrix.mul_assoc]
    _ = η⁻¹.map PowerSeries.C := by
        rw [← matrix_map_C_mul, hη.nonsing_inv_mul, matrix_map_C_one, Matrix.mul_one,
          R₀.symplecticInv_mul_mat hη, Matrix.one_mul]
private lemma twisted_alt_sum {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) (μ ν : B) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : R) ^ k *
        ∑ α : B, ∑ β : B, PowerSeries.coeff k (R₀.symplecticInv μ α) * η⁻¹ α β *
          PowerSeries.coeff (n - k) (R₀.symplecticInv ν β) =
      if n = 0 then η⁻¹ μ ν else 0 := by
  have hentry := congrArg (fun M : Matrix B B (PowerSeries R) ↦ PowerSeries.coeff n (M μ ν))
    (twisted_symplectic_inv_identity hη R₀)
  have hrhs : PowerSeries.coeff n ((η⁻¹.map (PowerSeries.C (R := R))) μ ν) =
      if n = 0 then η⁻¹ μ ν else 0 := by cases n <;> simp
  rw [hrhs] at hentry
  have hlhs : PowerSeries.coeff n
      ((R₀.symplecticInv * η⁻¹.map PowerSeries.C *
        (R₀.symplecticInv.map PowerSeries.evalNegHom)ᵀ) μ ν) =
      (-1 : R) ^ n * ∑ k ∈ range (n + 1), (-1 : R) ^ k *
        ∑ α : B, ∑ β : B, PowerSeries.coeff k (R₀.symplecticInv μ α) * η⁻¹ α β *
          PowerSeries.coeff (n - k) (R₀.symplecticInv ν β) := by
    rw [Matrix.mul_apply, map_sum]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, map_sum]
    have hterm : ∀ β α : B, PowerSeries.coeff n
        (R₀.symplecticInv μ α * PowerSeries.C (η⁻¹ α β) *
          PowerSeries.evalNegHom (R₀.symplecticInv ν β)) =
        ∑ k ∈ range (n + 1), (-1 : R) ^ (n - k) *
          (PowerSeries.coeff k (R₀.symplecticInv μ α) * η⁻¹ α β *
            PowerSeries.coeff (n - k) (R₀.symplecticInv ν β)) := fun β α ↦ by
      rw [show R₀.symplecticInv μ α * PowerSeries.C (η⁻¹ α β) *
          PowerSeries.evalNegHom (R₀.symplecticInv ν β) = PowerSeries.C (η⁻¹ α β) *
          (R₀.symplecticInv μ α * PowerSeries.evalNegHom (R₀.symplecticInv ν β)) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
          PowerSeries.coeff a (R₀.symplecticInv μ α) *
            PowerSeries.coeff b (PowerSeries.evalNegHom (R₀.symplecticInv ν β))), mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]; ring
    simp_rw [hterm]; rw [sum_comm (s := univ) (t := univ)]
    trans ∑ α : B, ∑ k ∈ range (n + 1), ∑ β : B, (-1 : R) ^ (n - k) *
        (PowerSeries.coeff k (R₀.symplecticInv μ α) * η⁻¹ α β *
          PowerSeries.coeff (n - k) (R₀.symplecticInv ν β))
    · exact sum_congr rfl fun _ _ ↦ sum_comm
    · rw [sum_comm, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsign : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
        rw [← Nat.sub_add_cancel hkn, pow_add, mul_assoc, ← mul_pow]; simp
      rw [← mul_assoc, hsign, mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  rw [hlhs] at hentry
  have hmul := congrArg (fun x : R ↦ (-1 : R) ^ n * x) hentry
  have hsq : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc, hsq, one_mul] at hmul; rw [hmul]; split_ifs with hn0 <;> simp [hn0]
/-- **Exact $(w + z)$-division theorem** for the $\eta$-twisted Givental edge bivector. -/
theorem twistedEdgeCoeff_mul_add {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) (μ ν : B) (m n : ℕ) :
    edgeDivStep (twistedEdgeCoeff R₀ μ ν) m n =
      (if m = 0 ∧ n = 0 then η⁻¹ μ ν else 0) -
        ∑ α : B, ∑ β : B, PowerSeries.coeff m (R₀.symplecticInv μ α) * η⁻¹ α β *
          PowerSeries.coeff n (R₀.symplecticInv ν β) := by
  let c : ℕ → ℕ → R := fun a b ↦ ∑ α : B, ∑ β : B,
    PowerSeries.coeff a (R₀.symplecticInv μ α) * η⁻¹ α β *
      PowerSeries.coeff b (R₀.symplecticInv ν β)
  change (if 1 ≤ m then twistedEdgeCoeff R₀ μ ν (m - 1) n else 0) +
      (if 1 ≤ n then twistedEdgeCoeff R₀ μ ν m (n - 1) else 0) =
    (if m = 0 ∧ n = 0 then η⁻¹ μ ν else 0) - c m n
  have h01 : ¬ (1 ≤ 0) := by omega
  cases m with
  | zero =>
    cases n with
    | zero =>
      have h0 := twisted_alt_sum hη R₀ μ ν 0; rw [sum_range_one] at h0
      simp only [pow_zero, one_mul, Nat.sub_zero, ↓reduceIte] at h0
      simp only [h01, ↓reduceIte, add_zero, and_self]; change (0 : R) = η⁻¹ μ ν - c 0 0
      rw [show c 0 0 = η⁻¹ μ ν from h0, sub_self]
    | succ b =>
      have hb := twisted_alt_sum hη R₀ μ ν (b + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hb; rw [sum_range_succ'] at hb
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at hb
      simp only [h01, ↓reduceIte, zero_add, Nat.le_add_left, Nat.add_sub_cancel, Nat.succ_ne_zero,
        and_false, zero_sub, twistedEdgeCoeff]
      exact eq_neg_of_add_eq_zero_left hb
  | succ a =>
    cases n with
    | zero => simp [h01, twistedEdgeCoeff, c]
    | succ b =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
        zero_sub, twistedEdgeCoeff]; rw [sum_range_succ']
      have hcancel : (∑ j ∈ range (b + 1), (-1 : R) ^ (j + 1 + 1) *
            c (a + (j + 1) + 1) (b + 1 - (j + 1))) +
          ∑ j ∈ range (b + 1), (-1 : R) ^ (j + 1) * c (a + 1 + j + 1) (b - j) = 0 := by
        rw [← sum_add_distrib]; exact sum_eq_zero fun j _ ↦ by
          rw [show a + (j + 1) + 1 = a + 1 + j + 1 by omega,
            show b + 1 - (j + 1) = b - j by omega, pow_succ]; ring
      change (∑ j ∈ range (b + 1), (-1 : R) ^ (j + 1 + 1) *
            c (a + (j + 1) + 1) (b + 1 - (j + 1))) +
          (-1 : R) ^ (0 + 1) * c (a + 0 + 1) (b + 1 - 0) +
          ∑ j ∈ range (b + 1), (-1 : R) ^ (j + 1) * c (a + 1 + j + 1) (b - j) = -c (a + 1) (b + 1)
      rw [add_right_comm, hcancel, zero_add]; simp
@[simp, grind =]
theorem twistedEdgeCoeff_one {η : Matrix B B R} (hη : IsPoincareMetric η) (μ ν : B) (d₁ d₂ : ℕ) :
    twistedEdgeCoeff (1 : TwistedLoopElement R B η) μ ν d₁ d₂ = 0 := by
  suffices h0 : twistedEdgeCoeff (1 : TwistedLoopElement R B η) μ ν = fun _ _ ↦ 0 from
    congrFun (congrFun h0 d₁) d₂
  refine edgeDivStep_injective fun m n ↦ ?_
  rw [twistedEdgeCoeff_mul_add hη, TwistedLoopElement.symplecticInv_one hη]
  have hsum : (∑ α : B, ∑ β : B,
      PowerSeries.coeff m ((1 : Matrix B B (PowerSeries R)) μ α) * η⁻¹ α β *
        PowerSeries.coeff n ((1 : Matrix B B (PowerSeries R)) ν β)) =
      if m = 0 ∧ n = 0 then η⁻¹ μ ν else 0 := by
    rw [sum_eq_single μ (fun α _ hα ↦ sum_eq_zero fun β _ ↦ by simp [Matrix.one_apply_ne hα.symm])
      (fun h ↦ absurd (mem_univ μ) h)]
    rw [sum_eq_single ν (fun β _ hβ ↦ by simp [Matrix.one_apply_ne hβ.symm])
      (fun h ↦ absurd (mem_univ ν) h)]
    cases m <;> cases n <;> simp [Matrix.one_apply_eq, PowerSeries.coeff_one]
  rw [hsum, sub_self]; simp [edgeDivStep]
/-- **Symmetry of the $\eta$-twisted Givental edge bivector**:
$V_R^{\mu, \nu}(d_1, d_2) = V_R^{\nu, \mu}(d_2, d_1)$. -/
theorem twistedEdgeCoeff_symm {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η) (μ ν : B) (d₁ d₂ : ℕ) :
    twistedEdgeCoeff R₀ μ ν d₁ d₂ = twistedEdgeCoeff R₀ ν μ d₂ d₁ := by
  suffices hS : twistedEdgeCoeff R₀ μ ν = fun a b ↦ twistedEdgeCoeff R₀ ν μ b a from
    congrFun (congrFun hS d₁) d₂
  refine edgeDivStep_injective fun m n ↦ ?_
  have hswap : edgeDivStep (fun a b ↦ twistedEdgeCoeff R₀ ν μ b a) m n =
      edgeDivStep (twistedEdgeCoeff R₀ ν μ) n m := add_comm _ _
  rw [hswap, twistedEdgeCoeff_mul_add hη R₀ μ ν m n, twistedEdgeCoeff_mul_add hη R₀ ν μ n m]
  have h1 : (if m = 0 ∧ n = 0 then η⁻¹ μ ν else 0) = if n = 0 ∧ m = 0 then η⁻¹ ν μ else 0 := by
    by_cases hmn : m = 0 ∧ n = 0
    · rw [ite_eq_left hmn, ite_eq_left hmn.symm, hη.isSymm_inv.apply μ ν]
    · rw [ite_eq_right hmn, ite_eq_right (mt And.symm hmn)]
  have h2 : (∑ α : B, ∑ β : B, PowerSeries.coeff m (R₀.symplecticInv μ α) * η⁻¹ α β *
      PowerSeries.coeff n (R₀.symplecticInv ν β)) =
      ∑ α : B, ∑ β : B, PowerSeries.coeff n (R₀.symplecticInv ν α) * η⁻¹ α β *
        PowerSeries.coeff m (R₀.symplecticInv μ β) := by
    rw [sum_comm]; refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
    rw [hη.isSymm_inv.apply α β]; ring
  rw [h1, h2]
end Cocycles
end TwistedLoopGroup

/-! ### 2. Quantized Quadratic-Hamiltonian Operators and Loop-Space Affine Action -/
section QuantizedAction
private lemma sum4_swap {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (f : α → α → α → α → M) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d) =
      ∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, f a b c d := by
  trans ∑ a : α, ∑ c : α, ∑ b : α, ∑ d : α, f a b c d
  · exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [sum_comm]; refine sum_congr rfl fun c _ ↦ ?_
  trans ∑ a : α, ∑ d : α, ∑ b : α, f a b c d
  · exact sum_congr rfl fun _ _ ↦ sum_comm
  exact sum_comm
/-- Second-order quantized quadratic-Hamiltonian Wick operator on `MvPolynomial (B × Fin D) R`. -/
noncomputable def wickDelta {R : Type u} [CommRing R] [Algebra ℚ R] {B : Type v} [Fintype B]
    {D : ℕ} (V : B → B → ℕ → ℕ → R) :
    MvPolynomial (B × Fin D) R →ₗ[R] MvPolynomial (B × Fin D) R where
  toFun P := algebraMap ℚ R (1 / 2 : ℚ) • ∑ x : B × Fin D, ∑ y : B × Fin D,
    V x.1 y.1 x.2.1 y.2.1 • MvPolynomial.pderiv x (MvPolynomial.pderiv y P)
  map_add' _ _ := by simp only [map_add, smul_add, sum_add_distrib]
  map_smul' r _ := by
    simp only [RingHom.id_apply, Derivation.map_smul, smul_comm _ r, Finset.smul_sum]
/-- Commutativity $[\Delta_{V_1}, \Delta_{V_2}] = 0$ of quantized quadratic Wick operators. -/
theorem wickDelta_comm {R : Type u} [CommRing R] [Algebra ℚ R] {B : Type v} [Fintype B]
    {D : ℕ} (V₁ V₂ : B → B → ℕ → ℕ → R) (P : MvPolynomial (B × Fin D) R) :
    wickDelta V₁ (wickDelta V₂ P) = wickDelta V₂ (wickDelta V₁ P) := by
  dsimp only [wickDelta, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Derivation.map_smul, map_sum, Finset.smul_sum]
  rw [sum4_swap]
  refine sum_congr rfl fun x₂ _ ↦ sum_congr rfl fun y₂ _ ↦
    sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun y₁ _ ↦ ?_
  rw [MvPolynomial.pderiv_comm y₁ x₂, MvPolynomial.pderiv_comm x₁ x₂,
    MvPolynomial.pderiv_comm y₁ y₂, MvPolynomial.pderiv_comm x₁ y₂]
  simp only [smul_smul]; congr 1; ring
/-- All-orders Givental loop-space affine transformation
$(\Psi_{R, b_0} \mathbf{q})(z) = R^{-1}(z) \mathbf{q}(z) + T_R(z)$ on $V\llbracket z \rrbracket$. -/
noncomputable def loopAffineAction {R : Type u} [CommRing R] {B : Type v} [Fintype B]
    [DecidableEq B] {η : Matrix B B R} (R₀ : TwistedLoopElement R B η) (b₀ : B)
    (q : B → PowerSeries R) : B → PowerSeries R :=
  fun μ ↦ dilatonTailSeries R₀ b₀ μ + ∑ ν : B, R₀.symplecticInv μ ν * q ν
@[simp]
theorem loopAffineAction_one {R : Type u} [CommRing R] {B : Type v} [Fintype B] [DecidableEq B]
    {η : Matrix B B R} (hη : IsPoincareMetric η) (b₀ : B) (q : B → PowerSeries R) :
    loopAffineAction (1 : TwistedLoopElement R B η) b₀ q = q := by
  ext μ; simp only [loopAffineAction, dilatonTailSeries_one hη, zero_add,
    TwistedLoopElement.symplecticInv_one hη]
  rw [sum_eq_single μ (fun ν _ hν ↦ by simp [Matrix.one_apply_ne hν.symm])
    (fun h ↦ absurd (mem_univ μ) h), Matrix.one_apply_eq, one_mul]
/-- Contravariant loop-space composition
$\Psi_{R_1 R_2, b_0}(\mathbf{q}) = \Psi_{R_2, b_0}(\Psi_{R_1, b_0}(\mathbf{q}))$. -/
theorem loopAffineAction_mul {R : Type u} [CommRing R] {B : Type v} [Fintype B] [DecidableEq B]
    {η : Matrix B B R} (hη : IsPoincareMetric η)
    (R₁ R₂ : TwistedLoopElement R B η) (b₀ : B) (q : B → PowerSeries R) :
    loopAffineAction (R₁ * R₂) b₀ q = loopAffineAction R₂ b₀ (loopAffineAction R₁ b₀ q) := by
  ext μ
  simp only [loopAffineAction, dilatonTailSeries_mul hη, TwistedLoopElement.symplecticInv_mul hη,
    Matrix.mul_apply, mul_add, sum_add_distrib]
  have hmul : (∑ ν : B, (∑ α : B, R₂.symplecticInv μ α * R₁.symplecticInv α ν) * q ν) =
      ∑ α : B, R₂.symplecticInv μ α * ∑ ν : B, R₁.symplecticInv α ν * q ν := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact sum_comm
  rw [hmul, add_assoc]
end QuantizedAction

/-! ### 3. Labeled Stable Dual Graphs, Tautological Curve Cohomology, and `giventalRAction` -/
section CohFTGraphAction
/-- Canonical enumeration of flags `Fin n ⊕ (Fin e × Fin 2) ≃ Fin (n + e * 2)`. -/
def flagEquivFin (n e : ℕ) : (Fin n ⊕ (Fin e × Fin 2)) ≃ Fin (n + e * 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv
/-- Single-step neighbor expansion of a vertex subset `S ⊆ Fin v` along `ep`. -/
def stepReach {v e : ℕ} (ep : Fin e → Fin 2 → Fin v) (S : Finset (Fin v)) : Finset (Fin v) :=
  S ∪ univ.filter fun y ↦ ∃ x ∈ S, ∃ ed : Fin e,
    (ep ed 0 = x ∧ ep ed 1 = y) ∨ (ep ed 1 = x ∧ ep ed 0 = y)
/-- Computable reachability test on `Fin v` along `ep`. -/
def isGraphConnectedBool {v e : ℕ} (ep : Fin e → Fin 2 → Fin v) : Bool :=
  if hv : 0 < v then decide ((stepReach ep)^[v] {⟨0, hv⟩} = univ) else false
/-- Incident vertex of flag `f : Fin (n + e * 2)` on raw graph tuple `(ep, mk)`. -/
def rawFlagVertex {v e n : ℕ} (ep : Fin e → Fin 2 → Fin v) (mk : Fin n → Fin v)
    (f : Fin (n + e * 2)) : Fin v :=
  match (flagEquivFin n e).symm f with
  | .inl i => mk i
  | .inr (ed, br) => ep ed br
/-- Ordered `Finset` of flags in `Fin (n + e * 2)` incident to vertex `x : Fin v`. -/
def rawVertexFlags {v e n : ℕ} (ep : Fin e → Fin 2 → Fin v) (mk : Fin n → Fin v) (x : Fin v) :
    Finset (Fin (n + e * 2)) := univ.filter fun f ↦ rawFlagVertex ep mk f = x
/-- **Labeled stable dual graph** on `Fin v`, `Fin e`, markings `Fin n`, and genus `g`. -/
@[ext] structure LabeledStableGraph (v e g n : ℕ) where
  /-- Incidence map sending each edge and half-edge branch to its endpoint vertex. -/
  endpoint : Fin e → Fin 2 → Fin v
  /-- Bounded geometric genus `g(x) ≤ g` of each vertex `x : Fin v`. -/
  genusFin : Fin v → Fin (g + 1)
  /-- Vertex assignment of each external leg `i : Fin n`. -/
  marking : Fin n → Fin v
  connected_bool : isGraphConnectedBool endpoint = true
  vertex_stable : ∀ x : Fin v, 2 < 2 * (genusFin x).1 + (rawVertexFlags endpoint marking x).card
  arith_genus_eq : (∑ x : Fin v, (genusFin x).1) + e + 1 = g + v
namespace LabeledStableGraph
/-- Geometric genus `g(x)` of vertex `x` as a natural number. -/
def genus {v e g n : ℕ} (Γ : LabeledStableGraph v e g n) (x : Fin v) : ℕ := (Γ.genusFin x).1
/-- Finite set of flags in `Fin (n + e * 2)` incident to vertex `x`. -/
def flags {v e g n : ℕ} (Γ : LabeledStableGraph v e g n) (x : Fin v) : Finset (Fin (n + e * 2)) :=
  rawVertexFlags Γ.endpoint Γ.marking x
/-- Total flag valence `n(x)` of vertex `x`. -/
def flagCard {v e g n : ℕ} (Γ : LabeledStableGraph v e g n) (x : Fin v) : ℕ := (Γ.flags x).card
/-- Expected complex moduli dimension `3 * g(x) + n(x) - 3` at vertex `x`. -/
def moduliDim {v e g n : ℕ} (Γ : LabeledStableGraph v e g n) (x : Fin v) : ℕ :=
  3 * Γ.genus x + Γ.flagCard x - 3
end LabeledStableGraph
/-- Computable `Finset` of all `LabeledStableGraph v e g n` structures. -/
def labeledStableGraphs (v e g n : ℕ) : Finset (LabeledStableGraph v e g n) :=
  (univ.filter fun raw : (Fin e → Fin 2 → Fin v) × (Fin v → Fin (g + 1)) × (Fin n → Fin v) ↦
    isGraphConnectedBool raw.1 = true ∧
      (∀ x : Fin v, 2 < 2 * (raw.2.1 x).1 + (rawVertexFlags raw.1 raw.2.2 x).card) ∧
      (∑ x : Fin v, (raw.2.1 x).1) + e + 1 = g + v).attach.map
    ⟨fun a ↦
      have hm := (mem_filter.mp a.2).2
      ⟨a.1.1, a.1.2.1, a.1.2.2, hm.1, hm.2.1, hm.2.2⟩,
     fun _ _ heq ↦ Subtype.ext <| Prod.ext (congrArg LabeledStableGraph.endpoint heq) <|
      Prod.ext (congrArg LabeledStableGraph.genusFin heq) (congrArg LabeledStableGraph.marking heq)⟩
/-- Unique smooth `(v = 1, e = 0)` labeled stable graph for `2 < 2 * g + n`. -/
def smoothLabeledGraph {g n : ℕ} (hs : 2 < 2 * g + n) : LabeledStableGraph 1 0 g n where
  endpoint := Fin.elim0
  genusFin _ := ⟨g, Nat.lt_succ_self g⟩
  marking _ := 0
  connected_bool := by
    simp only [isGraphConnectedBool, Nat.zero_lt_one, ↓reduceDIte, Function.iterate_one,
      decide_eq_true_eq]
    ext y; simp [stepReach, Fin.eq_zero y]
  vertex_stable x := by
    have huniv : rawVertexFlags (Fin.elim0 : Fin 0 → Fin 2 → Fin 1)
        (fun _ : Fin n ↦ (0 : Fin 1)) x = univ := by
      ext f; simp [rawVertexFlags, Subsingleton.elim (rawFlagVertex _ _ f) x]
    rw [huniv, card_univ, Fintype.card_fin, Nat.zero_mul, add_zero]; exact hs
  arith_genus_eq := by simp
theorem smoothLabeledGraph_flags {g n : ℕ} (hs : 2 < 2 * g + n) (x : Fin 1) :
    (smoothLabeledGraph hs).flags x = univ := by
  ext f; simp [LabeledStableGraph.flags, rawVertexFlags, Subsingleton.elim (rawFlagVertex _ _ f) x]
theorem smoothLabeledGraph_flagCard {g n : ℕ} (hs : 2 < 2 * g + n) (x : Fin 1) :
    (smoothLabeledGraph hs).flagCard x = n := by
  simp [LabeledStableGraph.flagCard, smoothLabeledGraph_flags]
/-- Canonical order bijection between flags of `smoothLabeledGraph hs` and `Fin n`. -/
def smoothFlagEquiv {g n : ℕ} (hs : 2 < 2 * g + n) :
    Fin ((smoothLabeledGraph hs).flagCard 0) ≃ Fin n :=
  finCongr (smoothLabeledGraph_flagCard hs 0)
private lemma labeledStableGraphs_zero_edges_of_two_le {v g n : ℕ} (hv : 2 ≤ v) :
    labeledStableGraphs v 0 g n = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun Γ _ ↦ ?_
  have hc := Γ.connected_bool
  simp only [isGraphConnectedBool, show 0 < v by omega, ↓reduceDIte, decide_eq_true_eq] at hc
  have hstep : ∀ S : Finset (Fin v), stepReach Γ.endpoint S = S := fun S ↦ by
    ext y; simp [stepReach]
  have hiter : ∀ k : ℕ, (stepReach Γ.endpoint)^[k] ({⟨0, by omega⟩} : Finset (Fin v)) =
      {⟨0, by omega⟩} := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
  rw [hiter v] at hc
  have h1 : (⟨1, by omega⟩ : Fin v) ∈ (univ : Finset (Fin v)) := mem_univ _
  rw [← hc, mem_singleton, Fin.ext_iff] at h1; exact Nat.one_ne_zero h1
private lemma labeledStableGraphs_one_zero {g n : ℕ} (hs : 2 < 2 * g + n) :
    labeledStableGraphs 1 0 g n = {smoothLabeledGraph hs} := by
  ext Γ; rw [mem_singleton]
  refine ⟨fun _ ↦ LabeledStableGraph.ext (funext fun x ↦ x.elim0) (funext fun x ↦ ?_)
    (funext fun _ ↦ Subsingleton.elim _ _), fun h ↦ ?_⟩
  · have ha := Γ.arith_genus_eq; rw [Fin.sum_univ_one] at ha
    rw [Fin.eq_zero x]; exact Fin.ext (by simp [smoothLabeledGraph]; omega)
  · subst h; simp only [labeledStableGraphs, mem_map, mem_attach, true_and, Subtype.exists]
    exact ⟨((smoothLabeledGraph hs).endpoint, (smoothLabeledGraph hs).genusFin,
      (smoothLabeledGraph hs).marking),
      mem_filter.mpr ⟨mem_univ _, (smoothLabeledGraph hs).connected_bool,
        (smoothLabeledGraph hs).vertex_stable, (smoothLabeledGraph hs).arith_genus_eq⟩, rfl⟩
/-- **Tautological curve cohomology operad** $R^\bullet(\overline{\mathcal{M}}_{g, n}; R)$ with
cotangent $\psi$-classes, degree projections, and forgetful and stratum pushforwards. -/
structure TautologicalCurveCohomology (R : Type u) [CommRing R] [Algebra ℚ R]
    extends ModuliCurveCohomology.{u, w} R where
  /-- Cotangent line Chern class $\psi_i \in R^1(\overline{\mathcal{M}}_{g, n}; R)$ at leg `i`. -/
  psiClass : ∀ g n, Fin n → carrier g n
  /-- Projection onto complex cohomological degree `d` ($H^{2d}$). -/
  cohDeg : ∀ g n (_ : ℕ), carrier g n →ₗ[R] carrier g n
  /-- Gysin pushforward along the morphism forgetting the last `k` marked points. -/
  forgetPush : ∀ g n (k : ℕ), carrier g (n + k) →ₗ[R] carrier g n
  /-- Pushforward along the clutching morphism of a labeled stable graph `Γ`. -/
  stratumPush : ∀ {v e g n : ℕ} (Γ : LabeledStableGraph v e g n),
    ((x : Fin v) → carrier (Γ.genus x) (Γ.flagCard x)) → carrier g n
  degZeroProj_psiClass : ∀ g n (i : Fin n), degZeroProj g n (psiClass g n i) = 0
  psiClass_zero_three : ∀ i : Fin 3, psiClass 0 3 i = 0
  topIntegral_psiClass_prod : ∀ g n, 2 < 2 * g + n → ∀ d : Fin n → ℕ,
    topIntegral g n (∏ i : Fin n, psiClass g n i ^ (d i)) =
      algebraMap ℚ R (wittenKontsevichPsiFun g d)
  cohDeg_sum : ∀ g n, 2 < 2 * g + n → ∀ x : carrier g n,
    ∑ d ∈ range (3 * g + n - 2), cohDeg g n d x = x
  cohDeg_zero : ∀ g n, 2 < 2 * g + n → ∀ x : carrier g n,
    cohDeg g n 0 x = algebraMap R (carrier g n) (degZeroProj g n x)
  forgetPush_zero : ∀ g n (x : carrier g (n + 0)), forgetPush g n 0 x = x
  topIntegral_forgetPush : ∀ g n (k : ℕ) (x : carrier g (n + k)),
    topIntegral g n (forgetPush g n k x) = topIntegral g (n + k) x
  stratumPush_smooth : ∀ {g n : ℕ} (hs : 2 < 2 * g + n)
    (α : (x : Fin 1) → carrier ((smoothLabeledGraph hs).genus x)
      ((smoothLabeledGraph hs).flagCard x)),
    stratumPush (smoothLabeledGraph hs) α = reindexPullback (smoothFlagEquiv hs) (α 0)
  degZeroProj_stratumPush_edge_pos : ∀ {v e g n : ℕ}, 1 ≤ e →
    ∀ (Γ : LabeledStableGraph v e g n)
      (α : (x : Fin v) → carrier (Γ.genus x) (Γ.flagCard x)), degZeroProj g n (stratumPush Γ α) = 0
  topIntegral_stratumPush : ∀ {v e g n : ℕ} (Γ : LabeledStableGraph v e g n)
    (α : (x : Fin v) → carrier (Γ.genus x) (Γ.flagCard x)),
    topIntegral g n (stratumPush Γ α) = ∏ x : Fin v, topIntegral (Γ.genus x) (Γ.flagCard x) (α x)
  tautological_span : ∀ g n, 2 < 2 * g + n → ∀ y : carrier g n, y ∈ Submodule.span R
      {z : carrier g n | ∃ (v e : ℕ) (Γ : LabeledStableGraph v e g n)
        (d : (x : Fin v) → Fin (Γ.flagCard x) → ℕ),
        z = stratumPush Γ (fun x ↦ ∏ j : Fin (Γ.flagCard x),
          psiClass (Γ.genus x) (Γ.flagCard x) j ^ (d x j))}
section ActionDef
variable {R : Type u} [CommRing R] [Algebra ℚ R]
  (M : TautologicalCurveCohomology.{u, w} R)
  {B : Type v} [Fintype B] [DecidableEq B] {η : Matrix B B R} {b₀ : B}
/-- Vertex cohomology contribution inside `giventalRAction` at vertex `x : Fin v`. -/
noncomputable def giventalCohFTVertexClass (R₀ : TwistedLoopElement R B η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀)
    {v e g n : ℕ} (Γ : LabeledStableGraph v e g n) (x : Fin v)
    (lbl : Fin (n + e * 2) → B) (A : Fin (n + e * 2) → ℕ) :
    M.carrier (Γ.genus x) (Γ.flagCard x) :=
  let emb := (Γ.flags x).orderEmbOfFin rfl
  let dmax := Γ.moduliDim x
  (∏ j : Fin (Γ.flagCard x), M.psiClass (Γ.genus x) (Γ.flagCard x) j ^ A (emb j)) *
    ∑ k ∈ range (dmax + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) •
        M.forgetPush (Γ.genus x) (Γ.flagCard x) k
          (∑ deg ∈ Fintype.piFinset (fun _ : Fin k ↦ Ico 2 (dmax + 2)), ∑ tb : Fin k → B,
              ((∏ r : Fin k, dilatonTailCoeff R₀ b₀ (tb r) (deg r)) •
                (∏ r : Fin k,
                  M.psiClass (Γ.genus x) (Γ.flagCard x + k) (Fin.natAdd (Γ.flagCard x) r) ^
                    (deg r)) *
                Ω.correlator (Γ.genus x) (Γ.flagCard x + k)
                  (Fin.append (fun j ↦ lbl (emb j)) tb)))
/-- **Givental stable-graph $R$-matrix action** $(R_0 . \Omega)_{g, n}$ in
$R^\bullet(\overline{\mathcal{M}}_{g, n}; R)$. -/
noncomputable def giventalRAction (R₀ : TwistedLoopElement R B η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀)
    (g n : ℕ) (c : Fin n → B) : M.carrier g n :=
  if 2 < 2 * g + n then
    ∑ v ∈ Icc 1 (2 * g + n - 2), ∑ e ∈ range (3 * g + n - 2),
        algebraMap ℚ R (((v.factorial * e.factorial * 2 ^ e : ℕ) : ℚ)⁻¹) •
          ∑ Γ ∈ labeledStableGraphs v e g n, ∑ A ∈ Fintype.piFinset (fun f : Fin (n + e * 2) ↦
                range (Γ.moduliDim (rawFlagVertex Γ.endpoint Γ.marking f) + 1)),
              ∑ lbl : Fin (n + e * 2) → B, ((∏ i : Fin n,
                    PowerSeries.coeff (A (flagEquivFin n e (.inl i)))
                      (R₀.symplecticInv (lbl (flagEquivFin n e (.inl i))) (c i))) *
                  ∏ ed : Fin e, twistedEdgeCoeff R₀
                      (lbl (flagEquivFin n e (.inr (ed, 0))))
                      (lbl (flagEquivFin n e (.inr (ed, 1))))
                      (A (flagEquivFin n e (.inr (ed, 0))))
                      (A (flagEquivFin n e (.inr (ed, 1))))) •
                  M.stratumPush Γ (fun x ↦ giventalCohFTVertexClass M R₀ Ω Γ x lbl A)
  else 0
@[simp, grind =] theorem giventalRAction_unstable (R₀ : TwistedLoopElement R B η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀)
    {g n : ℕ} (hu : 2 * g + n ≤ 2) (c : Fin n → B) :
    giventalRAction M R₀ Ω g n c = 0 :=
  ite_eq_right (by omega)
private lemma smooth_flagEquivFin_inl {n : ℕ} (i : Fin n) :
    flagEquivFin n 0 (.inl i) = Fin.cast (Nat.add_zero n).symm i := by
  ext; suffices ((finSumFinEquiv (m := n) (n := 0 * 2) (.inl i)) : ℕ) = i.1 by
    simpa [flagEquivFin] using this
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd]
private lemma smooth_orderEmbOfFin_val {g n : ℕ} (hs : 2 < 2 * g + n)
    (j : Fin ((smoothLabeledGraph hs).flagCard 0)) :
    (((smoothLabeledGraph hs).flags 0).orderEmbOfFin rfl j : Fin (n + 0 * 2)).1 = j.1 := by
  let s := (smoothLabeledGraph hs).flags 0
  have hs_mem : ∀ x : Fin (n + 0 * 2), x ∈ s := fun x ↦ by
    dsimp [s]; rw [smoothLabeledGraph_flags]; exact mem_univ x
  have hcard : s.card = n + 0 * 2 := by simp [s, smoothLabeledGraph_flags]
  have heq : (s.orderEmbOfFin rfl : Fin s.card → Fin (n + 0 * 2)) = finCongr hcard :=
    (Finset.orderEmbOfFin_unique (s := s) rfl (fun i ↦ hs_mem _) (fun _ _ hab ↦ hab)).symm
  exact congrArg Fin.val (congrFun heq j)
private lemma smooth_zero_flag_eval {g n : ℕ} (hs : 2 < 2 * g + n) (hη : IsPoincareMetric η)
    (R₀ : TwistedLoopElement R B η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀) (c : Fin n → B)
    (hk0 : ∀ k : ℕ, 1 ≤ k → k ≤ (smoothLabeledGraph hs).moduliDim 0 →
      ∀ (deg : Fin k → ℕ) (tb : Fin k → B),
        (∏ r : Fin k, dilatonTailCoeff R₀ b₀ (tb r) (deg r)) = 0) :
    (∑ lbl : Fin (n + 0 * 2) → B, ((∏ i : Fin n, PowerSeries.coeff 0
          (R₀.symplecticInv (lbl (flagEquivFin n 0 (.inl i))) (c i))) *
        ∏ ed : Fin 0, twistedEdgeCoeff R₀
          (lbl (flagEquivFin n 0 (.inr (ed, 0)))) (lbl (flagEquivFin n 0 (.inr (ed, 1)))) 0 0) •
        M.stratumPush (smoothLabeledGraph hs)
          (fun x ↦ giventalCohFTVertexClass M R₀ Ω (smoothLabeledGraph hs) x lbl 0)) =
      Ω.correlator g n c := by
  have hc0 : ∀ a b : B, PowerSeries.coeff 0 (R₀.symplecticInv a b) = if a = b then 1 else 0 := by
    intro a b
    simpa [Matrix.one_apply] using
      congrArg (fun X : Matrix B B R ↦ X a b) (R₀.constantCoeff_symplecticInv hη)
  let lbl₀ : Fin (n + 0 * 2) → B := fun f ↦ c (Fin.cast (Nat.add_zero n) f)
  rw [sum_eq_single lbl₀ (fun lbl _ hlbl ↦ ?_) (fun h ↦ absurd (mem_univ lbl₀) h)]
  · have hleg1 : (∏ i : Fin n, PowerSeries.coeff 0
        (R₀.symplecticInv (lbl₀ (flagEquivFin n 0 (.inl i))) (c i))) = 1 :=
      prod_eq_one fun i _ ↦ by rw [smooth_flagEquivFin_inl, hc0]; simp [lbl₀]
    rw [hleg1, Fintype.prod_empty, mul_one, one_smul, M.stratumPush_smooth hs]
    have hvtx : giventalCohFTVertexClass M R₀ Ω (smoothLabeledGraph hs) 0 lbl₀ 0 =
        Ω.correlator g ((smoothLabeledGraph hs).flagCard 0) (c ∘ smoothFlagEquiv hs) := by
      dsimp only [giventalCohFTVertexClass]
      simp only [Pi.zero_apply, pow_zero, prod_const_one, one_mul]
      rw [sum_eq_single 0 (fun k hk hne ↦ ?_)
        (fun h ↦ absurd (mem_range.mpr (Nat.zero_lt_succ _)) h)]
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul]
        have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦
            Ico 2 ((smoothLabeledGraph hs).moduliDim 0 + 2)) = {Fin.elim0} := by
          ext f; simp only [Fintype.mem_piFinset, mem_singleton]
          exact ⟨fun _ ↦ funext fun x ↦ x.elim0, fun _ x ↦ x.elim0⟩
        have htb0 : (univ : Finset (Fin 0 → B)) = {Fin.elim0} := by
          ext f; simp only [mem_univ, mem_singleton, true_iff]; exact funext fun x ↦ x.elim0
        rw [hpi0, sum_singleton, htb0, sum_singleton]
        simp only [Fintype.prod_empty, one_smul, one_mul, M.forgetPush_zero]
        change Ω.correlator g _ _ = Ω.correlator g _ _
        congr 1; ext j; obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective j
        · simp only [finSumFinEquiv_apply_left, Fin.append_left, Function.comp_apply, lbl₀,
            smoothFlagEquiv]
          congr 1; ext; simpa using smooth_orderEmbOfFin_val hs a
        · exact b.elim0
      · have hdt := hk0 k (Nat.pos_of_ne_zero hne) (Nat.lt_succ_iff.mp (mem_range.mp hk))
        simp [hdt]
    rw [hvtx]
    have hstab0 : 2 < 2 * g + (smoothLabeledGraph hs).flagCard 0 :=
      (smoothLabeledGraph hs).vertex_stable 0
    rw [← Ω.reindex_equivariant hstab0 (smoothFlagEquiv hs) c]
    have htr := M.toModuliCurveCohomology.reindexPullback_trans (g := g)
      (smoothFlagEquiv hs).symm (smoothFlagEquiv hs) (Ω.correlator g n c)
    rw [Equiv.symm_trans_self, M.toModuliCurveCohomology.reindexPullback_refl] at htr
    exact htr.symm
  · have hex : ∃ i : Fin n, lbl (flagEquivFin n 0 (.inl i)) ≠ c i := by
      by_contra hall; push Not at hall; apply hlbl; ext f
      have hf := hall (Fin.cast (Nat.add_zero n) f)
      rw [smooth_flagEquivFin_inl] at hf; simpa [lbl₀] using hf
    obtain ⟨i, hi⟩ := hex
    rw [prod_eq_zero (mem_univ i) (by rw [hc0, ite_eq_right hi]), zero_mul, zero_smul]
/-- Identity normalization `(1 . Ω) = Ω.correlator` of `giventalRAction`. -/
@[simp, grind =] theorem giventalRAction_one (hη : IsPoincareMetric η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀) :
    giventalRAction M (1 : TwistedLoopElement R B η) Ω = Ω.correlator := by
  ext g n c
  by_cases hs : 2 < 2 * g + n
  · have he_zero : ∀ (e : ℕ) (_ : e ≠ 0) (A : Fin (n + e * 2) → ℕ) (lbl : Fin (n + e * 2) → B),
        (∏ ed : Fin e, twistedEdgeCoeff (1 : TwistedLoopElement R B η)
          (lbl (flagEquivFin n e (.inr (ed, 0)))) (lbl (flagEquivFin n e (.inr (ed, 1))))
          (A (flagEquivFin n e (.inr (ed, 0)))) (A (flagEquivFin n e (.inr (ed, 1))))) = 0 :=
      fun e he0 _ _ ↦ prod_eq_zero (mem_univ ⟨0, Nat.pos_of_ne_zero he0⟩)
        (twistedEdgeCoeff_one hη _ _ _ _)
    rw [giventalRAction, ite_eq_left hs]
    rw [sum_eq_single 1 (fun v hv hv1 ↦ ?_)
      (fun h ↦ absurd (mem_Icc.mpr ⟨le_rfl, by omega⟩) h)]
    · rw [sum_eq_single 0 (fun e _ he0 ↦ by simp [he_zero e he0])
        (fun h ↦ absurd (mem_range.mpr (by omega)) h),
        labeledStableGraphs_one_zero hs, sum_singleton]
      simp only [Nat.factorial_one, Nat.factorial_zero, pow_zero, mul_one, Nat.cast_one, inv_one,
        map_one, one_smul]
      have hA0 : (0 : Fin (n + 0 * 2) → ℕ) ∈ Fintype.piFinset (fun f : Fin (n + 0 * 2) ↦
          range ((smoothLabeledGraph hs).moduliDim
            (rawFlagVertex (smoothLabeledGraph hs).endpoint
              (smoothLabeledGraph hs).marking f) + 1)) :=
        Fintype.mem_piFinset.mpr fun _ ↦ mem_range.mpr (Nat.zero_lt_succ _)
      rw [sum_eq_single 0 (fun A _ hne ↦ ?_) (fun h ↦ absurd hA0 h)]
      · exact smooth_zero_flag_eval M hs hη 1 Ω c fun k hk1 _ _ _ ↦
          prod_eq_zero (mem_univ ⟨0, hk1⟩) (by simp [dilatonTailCoeff, dilatonTailSeries_one hη])
      · have hex : ∃ i : Fin n, A (flagEquivFin n 0 (.inl i)) ≠ 0 := by
          by_contra hall; push Not at hall; apply hne; ext f
          have hf := hall (Fin.cast (Nat.add_zero n) f)
          rw [smooth_flagEquivFin_inl] at hf; simpa using hf
        obtain ⟨i, hi⟩ := hex
        refine sum_eq_zero fun lbl _ ↦ ?_
        rw [TwistedLoopElement.symplecticInv_one hη, prod_eq_zero (mem_univ i) (by
          rcases eq_or_ne (lbl (flagEquivFin n 0 (.inl i))) (c i) with h1 | h1
          · rw [h1, Matrix.one_apply_eq, PowerSeries.coeff_one, ite_eq_right hi]
          · rw [Matrix.one_apply_ne h1, map_zero]), zero_mul, zero_smul]
    · refine sum_eq_zero fun e _ ↦ ?_
      rcases eq_or_ne e 0 with rfl | he0
      · rw [labeledStableGraphs_zero_edges_of_two_le (by rw [mem_Icc] at hv; omega), sum_empty,
          smul_zero]
      · simp [he_zero e he0]
  · rw [giventalRAction_unstable M 1 Ω (by omega), Ω.correlator_unstable g n (by omega)]
/-- On `(g, n) = (0, 3)`, `giventalRAction M R₀ Ω 0 3 = Ω.correlator 0 3` for every `R₀`. -/
@[simp, grind =]
theorem giventalRAction_zero_three (hη : IsPoincareMetric η) (R₀ : TwistedLoopElement R B η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀) (c : Fin 3 → B) :
    giventalRAction M R₀ Ω 0 3 c = Ω.correlator 0 3 c := by
  have hs : 2 < 2 * 0 + 3 := by omega
  rw [giventalRAction, ite_eq_left hs, show 2 * 0 + 3 - 2 = 1 from rfl, Finset.Icc_self,
    sum_singleton, range_one, sum_singleton, labeledStableGraphs_one_zero hs, sum_singleton]
  simp only [Nat.factorial_one, Nat.factorial_zero, pow_zero, mul_one, Nat.cast_one, inv_one,
    map_one, one_smul]
  have hd0 : ∀ x : Fin 1, (smoothLabeledGraph hs).moduliDim x = 0 := fun x ↦ by
    rw [LabeledStableGraph.moduliDim, show (smoothLabeledGraph hs).genus x = 0 from rfl,
      smoothLabeledGraph_flagCard]
  have hbox : Fintype.piFinset (fun f : Fin (3 + 0 * 2) ↦
      range ((smoothLabeledGraph hs).moduliDim
        (rawFlagVertex (smoothLabeledGraph hs).endpoint (smoothLabeledGraph hs).marking f) + 1)) =
      {0} := by
    ext A; simp only [Fintype.mem_piFinset, hd0 _, zero_add, range_one, mem_singleton, funext_iff,
      Pi.zero_apply]
  rw [hbox, sum_singleton]
  exact smooth_zero_flag_eval M hs hη R₀ Ω c fun k hk1 hle ↦ absurd (hd0 0 ▸ hle) (by omega)
/-- **Well-definedness, cocycle structure, $(0, 3)$-metric preservation, and loop-space group
action law** for Givental's twisted loop group action. -/
theorem givental_r_group_action (hη : IsPoincareMetric η) (R₁ R₂ : TwistedLoopElement R B η)
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀) :
    (∀ μ ν : B, ∀ m n : ℕ, edgeDivStep (twistedEdgeCoeff R₁ μ ν) m n =
      (if m = 0 ∧ n = 0 then η⁻¹ μ ν else 0) -
        ∑ α : B, ∑ β : B, PowerSeries.coeff m (R₁.symplecticInv μ α) * η⁻¹ α β *
          PowerSeries.coeff n (R₁.symplecticInv ν β)) ∧
    (∀ μ ν : B, ∀ d₁ d₂ : ℕ, twistedEdgeCoeff R₁ μ ν d₁ d₂ = twistedEdgeCoeff R₁ ν μ d₂ d₁) ∧
    (giventalRAction M (1 : TwistedLoopElement R B η) Ω = Ω.correlator ∧
      ∀ b₁ b₂ : B, giventalRAction M R₁ Ω 0 3 ![b₁, b₂, b₀] =
        algebraMap R (M.carrier 0 3) (η b₁ b₂)) ∧
    (∀ q : B → PowerSeries R, loopAffineAction (1 : TwistedLoopElement R B η) b₀ q = q ∧
      loopAffineAction (R₁ * R₂) b₀ q = loopAffineAction R₂ b₀ (loopAffineAction R₁ b₀ q)) :=
  ⟨twistedEdgeCoeff_mul_add hη R₁, twistedEdgeCoeff_symm hη R₁,
    ⟨giventalRAction_one M hη Ω, fun b₁ b₂ ↦ by
      rw [giventalRAction_zero_three M hη R₁ Ω, Ω.zero_three_unit]⟩,
    fun q ↦ ⟨loopAffineAction_one hη b₀ q, loopAffineAction_mul hη R₁ R₂ b₀ q⟩⟩
end ActionDef
end CohFTGraphAction

/-! ### 4. Dubrovin Asymptotic $R$-Matrix ODE and Conformal Dubrovin Uniqueness -/
section DubrovinConformalUniqueness
/-- Matrix of Frobenius multiplication $v \star -$ on the standard basis of `B → R`. -/
def frobMulMatrix {R : Type u} [CommRing R] {B : Type v} [Fintype B] [DecidableEq B]
    {η : Matrix B B R} {b₀ : B} (A : CommutativeFrobeniusAlgebra R B η b₀) (v : B → R) :
    Matrix B B R :=
  Matrix.of fun α β ↦ A.mul v (Pi.single β 1) α
private lemma frobMulMatrix_mulVec {R : Type u} [CommRing R] {B : Type v} [Fintype B]
    [DecidableEq B] {η : Matrix B B R} {b₀ : B} (A : CommutativeFrobeniusAlgebra R B η b₀)
    (v w : B → R) : (frobMulMatrix A v) *ᵥ w = A.mul v w := by
  ext α
  have hw : w = ∑ β : B, w β • Pi.single β 1 := funext fun p ↦ by
    rw [Finset.sum_apply, sum_eq_single p (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h.symm])
      (fun h ↦ absurd (mem_univ p) h)]; simp
  conv_rhs => rw [hw]
  rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun _ _ ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, frobMulMatrix, Matrix.of_apply, mul_comm]
/-- **Dubrovin's asymptotic deformed-connection $R$-matrix ODE**
$(z^2 \partial_z - [U, \cdot] - z \mu) R(z) = 0$ with $R(0) = I_B$. -/
def IsDubrovinAsymptoticRMatrix {R : Type u} [CommRing R] {B : Type v} [Fintype B] [DecidableEq B]
    (U μ : Matrix B B R) (Rmat : Matrix B B (PowerSeries R)) : Prop :=
  Rmat.map PowerSeries.constantCoeff = 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      U * Rmat.map (PowerSeries.coeff k) - Rmat.map (PowerSeries.coeff k) * U =
        ((k - 1 : ℕ) : R) • Rmat.map (PowerSeries.coeff (k - 1)) -
          μ * Rmat.map (PowerSeries.coeff (k - 1))
private noncomputable def dubrovinDiagStep {K : Type u} [Field K] {B : Type v} [Fintype B]
    [DecidableEq B] (u : B → K) (V : Matrix B B K) : ℕ → Matrix B B K
  | 0 => 1
  | k + 1 =>
    let prev := dubrovinDiagStep u V k
    let rhs := (k : K) • prev - V * prev
    let offDiag : B → B → K := fun i j ↦ if i = j then 0 else (u i - u j)⁻¹ * rhs i j
    Matrix.of fun i j ↦
      if i = j then ((k + 1 : ℕ) : K)⁻¹ * ∑ l : B, V i l * offDiag l i else offDiag i j
private lemma dubrovinDiagStep_comm_eq {K : Type u} [Field K] [CharZero K]
    {B : Type v} [Fintype B] [DecidableEq B] {u : B → K} (hu : Function.Injective u)
    {V : Matrix B B K} (hVdiag : ∀ i : B, V i i = 0) (k : ℕ) :
    Matrix.diagonal u * dubrovinDiagStep u V (k + 1) -
      dubrovinDiagStep u V (k + 1) * Matrix.diagonal u =
      (k : K) • dubrovinDiagStep u V k - V * dubrovinDiagStep u V k := by
  have hdiag0 : ∀ m : ℕ, ∀ i : B,
      (((m : K) • dubrovinDiagStep u V m - V * dubrovinDiagStep u V m) i i) = 0 := by
    intro m i; rcases m with _ | m
    · simp [dubrovinDiagStep, hVdiag i]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      conv_lhs => arg 1; arg 2; rw [dubrovinDiagStep]
      simp only [Matrix.of_apply, ↓reduceIte]
      rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
      have hsum : (∑ l : B, V i l * dubrovinDiagStep u V (m + 1) l i) =
          ∑ l : B, V i l * (if l = i then 0 else (u l - u i)⁻¹ *
            (((m : K) • dubrovinDiagStep u V m - V * dubrovinDiagStep u V m) l i)) :=
        sum_congr rfl fun l _ ↦ by
          by_cases hli : l = i
          · subst hli; simp [hVdiag l]
          · conv_lhs => arg 2; rw [dubrovinDiagStep]
            simp [hli]
      rw [hsum, sub_self]
  ext i j; rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases eq_or_ne i j with rfl | hij
  · rw [mul_comm (u i), sub_self, hdiag0 k i]
  · have hne : u i - u j ≠ 0 := sub_ne_zero.mpr (hu.ne hij)
    conv_lhs => rw [dubrovinDiagStep]
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    calc u i * ((u i - u j)⁻¹ *
            (((k : K) • dubrovinDiagStep u V k - V * dubrovinDiagStep u V k) i j)) -
          ((u i - u j)⁻¹ *
            (((k : K) • dubrovinDiagStep u V k - V * dubrovinDiagStep u V k) i j)) * u j
        = (u i - u j) * (u i - u j)⁻¹ *
            (((k : K) • dubrovinDiagStep u V k - V * dubrovinDiagStep u V k) i j) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hne, one_mul]
private lemma dubrovinDiag_unique {K : Type u} [Field K] [CharZero K]
    {B : Type v} [Fintype B] [DecidableEq B] {u : B → K} (hu : Function.Injective u)
    {V : Matrix B B K} (hVdiag : ∀ i : B, V i i = 0) {D : ℕ → Matrix B B K} (h0 : D 0 = 0)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      Matrix.diagonal u * D k - D k * Matrix.diagonal u =
        ((k - 1 : ℕ) : K) • D (k - 1) - V * D (k - 1)) :
    ∀ k : ℕ, D k = 0 := by
  intro k; induction k with
  | zero => exact h0
  | succ k ih =>
    have hcomm := hstep (k + 1) (Nat.succ_pos k)
    rw [Nat.add_sub_cancel, ih, smul_zero, Matrix.mul_zero, sub_zero] at hcomm
    have hoff : ∀ i j : B, i ≠ j → D (k + 1) i j = 0 := fun i j hij ↦ by
      have hij_eq := congrArg (fun M : Matrix B B K ↦ M i j) hcomm
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
        at hij_eq
      exact (mul_eq_zero.mp (by linear_combination hij_eq : (u i - u j) * D (k + 1) i j = 0))
        |>.resolve_left (sub_ne_zero.mpr (hu.ne hij))
    have hcomm2 := hstep (k + 2) (by omega)
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have hii := congrArg (fun M : Matrix B B K ↦ M i i) hcomm2
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (u i), sub_self,
        show k + 2 - 1 = k + 1 by omega, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply] at hii
      have hV0 : ∑ l : B, V i l * D (k + 1) l i = 0 := sum_eq_zero fun l _ ↦ by
        rcases eq_or_ne l i with rfl | hli
        · rw [hVdiag l, zero_mul]
        · rw [hoff l i hli, mul_zero]
      rw [hV0, sub_zero] at hii
      exact (mul_eq_zero.mp hii.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    · exact hoff i j hij
/-- **Existence, Uniqueness, and Automatic Symplectic Unitarity** of Dubrovin's asymptotic
$R$-matrix for any injective canonical coordinate tuple `u` and $\delta$-skew-adjoint `V`. -/
theorem existsUnique_dubrovinAsymptoticRMatrix {K : Type u} [Field K] [CharZero K]
    {B : Type v} [Fintype B] [DecidableEq B] {u : B → K} (hu : Function.Injective u)
    (δ : B → Kˣ) {V : Matrix B B K}
    (hV : Vᵀ * Matrix.diagonal (fun i ↦ (δ i : K)) + Matrix.diagonal (fun i ↦ (δ i : K)) * V = 0) :
    (∃! Rmat : Matrix B B (PowerSeries K),
      IsDubrovinAsymptoticRMatrix (Matrix.diagonal u) V Rmat) ∧
    ∀ Rmat : Matrix B B (PowerSeries K), IsDubrovinAsymptoticRMatrix (Matrix.diagonal u) V Rmat →
        (Rmat.map PowerSeries.evalNegHom)ᵀ *
            (Matrix.diagonal (fun i ↦ (δ i : K))).map PowerSeries.C * Rmat =
          (Matrix.diagonal (fun i ↦ (δ i : K))).map PowerSeries.C := by
  let Dmat : Matrix B B K := Matrix.diagonal (fun i ↦ (δ i : K))
  have hVdiag : ∀ i : B, V i i = 0 := fun i ↦ by
    have hii := congrArg (fun M : Matrix B B K ↦ M i i) hV
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.zero_apply] at hii
    exact (mul_eq_zero.mp (by linear_combination hii : ((2 : K) * (δ i : K)) * V i i = 0))
      |>.resolve_left (mul_ne_zero two_ne_zero (δ i).ne_zero)
  let Rstar : Matrix B B (PowerSeries K) :=
    Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ dubrovinDiagStep u V k i j
  have hRstar : IsDubrovinAsymptoticRMatrix (Matrix.diagonal u) V Rstar := by
    refine ⟨by ext i j; simp [Rstar, dubrovinDiagStep, Matrix.one_apply], fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hmap : ∀ q : ℕ, Rstar.map (PowerSeries.coeff q) = dubrovinDiagStep u V q := fun q ↦ by
      ext i j; simp [Rstar]
    simpa [hmap] using dubrovinDiagStep_comm_eq hu hVdiag m
  have huniq : ∀ Rmat : Matrix B B (PowerSeries K),
      IsDubrovinAsymptoticRMatrix (Matrix.diagonal u) V Rmat → Rmat = Rstar := fun Rmat hR ↦ by
    have hD0 : ∀ k : ℕ, Rmat.map (PowerSeries.coeff k) - Rstar.map (PowerSeries.coeff k) = 0 :=
      dubrovinDiag_unique hu hVdiag
        (by rw [PowerSeries.coeff_zero_eq_constantCoeff, hR.1, hRstar.1, sub_self])
        (fun k hk ↦ by
          rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, hR.2 k hk, hRstar.2 k hk,
            smul_sub, Matrix.mul_sub, sub_sub_sub_comm])
    ext i j k; simpa [sub_eq_zero] using congrArg (fun M : Matrix B B K ↦ M i j) (hD0 k)
  refine ⟨⟨Rstar, hRstar, huniq⟩, fun Rmat hR ↦ ?_⟩
  let A : ℕ → Matrix B B K := fun k ↦ Rmat.map (PowerSeries.coeff k)
  have hA0 : A 0 = 1 := by simpa [A, PowerSeries.coeff_zero_eq_constantCoeff] using hR.1
  let M : Matrix B B (PowerSeries K) :=
    (Rmat.map PowerSeries.evalNegHom)ᵀ * Dmat.map PowerSeries.C * Rmat
  have hMk : ∀ k : ℕ, M.map (PowerSeries.coeff k) =
      ∑ ab ∈ antidiagonal k, ((-1 : K) ^ ab.1) • ((A ab.1)ᵀ * Dmat * A ab.2) := fun k ↦ by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.transpose_apply]
    trans ∑ ab ∈ antidiagonal k, ∑ α : B, ∑ β : B,
        (-1 : K) ^ ab.1 * (PowerSeries.coeff ab.1 (Rmat α i) * Dmat α β *
          PowerSeries.coeff ab.2 (Rmat β j))
    · simp_rw [Finset.sum_mul, map_sum]; rw [sum_comm (s := univ) (t := univ)]
      trans ∑ α : B, ∑ β : B, ∑ ab ∈ antidiagonal k,
          (-1 : K) ^ ab.1 * (PowerSeries.coeff ab.1 (Rmat α i) * Dmat α β *
            PowerSeries.coeff ab.2 (Rmat β j))
      · refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
        rw [show PowerSeries.evalNegHom (Rmat α i) * PowerSeries.C (Dmat α β) * Rmat β j =
            PowerSeries.C (Dmat α β) * (PowerSeries.evalNegHom (Rmat α i) * Rmat β j) by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, mul_sum]
        refine sum_congr rfl fun ab _ ↦ ?_
        rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]; ring
      · trans ∑ α : B, ∑ ab ∈ antidiagonal k, ∑ β : B,
            (-1 : K) ^ ab.1 * (PowerSeries.coeff ab.1 (Rmat α i) * Dmat α β *
              PowerSeries.coeff ab.2 (Rmat β j))
        · exact sum_congr rfl fun _ _ ↦ sum_comm
        · exact sum_comm
    · refine sum_congr rfl fun ab _ ↦ ?_
      dsimp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
      simp only [Finset.sum_mul, Finset.mul_sum]; exact sum_comm
  let U := Matrix.diagonal u
  have hcUD : U * Dmat = Dmat * U := by
    dsimp [U, Dmat]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  change Vᵀ * Dmat + Dmat * V = 0 at hV
  have hVT_D : Vᵀ * Dmat = -(Dmat * V) := eq_neg_of_add_eq_zero_left hV
  have hM_comm : ∀ m : ℕ, U * M.map (PowerSeries.coeff (m + 1)) -
      M.map (PowerSeries.coeff (m + 1)) * U = (m : K) • M.map (PowerSeries.coeff m) := fun m ↦ by
    rw [hMk (m + 1), hMk m, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
    have hsplit : ∀ ab ∈ antidiagonal (m + 1),
        U * (((-1 : K) ^ ab.1) • ((A ab.1)ᵀ * Dmat * A ab.2)) -
          (((-1 : K) ^ ab.1) • ((A ab.1)ᵀ * Dmat * A ab.2)) * U =
        ((-1 : K) ^ ab.1) • ((U * (A ab.1)ᵀ - (A ab.1)ᵀ * U) * Dmat * A ab.2) +
          ((-1 : K) ^ ab.1) • ((A ab.1)ᵀ * Dmat * (U * A ab.2 - A ab.2 * U)) := fun ab _ ↦ by
      have hUDm : (A ab.1)ᵀ * U * Dmat * A ab.2 = (A ab.1)ᵀ * Dmat * U * A ab.2 := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U, hcUD, Matrix.mul_assoc]
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← smul_add]; congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [show (A ab.1)ᵀ * (U * (Dmat * A ab.2)) = (A ab.1)ᵀ * U * Dmat * A ab.2 by
          simp [Matrix.mul_assoc], hUDm]
      simp only [Matrix.mul_assoc, sub_add_sub_cancel]
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hs1 : (∑ ab ∈ antidiagonal (m + 1),
        ((-1 : K) ^ ab.1) • ((U * (A ab.1)ᵀ - (A ab.1)ᵀ * U) * Dmat * A ab.2)) =
        ∑ pq ∈ antidiagonal m, ((-1 : K) ^ pq.1) •
          ((pq.1 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) + (A pq.1)ᵀ * Dmat * V * A pq.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [hA0, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, sub_self,
        Matrix.zero_mul, smul_zero, zero_add]
      refine sum_congr rfl fun pq _ ↦ ?_
      have hstepT : U * (A (pq.1 + 1))ᵀ - (A (pq.1 + 1))ᵀ * U =
          -((pq.1 : K) • (A pq.1)ᵀ) + (A pq.1)ᵀ * Vᵀ := by
        have hs := congrArg Matrix.transpose (hR.2 (pq.1 + 1) (Nat.succ_pos _))
        simp only [Nat.add_sub_cancel, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.diagonal_transpose, Matrix.transpose_smul] at hs
        change (A (pq.1 + 1))ᵀ * U - U * (A (pq.1 + 1))ᵀ =
          (pq.1 : K) • (A pq.1)ᵀ - (A pq.1)ᵀ * Vᵀ at hs
        calc U * (A (pq.1 + 1))ᵀ - (A (pq.1 + 1))ᵀ * U
            = -((A (pq.1 + 1))ᵀ * U - U * (A (pq.1 + 1))ᵀ) := by abel
          _ = -((pq.1 : K) • (A pq.1)ᵀ) + (A pq.1)ᵀ * Vᵀ := by rw [hs]; abel
      have hprod : (U * (A (pq.1 + 1))ᵀ - (A (pq.1 + 1))ᵀ * U) * Dmat * A pq.2 =
          -((pq.1 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) + (A pq.1)ᵀ * Dmat * V * A pq.2) := by
        rw [hstepT, Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (A pq.1)ᵀ Vᵀ Dmat, hVT_D,
          Matrix.mul_neg, Matrix.neg_mul]
        simp only [Matrix.mul_assoc]; abel
      rw [hprod, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]
    have hs2 : (∑ ab ∈ antidiagonal (m + 1),
        ((-1 : K) ^ ab.1) • ((A ab.1)ᵀ * Dmat * (U * A ab.2 - A ab.2 * U))) =
        ∑ pq ∈ antidiagonal m, ((-1 : K) ^ pq.1) •
          ((pq.2 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) - (A pq.1)ᵀ * Dmat * V * A pq.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [hA0, Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.mul_zero, smul_zero,
        zero_add]
      refine sum_congr rfl fun pq _ ↦ ?_
      have hstep := hR.2 (pq.2 + 1) (Nat.succ_pos _)
      rw [Nat.add_sub_cancel] at hstep
      rw [hstep, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [hs1, hs2, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun pq hpq ↦ ?_
    have hsum_pq : (pq.1 : K) + (pq.2 : K) = (m : K) := by exact_mod_cast mem_antidiagonal.mp hpq
    rw [← smul_add, show (pq.1 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) + (A pq.1)ᵀ * Dmat * V * A pq.2 +
        ((pq.2 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) - (A pq.1)ᵀ * Dmat * V * A pq.2) =
        (pq.1 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) + (pq.2 : K) • ((A pq.1)ᵀ * Dmat * A pq.2) by
        abel, ← add_smul, hsum_pq, smul_comm]
  let E : ℕ → Matrix B B K := fun k ↦
    M.map (PowerSeries.coeff k) - if k = 0 then Dmat else 0
  have hE0 : ∀ k : ℕ, E k = 0 := dubrovinDiag_unique hu (V := 0) (fun _ ↦ rfl)
    (by dsimp [E]; rw [hMk 0, Finset.Nat.antidiagonal_zero, sum_singleton]; simp [hA0])
    (fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [E, Nat.succ_ne_zero, ↓reduceIte, sub_zero, Matrix.zero_mul, Nat.succ_sub_one]
      rw [show m.succ = m + 1 from rfl, hM_comm m]; cases m <;> simp)
  change M = Dmat.map PowerSeries.C
  ext i j k
  have hk := congrArg (fun X : Matrix B B K ↦ X i j) (hE0 k)
  cases k <;> simpa [E] using sub_eq_zero.mp hk
/-- **Sharpness Counterexample**: when canonical coordinates fail injectivity ($u = 0$ on `Fin 2`),
Dubrovin's ODE has no solution for $V = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
theorem not_exists_dubrovinAsymptoticRMatrix_noninjective :
    let V : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![-1, 0]]
    Vᵀ = -V ∧
      ¬ ∃ Rmat : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ),
        IsDubrovinAsymptoticRMatrix (Matrix.diagonal (0 : Fin 2 → ℚ)) V Rmat := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
  rintro ⟨Rmat, h0, hstep⟩
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) (hstep 1 le_rfl)
  have hc0 : Rmat.map (PowerSeries.coeff 0) = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  rw [Nat.sub_self, hc0, show (0 : Fin 2 → ℚ) = fun _ ↦ 0 from rfl, Matrix.diagonal_zero,
    Matrix.zero_mul, Matrix.mul_zero, sub_self, Nat.cast_zero, zero_smul, zero_sub,
    Matrix.mul_one] at h1
  simp at h1
/-- Canonical degree-zero projection `degZeroCohFT H Ω` of any `CohomologicalFieldTheory H η b₀`. -/
noncomputable def degZeroCohFT {R : Type u} [CommRing R] (H : ModuliCurveCohomology.{u, w} R)
    {B : Type v} [Fintype B] [DecidableEq B] {η : Matrix B B R} {b₀ : B}
    (Ω : CohomologicalFieldTheory H η b₀) : CohomologicalFieldTheory H η b₀ where
  correlator g n c := algebraMap R (H.carrier g n) (H.degZeroProj g n (Ω.correlator g n c))
  correlator_unstable g n hu c := by rw [Ω.correlator_unstable g n hu c, map_zero, map_zero]
  reindex_equivariant {g n₁ n₂} hs e c := by
    rw [AlgEquiv.commutes, ← H.degZeroProj_reindexPullback e.symm, Ω.reindex_equivariant hs e c]
  sep_clutch g₁ g₂ n₁ n₂ hs₁ hs₂ c₁ c₂ := by
    rw [AlgHom.commutes, ← H.degZeroProj_sepPullback g₁ g₂ n₁ n₂,
      Ω.sep_clutch g₁ g₂ n₁ n₂ hs₁ hs₂ c₁ c₂, map_sum, map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [map_sum, map_sum]; refine sum_congr rfl fun ν _ ↦ ?_
    rw [LinearMap.map_smul, tensorBilinearLift_tmul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul_smul, smul_smul]; rfl
  irr_clutch g n hs c := by
    rw [AlgHom.commutes, ← H.degZeroProj_irrPullback g n, Ω.irr_clutch g n hs c, map_sum, map_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [map_sum, map_sum]; exact sum_congr rfl fun _ _ ↦ by
        rw [AlgHom.map_smul_of_tower, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_smul]; rfl
  flat_unit g n hs c := by rw [AlgHom.commutes, Ω.flat_unit g n hs c, H.degZeroProj_forgetPullback]
  zero_three_unit b₁ b₂ := by rw [Ω.zero_three_unit b₁ b₂, AlgHom.commutes]; simp
theorem isDegreeZero_degZeroCohFT {R : Type u} [CommRing R] (H : ModuliCurveCohomology.{u, w} R)
    {B : Type v} [Fintype B] [DecidableEq B] {η : Matrix B B R} {b₀ : B}
    (Ω : CohomologicalFieldTheory H η b₀) : (degZeroCohFT H Ω).IsDegreeZero :=
  fun _ _ _ _ ↦ by dsimp [degZeroCohFT]; rw [AlgHom.commutes]; simp
/-- Underlying genus-$0$ `CommutativeFrobeniusAlgebra` of any `CohomologicalFieldTheory`. -/
noncomputable def cohftUnderlyingFrobeniusAlgebra {R : Type u} [CommRing R] [Algebra ℚ R]
    {H : ModuliCurveCohomology.{u, w} R} {B : Type v} [Fintype B] [DecidableEq B]
    {η : Matrix B B R} {b₀ : B} (hη : IsPoincareMetric η)
    (Ω : CohomologicalFieldTheory H η b₀) : CommutativeFrobeniusAlgebra R B η b₀ :=
  frobeniusAlgebraOfDegreeZeroCohFT hη (degZeroCohFT H Ω) (isDegreeZero_degZeroCohFT H Ω)
/-- **Conformal (Euler-homogeneous) CohFT** of conformal dimension `d` with Euler vector `E₀` and
$\eta$-skew-adjoint grading matrix `μ`. -/
def IsConformalCohFT {R : Type u} [CommRing R] [Algebra ℚ R]
    (M : TautologicalCurveCohomology.{u, w} R) {B : Type v} [Fintype B] [DecidableEq B]
    {η : Matrix B B R} {b₀ : B}
    (Ω : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀)
    (E₀ : B → R) (μ : Matrix B B R) (d : R) : Prop :=
  μᵀ * η + η * μ = 0 ∧
    (μ *ᵥ Pi.single b₀ 1) = (-(algebraMap ℚ R (1 / 2 : ℚ) * d)) • Pi.single b₀ 1 ∧
    ∀ g n : ℕ, 2 < 2 * g + n → ∀ (m : ℕ) (v : Fin n → (B → R)),
      (m : R) • M.cohDeg g n m (Ω.eval g n v) +
        M.cohDeg g n m (M.forgetPush g n 1 (Ω.eval g (n + 1) (Fin.snoc v E₀))) +
        (∑ i : Fin n, M.cohDeg g n m (Ω.eval g n (Function.update v i (μ *ᵥ v i)))) =
      (((g : R) - 1) * d + (n : R) * (algebraMap ℚ R (1 / 2 : ℚ) * d)) •
        M.cohDeg g n m (Ω.eval g n v)
/-- **Constructive Conformal Semisimple Dubrovin $R$-Matrix and Reconstructed CohFT Uniqueness**:
if two CohFTs `Ω₁, Ω₂` share the same semisimple degree-$0$ Frobenius algebra and regular
conformal Euler data `(E₀, μ)` and are reconstructed via `giventalRAction` from twisted
symplectic loop elements `R₁, R₂` solving `IsDubrovinAsymptoticRMatrix` for `(E₀ ⋆₀ -, μ)`,
then `R₁ = R₂` and `Ω₁ = Ω₂` in all genera and markings. -/
theorem dubrovin_cohft_eq_of_semisimple_conformal
    {K : Type u} [Field K] [CharZero K]
    (M : TautologicalCurveCohomology.{u, w} K)
    {B : Type v} [Fintype B] [DecidableEq B]
    {η : Matrix B B K} {b₀ : B} (hη : IsPoincareMetric η)
    (Ω₁ Ω₂ : CohomologicalFieldTheory M.toModuliCurveCohomology η b₀)
    (hdeg : cohftUnderlyingFrobeniusAlgebra hη Ω₁ = cohftUnderlyingFrobeniusAlgebra hη Ω₂)
    (s₁ : SemisimpleIdempotentBasis (cohftUnderlyingFrobeniusAlgebra hη Ω₁))
    (u : B → K) (hu : Function.Injective u) (μ : Matrix B B K) (d : K)
    (hconf₁ : IsConformalCohFT M Ω₁ (∑ i : B, u i • s₁.idempotent i) μ d)
    (R₁ R₂ : TwistedLoopElement K B η)
    (hDub₁ : IsDubrovinAsymptoticRMatrix
      (frobMulMatrix (cohftUnderlyingFrobeniusAlgebra hη Ω₁) (∑ i : B, u i • s₁.idempotent i))
      μ R₁.mat)
    (hDub₂' : IsDubrovinAsymptoticRMatrix
      (frobMulMatrix (cohftUnderlyingFrobeniusAlgebra hη Ω₁) (∑ i : B, u i • s₁.idempotent i))
      μ R₂.mat)
    (hAct₁ : giventalRAction M R₁
      (tqftOfFrobeniusAlgebra hη M.toModuliCurveCohomology
        (cohftUnderlyingFrobeniusAlgebra hη Ω₁)) = Ω₁.correlator)
    (hAct₂ : giventalRAction M R₂
      (tqftOfFrobeniusAlgebra hη M.toModuliCurveCohomology
        (cohftUnderlyingFrobeniusAlgebra hη Ω₂)) = Ω₂.correlator) :
    R₁ = R₂ ∧ Ω₁ = Ω₂ := by
  have hR_eq : R₁ = R₂ := by
    let P : Matrix B B K := Matrix.of fun α i ↦ s₁.idempotent i α
    let Pinv : Matrix B B K := Matrix.of fun i β ↦
      ((s₁.invMetricDiag i : Kˣ) : K) * frobPairing η (s₁.idempotent i) (Pi.single β 1)
    have hPPinv : P * Pinv = 1 := by
      ext α β
      have hrepr := congrFun (s₁.basis_repr (Pi.single β 1)) α
      rw [Finset.sum_apply] at hrepr
      simp only [P, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      calc (∑ i : B, s₁.idempotent i α * (((s₁.invMetricDiag i : Kˣ) : K) *
              frobPairing η (s₁.idempotent i) (Pi.single β 1)))
          = ∑ i : B, (((s₁.invMetricDiag i : Kˣ) : K) *
              frobPairing η (s₁.idempotent i) (Pi.single β 1)) • s₁.idempotent i α :=
            sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
        _ = (Pi.single β (1 : K) : B → K) α := hrepr.symm
        _ = if α = β then 1 else 0 := by by_cases h : α = β <;> simp [h]
    have hPinvP : Pinv * P = 1 := matrix_mul_eq_one_comm hPPinv
    have hUP : frobMulMatrix (cohftUnderlyingFrobeniusAlgebra hη Ω₁)
        (∑ i : B, u i • s₁.idempotent i) * P = P * Matrix.diagonal u := by
      ext α j
      have hcol : (frobMulMatrix (cohftUnderlyingFrobeniusAlgebra hη Ω₁)
          (∑ i : B, u i • s₁.idempotent i) * P) α j =
          ((frobMulMatrix (cohftUnderlyingFrobeniusAlgebra hη Ω₁)
            (∑ i : B, u i • s₁.idempotent i)) *ᵥ s₁.idempotent j) α := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
      rw [hcol, frobMulMatrix_mulVec, LinearMap.map_sum₂, Finset.sum_apply,
        sum_eq_single j (fun i _ hij ↦ by
          rw [LinearMap.map_smul₂, s₁.mul_idempotent, ite_eq_right hij, smul_zero, Pi.zero_apply])
        (fun h ↦ absurd (mem_univ j) h),
        LinearMap.map_smul₂, s₁.mul_idempotent, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal, mul_comm]; rfl
    have hVdiag0 : ∀ i : B, (Pinv * μ * P) i i = 0 := fun i ↦ by
      have hPηP : Pᵀ * η * P = Matrix.diagonal (fun q ↦ (((s₁.invMetricDiag q)⁻¹ : Kˣ) : K)) := by
        refine Matrix.ext fun p q ↦ ?_
        have hpq := s₁.pairing_idempotent p q; rw [frobPairing_apply] at hpq; dsimp only [P]
        rw [Matrix.mul_apply, Matrix.diagonal_apply, ← hpq]
        trans ∑ α : B, ∑ β : B, s₁.idempotent p β * η β α * s₁.idempotent q α
        · refine sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
          exact sum_congr rfl fun _ _ ↦ rfl
        · rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      have hPT : Pᵀ * Pinvᵀ = 1 := by simpa using congrArg Matrix.transpose hPinvP
      have hskew : (Pinv * μ * P)ᵀ * Matrix.diagonal (fun q ↦ (((s₁.invMetricDiag q)⁻¹ : Kˣ) : K)) +
          Matrix.diagonal (fun q ↦ (((s₁.invMetricDiag q)⁻¹ : Kˣ) : K)) * (Pinv * μ * P) = 0 := by
        rw [← hPηP]
        calc (Pinv * μ * P)ᵀ * (Pᵀ * η * P) + (Pᵀ * η * P) * (Pinv * μ * P)
            = Pᵀ * μᵀ * (Pinvᵀ * Pᵀ) * η * P + Pᵀ * η * (P * Pinv) * μ * P := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Pᵀ * (μᵀ * η + η * μ) * P := by
              rw [matrix_mul_eq_one_comm hPT, hPPinv, Matrix.mul_one, Matrix.mul_one,
                Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hconf₁.1, Matrix.mul_zero, Matrix.zero_mul]
      have hii := congrArg (fun X : Matrix B B K ↦ X i i) hskew
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
        Matrix.zero_apply] at hii
      exact (mul_eq_zero.mp (by
          linear_combination hii :
            ((2 : K) * (((s₁.invMetricDiag i)⁻¹ : Kˣ) : K)) * (Pinv * μ * P) i i = 0))
        |>.resolve_left (mul_ne_zero two_ne_zero (s₁.invMetricDiag i)⁻¹.ne_zero)
    let D : ℕ → Matrix B B K := fun k ↦
      Pinv * (R₁.mat.map (PowerSeries.coeff k) - R₂.mat.map (PowerSeries.coeff k)) * P
    have hD0 : ∀ k : ℕ, D k = 0 := dubrovinDiag_unique hu hVdiag0
      (by simp [D, PowerSeries.coeff_zero_eq_constantCoeff, hDub₁.1, hDub₂'.1])
      (fun k hk ↦ by
        let Xk := R₁.mat.map (PowerSeries.coeff k) - R₂.mat.map (PowerSeries.coeff k)
        let Xprev := R₁.mat.map (PowerSeries.coeff (k - 1)) - R₂.mat.map (PowerSeries.coeff (k - 1))
        let U₀ := frobMulMatrix (cohftUnderlyingFrobeniusAlgebra hη Ω₁)
          (∑ i : B, u i • s₁.idempotent i)
        have hdiff : U₀ * Xk - Xk * U₀ = ((k - 1 : ℕ) : K) • Xprev - μ * Xprev := by
          dsimp [Xk, Xprev, U₀]
          rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, hDub₁.2 k hk, hDub₂'.2 k hk,
            smul_sub, Matrix.mul_sub, sub_sub_sub_comm]
        have hPinvU : Pinv * U₀ = Matrix.diagonal u * Pinv := by
          calc Pinv * U₀ = Pinv * U₀ * (P * Pinv) := by rw [hPPinv, Matrix.mul_one]
            _ = Pinv * (U₀ * P) * Pinv := by simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal u * Pinv := by
                rw [hUP, ← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul]
        change Matrix.diagonal u * (Pinv * Xk * P) - (Pinv * Xk * P) * Matrix.diagonal u =
          ((k - 1 : ℕ) : K) • (Pinv * Xprev * P) - (Pinv * μ * P) * (Pinv * Xprev * P)
        calc Matrix.diagonal u * (Pinv * Xk * P) - (Pinv * Xk * P) * Matrix.diagonal u
            = (Matrix.diagonal u * Pinv) * Xk * P - Pinv * Xk * (P * Matrix.diagonal u) := by
              simp only [Matrix.mul_assoc]
          _ = Pinv * (U₀ * Xk - Xk * U₀) * P := by
              rw [← hPinvU, ← hUP, Matrix.mul_sub Pinv (U₀ * Xk) (Xk * U₀),
                Matrix.sub_mul (Pinv * (U₀ * Xk)) (Pinv * (Xk * U₀)) P]
              simp only [Matrix.mul_assoc]; dsimp only [U₀]
          _ = ((k - 1 : ℕ) : K) • (Pinv * Xprev * P) - (Pinv * μ * P) * (Pinv * Xprev * P) := by
              rw [hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
              congr 1; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P Pinv, hPPinv, Matrix.one_mul])
    apply TwistedLoopElement.ext; ext i j k
    have hk := congrArg (fun X : Matrix B B K ↦ (P * X * Pinv) i j) (hD0 k)
    have hP_cancel : P * D k * Pinv =
        R₁.mat.map (PowerSeries.coeff k) - R₂.mat.map (PowerSeries.coeff k) := by
      dsimp only [D]; simp only [Matrix.mul_assoc]
      rw [hPPinv, Matrix.mul_one, ← Matrix.mul_assoc P Pinv, hPPinv, Matrix.one_mul]
    rw [hP_cancel, Matrix.mul_zero, Matrix.zero_mul] at hk
    exact sub_eq_zero.mp (by simpa using hk)
  have hcorr : Ω₁.correlator = Ω₂.correlator := by rw [← hAct₁, ← hAct₂, hR_eq, hdeg]
  exact ⟨hR_eq, CohomologicalFieldTheory.ext hcorr⟩
end DubrovinConformalUniqueness

/-! ### 5. Non-Degenerate Witness: Mumford's Formula Realizes the Hodge CohFT -/
section MumfordHodgeWitness
variable (R : Type u) [CommRing R] [Algebra ℚ R]
/-- Odd Bernoulli exponent series
$E_{\mathrm{Mum}}(u; z) = \sum_{k \ge 1} \frac{B_{2k}}{2k(2k-1)} (u z)^{2k-1}$. -/
noncomputable def mumfordExponent (u : R) : PowerSeries R :=
  PowerSeries.mk fun m ↦
    if m % 2 = 1 then
      algebraMap ℚ R (bernoulli' (m + 1) / (((m + 1 : ℕ) : ℚ) * (m : ℚ))) * u ^ m
    else 0
@[simp, grind =] theorem constantCoeff_mumfordExponent (u : R) :
    PowerSeries.constantCoeff (mumfordExponent R u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, mumfordExponent, PowerSeries.coeff_mk]; simp
theorem hasSubst_mumfordExponent (u : R) : PowerSeries.HasSubst (mumfordExponent R u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_mumfordExponent R u)
theorem evalNegHom_mumfordExponent (u : R) :
    PowerSeries.evalNegHom (mumfordExponent R u) = -mumfordExponent R u := by
  ext m
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_neg, mumfordExponent,
    PowerSeries.coeff_mk]
  by_cases hm : m % 2 = 1
  · rw [ite_eq_left hm, (Nat.odd_iff.mpr hm).neg_one_pow, neg_one_mul]
  · simp [hm]
theorem mumfordExponent_neg (u : R) : mumfordExponent R (-u) = -mumfordExponent R u := by
  ext m
  rw [map_neg, mumfordExponent, mumfordExponent, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hm : m % 2 = 1
  · rw [ite_eq_left hm, ite_eq_left hm, (Nat.odd_iff.mpr hm).neg_pow, mul_neg]
  · simp [hm]
@[simp, grind =] theorem coeff_one_mumfordExponent (u : R) :
    PowerSeries.coeff 1 (mumfordExponent R u) = algebraMap ℚ R (1 / 12 : ℚ) * u := by
  rw [mumfordExponent, PowerSeries.coeff_mk, ite_eq_left rfl, pow_one]
  congr 1; rw [show (1 + 1 : ℕ) = 2 from rfl, bernoulli'_two]; norm_num
/-- **Mumford's formal $R$-series**
$R_{\mathrm{Mum}}(u; z) = \exp\bigl(\sum_{k \ge 1} \frac{B_{2k}}{2k(2k-1)} (u z)^{2k-1}\bigr)$. -/
noncomputable def mumfordSeries (u : R) : PowerSeries R :=
  (PowerSeries.exp R).subst (mumfordExponent R u)
@[simp, grind =] theorem constantCoeff_mumfordSeries (u : R) :
    PowerSeries.constantCoeff (mumfordSeries R u) = 1 := by
  change MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst (mumfordExponent R u)) = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_mumfordExponent R u),
    PowerSeries.constantCoeff_exp, map_one]
theorem evalNegHom_mumfordSeries (u : R) :
    PowerSeries.evalNegHom (mumfordSeries R u) = mumfordSeries R (-u) := by
  change PowerSeries.rescale (-1 : R) ((PowerSeries.exp R).subst (mumfordExponent R u)) = _
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
    (hasSubst_mumfordExponent R u) (PowerSeries.HasSubst.smul_X' (-1 : R)),
    ← PowerSeries.rescale_eq_subst, show PowerSeries.rescale (-1 : R) (mumfordExponent R u) =
      PowerSeries.evalNegHom (mumfordExponent R u) from rfl,
    evalNegHom_mumfordExponent, ← mumfordExponent_neg]; rfl
/-- **All-orders symplectic unitarity** $R_{\mathrm{Mum}}(u; z)\, R_{\mathrm{Mum}}(u; -z) = 1$. -/
theorem mumfordSeries_mul_evalNegHom (u : R) :
    mumfordSeries R u * PowerSeries.evalNegHom (mumfordSeries R u) = 1 := by
  rw [evalNegHom_mumfordSeries, mumfordSeries, mumfordSeries, mumfordExponent_neg]
  have hsub : -mumfordExponent R u =
      ((-1 : R) • (PowerSeries.X : PowerSeries R)).subst (mumfordExponent R u) := by
    rw [PowerSeries.subst_smul (hasSubst_mumfordExponent R u),
      PowerSeries.subst_X (hasSubst_mumfordExponent R u), neg_one_smul]
  rw [hsub, ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-1 : R))
    (hasSubst_mumfordExponent R u), ← PowerSeries.rescale_eq_subst,
    show PowerSeries.rescale (-1 : R) (PowerSeries.exp R) =
      PowerSeries.evalNegHom (PowerSeries.exp R) from rfl,
    ← PowerSeries.subst_mul (hasSubst_mumfordExponent R u),
    PowerSeries.exp_mul_exp_neg_eq_one (A := R)]
  ext m; rw [PowerSeries.coeff_subst' (hasSubst_mumfordExponent R u),
    finsum_eq_single _ 0 (fun d hd ↦ by simp [PowerSeries.coeff_one, hd])]
  simp [PowerSeries.coeff_one]
@[simp, grind =] theorem coeff_one_mumfordSeries (u : R) :
    PowerSeries.coeff 1 (mumfordSeries R u) = algebraMap ℚ R (1 / 12 : ℚ) * u := by
  rw [mumfordSeries, PowerSeries.coeff_subst' (hasSubst_mumfordExponent R u)]
  have hpow0 : ∀ d : ℕ, d ≠ 1 → PowerSeries.coeff 1 (mumfordExponent R u ^ d) = 0 := by
    intro d hd; rcases d with _ | _ | k
    · simp [PowerSeries.coeff_one]
    · exact absurd rfl hd
    · rw [pow_succ', pow_succ', PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
          PowerSeries.coeff a (mumfordExponent R u) *
            PowerSeries.coeff b (mumfordExponent R u * mumfordExponent R u ^ k)),
        sum_range_succ, sum_range_one]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_mumfordExponent, zero_mul,
        zero_add, Nat.sub_self, map_mul, mul_zero]
  rw [finsum_eq_single _ 1 (fun d hd ↦ by rw [hpow0 d hd, smul_zero])]
  simp [PowerSeries.coeff_exp, coeff_one_mumfordExponent]
/-- **Mumford's rank-$1$ `TwistedLoopElement`** on `Unit` with $\eta = 1$. -/
noncomputable def mumfordRMatrix (u : R) : TwistedLoopElement R Unit 1 where
  mat := Matrix.of fun _ _ ↦ mumfordSeries R u
  constantCoeff_mat := by refine Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_; simp [constantCoeff_mumfordSeries]
  symplectic := by
    refine Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_
    simp only [Matrix.mul_apply, Fintype.univ_punit, sum_singleton, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.of_apply, Matrix.one_apply_eq, map_one, mul_one]
    rw [mul_comm]; exact mumfordSeries_mul_evalNegHom R u
@[simp, grind =] theorem symplecticInv_mumfordRMatrix_apply (u : R) :
    (mumfordRMatrix R u).symplecticInv () () = mumfordSeries R (-u) := by
  dsimp [TwistedLoopElement.symplecticInv, mumfordRMatrix]
  simp [inv_one, Matrix.mul_apply, evalNegHom_mumfordSeries]
/-- Canonical `GiventalAction` induced by `mumfordRMatrix R u`. -/
noncomputable def mumfordGiventalAction (u : R) : GiventalAction R Unit :=
  GiventalAction.ofRMatrix (fun _ ↦ 1)
    (dilatonTailCoeff (mumfordRMatrix R u) ()) (mumfordRMatrix R u).symplecticInv
/-- The $1$-marked, $1$-vertex, $1$-loop dual graph of arithmetic genus $1$. -/
abbrev markedLoopGraphOneOne : TauCeti.DualGraph.{0, 0} (Fin 1) where
  Vertex := Fin 1
  Edge := Fin 1
  endpoint _ _ := 0
  genus _ := 0
  marking _ := 0
  connected v w := by rw [Subsingleton.elim v w]
private lemma card_halfEdgeAut_markedLoopGraphOneOne :
    Fintype.card (TauCeti.DualGraph.HalfEdgeAut markedLoopGraphOneOne) = 2 := by
  rw [Fintype.card_eq_nat_card]
  exact TauCeti.DualGraph.card_halfEdgeAut_of_card_edge_eq_one_of_card_vertex_eq_one
    (G := markedLoopGraphOneOne) rfl rfl
private lemma vertexFlags_markedLoopGraphOneOne_card (v : Fin 1) :
    (vertexFlags markedLoopGraphOneOne v).card = 3 := by
  have hu : vertexFlags markedLoopGraphOneOne v = univ := by
    ext f; simp [mem_vertexFlags, Subsingleton.elim (giventalFlagVertex _ f) v]
  rw [hu, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
/-- Closed-form evaluation of `giventalGraphCont` on `markedLoopGraphOneOne`. -/
theorem giventalGraphCont_markedLoopGraphOneOne {B : Type*}
    (data : GiventalAction R B) (p : Fin 1 → B) (c : Fin 1 → B) :
    giventalGraphCont data markedLoopGraphOneOne p c =
      algebraMap ℚ R (1 / 2 : ℚ) *
        (data.normFactor (p 0) * data.edgeCoeff (p 0) (p 0) 0 0 * data.legCoeff (c 0) (p 0) 0) := by
  have hd0 (v : Fin 1) : vertexModuliDim markedLoopGraphOneOne v = 0 := by
    rw [vertexModuliDim_def, vertexFlags_markedLoopGraphOneOne_card]; rfl
  have hbox : giventalFlagBox markedLoopGraphOneOne
      (fun f ↦ vertexModuliDim markedLoopGraphOneOne
        (giventalFlagVertex markedLoopGraphOneOne f)) = {0} := by
    ext A; simp [mem_giventalFlagBox, hd0, funext_iff]
  rw [giventalGraphCont_def, card_halfEdgeAut_markedLoopGraphOneOne, hbox,
    sum_singleton, giventalGraphFlagCont_def]
  simp only [Fin.prod_univ_one, Pi.zero_apply]
  have hv0 : giventalVertexCont data markedLoopGraphOneOne 0 (p 0) 0 =
      data.normFactor (p 0) := by
    rw [giventalVertexCont_def, giventalVertexContTrunc_def,
      hd0 0, vertexFlags_markedLoopGraphOneOne_card]
    have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦ Ico 2 (0 + 2)) = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ ↦ funext fun x ↦ x.elim0, fun _ x ↦ x.elim0⟩
    rw [range_one, sum_singleton, hpi0, sum_singleton, Fintype.prod_empty, one_mul]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul,
      show 2 * 0 + 3 + 0 - 2 = 1 from rfl, pow_one]
    have hcard3 : Fintype.card
        ({f // f ∈ vertexFlags markedLoopGraphOneOne 0} ⊕ Fin 0) = 3 := by
      rw [Fintype.card_sum, Fintype.card_coe, vertexFlags_markedLoopGraphOneOne_card,
        Fintype.card_fin]
    let e3 : Fin 3 ≃ {f // f ∈ vertexFlags markedLoopGraphOneOne 0} ⊕ Fin 0 :=
      (Fintype.equivFinOfCardEq hcard3).symm
    rw [← wittenKontsevichPsiFun_comp_equiv 0 e3,
      show (Sum.elim (fun f : {f // f ∈ vertexFlags markedLoopGraphOneOne 0} ↦
          (0 : GiventalFlag markedLoopGraphOneOne → ℕ) f.1) Fin.elim0) ∘ e3 =
        fun _ : Fin 3 ↦ 0 by
        ext x; rcases hx : e3 x with f | y
        · simp [Function.comp_apply, hx]
        · exact y.elim0, wittenKontsevichPsiFun_def,
      show (univ : Finset (Fin 3)).val.map (fun _ : Fin 3 ↦ (0 : ℕ)) = 0 ::ₘ 0 ::ₘ {0} by
        simp [Fin.univ_succ], wittenKontsevichPsi_zero_three, map_one, mul_one]
  rw [hv0, show ((2 : ℕ) : ℚ)⁻¹ = (1 / 2 : ℚ) by norm_num]
/-- **Non-Degenerate Witness (`mumford_givental_hodge_witness`)**: `mumfordRMatrix R u` is unitary
and reconstructs $\int_{\overline{\mathcal{M}}_{1,1}} c(u\,\mathbb{E}) = u/24$. -/
theorem mumford_givental_hodge_witness (u : R) (c : Fin 1 → Unit) :
    ((mumfordRMatrix R u).mat () () * PowerSeries.evalNegHom ((mumfordRMatrix R u).mat () ()) = 1) ∧
    (giventalSumGraphCont (mumfordGiventalAction R u)
        (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) c +
      giventalSumGraphCont (mumfordGiventalAction R u)
        markedLoopGraphOneOne c =
      (hodgeModuliCohomology R).topIntegral 1 1
        ((hodgeCohFT (hodgeModuliCohomology R) u).correlator 1 1 c)) ∧
    (giventalSumGraphCont (mumfordGiventalAction R (-1))
        (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) c +
      giventalSumGraphCont (mumfordGiventalAction R (-1))
        markedLoopGraphOneOne c =
      algebraMap ℚ R (-1 / 24 : ℚ)) := by
  have hsum_eval : ∀ w : R, giventalSumGraphCont (mumfordGiventalAction R w)
        (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) c +
      giventalSumGraphCont (mumfordGiventalAction R w)
        markedLoopGraphOneOne c = w * algebraMap ℚ R (1 / 24 : ℚ) := fun w ↦ by
    have hp1 : (univ : Finset ((PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Vertex → Unit)) =
        {fun _ ↦ ()} := by ext f; simp
    have hp2 : (univ : Finset (Fin 1 → Unit)) = {fun _ ↦ ()} := by ext f; simp
    obtain ⟨v₀⟩ : Nonempty (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Vertex := inferInstance
    rw [giventalSumGraphCont_def, giventalSumGraphCont_def,
      hp1, sum_singleton, hp2, sum_singleton,
      giventalGraphCont_singleVertex_one_one _ _ _ v₀,
      giventalGraphCont_markedLoopGraphOneOne, Subsingleton.elim (c 0) ()]
    have hleg0 : (mumfordGiventalAction R w).legCoeff () () 0 = 1 := by
      dsimp [mumfordGiventalAction]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, symplecticInv_mumfordRMatrix_apply,
        constantCoeff_mumfordSeries]
    have hleg1 : (mumfordGiventalAction R w).legCoeff () () 1 =
        -(algebraMap ℚ R (1 / 12 : ℚ) * w) := by
      dsimp [mumfordGiventalAction]
      rw [symplecticInv_mumfordRMatrix_apply, coeff_one_mumfordSeries]; ring
    have htr2 : (mumfordGiventalAction R w).transCoeff () 2 =
        algebraMap ℚ R (1 / 12 : ℚ) * w := by
      dsimp [mumfordGiventalAction]
      rw [dilatonTailCoeff_add_two (k := 0), symplecticInv_mumfordRMatrix_apply,
        coeff_one_mumfordSeries]; ring
    have hedge00 : (mumfordGiventalAction R w).edgeCoeff () () 0 0 =
        algebraMap ℚ R (1 / 12 : ℚ) * w := by
      dsimp [mumfordGiventalAction]
      rw [giventalEdgeCoeff_def, sum_range_one, Fintype.univ_punit,
        sum_singleton, symplecticInv_mumfordRMatrix_apply, Nat.add_zero, Nat.sub_self,
        coeff_one_mumfordSeries, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_mumfordSeries]; ring
    rw [hleg0, hleg1, htr2, hedge00]
    dsimp only [mumfordGiventalAction, GiventalAction.ofRMatrix_normFactor]
    have h24 : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 12 : ℚ) =
        algebraMap ℚ R (1 / 24 : ℚ) := by rw [← map_mul]; norm_num
    linear_combination w * h24
  refine ⟨by simpa [mumfordRMatrix] using mumfordSeries_mul_evalNegHom R u, ?_, ?_⟩
  · rw [hsum_eval u, (hodge_cohft_witness.{u, u} u).2.1 c]
  · rw [hsum_eval (-1), neg_one_mul, ← map_neg]; norm_num
end MumfordHodgeWitness
end AlgebraicGeometry.ModuliCurveK3
