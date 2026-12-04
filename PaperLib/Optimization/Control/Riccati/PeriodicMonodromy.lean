module

public import PaperLib.Optimization.Control.Riccati.PeriodicParametric

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Periodic PDARE Monotonicity, Monodromy Stability, and Discounted LQR Optimality

Closed-loop monodromy stability, Loewner parameter monotonicity, discounted infinite-horizon LQR
optimality, and finite-dimensional tightness witnesses for periodic parametric discrete-time
algebraic Riccati equations (`Matrix.IsPeriodicPDARE`) on canonical `Matrix` carriers over
$\mathbb{R}$, handling empty index types without extra hypotheses:

1. **Periodic feedback gain, closed-loop transitions, and monodromy**:
   `Matrix.periodicPDAREGain`, `Matrix.periodicPDAREClosedLoop`,
   `Matrix.periodicPDAREClosedLoopTraj`, and `Matrix.periodicPDAREMonodromy`.
2. **Loewner monotonicity and monodromy stability**: monotonicity of periodic PDARE solutions in
   the discount schedule $\gamma$ (`Matrix.isPeriodicPDARE_posSemidef_sub`), conjugation of the
   one-period closed-loop monodromy (`Matrix.periodicPDAREMonodromy_eq_conj`), spectral Schur
   stability equivalence (`Matrix.isSchurStable_periodicPDAREMonodromy_iff`), automatic stability
   whenever $\prod_\tau (1 - \gamma(\tau)) \le 1$
   (`Matrix.isSchurStable_periodicPDAREMonodromy_of_prod_le_one`), and geometric trajectory decay
   and convergence to `0`.
3. **Discounted infinite-horizon LQR optimality and tightness witnesses**: exact `HasSum`, global
   optimality lower bound, and uniqueness of the constant-$\gamma$ PDARE feedback (`γ < 1`), plus
   `Fin 2` and `Fin 1` positive and sharpness witnesses.

## Main declarations

- `Matrix.periodicPDAREGain`, `Matrix.periodicPDAREGain_def`, `Matrix.periodicPDAREClosedLoop`,
  `Matrix.periodicPDAREClosedLoop_def`, `Matrix.periodicPDAREClosedLoopTraj`,
  `Matrix.periodicPDAREClosedLoopTraj_def`, `Matrix.periodicPDAREClosedLoopTraj_zero`,
  `Matrix.periodicPDAREClosedLoopTraj_succ`, `Matrix.periodicPDAREMonodromy`,
  `Matrix.periodicPDAREMonodromy_def`.
- `Matrix.isPeriodicPDARE_posSemidef_sub`, `Matrix.periodicPDAREMonodromy_eq_conj`,
  `Matrix.isSchurStable_periodicPDAREMonodromy_iff`,
  `Matrix.isSchurStable_periodicPDAREMonodromy_of_prod_le_one`,
  `Matrix.periodicPDAREClosedLoopTraj_eq_monodromy_pow`,
  `Matrix.exists_norm_le_periodicPDAREClosedLoopTraj`,
  `Matrix.tendsto_periodicPDAREClosedLoopTraj_zero`.
- `Matrix.hasSum_discountedLqrCost_of_pdare`, `Matrix.le_tsum_discountedLqrCost_of_pdare`,
  `Matrix.tsum_discountedLqrCost_eq_iff_of_pdare`.
- `Matrix.periodicPDARE_fin_two_witnesses`,
  `Matrix.periodicPDARE_not_schurStable_of_neg_gamma_fin_one`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### Private periodic-product, conjugation, and quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_transpose_mul_mul_real {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_quad_nonneg_real {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff_real {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isUnit_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit Aᵀ :=
  (isUnit_iff_isUnit_det Aᵀ).mpr (by simpa [det_transpose] using (isUnit_iff_isUnit_det A).mp hA)

private lemma inv_pow_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) (k : ℕ) : (A ^ k)⁻¹ = A⁻¹ ^ k := by
  let _ := hA.invertible
  let _ := (hA.pow k).invertible
  rw [← Matrix.invOf_eq_nonsing_inv, ← Matrix.invOf_eq_nonsing_inv]
  exact invOf_pow A k

private lemma inv_smul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c ≠ 0) {A : Matrix n n ℝ} (hA : IsUnit A) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have h1 : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA)]
  exact Matrix.inv_eq_right_inv h1

private lemma isSchurStable_conj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A W : Matrix n n ℝ} (hW : IsUnit W) :
    (W * A * W⁻¹).IsSchurStable ↔ A.IsSchurStable := by
  have hpow : ∀ k : ℕ, (W * A * W⁻¹) ^ k = W * (A ^ k) * W⁻¹ := by
    intro k
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc (W * A ^ k * W⁻¹) * (W * A * W⁻¹)
          = W * A ^ k * ((W⁻¹ * W) * (A * W⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = W * (A ^ k * A) * W⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hW), Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [isSchurStable_iff, isSchurStable_iff]
  constructor
  · intro h
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ W⁻¹ * M * W) := by fun_prop
    have hlim := (hcont.tendsto 0).comp h
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards with k
    simp only [Function.comp_def, hpow k]
    calc W⁻¹ * (W * A ^ k * W⁻¹) * W
        = (W⁻¹ * W) * A ^ k * (W⁻¹ * W) := by simp only [Matrix.mul_assoc]
      _ = A ^ k := by
        rw [Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hW), Matrix.one_mul,
          Matrix.mul_one]
  · intro h
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ W * M * W⁻¹) := by fun_prop
    have hlim := (hcont.tendsto 0).comp h
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards with k
    simp only [Function.comp_def, hpow k]

private lemma fin_ofNat_self (T : ℕ) [NeZero T] : Fin.ofNat T T = 0 := by
  ext; simp

private lemma fin_ofNat_add_one (T : ℕ) [NeZero T] (k : ℕ) :
    Fin.ofNat T (k + 1) = Fin.ofNat T k + 1 := by
  ext
  change (k + 1) % T = (k % T + 1 % T) % T
  rw [Nat.add_mod]

private lemma fin_ofNat_add_T (T : ℕ) [NeZero T] (k : ℕ) :
    Fin.ofNat T (k + T) = Fin.ofNat T k := by
  ext
  change (k + T) % T = k % T
  rw [Nat.add_mod_right]

private lemma fin_prod_shift_sub {T : ℕ} [NeZero T] (γ : Fin T → ℝ) (τ : Fin T) :
    (∏ j ∈ Finset.range T, (1 - γ (τ + Fin.ofNat T j))) = ∏ σ : Fin T, (1 - γ σ) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ 1 - γ (τ + Fin.ofNat T j)) T]
  have hcongr :
      (∏ j : Fin T, (1 - γ (τ + Fin.ofNat T (j : ℕ)))) = ∏ j : Fin T, (1 - γ (τ + j)) :=
    Fintype.prod_congr _ _ fun j ↦ by simp [Fin.ofNat_eq_cast]
  rw [hcongr]
  exact Fintype.prod_equiv (Equiv.addLeft τ) (fun j ↦ 1 - γ (τ + j)) (fun σ ↦ 1 - γ σ)
    (fun _ ↦ rfl)

private lemma transpose_pow_mul_conj_pow {n : Type*} [Fintype n] [DecidableEq n]
    (F X : Matrix n n ℝ) (k : ℕ) :
    Fᵀ ^ k * (Fᵀ * X * F) * F ^ k = Fᵀ ^ (k + 1) * X * F ^ (k + 1) := by
  rw [pow_succ Fᵀ k, pow_succ' F k]
  simp only [Matrix.mul_assoc]

private lemma stein_quad_eq_conjugate_symm {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix m m ℝ) :
    A⁻¹ * B * S * Bᵀ * A⁻¹ᵀ = (Bᵀ * A⁻¹ᵀ)ᵀ * S * (Bᵀ * A⁻¹ᵀ) := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private noncomputable def stepProd {n : Type*} [Fintype n] [DecidableEq n] (T : ℕ) [NeZero T]
    (g : Fin T → Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | k + 1 => g (Fin.ofNat T k) * stepProd T g k

private lemma stepProd_zero {n : Type*} [Fintype n] [DecidableEq n] (T : ℕ) [NeZero T]
    (g : Fin T → Matrix n n ℝ) : stepProd T g 0 = 1 := rfl

private lemma stepProd_succ {n : Type*} [Fintype n] [DecidableEq n] (T : ℕ) [NeZero T]
    (g : Fin T → Matrix n n ℝ) (k : ℕ) :
    stepProd T g (k + 1) = g (Fin.ofNat T k) * stepProd T g k := rfl

private lemma stepProd_eq_natRec {n : Type*} [Fintype n] [DecidableEq n] (T : ℕ) [NeZero T]
    (g : Fin T → Matrix n n ℝ) (k : ℕ) :
    stepProd T g k = Nat.rec (1 : Matrix n n ℝ) (fun j acc ↦ g (Fin.ofNat T j) * acc) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stepProd_succ, ih]

private lemma stepProd_add_T {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ} [NeZero T]
    (g : Fin T → Matrix n n ℝ) (m : ℕ) :
    stepProd T g (m + T) = stepProd T g m * stepProd T g T := by
  induction m with
  | zero => simp [stepProd_zero]
  | succ m ih =>
    rw [Nat.succ_add, stepProd_succ, fin_ofNat_add_T, ih, stepProd_succ, Matrix.mul_assoc]

private lemma stepProd_add_mul_T {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ} [NeZero T]
    (g : Fin T → Matrix n n ℝ) (r q : ℕ) :
    stepProd T g (r + q * T) = stepProd T g r * (stepProd T g T) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, stepProd_add_T, ih, pow_succ, Matrix.mul_assoc]

end PrivateHelpers

/-! ### Closed-loop gain, periodic transition, trajectory, and monodromy -/

section ClosedLoopDefinitions

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m] {T : ℕ}

/-- Time-periodic feedback gain `K τ = lqrGain A B R (P (τ + 1))`. -/
noncomputable def periodicPDAREGain [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (τ : Fin T) : Matrix m n ℝ :=
  lqrGain A B R (P (τ + 1))

/-- Definitional formula for `Matrix.periodicPDAREGain`. -/
theorem periodicPDAREGain_def [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Fin T → Matrix n n ℝ) (τ : Fin T) :
    periodicPDAREGain A B R P τ = lqrGain A B R (P (τ + 1)) := rfl

/-- One-step closed-loop transition matrix `A_c τ = A - B * lqrGain A B R (P (τ + 1))`. -/
noncomputable def periodicPDAREClosedLoop [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (τ : Fin T) : Matrix n n ℝ :=
  A - B * periodicPDAREGain A B R P τ

/-- Definitional formula for `Matrix.periodicPDAREClosedLoop`. -/
theorem periodicPDAREClosedLoop_def [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (τ : Fin T) :
    periodicPDAREClosedLoop A B R P τ = A - B * lqrGain A B R (P (τ + 1)) := rfl

/-- Periodic closed-loop state trajectory `x(k + 1) = A_c(k mod T) x(k)` initialized at `x₀`. -/
noncomputable def periodicPDAREClosedLoopTraj [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => periodicPDAREClosedLoop A B R P (Fin.ofNat T k) *ᵥ
      periodicPDAREClosedLoopTraj A B R P x₀ k

/-- Structural recursion characterization of `Matrix.periodicPDAREClosedLoopTraj`. -/
theorem periodicPDAREClosedLoopTraj_def [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) :
    periodicPDAREClosedLoopTraj A B R P x₀ =
      Nat.rec x₀ (fun k xk ↦ periodicPDAREClosedLoop A B R P (Fin.ofNat T k) *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [periodicPDAREClosedLoopTraj, ih]

/-- At step `0`, `Matrix.periodicPDAREClosedLoopTraj` equals `x₀`. -/
@[simp, grind =]
lemma periodicPDAREClosedLoopTraj_zero [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) :
    periodicPDAREClosedLoopTraj A B R P x₀ 0 = x₀ := rfl

/-- One-step recursion for `Matrix.periodicPDAREClosedLoopTraj`. -/
@[simp, grind =]
lemma periodicPDAREClosedLoopTraj_succ [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    periodicPDAREClosedLoopTraj A B R P x₀ (k + 1) =
      periodicPDAREClosedLoop A B R P (Fin.ofNat T k) *ᵥ
        periodicPDAREClosedLoopTraj A B R P x₀ k := rfl

omit [DecidableEq m] in
/-- One-period closed-loop monodromy matrix `A_c(T-1) * ... * A_c(0)`. -/
noncomputable def periodicPDAREMonodromy [DecidableEq n] [NeZero T] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) : Matrix n n ℝ :=
  Nat.rec 1 (fun k acc ↦ periodicPDAREClosedLoop A B R P (Fin.ofNat T k) * acc) T

/-- Definitional formula for `Matrix.periodicPDAREMonodromy`. -/
theorem periodicPDAREMonodromy_def [DecidableEq n] [NeZero T] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) :
    periodicPDAREMonodromy A B R P =
      Nat.rec 1 (fun k acc ↦ periodicPDAREClosedLoop A B R P (Fin.ofNat T k) * acc) T := rfl

end ClosedLoopDefinitions

/-! ### Loewner monotonicity and monodromy Schur stability -/

section MonotonicityAndMonodromy

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {T : ℕ} [NeZero T]

/-- **Loewner monotonicity of periodic PDARE solutions in `γ`**: if `γ₁ τ ≤ γ₂ τ < 1` for all
`τ : Fin T` and `P₁, P₂` solve the respective periodic PDAREs, then `P₁ τ ≤ P₂ τ` in the Loewner
order (`(P₂ τ - P₁ τ).PosSemidef`). -/
theorem isPeriodicPDARE_posSemidef_sub {A : Matrix n n ℝ} (hA : IsUnit A) {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) {R : Matrix m m ℝ} (hR : R.PosDef) {γ₁ γ₂ : Fin T → ℝ}
    (hγ₁₂ : ∀ σ : Fin T, γ₁ σ ≤ γ₂ σ) (hγ₂ : ∀ σ : Fin T, γ₂ σ < 1)
    {P₁ P₂ : Fin T → Matrix n n ℝ}
    (hP₁ : IsPeriodicPDARE A B R γ₁ P₁) (hP₂ : IsPeriodicPDARE A B R γ₂ P₂) (τ : Fin T) :
    (P₂ τ - P₁ τ).PosSemidef := by
  have hγ₁ : ∀ σ : Fin T, γ₁ σ < 1 := fun σ ↦ lt_of_le_of_lt (hγ₁₂ σ) (hγ₂ σ)
  obtain ⟨hP₁_pos, _⟩ := isPeriodicPDARE_iff.mp hP₁
  obtain ⟨hP₂_pos, _⟩ := isPeriodicPDARE_iff.mp hP₂
  have hM₁ : (periodicPDARESteinMat A γ₁).IsSchurStable :=
    isSchurStable_periodicPDARESteinMat_of_isPeriodicPDARE hA hctrl hR hγ₁ hP₁
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  set S : Matrix n n ℝ := A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ
  set W₁ : Fin T → Matrix n n ℝ := fun σ ↦ (P₁ σ)⁻¹
  set W₂ : Fin T → Matrix n n ℝ := fun σ ↦ (P₂ σ)⁻¹
  set D : Fin T → Matrix n n ℝ := fun σ ↦ W₁ σ - W₂ σ
  have hW₁_step : ∀ σ : Fin T, W₁ σ = (1 - γ₁ σ) • (Fᵀ * W₁ (σ + 1) * F + S) := fun σ ↦ by
    simpa only [F, S, W₁, Matrix.mul_assoc] using inv_eq_of_isPeriodicPDARE hA B hR hγ₁ hP₁ σ
  have hW₂_step : ∀ σ : Fin T, W₂ σ = (1 - γ₂ σ) • (Fᵀ * W₂ (σ + 1) * F + S) := fun σ ↦ by
    simpa only [F, S, W₂, Matrix.mul_assoc] using inv_eq_of_isPeriodicPDARE hA B hR hγ₂ hP₂ σ
  have hD_step : ∀ σ : Fin T, (D σ - (1 - γ₁ σ) • (Fᵀ * D (σ + 1) * F)).PosSemidef := by
    intro σ
    have hdiff : D σ - (1 - γ₁ σ) • (Fᵀ * D (σ + 1) * F) =
        (γ₂ σ - γ₁ σ) • (Fᵀ * W₂ (σ + 1) * F + S) := by
      dsimp only [D]
      rw [hW₁_step σ, hW₂_step σ, Matrix.mul_sub, Matrix.sub_mul]
      module
    rw [hdiff]
    have hS_psd : S.PosSemidef := by
      dsimp only [S]
      rw [stein_quad_eq_conjugate_symm A B R⁻¹]
      exact posSemidef_transpose_mul_mul_real _ hR.inv.posSemidef
    exact PosSemidef.smul
      ((posSemidef_transpose_mul_mul_real F (hP₂_pos (σ + 1)).inv.posSemidef).add hS_psd)
      (sub_nonneg.mpr (hγ₁₂ σ))
  have hD_iter : ∀ k : ℕ, ∀ σ : Fin T,
      (D σ - (∏ j ∈ Finset.range k, (1 - γ₁ (σ + Fin.ofNat T j))) •
        (Fᵀ ^ k * D (σ + Fin.ofNat T k) * F ^ k)).PosSemidef := by
    intro k
    induction k with
    | zero => intro σ; simpa using PosSemidef.zero
    | succ k ih =>
      intro σ
      let p_k : ℝ := ∏ j ∈ Finset.range k, (1 - γ₁ (σ + Fin.ofNat T j))
      let c_k : ℝ := 1 - γ₁ (σ + Fin.ofNat T k)
      have hp_eq : ∏ j ∈ Finset.range (k + 1), (1 - γ₁ (σ + Fin.ofNat T j)) = p_k * c_k := by
        dsimp only [p_k, c_k]; rw [Finset.prod_range_succ]
      have hsub_mul : ∀ X Y Z₁ Z₂ : Matrix n n ℝ,
          X * (Z₁ - Z₂) * Y = X * Z₁ * Y - X * Z₂ * Y := fun X Y Z₁ Z₂ ↦ by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have hde : D σ - (p_k * c_k) •
            (Fᵀ ^ (k + 1) * D (σ + Fin.ofNat T (k + 1)) * F ^ (k + 1)) =
          (D σ - p_k • (Fᵀ ^ k * D (σ + Fin.ofNat T k) * F ^ k)) +
            p_k • (Fᵀ ^ k * (D (σ + Fin.ofNat T k) -
              c_k • (Fᵀ * D (σ + Fin.ofNat T k + 1) * F)) * F ^ k) := by
        rw [fin_ofNat_add_one, ← add_assoc,
          hsub_mul (Fᵀ ^ k) (F ^ k) (D (σ + Fin.ofNat T k))
            (c_k • (Fᵀ * D (σ + Fin.ofNat T k + 1) * F)),
          Matrix.mul_smul, Matrix.smul_mul,
          transpose_pow_mul_conj_pow F (D (σ + Fin.ofNat T k + 1)) k,
          smul_sub, smul_smul]
        abel
      rw [hp_eq, hde]
      refine (ih σ).add (PosSemidef.smul ?_ ?_)
      · rw [← transpose_pow F k]
        exact posSemidef_transpose_mul_mul_real (F ^ k) (hD_step (σ + Fin.ofNat T k))
      · exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hγ₁ _).le
  have hstein_D : (steinLinearMap (periodicPDARESteinMat A γ₁) (D τ)).PosSemidef := by
    have hT := hD_iter T τ
    rw [fin_ofNat_self, add_zero, fin_prod_shift_sub] at hT
    have hprodC₁ : 0 ≤ ∏ σ : Fin T, (1 - γ₁ σ) :=
      Finset.prod_nonneg fun σ _ ↦ sub_nonneg.mpr (hγ₁ σ).le
    have hM : (periodicPDARESteinMat A γ₁)ᵀ * D τ * periodicPDARESteinMat A γ₁ =
        (∏ σ : Fin T, (1 - γ₁ σ)) • (Fᵀ ^ T * D τ * F ^ T) := by
      dsimp only [F]
      simp only [periodicPDARESteinMat_def, transpose_smul, transpose_pow, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hprodC₁, Matrix.mul_assoc]
    rwa [steinLinearMap_apply, hM]
  have hW_sub : (W₁ τ - W₂ τ).PosSemidef := by
    have hDW : D τ = steinSeries (periodicPDARESteinMat A γ₁)
        (steinLinearMap (periodicPDARESteinMat A γ₁) (D τ)) :=
      hM₁.eq_steinSeries_of_steinLinearMap_eq rfl
    change (D τ).PosSemidef
    rw [hDW]
    exact hM₁.posSemidef_steinSeries hstein_D
  have hinv_le := PosDef.inv_sub_inv_posSemidef (hP₂_pos τ).inv (hP₁_pos τ).inv hW_sub
  let _ := (hP₁_pos τ).isUnit.invertible
  let _ := (hP₂_pos τ).isUnit.invertible
  simpa only [Matrix.inv_inv_of_invertible] using hinv_le

/-- **Closed-loop monodromy conjugation**: along any periodic PDARE solution `P` with
`W₀ = (P 0)⁻¹`, the one-period monodromy matrix satisfies
`periodicPDAREMonodromy A B R P = W₀ * ((∏ τ, (1 - γ τ)) • ((Aᵀ)⁻¹ ^ T)) * W₀⁻¹`. -/
theorem periodicPDAREMonodromy_eq_conj {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {γ : Fin T → ℝ} {P : Fin T → Matrix n n ℝ}
    (hP : IsPeriodicPDARE A B R γ P) :
    periodicPDAREMonodromy A B R P =
      (P 0)⁻¹ * ((∏ τ : Fin T, (1 - γ τ)) • ((Aᵀ)⁻¹ ^ T)) * P 0 := by
  obtain ⟨hP_pos, hP_eq⟩ := isPeriodicPDARE_iff.mp hP
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  have hstep_Ac : ∀ τ : Fin T,
      periodicPDAREClosedLoop A B R P τ =
        (1 - γ τ) • ((P (τ + 1))⁻¹ * F * P τ) := by
    intro τ
    have hfac := riccatiStep_zero_eq_mul_closedLoop A B R (P (τ + 1))
    rw [← hP_eq τ, ← periodicPDAREClosedLoop_def] at hfac
    have h1 := congrArg ((P (τ + 1))⁻¹ * F * ·) hfac
    have hinvA : F * Aᵀ = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_transpose_of_isUnit hA))
    have hinvP : (P (τ + 1))⁻¹ * P (τ + 1) = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hP_pos (τ + 1)).isUnit)
    have hLHS : (P (τ + 1))⁻¹ * F * (Aᵀ * P (τ + 1) * periodicPDAREClosedLoop A B R P τ) =
        periodicPDAREClosedLoop A B R P τ := by
      calc (P (τ + 1))⁻¹ * F * (Aᵀ * P (τ + 1) * periodicPDAREClosedLoop A B R P τ)
          = (P (τ + 1))⁻¹ * ((F * Aᵀ) * P (τ + 1)) * periodicPDAREClosedLoop A B R P τ := by
            simp only [Matrix.mul_assoc]
        _ = ((P (τ + 1))⁻¹ * P (τ + 1)) * periodicPDAREClosedLoop A B R P τ := by
            rw [hinvA, Matrix.one_mul]
        _ = periodicPDAREClosedLoop A B R P τ := by rw [hinvP, Matrix.one_mul]
    rw [hLHS, Matrix.mul_smul] at h1
    exact h1.symm
  have hprod_k : ∀ k : ℕ,
      stepProd T (periodicPDAREClosedLoop A B R P) k =
        (∏ j ∈ Finset.range k, (1 - γ (Fin.ofNat T j))) •
          ((P (Fin.ofNat T k))⁻¹ * F ^ k * P 0) := by
    intro k
    induction k with
    | zero =>
      simp only [stepProd_zero, Finset.range_zero, Finset.prod_empty, Fin.ofNat_zero, pow_zero,
        Matrix.mul_one, one_smul]
      exact (Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hP_pos 0).isUnit)).symm
    | succ k ih =>
      rw [stepProd_succ, ih, hstep_Ac (Fin.ofNat T k), fin_ofNat_add_one, Finset.prod_range_succ,
        pow_succ']
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hM : ((P (Fin.ofNat T k + 1))⁻¹ * F * P (Fin.ofNat T k)) *
            ((P (Fin.ofNat T k))⁻¹ * F ^ k * P 0) =
          (P (Fin.ofNat T k + 1))⁻¹ * (F * F ^ k) * P 0 := by
        calc ((P (Fin.ofNat T k + 1))⁻¹ * F * P (Fin.ofNat T k)) *
              ((P (Fin.ofNat T k))⁻¹ * F ^ k * P 0)
            = (P (Fin.ofNat T k + 1))⁻¹ * F *
                ((P (Fin.ofNat T k) * (P (Fin.ofNat T k))⁻¹) * F ^ k) * P 0 := by
              simp only [Matrix.mul_assoc]
          _ = (P (Fin.ofNat T k + 1))⁻¹ * (F * F ^ k) * P 0 := by
              rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hP_pos _).isUnit),
                Matrix.one_mul]
              simp only [Matrix.mul_assoc]
      rw [hM]
  rw [periodicPDAREMonodromy_def, ← stepProd_eq_natRec]
  have hT := hprod_k T
  rw [fin_ofNat_self, ← Fin.prod_univ_eq_prod_range (fun j ↦ 1 - γ (Fin.ofNat T j)) T] at hT
  have hprod_eq : (∏ j : Fin T, (1 - γ (Fin.ofNat T (j : ℕ)))) = ∏ τ : Fin T, (1 - γ τ) :=
    Fintype.prod_congr _ _ fun j ↦ by simp [Fin.ofNat_eq_cast]
  rw [hprod_eq, ← Matrix.smul_mul, ← Matrix.mul_smul] at hT
  exact hT

/-- **Spectral characterization of closed-loop periodic monodromy Schur stability**: along a
positive-definite periodic PDARE solution `P` with `γ < 1`, `periodicPDAREMonodromy A B R P` is
Schur stable if and only if every `ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom)` satisfies
`∏ τ, (1 - γ τ) < ‖ν‖`. -/
theorem isSchurStable_periodicPDAREMonodromy_iff {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1)
    {P : Fin T → Matrix n n ℝ} (hP : IsPeriodicPDARE A B R γ P) :
    (periodicPDAREMonodromy A B R P).IsSchurStable ↔
      ∀ ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom),
        ∏ σ : Fin T, (1 - γ σ) < ‖ν‖ := by
  obtain ⟨hP_pos, _⟩ := isPeriodicPDARE_iff.mp hP
  have hconj := periodicPDAREMonodromy_eq_conj hA hP
  let _ := (hP_pos 0).isUnit.invertible
  have hconj' : periodicPDAREMonodromy A B R P =
      (P 0)⁻¹ * ((∏ τ : Fin T, (1 - γ τ)) • ((Aᵀ)⁻¹ ^ T)) * (P 0)⁻¹⁻¹ := by
    simpa only [Matrix.inv_inv_of_invertible] using hconj
  rw [hconj', isSchurStable_conj_of_isUnit (hP_pos 0).inv.isUnit,
    isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  set c : ℝ := ∏ σ : Fin T, (1 - γ σ)
  have hprodC_pos : 0 < c := Finset.prod_pos fun σ _ ↦ sub_pos.mpr (hγ σ)
  have hprodC_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hprodC_pos.ne'
  set X : Matrix n n ℂ := ((A ^ T).map Complex.ofRealHom)ᵀ
  set Z : Matrix n n ℂ := (c • ((Aᵀ)⁻¹ ^ T)).map Complex.ofRealHom
  have hXZ : X * Z = (c : ℂ) • 1 ∧ Z * X = (c : ℂ) • 1 := by
    have hFT : (Aᵀ) ^ T * (Aᵀ)⁻¹ ^ T = 1 := by
      rw [← inv_pow_of_isUnit (isUnit_transpose_of_isUnit hA) T,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
          ((isUnit_transpose_of_isUnit hA).pow T))]
    have hFT' : (Aᵀ)⁻¹ ^ T * (Aᵀ) ^ T = 1 := by
      rw [← inv_pow_of_isUnit (isUnit_transpose_of_isUnit hA) T,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
          ((isUnit_transpose_of_isUnit hA).pow T))]
    have hXeq : X = ((Aᵀ) ^ T).map Complex.ofRealHom := by
      dsimp only [X]; rw [← transpose_pow]; rfl
    have hZeq : Z = (c : ℂ) • (((Aᵀ)⁻¹ ^ T).map Complex.ofRealHom) := by
      ext i j; simp only [Z, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        Complex.ofRealHom_eq_coe]
    constructor
    · rw [hXeq, hZeq, Matrix.mul_smul]
      have hmap : ((Aᵀ) ^ T).map Complex.ofRealHom * ((Aᵀ)⁻¹ ^ T).map Complex.ofRealHom = 1 := by
        simpa [map_mul] using congrArg Complex.ofRealHom.mapMatrix hFT
      rw [hmap]
    · rw [hXeq, hZeq, Matrix.smul_mul]
      have hmap : ((Aᵀ)⁻¹ ^ T).map Complex.ofRealHom * ((Aᵀ) ^ T).map Complex.ofRealHom = 1 := by
        simpa [map_mul] using congrArg Complex.ofRealHom.mapMatrix hFT'
      rw [hmap]
  have hspecT : spectrum ℂ ((A ^ T).map Complex.ofRealHom) = spectrum ℂ X := by
    dsimp only [X]; exact (Matrix.spectrum_transpose _).symm
  rw [hspecT]
  constructor
  · intro h ν hν
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
    obtain ⟨v, hv_ne, hXv⟩ := hν
    have hν_ne : ν ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hXv
      have hv0 : v = 0 := by
        have h1 := congrArg (Z *ᵥ ·) hXv
        rw [mulVec_mulVec, hXZ.2, smul_mulVec, one_mulVec, mulVec_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_left hprodC_ne
      exact hv_ne hv0
    have hZv : Z *ᵥ v = ((c : ℂ) / ν) • v := by
      have h1 := congrArg (Z *ᵥ ·) hXv
      rw [mulVec_mulVec, hXZ.2, smul_mulVec, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (ν⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hν_ne, one_smul] at h2
      rw [← h2, div_eq_mul_inv, mul_comm]
    have hμ_lt : ‖(c : ℂ) / ν‖ < 1 :=
      h _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hZv⟩)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hprodC_pos.le,
      div_lt_one (norm_pos_iff.mpr hν_ne)] at hμ_lt
    exact hμ_lt
  · intro h μ hμ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv_ne, hZv⟩ := hμ
    have hμ_ne : μ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hZv
      have hv0 : v = 0 := by
        have h1 := congrArg (X *ᵥ ·) hZv
        rw [mulVec_mulVec, hXZ.1, smul_mulVec, one_mulVec, mulVec_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_left hprodC_ne
      exact hv_ne hv0
    have hXv : X *ᵥ v = ((c : ℂ) / μ) • v := by
      have h1 := congrArg (X *ᵥ ·) hZv
      rw [mulVec_mulVec, hXZ.1, smul_mulVec, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (μ⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
      rw [← h2, div_eq_mul_inv, mul_comm]
    have hlt := h _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hXv⟩)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hprodC_pos.le,
      lt_div_iff₀ (norm_pos_iff.mpr hμ_ne)] at hlt
    exact lt_of_mul_lt_mul_left (by simpa [mul_one] using hlt) hprodC_pos.le

/-- Whenever a periodic PDARE solution exists and `∏ τ, (1 - γ τ) ≤ 1` (in particular whenever
`γ τ ∈ [0, 1)` for all `τ`), the closed-loop monodromy `periodicPDAREMonodromy A B R P` is
automatically Schur stable. -/
theorem isSchurStable_periodicPDAREMonodromy_of_prod_le_one {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) {R : Matrix m m ℝ} (hR : R.PosDef)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) (hprod : ∏ σ : Fin T, (1 - γ σ) ≤ 1)
    {P : Fin T → Matrix n n ℝ} (hP : IsPeriodicPDARE A B R γ P) :
    (periodicPDAREMonodromy A B R P).IsSchurStable := by
  have hspec := (isSchurStable_periodicPDARESteinMat_iff_spectrum hA hγ).mp
    (isSchurStable_periodicPDARESteinMat_of_isPeriodicPDARE hA hctrl hR hγ hP)
  rw [isSchurStable_periodicPDAREMonodromy_iff hA hγ hP]
  intro ν hν
  have hlt := hspec ν hν
  by_cases h1 : ‖ν‖ < 1
  · nlinarith [norm_nonneg ν]
  · have hge : 1 ≤ ‖ν‖ := not_lt.mp h1
    by_cases hlt1 : ∏ σ : Fin T, (1 - γ σ) < 1
    · exact lt_of_lt_of_le hlt1 hge
    · have heq : ∏ σ : Fin T, (1 - γ σ) = 1 := le_antisymm hprod (not_lt.mp hlt1)
      rw [heq] at hlt ⊢
      nlinarith [norm_nonneg ν]

/-- Period-division decomposition of `Matrix.periodicPDAREClosedLoopTraj`:
`x(r + q * T) = A_c(r-1)...A_c(0) * (Φ_c ^ q) *ᵥ x₀`. -/
theorem periodicPDAREClosedLoopTraj_eq_monodromy_pow (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) (r q : ℕ) :
    periodicPDAREClosedLoopTraj A B R P x₀ (r + q * T) =
      (Nat.rec (1 : Matrix n n ℝ)
          (fun j acc ↦ periodicPDAREClosedLoop A B R P (Fin.ofNat T j) * acc) r *
        (periodicPDAREMonodromy A B R P) ^ q) *ᵥ x₀ := by
  have htraj : ∀ k : ℕ, periodicPDAREClosedLoopTraj A B R P x₀ k =
      stepProd T (periodicPDAREClosedLoop A B R P) k *ᵥ x₀ := by
    intro k
    induction k with
    | zero => simp [stepProd_zero]
    | succ k ih => rw [periodicPDAREClosedLoopTraj_succ, ih, stepProd_succ, mulVec_mulVec]
  rw [htraj (r + q * T), stepProd_add_mul_T, periodicPDAREMonodromy_def, ← stepProd_eq_natRec,
    ← stepProd_eq_natRec]

/-- **Geometric closed-loop decay for periodic PDAREs**: when `periodicPDAREMonodromy A B R P` is
Schur stable, there exist `M > 0` and `α ∈ (0, 1)` such that
`‖WithLp.toLp 2 (periodicPDAREClosedLoopTraj A B R P x₀ k)‖ ≤ M * α ^ k * ‖WithLp.toLp 2 x₀‖`
for all `k : ℕ` and `x₀ : n → ℝ`. -/
theorem exists_norm_le_periodicPDAREClosedLoopTraj {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Fin T → Matrix n n ℝ}
    (hmono : (periodicPDAREMonodromy A B R P).IsSchurStable) :
    ∃ M > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x₀ : n → ℝ),
      ‖WithLp.toLp 2 (periodicPDAREClosedLoopTraj A B R P x₀ k)‖ ≤
        M * α ^ k * ‖WithLp.toLp 2 x₀‖ := by
  classical
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨M₀, hM₀, ρ, hρ, hbound⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hmono
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  let α : ℝ := ρ ^ ((1 : ℝ) / (T : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hρ.1 _
  have hα_lt : α < 1 := Real.rpow_lt_one hρ.1.le hρ.2 (by positivity)
  have hα_pow_T : α ^ T = ρ := by
    rw [← Real.rpow_natCast α T]
    dsimp only [α]
    rw [← Real.rpow_mul hρ.1.le, one_div_mul_cancel hT_pos.ne', Real.rpow_one]
  let G : ℕ → Matrix n n ℝ := stepProd T (periodicPDAREClosedLoop A B R P)
  let Bmax : ℝ := 1 + ∑ r ∈ Finset.range T, ‖G r‖
  have hBmax_pos : 0 < Bmax := by
    have : 0 ≤ ∑ r ∈ Finset.range T, ‖G r‖ := Finset.sum_nonneg fun r _ ↦ norm_nonneg _
    dsimp only [Bmax]; linarith
  have hBmax_ge : ∀ r < T, ‖G r‖ ≤ Bmax := fun r hr ↦ by
    have hle := Finset.single_le_sum (f := fun j ↦ ‖G j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hr)
    dsimp only [Bmax]; linarith
  let M : ℝ := Bmax * M₀ / α ^ (T - 1)
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, α, ⟨hα_pos, hα_lt⟩, fun k x₀ ↦ ?_⟩
  set q : ℕ := k / T
  set r : ℕ := k % T
  have hkr : k = r + q * T := by
    dsimp only [r, q]; linarith [Nat.div_add_mod k T, Nat.mul_comm q T]
  have hr_lt : r < T := Nat.mod_lt k (NeZero.pos T)
  have htraj_eq : periodicPDAREClosedLoopTraj A B R P x₀ k =
      G r *ᵥ (((periodicPDAREMonodromy A B R P) ^ q) *ᵥ x₀) := by
    conv_lhs => rw [hkr]
    rw [periodicPDAREClosedLoopTraj_eq_monodromy_pow, ← stepProd_eq_natRec, mulVec_mulVec]
  have hnorm_G : ∀ (Bmat : Matrix n n ℝ) (y : n → ℝ),
      ‖WithLp.toLp 2 (Bmat *ᵥ y)‖ ≤ ‖Bmat‖ * ‖WithLp.toLp 2 y‖ := by
    intro Bmat y
    have hrep : Bmat * replicateCol Unit y = replicateCol Unit (Bmat *ᵥ y) := by
      ext i u; simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [← frobenius_norm_replicateCol (ι := Unit) (Bmat *ᵥ y),
      ← frobenius_norm_replicateCol (ι := Unit) y, ← hrep]
    exact frobenius_norm_mul Bmat (replicateCol Unit y)
  have hpow_le : ρ ^ q ≤ α ^ k / α ^ (T - 1) := by
    rw [← hα_pow_T, ← pow_mul, le_div_iff₀ (pow_pos hα_pos _), ← pow_add]
    have hr1 : r ≤ T - 1 := Nat.le_sub_one_of_lt hr_lt
    have hk_le : k ≤ T * q + (T - 1) := by linarith
    exact pow_le_pow_of_le_one hα_pos.le hα_lt.le hk_le
  calc ‖WithLp.toLp 2 (periodicPDAREClosedLoopTraj A B R P x₀ k)‖
      = ‖WithLp.toLp 2 (G r *ᵥ (((periodicPDAREMonodromy A B R P) ^ q) *ᵥ x₀))‖ := by
        rw [htraj_eq]
    _ ≤ ‖G r‖ * ‖WithLp.toLp 2 (((periodicPDAREMonodromy A B R P) ^ q) *ᵥ x₀)‖ :=
        hnorm_G (G r) _
    _ ≤ Bmax * (M₀ * ρ ^ q * ‖WithLp.toLp 2 x₀‖) := by
        gcongr
        · exact hBmax_ge r hr_lt
        · exact hbound q x₀
    _ ≤ Bmax * (M₀ * (α ^ k / α ^ (T - 1)) * ‖WithLp.toLp 2 x₀‖) := by
        gcongr
    _ = M * α ^ k * ‖WithLp.toLp 2 x₀‖ := by
        dsimp only [M]; ring

/-- Asymptotic convergence `periodicPDAREClosedLoopTraj A B R P x₀ k → 0` whenever the periodic
monodromy `periodicPDAREMonodromy A B R P` is Schur stable. -/
theorem tendsto_periodicPDAREClosedLoopTraj_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Fin T → Matrix n n ℝ}
    (hmono : (periodicPDAREMonodromy A B R P).IsSchurStable) (x₀ : n → ℝ) :
    Tendsto (periodicPDAREClosedLoopTraj A B R P x₀) atTop (𝓝 0) := by
  obtain ⟨M, -, α, hα, hbound⟩ := exists_norm_le_periodicPDAREClosedLoopTraj hmono
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (PiLp.norm_apply_le (WithLp.toLp 2 (periodicPDAREClosedLoopTraj A B R P x₀ k)) i).trans
      (hbound k x₀)) ?_)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα.1.le hα.2).const_mul M).mul_const
    ‖WithLp.toLp 2 x₀‖

end MonotonicityAndMonodromy

/-! ### Discounted infinite-horizon LQR optimality for scalar PDARE -/

section DiscountedLQR

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma sum_discounted_stageCost_eq_of_pdare {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {γ : ℝ} (hγ : γ < 1) (hR : R.PosDef)
    (hP : P.PosDef) (hpdare : (1 - γ) • P = riccatiStep A B 0 R P) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    let c := 1 - γ
    let K := lqrGain A B R P
    let S := lqrControlHessian B R P
    (∑ k ∈ Finset.range N, (c⁻¹ ^ (k + 1)) * (u k ⬝ᵥ (R *ᵥ u k))) =
      x₀ ⬝ᵥ (P *ᵥ x₀) -
        (c⁻¹ ^ N) * (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N)) +
        ∑ k ∈ Finset.range N, (c⁻¹ ^ (k + 1)) *
          ((u k + K *ᵥ controlTrajectory A B x₀ u k) ⬝ᵥ
            (S *ᵥ (u k + K *ᵥ controlTrajectory A B x₀ u k))) := by
  intro c K S
  have hc_pos : 0 < c := sub_pos.mpr hγ
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, controlTrajectory_succ]
    have hcomp := lqr_step_completion_of_squares A B 0 hR hP.posSemidef
      (controlTrajectory A B x₀ u N) (u N)
    rw [← hpdare, zero_mulVec, dotProduct_zero, zero_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hcomp
    have hmul := congrArg (c⁻¹ ^ (N + 1) * ·) hcomp
    have hleft :
        c⁻¹ ^ (N + 1) * (u N ⬝ᵥ (R *ᵥ u N) +
          (A *ᵥ controlTrajectory A B x₀ u N + B *ᵥ u N) ⬝ᵥ
            (P *ᵥ (A *ᵥ controlTrajectory A B x₀ u N + B *ᵥ u N))) =
        c⁻¹ ^ (N + 1) * (u N ⬝ᵥ (R *ᵥ u N)) +
          c⁻¹ ^ (N + 1) * ((A *ᵥ controlTrajectory A B x₀ u N + B *ᵥ u N) ⬝ᵥ
            (P *ᵥ (A *ᵥ controlTrajectory A B x₀ u N + B *ᵥ u N))) := by ring
    have hright :
        c⁻¹ ^ (N + 1) * (c * (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N)) +
          (u N + K *ᵥ controlTrajectory A B x₀ u N) ⬝ᵥ
            (S *ᵥ (u N + K *ᵥ controlTrajectory A B x₀ u N))) =
        c⁻¹ ^ N * (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N)) +
          c⁻¹ ^ (N + 1) * ((u N + K *ᵥ controlTrajectory A B x₀ u N) ⬝ᵥ
            (S *ᵥ (u N + K *ᵥ controlTrajectory A B x₀ u N))) := by
      rw [mul_add, pow_succ]
      calc c⁻¹ ^ N * c⁻¹ *
              (c * (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N))) +
            c⁻¹ ^ N * c⁻¹ * ((u N + K *ᵥ controlTrajectory A B x₀ u N) ⬝ᵥ
              (S *ᵥ (u N + K *ᵥ controlTrajectory A B x₀ u N)))
          = c⁻¹ ^ N * (c⁻¹ * c) *
              (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N)) +
            (c⁻¹ ^ N * c⁻¹) * ((u N + K *ᵥ controlTrajectory A B x₀ u N) ⬝ᵥ
              (S *ᵥ (u N + K *ᵥ controlTrajectory A B x₀ u N))) := by ring
        _ = c⁻¹ ^ N * (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N)) +
            (c⁻¹ ^ N * c⁻¹) * ((u N + K *ᵥ controlTrajectory A B x₀ u N) ⬝ᵥ
              (S *ᵥ (u N + K *ᵥ controlTrajectory A B x₀ u N))) := by
          rw [inv_mul_cancel₀ hc_pos.ne', mul_one]
    rw [hleft, hright] at hmul
    linarith

/-- **Discounted infinite-horizon LQR `HasSum` identity for scalar PDARE feedback**: when
`(1 - γ) • P = riccatiStep A B 0 R P` with `P.PosDef`, `R.PosDef`, `γ < 1`, and
`((Real.sqrt (1 - γ))⁻¹ • (A - B * K)).IsSchurStable`, the optimal closed-loop discounted control
cost equals `x₀ ⬝ᵥ (P *ᵥ x₀)`. -/
theorem hasSum_discountedLqrCost_of_pdare [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {γ : ℝ} (hγ : γ < 1) (hR : R.PosDef) (hP : P.PosDef)
    (hpdare : (1 - γ) • P = riccatiStep A B 0 R P)
    (hstab : ((Real.sqrt (1 - γ))⁻¹ • (A - B * lqrGain A B R P)).IsSchurStable) (x₀ : n → ℝ) :
    let K := lqrGain A B R P
    let Astar := A - B * K
    HasSum (fun k : ℕ ↦ (1 - γ)⁻¹ ^ (k + 1) *
        ((-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))))))
      (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  intro K Astar
  have hc_pos : 0 < 1 - γ := sub_pos.mpr hγ
  have hsqrt_pos : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr hc_pos
  have hu : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (1 - γ)⁻¹ ^ (k + 1) *
        ((-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀)))))) =
        x₀ ⬝ᵥ (P *ᵥ x₀) -
          (1 - γ)⁻¹ ^ N * (((Astar ^ N) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((Astar ^ N) *ᵥ x₀))) := fun N ↦ by
    have hsum := sum_discounted_stageCost_eq_of_pdare hγ hR hP hpdare N x₀
      (fun j ↦ -(K *ᵥ ((Astar ^ j) *ᵥ x₀)))
    have htraj : ∀ k : ℕ,
        controlTrajectory A B x₀ (fun j ↦ -(K *ᵥ ((Astar ^ j) *ᵥ x₀))) k = (Astar ^ k) *ᵥ x₀ :=
      fun k ↦ controlTrajectory_closedLoop_feedback A B K x₀ k
    have hzero : ∑ k ∈ Finset.range N, (1 - γ)⁻¹ ^ (k + 1) *
        ((-(K *ᵥ ((Astar ^ k) *ᵥ x₀)) +
            K *ᵥ controlTrajectory A B x₀ (fun j ↦ -(K *ᵥ ((Astar ^ j) *ᵥ x₀))) k) ⬝ᵥ
          (lqrControlHessian B R P *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀)) +
            K *ᵥ controlTrajectory A B x₀ (fun j ↦ -(K *ᵥ ((Astar ^ j) *ᵥ x₀))) k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [htraj k, neg_add_cancel, mulVec_zero, dotProduct_zero, mul_zero]
    rw [hsum, hzero, add_zero, htraj N]
  have hterm_tendsto :
      Tendsto (fun N : ℕ ↦ (1 - γ)⁻¹ ^ N * (((Astar ^ N) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((Astar ^ N) *ᵥ x₀))))
        atTop (𝓝 0) := by
    let M : Matrix n n ℝ := (Real.sqrt (1 - γ))⁻¹ • Astar
    have hvec : Tendsto (fun N : ℕ ↦ (M ^ N) *ᵥ x₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mulVec] using
        ((by fun_prop : Continuous fun Bmat : Matrix n n ℝ ↦ Bmat *ᵥ x₀).tendsto 0).comp
          (isSchurStable_iff.mp hstab)
    have hquad : Tendsto (fun N : ℕ ↦ ((M ^ N) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((M ^ N) *ᵥ x₀))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mulVec_zero, dotProduct_zero] using
        ((by fun_prop : Continuous fun v : n → ℝ ↦ v ⬝ᵥ (P *ᵥ v)).tendsto 0).comp hvec
    refine hquad.congr fun N ↦ ?_
    have hMpow : M ^ N = ((Real.sqrt (1 - γ))⁻¹ ^ N) • (Astar ^ N) := smul_pow _ _ N
    rw [hMpow, smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_pow]
    congr 1
    congr 1
    field_simp [hsqrt_pos.ne']
    rw [Real.sq_sqrt hc_pos.le]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hc_pos.le) _)
    (posSemidef_quad_nonneg_real hR.posSemidef _)]
  simp_rw [hu]
  simpa using tendsto_const_nhds.sub hterm_tendsto

/-- **Global optimality of discounted PDARE feedback**: for any control `u` driving the weighted
state `(1 - γ)⁻¹ ^ N * (x N ⬝ᵥ (P *ᵥ x N))` to `0` with summable discounted control cost,
`x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∑' k, (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k))`. -/
theorem le_tsum_discountedLqrCost_of_pdare {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {γ : ℝ} (hγ : γ < 1) (hR : R.PosDef) (hP : P.PosDef)
    (hpdare : (1 - γ) • P = riccatiStep A B 0 R P) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (hlim : Tendsto (fun N : ℕ ↦ (1 - γ)⁻¹ ^ N *
        (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N))) atTop (𝓝 0))
    (hsumm : Summable (fun k : ℕ ↦ (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k)))) :
    x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∑' k : ℕ, (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k)) := by
  have hc_pos : 0 < 1 - γ := sub_pos.mpr hγ
  have hlower : ∀ N : ℕ,
      x₀ ⬝ᵥ (P *ᵥ x₀) - (1 - γ)⁻¹ ^ N *
        (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N)) ≤
        ∑ k ∈ Finset.range N, (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k)) := fun N ↦ by
    rw [sum_discounted_stageCost_eq_of_pdare hγ hR hP hpdare N x₀ u]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (pow_nonneg (inv_nonneg.mpr hc_pos.le) _)
      (posSemidef_quad_nonneg_real (posDef_lqrControlHessian B hR hP.posSemidef).posSemidef _))
  exact le_of_tendsto_of_tendsto (by simpa using tendsto_const_nhds.sub hlim)
    hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hlower)

/-- **Uniqueness of the discounted PDARE optimal control**: a summable weighted-stabilizing
control `u` attains `∑' k, (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k)) = x₀ ⬝ᵥ (P *ᵥ x₀)` if and
only if `u k = -(lqrGain A B R P *ᵥ ((A - B * lqrGain A B R P) ^ k *ᵥ x₀))` for all `k`. -/
theorem tsum_discountedLqrCost_eq_iff_of_pdare [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {γ : ℝ} (hγ : γ < 1) (hR : R.PosDef) (hP : P.PosDef)
    (hpdare : (1 - γ) • P = riccatiStep A B 0 R P)
    (hstab : ((Real.sqrt (1 - γ))⁻¹ • (A - B * lqrGain A B R P)).IsSchurStable)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (hlim : Tendsto (fun N : ℕ ↦ (1 - γ)⁻¹ ^ N *
        (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N))) atTop (𝓝 0))
    (hsumm : Summable (fun k : ℕ ↦ (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k)))) :
    (∑' k : ℕ, (1 - γ)⁻¹ ^ (k + 1) * (u k ⬝ᵥ (R *ᵥ u k))) = x₀ ⬝ᵥ (P *ᵥ x₀) ↔
      ∀ k : ℕ, u k = -(lqrGain A B R P *ᵥ (((A - B * lqrGain A B R P) ^ k) *ᵥ x₀)) := by
  have hc_pos : 0 < 1 - γ := sub_pos.mpr hγ
  let K := lqrGain A B R P
  let S := lqrControlHessian B R P
  have hS_pos : S.PosDef := posDef_lqrControlHessian B hR hP.posSemidef
  constructor
  · intro heq
    have hgap_zero : ∀ k : ℕ,
        (1 - γ)⁻¹ ^ (k + 1) * ((u k + K *ᵥ controlTrajectory A B x₀ u k) ⬝ᵥ
          (S *ᵥ (u k + K *ᵥ controlTrajectory A B x₀ u k))) = 0 := by
      have hterm : ∀ k : ℕ,
          (1 - γ)⁻¹ ^ (k + 1) * ((u k + K *ᵥ controlTrajectory A B x₀ u k) ⬝ᵥ
            (S *ᵥ (u k + K *ᵥ controlTrajectory A B x₀ u k))) ≤ 0 := fun k ↦ by
        have hsub : ∀ N ≥ k + 1,
            (1 - γ)⁻¹ ^ (k + 1) * ((u k + K *ᵥ controlTrajectory A B x₀ u k) ⬝ᵥ
              (S *ᵥ (u k + K *ᵥ controlTrajectory A B x₀ u k))) ≤
            (∑ j ∈ Finset.range N, (1 - γ)⁻¹ ^ (j + 1) * (u j ⬝ᵥ (R *ᵥ u j))) -
              (x₀ ⬝ᵥ (P *ᵥ x₀) - (1 - γ)⁻¹ ^ N *
                (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N))) := by
          intro N hN
          rw [sum_discounted_stageCost_eq_of_pdare hγ hR hP hpdare N x₀ u]
          have hsingle := Finset.single_le_sum
            (f := fun j ↦ (1 - γ)⁻¹ ^ (j + 1) * ((u j + K *ᵥ controlTrajectory A B x₀ u j) ⬝ᵥ
              (S *ᵥ (u j + K *ᵥ controlTrajectory A B x₀ u j))))
            (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hc_pos.le) _)
              (posSemidef_quad_nonneg_real hS_pos.posSemidef _))
            (Finset.mem_range.mpr hN)
          linarith
        have hrhs : Tendsto (fun N : ℕ ↦
            (∑ j ∈ Finset.range N, (1 - γ)⁻¹ ^ (j + 1) * (u j ⬝ᵥ (R *ᵥ u j))) -
              (x₀ ⬝ᵥ (P *ᵥ x₀) - (1 - γ)⁻¹ ^ N *
                (controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N))))
            atTop (𝓝 ((∑' j : ℕ, (1 - γ)⁻¹ ^ (j + 1) * (u j ⬝ᵥ (R *ᵥ u j))) -
              x₀ ⬝ᵥ (P *ᵥ x₀))) :=
          hsumm.hasSum.tendsto_sum_nat.sub (by simpa using tendsto_const_nhds.sub hlim)
        rw [heq, sub_self] at hrhs
        exact ge_of_tendsto hrhs (eventually_atTop.mpr ⟨k + 1, hsub⟩)
      intro k
      exact le_antisymm (hterm k) (mul_nonneg (pow_nonneg (inv_nonneg.mpr hc_pos.le) _)
        (posSemidef_quad_nonneg_real hS_pos.posSemidef _))
    have hfb : ∀ k : ℕ, u k = -(K *ᵥ controlTrajectory A B x₀ u k) := fun k ↦ by
      have hzk := (mul_eq_zero.mp (hgap_zero k)).resolve_left
        (pow_ne_zero _ (inv_ne_zero hc_pos.ne'))
      exact add_eq_zero_iff_eq_neg.mp ((posDef_quad_eq_zero_iff_real hS_pos _).mp hzk)
    have htraj : ∀ k : ℕ, controlTrajectory A B x₀ u k = ((A - B * K) ^ k) *ᵥ x₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [controlTrajectory_succ, hfb k, ih]
        calc A *ᵥ ((A - B * K) ^ k *ᵥ x₀) + B *ᵥ (-(K *ᵥ ((A - B * K) ^ k *ᵥ x₀)))
            = (A - B * K) *ᵥ ((A - B * K) ^ k *ᵥ x₀) := by
              rw [sub_mulVec, mulVec_neg, ← mulVec_mulVec,
                sub_eq_add_neg (A *ᵥ ((A - B * K) ^ k *ᵥ x₀))]
          _ = ((A - B * K) ^ (k + 1)) *ᵥ x₀ := by
              rw [mulVec_mulVec, pow_succ']
    intro k; rw [hfb k, htraj k]
  · intro hall
    have hfun : u = fun j ↦ -(K *ᵥ (((A - B * K) ^ j) *ᵥ x₀)) := funext hall
    rw [hfun]
    exact (hasSum_discountedLqrCost_of_pdare hγ hR hP hpdare hstab x₀).tsum_eq

end DiscountedLQR

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 1` -/

section Witnesses

private lemma diag_smul_one_riccati {n : Type*} [Fintype n] [DecidableEq n]
    {a p : ℝ} (hp1 : 1 + p ≠ 0) :
    riccatiStep (a • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) 0 (1 : Matrix n n ℝ)
        (p • (1 : Matrix n n ℝ)) =
      (a ^ 2 * p / (1 + p)) • (1 : Matrix n n ℝ) := by
  have hS : lqrControlHessian (1 : Matrix n n ℝ) 1 (p • 1) = (1 + p) • 1 := by
    rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => lhs; rw [← one_smul ℝ (1 : Matrix n n ℝ)]
    rw [← add_smul]
  rw [riccatiStep_def, zero_add, hS, inv_smul_of_isUnit hp1 isUnit_one, inv_one]
  simp only [transpose_smul, transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul,
    ← sub_smul]
  congr 1; field_simp [hp1]; ring

/-- **Two-dimensional periodic PDARE witnesses**:
1. For `n = Fin 2`, `T = 2`, `(A, B, R) = (2 • 1, 1, 1)`, and `γ = ![1 / 2, 1 / 2]`, the family
   `P τ = 7 • 1` is the unique `IsPeriodicPDARE` solution (`∏ (1 - γ) = 1/4 < 16 = ‖2^2‖^2`)
   and its monodromy `(1 / 16) • 1` is Schur stable.
2. For `A = (1 / 2) • 1`, `B = 0`, `R = 1`, `T = 2`, `γ = ![0, 0]`, `(A, B)` is stabilizable yet
   uncontrollable and no `IsPeriodicPDARE` solution exists. -/
theorem periodicPDARE_fin_two_witnesses :
    (∃ P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      IsPeriodicPDARE ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2] P ∧
        P 0 = (7 : ℝ) • 1 ∧
        (periodicPDAREMonodromy ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) P).IsSchurStable) ∧
    (IsStabilizable ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsControllable ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ ∃ P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        IsPeriodicPDARE ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ![0, 0] P) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let P₁ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (7 : ℝ) • 1
  have hP₁ : IsPeriodicPDARE ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ![1 / 2, 1 / 2] P₁ := by
    refine isPeriodicPDARE_iff.mpr ⟨fun _ ↦ PosDef.one.smul (by norm_num), fun τ ↦ ?_⟩
    have hstep := diag_smul_one_riccati (n := Fin 2) (a := 2) (p := 7) (by norm_num)
    change (1 - ![1 / 2, 1 / 2] τ) • ((7 : ℝ) • 1) =
      riccatiStep ((2 : ℝ) • 1) 1 0 1 ((7 : ℝ) • 1)
    rw [hstep, smul_smul]
    fin_cases τ <;> norm_num
  have hA₁_unit : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ⟨⟨(2 : ℝ) • 1, (1 / 2 : ℝ) • 1, ?_, ?_⟩, rfl⟩ <;>
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  have hmono₁ :
      (periodicPDAREMonodromy ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P₁).IsSchurStable := by
    refine isSchurStable_periodicPDAREMonodromy_of_prod_le_one hA₁_unit ?_ PosDef.one ?_ ?_ hP₁
    · rw [isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
      intro x
      exact reachableSubmoduleUpTo_mono A₁ 1 (by decide : 1 ≤ Fintype.card (Fin 2))
        (by
          have hx := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A₁)
            (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (k := 0) (N := 1) Nat.zero_lt_one x
          simpa using hx)
    · intro σ; fin_cases σ <;> norm_num
    · rw [Fin.prod_univ_two]; norm_num
  refine ⟨⟨P₁, hP₁, rfl, hmono₁⟩, ?_⟩
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  refine ⟨⟨0, by simpa [A₂] using isSchurStable_smul_one (n := Fin 2) (by norm_num)⟩, ?_, ?_⟩
  · intro hctrl
    rw [isControllable_iff, reachableSubmodule_def] at hctrl
    have hbot : (⨆ k : ℕ, LinearMap.range ((A₂ ^ k * (0 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin)) =
        ⊥ := by simp
    rw [hbot] at hctrl
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ ↦ 1) ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ)) :=
      trivial
    rw [← hctrl] at h01
    simpa using congrFun h01 0
  · rintro ⟨P, hP⟩
    obtain ⟨hP_pos, hP_eq⟩ := isPeriodicPDARE_iff.mp hP
    have hstep0 : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * Q *
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 / 4 : ℝ) • Q := fun Q ↦ by
      simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one]
      congr 1; norm_num
    have h0 := hP_eq 0
    have h1 := hP_eq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_smul,
      riccatiStep_def, zero_add, transpose_zero, Matrix.mul_zero, Matrix.zero_mul] at h0 h1
    rw [hstep0 (P 1)] at h0
    rw [hstep0 (P (1 + 1)), show (1 + 1 : Fin 2) = 0 from rfl] at h1
    have h00 : P 0 0 0 = (1 / 4 : ℝ) * P 1 0 0 := by
      simpa [Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    have h10 : P 1 0 0 = (1 / 4 : ℝ) * P 0 0 0 := by
      simpa [Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h1
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀ : e₀ ≠ 0 := fun hzero ↦ by simpa [e₀] using congrFun hzero 0
    have hpos : 0 < P 0 0 0 := by
      simpa [e₀, dotProduct, mulVec, Fin.sum_univ_two] using
        (hP_pos 0).dotProduct_mulVec_pos (x := e₀) he₀
    linarith

/-- **One-dimensional negative-`γ` closed-loop sharpness witness**: for `n = Fin 1`, `T = 1`,
`(A, B, R) = (2 • 1, 1, 1)`, and `γ = ![-2]`, the condition `∏ (1 - γ) = 3 < 4 = ‖2‖^2` holds
and `P = (1 / 3) • 1` is positive definite solving `IsPeriodicPDARE`, yet `1 - γ = 3 ≮ ‖2‖ = 2`
and the closed-loop monodromy `(3 / 2) • 1` fails to be Schur stable. -/
theorem periodicPDARE_not_schurStable_of_neg_gamma_fin_one :
    let One1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 3 : ℝ) • One1
    IsPeriodicPDARE ((2 : ℝ) • One1) One1 One1 ![-2] P ∧
      ¬ (periodicPDAREMonodromy ((2 : ℝ) • One1) One1 One1 P).IsSchurStable := by
  intro One1 P
  have hP : IsPeriodicPDARE ((2 : ℝ) • One1) One1 One1 ![-2] P := by
    refine isPeriodicPDARE_iff.mpr ⟨fun _ ↦ PosDef.one.smul (by norm_num), fun τ ↦ ?_⟩
    have hstep := diag_smul_one_riccati (n := Fin 1) (a := 2) (p := 1 / 3) (by norm_num)
    fin_cases τ
    change (1 - (-2 : ℝ)) • ((1 / 3 : ℝ) • 1) =
      riccatiStep ((2 : ℝ) • 1) 1 0 1 ((1 / 3 : ℝ) • 1)
    rw [hstep, smul_smul]; norm_num
  refine ⟨hP, fun hmono ↦ ?_⟩
  have hM : periodicPDAREMonodromy ((2 : ℝ) • One1) One1 One1 P = (3 / 2 : ℝ) • One1 := by
    have hS : lqrControlHessian One1 One1 ((1 / 3 : ℝ) • One1) = (4 / 3 : ℝ) • One1 := by
      rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one]
      conv_lhs => lhs; rw [← one_smul ℝ One1]
      rw [← add_smul]
      norm_num
    have hK : lqrGain ((2 : ℝ) • One1) One1 One1 ((1 / 3 : ℝ) • One1) = (1 / 2 : ℝ) • One1 := by
      rw [lqrGain_def, hS, inv_smul_of_isUnit (by norm_num) isUnit_one, inv_one]
      simp [One1, smul_smul]; norm_num
    rw [periodicPDAREMonodromy_def]
    change periodicPDAREClosedLoop ((2 : ℝ) • One1) One1 One1 P (Fin.ofNat 1 0) * 1 =
      (3 / 2 : ℝ) • One1
    rw [Matrix.mul_one, periodicPDAREClosedLoop_def]
    dsimp only [P]
    rw [Matrix.one_mul, hK, ← sub_smul]; norm_num
  rw [hM, isSchurStable_iff] at hmono
  have h00 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmono 0) 0
  have hev : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    refine h00.congr fun k ↦ ?_
    simp [One1, smul_pow]
  have hle : ∀ k : ℕ, (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := fun k ↦ one_le_pow₀ (by norm_num)
  have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto hev (Eventually.of_forall hle)
  linarith

end Witnesses

end Matrix
