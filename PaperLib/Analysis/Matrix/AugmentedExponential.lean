module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Normed

/-!
# Matrix $\varphi_1$ Function and Augmented Block Matrix Exponentials

The entire matrix function $\varphi_1(B) = \sum_{k=0}^\infty \frac{1}{(k+1)!} B^k$ and Saad's
augmented block-matrix exponential identity for upper-triangular block matrices with vanishing
bottom rows:
$$\exp\begin{pmatrix} B & C \\ 0 & 0 \end{pmatrix} =
\begin{pmatrix} \exp(B) & \varphi_1(B) C \\ 0 & I \end{pmatrix}.$$

## Main declarations

- `NormedSpace.phiOne`: the entire $\varphi_1$ function on a topological $\mathbb{R}$-algebra.
- `NormedSpace.mul_phiOne`, `NormedSpace.phiOne_mul`: fundamental identities
  $a \varphi_1(a) = \varphi_1(a) a = \exp(a) - 1$.
- `NormedSpace.hasDerivAt_smul_phiOne`:
  $\frac{\mathrm{d}}{\mathrm{d}t}(t \varphi_1(t a)) = \exp(t a)$.
- `Matrix.phiOne`, `Matrix.exp_fromBlocks_zero_row`: Saad's block-matrix exponential formula
  (Y. Saad, *SIAM J. Numer. Anal.* 29(1) (1992), 209–228, Theorem 2.1).
- `Matrix.exp_fromBlocks_zero_row_mul`: composition of two augmented block exponentials.
- `Matrix.hasDerivAt_exp_mulVec_add_phiOne`: variation-of-constants solution formula for affine
  linear ordinary differential equations $\dot{x} = B x + c$.
-/

universe u v

namespace NormedSpace

section TopologicalDef

variable {𝔸 : Type u} [Ring 𝔸] [Module ℝ 𝔸] [TopologicalSpace 𝔸]

/-- The entire $\varphi_1$ function $\varphi_1(a) = \sum_{k=0}^\infty \frac{1}{(k+1)!} a^k$. -/
@[expose]
public noncomputable def phiOne (a : 𝔸) : 𝔸 :=
  ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • a ^ k

/-- Definitional unfolding of `NormedSpace.phiOne`. -/
public theorem phiOne_def (a : 𝔸) :
    phiOne a = ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • a ^ k :=
  rfl

/-- At zero, $\varphi_1(0) = 1$. -/
@[simp]
public theorem phiOne_zero [IsTopologicalAddGroup 𝔸] [T2Space 𝔸] :
    phiOne (0 : 𝔸) = 1 := by
  have h0 : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • (0 : 𝔸) ^ k) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
      one_smul, sub_self]
    convert hasSum_zero (α := 𝔸) with b
    rw [zero_pow (Nat.succ_ne_zero b), smul_zero]
  exact h0.tsum_eq

end TopologicalDef

section NormedRingAux

variable {𝔸 : Type u} [NormedRing 𝔸]

private lemma norm_pow_le_mul (a : 𝔸) (k : ℕ) : ‖a ^ k‖ ≤ (‖(1 : 𝔸)‖ + 1) * ‖a‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    linarith
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      ‖a ^ k * a‖ ≤ ‖a ^ k‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ ((‖(1 : 𝔸)‖ + 1) * ‖a‖ ^ k) * ‖a‖ :=
        mul_le_mul_of_nonneg_right ih (norm_nonneg a)
      _ = (‖(1 : 𝔸)‖ + 1) * (‖a‖ ^ k * ‖a‖) := by ring

end NormedRingAux

section NormedAlgebra

variable {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

private lemma inv_succ_factorial_le_inv_factorial (k : ℕ) :
    (((k + 1).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hle : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
  exact inv_anti₀ hk_pos hle

/-- Summability of the $\varphi_1$ power series $\sum_{k=0}^\infty \frac{1}{(k+1)!} a^k$ in any
complete normed $\mathbb{R}$-algebra. -/
public theorem summable_phiOneSeries (a : 𝔸) :
    Summable fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • a ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖(k.factorial⁻¹ : ℝ) • a ^ k‖)
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a) fun k ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_right (inv_succ_factorial_le_inv_factorial k) (norm_nonneg _)

/-- Left multiplication identity $a \varphi_1(a) = \exp(a) - 1$. -/
@[simp]
public theorem mul_phiOne (a : 𝔸) : a * phiOne a = NormedSpace.exp a - 1 := by
  rw [phiOne_def, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hmul : a * (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • a ^ k) =
      ∑' k : ℕ, a * ((((k + 1).factorial : ℝ)⁻¹) • a ^ k) :=
    (ContinuousLinearMap.mul ℝ 𝔸 a).map_tsum (summable_phiOneSeries a)
  rw [hmul, Summable.tsum_eq_zero_add (NormedSpace.expSeries_summable' (𝕂 := ℝ) a)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_smul_comm, ← pow_succ']

/-- Right multiplication identity $\varphi_1(a) a = \exp(a) - 1$. -/
@[simp]
public theorem phiOne_mul (a : 𝔸) : phiOne a * a = NormedSpace.exp a - 1 := by
  rw [phiOne_def, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hmul : (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • a ^ k) * a =
      ∑' k : ℕ, ((((k + 1).factorial : ℝ)⁻¹) • a ^ k) * a :=
    ((ContinuousLinearMap.mul ℝ 𝔸).flip a).map_tsum (summable_phiOneSeries a)
  rw [hmul, Summable.tsum_eq_zero_add (NormedSpace.expSeries_summable' (𝕂 := ℝ) a)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  refine tsum_congr fun k ↦ ?_
  rw [smul_mul_assoc, ← pow_succ]

/-- Every element commutes with $\varphi_1(a)$. -/
public theorem commute_phiOne_right (a : 𝔸) : Commute a (phiOne a) := by
  rw [Commute, SemiconjBy, mul_phiOne, phiOne_mul]

/-- Every element commutes on the left with $\varphi_1(a)$. -/
public theorem commute_phiOne_left (a : 𝔸) : Commute (phiOne a) a :=
  (commute_phiOne_right a).symm

/-- Scalar-scaled identity $a (t \varphi_1(t a)) = \exp(t a) - 1$. -/
public theorem mul_smul_phiOne (a : 𝔸) (t : ℝ) :
    a * (t • phiOne (t • a)) = NormedSpace.exp (t • a) - 1 := by
  calc
    a * (t • phiOne (t • a)) = t • (a * phiOne (t • a)) := mul_smul_comm t a _
    _ = (t • a) * phiOne (t • a) := (smul_mul_assoc t a _).symm
    _ = NormedSpace.exp (t • a) - 1 := mul_phiOne (t • a)

private theorem smul_phiOne_eq_tsum (a : 𝔸) (u : ℝ) :
    u • phiOne (u • a) = ∑' k : ℕ, (u ^ (k + 1) * (((k + 1).factorial : ℝ)⁻¹)) • a ^ k := by
  rw [phiOne_def]
  have hsmul : u • (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • (u • a) ^ k) =
      ∑' k : ℕ, u • ((((k + 1).factorial : ℝ)⁻¹) • (u • a) ^ k) :=
    ((summable_phiOneSeries (u • a)).hasSum.const_smul u).tsum_eq.symm
  rw [hsmul]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  rw [pow_succ']
  ring

private theorem summable_phiOne_shifted (a : 𝔸) (t : ℝ) :
    Summable fun k : ℕ ↦ (t ^ (k + 1) * (((k + 1).factorial : ℝ)⁻¹)) • a ^ k := by
  refine ((summable_phiOneSeries (t • a)).const_smul t).congr fun k ↦ ?_
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  rw [pow_succ']
  ring

omit [CompleteSpace 𝔸] in
private theorem hasDerivAt_phiOne_term (a : 𝔸) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u ^ (k + 1) * (((k + 1).factorial : ℝ)⁻¹)) • a ^ k)
      ((k.factorial⁻¹ : ℝ) • (x • a) ^ k) x := by
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
    simpa using hasDerivAt_pow (k + 1) x
  have hs : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) * (((k + 1).factorial : ℝ)⁻¹))
      ((((k + 1 : ℕ) : ℝ) * x ^ k) * (((k + 1).factorial : ℝ)⁻¹)) x :=
    hp.mul_const _
  have hv := hs.smul_const (a ^ k)
  convert hv using 1
  rw [smul_pow, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1]

/-- The scaled primitive $t \mapsto t \varphi_1(t a)$ has derivative $\exp(t a)$ at every $t \in
\mathbb{R}$. -/
public theorem hasDerivAt_smul_phiOne (a : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u • phiOne (u • a)) (NormedSpace.exp (t • a)) t := by
  have heq : (fun u : ℝ ↦ u • phiOne (u • a)) =
      fun u : ℝ ↦ ∑' k : ℕ, (u ^ (k + 1) * (((k + 1).factorial : ℝ)⁻¹)) • a ^ k := by
    funext u
    exact smul_phiOne_eq_tsum a u
  rw [heq, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ ↦ (‖(1 : 𝔸)‖ + 1) * (((|t| + 1) * ‖a‖) ^ k / (k.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ((|t| + 1) * ‖a‖)).const_smul (‖(1 : 𝔸)‖ + 1))
    Metric.isOpen_ball (convex_ball t 1).isPreconnected
    (fun k x _ ↦ hasDerivAt_phiOne_term a k x)
    (fun k x hx ↦ ?_)
    (Metric.mem_ball_self zero_lt_one) (summable_phiOne_shifted a t)
    (Metric.mem_ball_self zero_lt_one)
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have habs : |x| ≤ |t| + 1 := by
    have h1 : |x| - |t| ≤ |x - t| := abs_sub_abs_le_abs_sub x t
    linarith
  rw [smul_pow, smul_smul, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow, div_eq_mul_inv]
  have hpow : |x| ^ k * ‖a‖ ^ k ≤ ((|t| + 1) * ‖a‖) ^ k := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) habs k)
      (pow_nonneg (norm_nonneg a) k)
  calc
    (k.factorial : ℝ)⁻¹ * |x| ^ k * ‖a ^ k‖ ≤
        (k.factorial : ℝ)⁻¹ * |x| ^ k * ((‖(1 : 𝔸)‖ + 1) * ‖a‖ ^ k) :=
      mul_le_mul_of_nonneg_left (norm_pow_le_mul a k)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg x) k))
    _ = (‖(1 : 𝔸)‖ + 1) * ((|x| ^ k * ‖a‖ ^ k) * (k.factorial : ℝ)⁻¹) := by ring
    _ ≤ (‖(1 : 𝔸)‖ + 1) * (((|t| + 1) * ‖a‖) ^ k * (k.factorial : ℝ)⁻¹) := by
      gcongr

end NormedAlgebra

end NormedSpace

namespace Matrix

section BlockAugmented

variable {m : Type u} {n : Type v} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The matrix $\varphi_1$ function $\varphi_1(B) = \sum_{k=0}^\infty \frac{1}{(k+1)!} B^k$. -/
@[expose]
public noncomputable def phiOne (B : Matrix m m ℝ) : Matrix m m ℝ :=
  NormedSpace.phiOne B

/-- Definitional unfolding of `Matrix.phiOne`. -/
public theorem phiOne_def (B : Matrix m m ℝ) : phiOne B = NormedSpace.phiOne B :=
  rfl

/-- At the zero matrix, $\varphi_1(0) = I$. -/
@[simp]
public theorem phiOne_zero : phiOne (0 : Matrix m m ℝ) = 1 :=
  NormedSpace.phiOne_zero

/-- Left matrix multiplication identity $B \varphi_1(B) = \exp(B) - I$. -/
@[simp]
public theorem mul_phiOne (B : Matrix m m ℝ) : B * phiOne B = NormedSpace.exp B - 1 :=
  open scoped Norms.Operator in NormedSpace.mul_phiOne B

/-- Right matrix multiplication identity $\varphi_1(B) B = \exp(B) - I$. -/
@[simp]
public theorem phiOne_mul (B : Matrix m m ℝ) : phiOne B * B = NormedSpace.exp B - 1 :=
  open scoped Norms.Operator in NormedSpace.phiOne_mul B

/-- Positive integer powers of an upper-triangular block matrix with vanishing bottom rows:
$$\begin{pmatrix} B & C \\ 0 & 0 \end{pmatrix}^{k+1} =
\begin{pmatrix} B^{k+1} & B^k C \\ 0 & 0 \end{pmatrix}.$$ -/
public theorem fromBlocks_zero_row_pow (B : Matrix m m ℝ) (C : Matrix m n ℝ) (k : ℕ) :
    (Matrix.fromBlocks B C (0 : Matrix n m ℝ) (0 : Matrix n n ℝ)) ^ (k + 1) =
      Matrix.fromBlocks (B ^ (k + 1)) (B ^ k * C) 0 0 := by
  induction k with
  | zero =>
    rw [pow_one, pow_one, pow_zero, Matrix.one_mul]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, ← pow_succ]

private lemma hasSum_entry {p q : Type*} (f : ℕ → Matrix p q ℝ) (S : Matrix p q ℝ)
    (hf : HasSum f S) (i : p) (j : q) :
    HasSum (fun k : ℕ ↦ f k i j) (S i j) := by
  have hcont : Continuous fun X : Matrix p q ℝ ↦ X i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hcont.continuousAt.tendsto.comp hf).congr fun s ↦ by
    simp [Matrix.sum_apply]

/-- Saad's augmented block-matrix exponential identity (Saad 1992, Theorem 2.1):
$$\exp\begin{pmatrix} B & C \\ 0 & 0 \end{pmatrix} =
\begin{pmatrix} \exp(B) & \varphi_1(B) C \\ 0 & I \end{pmatrix}.$$ -/
public theorem exp_fromBlocks_zero_row (B : Matrix m m ℝ) (C : Matrix m n ℝ) :
    NormedSpace.exp (Matrix.fromBlocks B C (0 : Matrix n m ℝ) (0 : Matrix n n ℝ)) =
      Matrix.fromBlocks (NormedSpace.exp B) (phiOne B * C) 0 1 := by
  generalize hM : Matrix.fromBlocks B C (0 : Matrix n m ℝ) (0 : Matrix n n ℝ) = M
  have hsumM : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • M ^ k) (NormedSpace.exp M) :=
    open scoped Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hshiftM : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • M ^ (k + 1))
      (NormedSpace.exp M - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsumM
    simpa [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] using h1
  have hsumB : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • B ^ k) (NormedSpace.exp B) :=
    open scoped Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hshiftB : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • B ^ (k + 1))
      (NormedSpace.exp B - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsumB
    simpa [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] using h1
  have hphi : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • B ^ k) (phiOne B) :=
    open scoped Norms.Operator in (NormedSpace.summable_phiOneSeries B).hasSum
  refine Matrix.ext fun i j ↦ ?_
  have hshift_ij : HasSum (fun k : ℕ ↦ ((((k + 1).factorial : ℝ)⁻¹) • M ^ (k + 1)) i j)
      ((NormedSpace.exp M - 1) i j) :=
    hasSum_entry _ _ hshiftM i j
  have hgoal : HasSum (fun k : ℕ ↦ ((((k + 1).factorial : ℝ)⁻¹) • M ^ (k + 1)) i j)
      ((Matrix.fromBlocks (NormedSpace.exp B) (phiOne B * C) 0 1 - 1) i j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq, Matrix.fromBlocks_apply₁₁]
        have hBij := hasSum_entry _ _ hshiftB i j
        refine hBij.congr_fun fun k ↦ ?_
        simp [← hM, fromBlocks_zero_row_pow]
      | inr j =>
        simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero,
          Matrix.fromBlocks_apply₁₂]
        have hCij : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) * (B ^ k * C) i j)
            ((phiOne B * C) i j) := by
          rw [Matrix.mul_apply]
          refine (hasSum_sum (α := ℝ) fun r _ ↦
            (hasSum_entry _ _ hphi i r).mul_right (C r j)).congr_fun fun k ↦ ?_
          simp [Matrix.mul_apply, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc]
        refine hCij.congr_fun fun k ↦ ?_
        simp [← hM, fromBlocks_zero_row_pow]
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        convert hasSum_zero (α := ℝ) with k
        simp [← hM, fromBlocks_zero_row_pow]
      | inr j =>
        simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq, Matrix.fromBlocks_apply₂₂,
          sub_self]
        convert hasSum_zero (α := ℝ) with k
        simp [← hM, fromBlocks_zero_row_pow]
  exact sub_left_inj.mp (hshift_ij.unique hgoal)

/-- Product of two augmented block matrix exponentials. -/
public theorem exp_fromBlocks_zero_row_mul (B₂ B₁ : Matrix m m ℝ) (C₂ C₁ : Matrix m n ℝ) :
    NormedSpace.exp (Matrix.fromBlocks B₂ C₂ (0 : Matrix n m ℝ) (0 : Matrix n n ℝ)) *
      NormedSpace.exp (Matrix.fromBlocks B₁ C₁ (0 : Matrix n m ℝ) (0 : Matrix n n ℝ)) =
      Matrix.fromBlocks (NormedSpace.exp B₂ * NormedSpace.exp B₁)
        (NormedSpace.exp B₂ * (phiOne B₁ * C₁) + phiOne B₂ * C₂) 0 1 := by
  rw [exp_fromBlocks_zero_row, exp_fromBlocks_zero_row, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_one]

omit [DecidableEq m] in
private lemma hasDerivAt_mulVec_const {f : ℝ → Matrix m m ℝ} {f' : Matrix m m ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (v : m → ℝ) :
    HasDerivAt (fun u : ℝ ↦ f u *ᵥ v) (f' *ᵥ v) t := by
  refine (hasDerivAt_pi (φ := fun u : ℝ ↦ f u *ᵥ v) (φ' := f' *ᵥ v) (x := t)).mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℝ) (x := t) (u := Finset.univ)
    (A := fun j (u : ℝ) ↦ f u i j * v j) (A' := fun j ↦ f' i j * v j) fun j _ ↦ ?_
  have hf_pi :
      HasDerivAt (fun u : ℝ ↦ fun r : m ↦ (f u r : m → ℝ)) (fun r : m ↦ (f' r : m → ℝ)) t := hf
  have hfi : HasDerivAt (fun u : ℝ ↦ (f u i : m → ℝ)) (f' i : m → ℝ) t :=
    (hasDerivAt_pi (φ := fun u : ℝ ↦ fun r : m ↦ (f u r : m → ℝ))
      (φ' := fun r : m ↦ (f' r : m → ℝ)) (x := t)).mp hf_pi i
  have hfij : HasDerivAt (fun u : ℝ ↦ f u i j) (f' i j) t :=
    (hasDerivAt_pi (φ := fun u : ℝ ↦ (f u i : m → ℝ)) (φ' := (f' i : m → ℝ)) (x := t)).mp hfi j
  exact hfij.mul_const (v j)

/-- Variation-of-constants solution formula for affine linear ODEs $\dot{x} = B x + c$:
$x(t) = \exp(t B) x_0 + (t \varphi_1(t B)) c$ satisfies $\dot{x}(t) = B x(t) + c$. -/
public theorem hasDerivAt_exp_mulVec_add_phiOne (B : Matrix m m ℝ) (x₀ c : m → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) *ᵥ x₀ + (u • phiOne (u • B)) *ᵥ c)
      (B *ᵥ (NormedSpace.exp (t • B) *ᵥ x₀ + (t • phiOne (t • B)) *ᵥ c) + c) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B)) (B * NormedSpace.exp (t • B)) t :=
    open scoped Norms.Operator in hasDerivAt_exp_smul_const' B t
  have h1v : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) *ᵥ x₀)
      ((B * NormedSpace.exp (t • B)) *ᵥ x₀) t :=
    hasDerivAt_mulVec_const h1 x₀
  have h2 : HasDerivAt (fun u : ℝ ↦ u • phiOne (u • B)) (NormedSpace.exp (t • B)) t :=
    open scoped Norms.Operator in NormedSpace.hasDerivAt_smul_phiOne B t
  have h2v : HasDerivAt (fun u : ℝ ↦ (u • phiOne (u • B)) *ᵥ c)
      (NormedSpace.exp (t • B) *ᵥ c) t :=
    hasDerivAt_mulVec_const h2 c
  have hsum : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) *ᵥ x₀ + (u • phiOne (u • B)) *ᵥ c)
      ((B * NormedSpace.exp (t • B)) *ᵥ x₀ + NormedSpace.exp (t • B) *ᵥ c) t :=
    HasDerivAt.add h1v h2v
  have hmul : B * (t • phiOne (t • B)) = NormedSpace.exp (t • B) - 1 :=
    open scoped Norms.Operator in NormedSpace.mul_smul_phiOne B t
  have hrhs : (B * NormedSpace.exp (t • B)) *ᵥ x₀ + NormedSpace.exp (t • B) *ᵥ c =
      B *ᵥ (NormedSpace.exp (t • B) *ᵥ x₀ + (t • phiOne (t • B)) *ᵥ c) + c := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  simpa [← hrhs] using hsum

end BlockAugmented

end Matrix
