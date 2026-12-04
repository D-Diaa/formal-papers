module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Cosine, Sine, and Unitary Exponential Calculus

Power-series, algebraic, spectral, and operator-norm theory of `Matrix.cos` and `Matrix.sin`:

- **Convergent rational power series**: `Matrix.cos` and `Matrix.sin` over any complete normed
  `ℚ`-algebra `𝔸`, with matrix-level and entrywise `HasSum` theorems independent of any fixed
  matrix norm in public signatures.
- **Algebraic, involution, functorial, and commutation laws**: values at `0`, parity, square-zero
  and involutory closed forms, `transpose`, `conjTranspose`, `IsSymm`, `IsHermitian`, continuous
  ring homomorphisms (`Complex.ofReal` and `RCLike.ofReal`), diagonal matrices, commutants, and
  similarity conjugation by matrix units.
- **Complex Euler, addition, Pythagorean, double-angle, and dyadic scaling laws**: Euler formulas
  on `Matrix m m ℂ` with real lifts, commuting addition/subtraction formulas over `[RCLike 𝕜]`,
  `cos A ^ 2 + sin A ^ 2 = 1`, double-angle formulas, and iterated dyadic exponential scaling.
- **Hermitian functional calculus and polynomial propagator bounds**: `Matrix.cos A = cfc Real.cos
  A`, `Matrix.sin A = cfc Real.sin A`, `ℓ²` contractions `‖cos A‖ ≤ 1` and `‖sin A‖ ≤ 1`,
  unitarity and unit `ℓ²` norm of `exp (±I • A)`, exact spectral-maximum and interval bounds for
  `‖Polynomial.aeval A P - exp (±I • A)‖`, and `2 × 2` real non-commuting sharpness witnesses.

## Main declarations

- `Matrix.cos`, `Matrix.sin`, `Matrix.cos_def`, `Matrix.sin_def`, `Matrix.summable_cos`,
  `Matrix.summable_sin`, `Matrix.hasSum_cos`, `Matrix.hasSum_sin`, `Matrix.hasSum_cos_apply`,
  `Matrix.hasSum_sin_apply`, `Matrix.cos_apply_eq_of_forall_pow_apply_eq`,
  `Matrix.sin_apply_eq_of_forall_pow_apply_eq`.
- `Matrix.cos_zero`, `Matrix.sin_zero`, `Matrix.cos_neg`, `Matrix.sin_neg`,
  `Matrix.cos_eq_one_of_sq_eq_zero`, `Matrix.sin_eq_self_of_sq_eq_zero`, `Matrix.cos_transpose`,
  `Matrix.sin_transpose`, `Matrix.IsSymm.cos`, `Matrix.IsSymm.sin`, `Matrix.cos_conjTranspose`,
  `Matrix.sin_conjTranspose`, `Matrix.IsHermitian.cos`, `Matrix.IsHermitian.sin`,
  `Matrix.map_ringHom_cos`, `Matrix.map_ringHom_sin`, `Matrix.map_ofReal_cos`,
  `Matrix.map_ofReal_sin`, `Matrix.cos_diagonal`, `Matrix.sin_diagonal`,
  `Matrix.cos_diagonal_complex`, `Matrix.sin_diagonal_complex`, `Matrix.cos_diagonal_ofReal`,
  `Matrix.sin_diagonal_ofReal`, `Matrix.cos_smul_of_sq_eq_one`, `Matrix.sin_smul_of_sq_eq_one`,
  `Matrix.cos_smul_of_sq_eq_one_complex`, `Matrix.sin_smul_of_sq_eq_one_complex`,
  `Matrix.commute_cos_of_commute`, `Matrix.commute_sin_of_commute`, `Matrix.commute_cos_self`,
  `Matrix.commute_sin_self`, `Matrix.commute_cos_sin`, `Matrix.cos_units_conj`,
  `Matrix.cos_units_conj'`, `Matrix.sin_units_conj`, `Matrix.sin_units_conj'`.
- `Matrix.exp_I_smul`, `Matrix.exp_neg_I_smul`, `Matrix.cos_eq_half_exp_add_exp`,
  `Matrix.sin_eq_two_I_inv_exp_sub_exp`, `Matrix.exp_I_smul_map_ofReal`,
  `Matrix.exp_neg_I_smul_map_ofReal`, `Matrix.cos_add_of_commute`, `Matrix.sin_add_of_commute`,
  `Matrix.cos_sub_of_commute`, `Matrix.sin_sub_of_commute`, `Matrix.cos_sq_add_sin_sq`,
  `Matrix.sin_sq_add_cos_sq`, `Matrix.cos_two_smul`, `Matrix.cos_two_smul_eq_one_sub`,
  `Matrix.sin_two_smul`, `Matrix.exp_dyadic_pow`.
- `Matrix.IsHermitian.cos_eq_cfc`, `Matrix.IsHermitian.sin_eq_cfc`,
  `Matrix.IsHermitian.exp_I_smul_mem_unitaryGroup`,
  `Matrix.IsHermitian.exp_neg_I_smul_mem_unitaryGroup`, `Matrix.IsHermitian.l2_opNorm_cos_le_one`,
  `Matrix.IsHermitian.l2_opNorm_sin_le_one`, `Matrix.IsHermitian.l2_opNorm_exp_I_smul`,
  `Matrix.IsHermitian.l2_opNorm_exp_neg_I_smul`,
  `Matrix.IsHermitian.l2_opNorm_aeval_sub_exp_neg_I_smul_eq_sup'`,
  `Matrix.IsHermitian.l2_opNorm_aeval_sub_exp_neg_I_smul_le`,
  `Matrix.IsHermitian.l2_opNorm_aeval_sub_exp_I_smul_eq_sup'`,
  `Matrix.IsHermitian.l2_opNorm_aeval_sub_exp_I_smul_le`,
  `Matrix.not_commute_and_cos_add_ne_and_sin_add_ne_fin_two`,
  `Matrix.exists_not_commute_cos_add_ne_and_sin_add_ne_fin_two`.
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### Power Series Definitions and Convergence -/

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
private lemma units_conj_pow {m 𝔸 : Type*} [Fintype m] [DecidableEq m] [Ring 𝔸]
    (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) (n : ℕ) :
    ((U : Matrix m m 𝔸) * A * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸)) ^ n =
      (U : Matrix m m 𝔸) * A ^ n * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) := by
  let uM : Matrix m m 𝔸 := U
  let vM : Matrix m m 𝔸 := (U⁻¹ : (Matrix m m 𝔸)ˣ)
  change (uM * A * vM) ^ n = uM * A ^ n * vM
  induction n with
  | zero => simp [uM, vM]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc (uM * A ^ n * vM) * (uM * A * vM)
        = uM * A ^ n * (vM * uM) * A * vM := by simp only [Matrix.mul_assoc]
      _ = uM * (A ^ n * A) * vM := by
            rw [show vM * uM = 1 from Units.inv_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma hasSum_of_forall_eq {α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f g : β → α} {a : α} (hf : HasSum f a) (hfg : ∀ k, f k = g k) : HasSum g a :=
  funext hfg ▸ hf

section PowerSeries

variable {m 𝔸 : Type*} [Fintype m] [DecidableEq m] [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- The matrix cosine $\cos(A) = \sum_{k=0}^\infty \frac{(-1)^k}{(2k)!} A^{2k}$ over a normed
`ℚ`-algebra. -/
def cos (A : Matrix m m 𝔸) : Matrix m m 𝔸 :=
  ∑' k : ℕ, ((-1 : ℚ) ^ k / ((2 * k).factorial : ℚ)) • A ^ (2 * k)

/-- The matrix sine $\sin(A) = \sum_{k=0}^\infty \frac{(-1)^k}{(2k+1)!} A^{2k+1}$ over a normed
`ℚ`-algebra. -/
def sin (A : Matrix m m 𝔸) : Matrix m m 𝔸 :=
  ∑' k : ℕ, ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) • A ^ (2 * k + 1)

/-- Explicit rational power-series expansion of `Matrix.cos`. -/
theorem cos_def (A : Matrix m m 𝔸) :
    Matrix.cos A = ∑' k : ℕ, ((-1 : ℚ) ^ k / ((2 * k).factorial : ℚ)) • A ^ (2 * k) := by rw [cos]

/-- Explicit rational power-series expansion of `Matrix.sin`. -/
theorem sin_def (A : Matrix m m 𝔸) :
    Matrix.sin A = ∑' k : ℕ, ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) • A ^ (2 * k + 1) := by
  rw [sin]

section Complete

variable [CompleteSpace 𝔸]

private lemma summable_alt_subseq (A : Matrix m m 𝔸) {φ : ℕ → ℕ} (hφ : Function.Injective φ) :
    Summable fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((φ k).factorial : ℚ)) • A ^ (φ k) := by
  open scoped Matrix.Norms.Operator in
  have hexp := (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) A).comp_injective hφ
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    rw [div_eq_mul_inv, mul_smul]
    exact (norm_smul_le ((-1 : ℚ) ^ k) _).trans_eq (by simp)) hexp).of_norm

/-- Unconditional summability of the rational power series defining `Matrix.cos A`. -/
theorem summable_cos (A : Matrix m m 𝔸) :
    Summable fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((2 * k).factorial : ℚ)) • A ^ (2 * k) :=
  summable_alt_subseq A (mul_right_injective₀ (two_ne_zero' ℕ))

/-- Unconditional summability of the rational power series defining `Matrix.sin A`. -/
theorem summable_sin (A : Matrix m m 𝔸) :
    Summable fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) • A ^ (2 * k + 1) :=
  summable_alt_subseq A ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))

/-- The alternating even power series converges unconditionally to `Matrix.cos A`. -/
theorem hasSum_cos (A : Matrix m m 𝔸) :
    HasSum (fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((2 * k).factorial : ℚ)) • A ^ (2 * k)) (Matrix.cos A) :=
  cos_def A ▸ (summable_cos A).hasSum

/-- The alternating odd power series converges unconditionally to `Matrix.sin A`. -/
theorem hasSum_sin (A : Matrix m m 𝔸) :
    HasSum (fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) • A ^ (2 * k + 1))
      (Matrix.sin A) :=
  sin_def A ▸ (summable_sin A).hasSum

/-- Entrywise unconditional convergence of the rational power series for `Matrix.cos A`. -/
theorem hasSum_cos_apply (A : Matrix m m 𝔸) (i j : m) :
    HasSum (fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((2 * k).factorial : ℚ)) • (A ^ (2 * k)) i j)
      (Matrix.cos A i j) :=
  hasSum_of_forall_eq ((hasSum_cos A).map (⟨⟨fun M ↦ M i j, rfl⟩, fun _ _ ↦ rfl⟩ : _ →+ 𝔸)
    ((continuous_apply j).comp (continuous_apply i))) fun _ ↦ rfl

/-- Entrywise unconditional convergence of the rational power series for `Matrix.sin A`. -/
theorem hasSum_sin_apply (A : Matrix m m 𝔸) (i j : m) :
    HasSum (fun k : ℕ ↦ ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) • (A ^ (2 * k + 1)) i j)
      (Matrix.sin A i j) :=
  hasSum_of_forall_eq ((hasSum_sin A).map (⟨⟨fun M ↦ M i j, rfl⟩, fun _ _ ↦ rfl⟩ : _ →+ 𝔸)
    ((continuous_apply j).comp (continuous_apply i))) fun _ ↦ rfl

/-- Equal entries in every even power imply equal entries in `Matrix.cos`. -/
theorem cos_apply_eq_of_forall_pow_apply_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m m 𝔸) (B : Matrix n n 𝔸) (i j : m) (u v : n)
    (hp : ∀ k : ℕ, (A ^ (2 * k)) i j = (B ^ (2 * k)) u v) :
    Matrix.cos A i j = Matrix.cos B u v := by
  have h := hasSum_cos_apply A i j; simp only [hp] at h; exact h.unique (hasSum_cos_apply B u v)

/-- Equal entries in every odd power imply equal entries in `Matrix.sin`. -/
theorem sin_apply_eq_of_forall_pow_apply_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m m 𝔸) (B : Matrix n n 𝔸) (i j : m) (u v : n)
    (hp : ∀ k : ℕ, (A ^ (2 * k + 1)) i j = (B ^ (2 * k + 1)) u v) :
    Matrix.sin A i j = Matrix.sin B u v := by
  have h := hasSum_sin_apply A i j; simp only [hp] at h; exact h.unique (hasSum_sin_apply B u v)

end Complete

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
private lemma hasSum_units_conj (U : (Matrix m m 𝔸)ˣ) (A S : Matrix m m 𝔸)
    {c : ℕ → ℚ} {φ : ℕ → ℕ} (hS : HasSum (fun k ↦ c k • A ^ φ k) S) :
    HasSum (fun k ↦
        c k • ((U : Matrix m m 𝔸) * A * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸)) ^ φ k)
      ((U : Matrix m m 𝔸) * S * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸)) := by
  let uM : Matrix m m 𝔸 := U
  let vM : Matrix m m 𝔸 := (U⁻¹ : (Matrix m m 𝔸)ˣ)
  let conjHom : Matrix m m 𝔸 →+ Matrix m m 𝔸 :=
    { toFun := fun X ↦ uM * X * vM
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  exact hasSum_of_forall_eq (hS.map conjHom ((continuous_const.mul continuous_id).mul
    continuous_const)) fun k ↦ by
      dsimp [conjHom]; rw [Matrix.mul_smul, Matrix.smul_mul, units_conj_pow U A (φ k)]

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
/-- Matrix cosine commutes with conjugation by a matrix unit. -/
theorem cos_units_conj [CompleteSpace 𝔸] (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) :
    Matrix.cos ((U : Matrix m m 𝔸) * A * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸)) =
      (U : Matrix m m 𝔸) * Matrix.cos A * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) :=
  (hasSum_cos _).unique (hasSum_units_conj U A (Matrix.cos A) (hasSum_cos A))

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
/-- Matrix cosine commutes with inverse conjugation by a matrix unit. -/
theorem cos_units_conj' [CompleteSpace 𝔸] (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) :
    Matrix.cos (((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) * A * (U : Matrix m m 𝔸)) =
      ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) * Matrix.cos A * (U : Matrix m m 𝔸) := by
  simpa only [inv_inv] using cos_units_conj U⁻¹ A

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
/-- Matrix sine commutes with conjugation by a matrix unit. -/
theorem sin_units_conj [CompleteSpace 𝔸] (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) :
    Matrix.sin ((U : Matrix m m 𝔸) * A * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸)) =
      (U : Matrix m m 𝔸) * Matrix.sin A * ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) :=
  (hasSum_sin _).unique (hasSum_units_conj U A (Matrix.sin A) (hasSum_sin A))

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
/-- Matrix sine commutes with inverse conjugation by a matrix unit. -/
theorem sin_units_conj' [CompleteSpace 𝔸] (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) :
    Matrix.sin (((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) * A * (U : Matrix m m 𝔸)) =
      ((U⁻¹ : (Matrix m m 𝔸)ˣ) : Matrix m m 𝔸) * Matrix.sin A * (U : Matrix m m 𝔸) := by
  simpa only [inv_inv] using sin_units_conj U⁻¹ A

/-! ### Algebraic, Involution, Functorial, and Commutation API -/

/-- The cosine of the zero matrix is the identity matrix. -/
@[simp, grind =]
theorem cos_zero : Matrix.cos (0 : Matrix m m 𝔸) = 1 := by
  rw [cos_def, tsum_eq_single 0]; · simp
  intro k hk; rw [zero_pow (by positivity), smul_zero]

/-- The sine of the zero matrix is the zero matrix. -/
@[simp, grind =]
theorem sin_zero : Matrix.sin (0 : Matrix m m 𝔸) = 0 := by
  rw [sin_def]; convert tsum_zero with k; rw [zero_pow (by positivity), smul_zero]

/-- Matrix cosine is even: `cos (-A) = cos A`. -/
@[simp, grind =]
theorem cos_neg (A : Matrix m m 𝔸) : Matrix.cos (-A) = Matrix.cos A := by
  simp_rw [cos_def, pow_mul, neg_sq]

/-- Matrix sine is odd: `sin (-A) = -sin A`. -/
@[simp, grind =]
theorem sin_neg (A : Matrix m m 𝔸) : Matrix.sin (-A) = -Matrix.sin A := by
  simp_rw [sin_def, pow_succ, pow_mul, neg_sq, mul_neg, smul_neg, tsum_neg]

/-- For a square-zero matrix `A ^ 2 = 0`, `Matrix.cos A = 1`. -/
theorem cos_eq_one_of_sq_eq_zero {A : Matrix m m 𝔸} (hA : A ^ 2 = 0) : Matrix.cos A = 1 := by
  rw [cos_def, tsum_eq_single 0]; · simp
  intro k hk; rw [pow_mul, hA, zero_pow hk, smul_zero]

/-- For a square-zero matrix `A ^ 2 = 0`, `Matrix.sin A = A`. -/
theorem sin_eq_self_of_sq_eq_zero {A : Matrix m m 𝔸} (hA : A ^ 2 = 0) : Matrix.sin A = A := by
  rw [sin_def, tsum_eq_single 0]; · simp
  intro k hk; rw [pow_succ, pow_mul, hA, zero_pow hk, zero_mul, smul_zero]

/-- If `A` commutes with `B`, then `Matrix.cos A` commutes with `B`. -/
theorem commute_cos_of_commute {A B : Matrix m m 𝔸} (h : Commute A B) :
    Commute (Matrix.cos A) B := by
  rw [cos_def]; exact Commute.tsum_left B fun k ↦ (h.pow_left (2 * k)).smul_left _

/-- If `A` commutes with `B`, then `Matrix.sin A` commutes with `B`. -/
theorem commute_sin_of_commute {A B : Matrix m m 𝔸} (h : Commute A B) :
    Commute (Matrix.sin A) B := by
  rw [sin_def]; exact Commute.tsum_left B fun k ↦ (h.pow_left (2 * k + 1)).smul_left _

/-- `Matrix.cos A` commutes with `A`. -/
theorem commute_cos_self (A : Matrix m m 𝔸) : Commute (Matrix.cos A) A :=
  commute_cos_of_commute (Commute.refl A)

/-- `Matrix.sin A` commutes with `A`. -/
theorem commute_sin_self (A : Matrix m m 𝔸) : Commute (Matrix.sin A) A :=
  commute_sin_of_commute (Commute.refl A)

/-- `Matrix.cos A` and `Matrix.sin A` commute for every matrix `A`. -/
theorem commute_cos_sin (A : Matrix m m 𝔸) : Commute (Matrix.cos A) (Matrix.sin A) :=
  (commute_sin_of_commute (commute_cos_self A).symm).symm

end PowerSeries

section ConjTranspose

variable {m 𝔸 : Type*} [Fintype m] [DecidableEq m] [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
  [StarRing 𝔸] [ContinuousStar 𝔸]

/-- Matrix cosine commutes with conjugate transposition. -/
theorem cos_conjTranspose (A : Matrix m m 𝔸) : Matrix.cos Aᴴ = (Matrix.cos A)ᴴ := by
  rw [cos_def, cos_def, conjTranspose_tsum]
  exact tsum_congr fun k ↦ by
    rw [conjTranspose_rat_smul, ← star_eq_conjTranspose, ← star_pow, star_eq_conjTranspose]

/-- Matrix sine commutes with conjugate transposition. -/
theorem sin_conjTranspose (A : Matrix m m 𝔸) : Matrix.sin Aᴴ = (Matrix.sin A)ᴴ := by
  rw [sin_def, sin_def, conjTranspose_tsum]
  exact tsum_congr fun k ↦ by
    rw [conjTranspose_rat_smul, ← star_eq_conjTranspose, ← star_pow, star_eq_conjTranspose]

/-- If `A` is Hermitian, then `Matrix.cos A` is Hermitian. -/
theorem IsHermitian.cos {A : Matrix m m 𝔸} (hA : A.IsHermitian) : (Matrix.cos A).IsHermitian :=
  (cos_conjTranspose A).symm.trans (congrArg Matrix.cos hA)

/-- If `A` is Hermitian, then `Matrix.sin A` is Hermitian. -/
theorem IsHermitian.sin {A : Matrix m m 𝔸} (hA : A.IsHermitian) : (Matrix.sin A).IsHermitian :=
  (sin_conjTranspose A).symm.trans (congrArg Matrix.sin hA)

end ConjTranspose

section Transpose

variable {m 𝔸 : Type*} [Fintype m] [DecidableEq m] [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- Over a commutative normed `ℚ`-algebra, matrix cosine commutes with transposition. -/
theorem cos_transpose (A : Matrix m m 𝔸) : Matrix.cos Aᵀ = (Matrix.cos A)ᵀ := by
  simp_rw [cos_def, transpose_tsum, transpose_smul, transpose_pow]

/-- Over a commutative normed `ℚ`-algebra, matrix sine commutes with transposition. -/
theorem sin_transpose (A : Matrix m m 𝔸) : Matrix.sin Aᵀ = (Matrix.sin A)ᵀ := by
  simp_rw [sin_def, transpose_tsum, transpose_smul, transpose_pow]

/-- If `A` is symmetric over a commutative normed `ℚ`-algebra, then `Matrix.cos A` is symmetric. -/
theorem IsSymm.cos {A : Matrix m m 𝔸} (hA : A.IsSymm) : (Matrix.cos A).IsSymm :=
  (cos_transpose A).symm.trans (congrArg Matrix.cos hA)

/-- If `A` is symmetric over a commutative normed `ℚ`-algebra, then `Matrix.sin A` is symmetric. -/
theorem IsSymm.sin {A : Matrix m m 𝔸} (hA : A.IsSymm) : (Matrix.sin A).IsSymm :=
  (sin_transpose A).symm.trans (congrArg Matrix.sin hA)

end Transpose

section RingHomAndDiagonal

variable {m 𝔸 𝔹 : Type*} [Fintype m] [DecidableEq m]

private lemma hasSum_mapMatrix [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormedRing 𝔹] [NormedAlgebra ℚ 𝔹] (f : 𝔸 →+* 𝔹) (hf : Continuous f)
    (A S : Matrix m m 𝔸) {c : ℕ → ℚ} {φ : ℕ → ℕ} (hS : HasSum (fun k ↦ c k • A ^ φ k) S) :
    HasSum (fun k ↦ c k • (A.map f) ^ φ k) (S.map f) := by
  let F : Matrix m m 𝔸 →+* Matrix m m 𝔹 := f.mapMatrix
  have hF : Continuous F :=
    continuous_matrix fun i j ↦ hf.comp ((continuous_apply j).comp (continuous_apply i))
  exact hasSum_of_forall_eq (hS.map F.toAddMonoidHom hF) fun k ↦ by
    change f.mapMatrix (c k • A ^ φ k) = c k • (f.mapMatrix A) ^ φ k
    rw [map_rat_smul f.mapMatrix, map_pow]

/-- Entrywise application of a continuous ring homomorphism between complete normed `ℚ`-algebras
commutes with `Matrix.cos`. -/
theorem map_ringHom_cos [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [NormedRing 𝔹] [NormedAlgebra ℚ 𝔹] [CompleteSpace 𝔹]
    (f : 𝔸 →+* 𝔹) (hf : Continuous f) (A : Matrix m m 𝔸) :
    (Matrix.cos A).map f = Matrix.cos (A.map f) :=
  (hasSum_mapMatrix f hf A (Matrix.cos A) (hasSum_cos A)).unique (hasSum_cos (A.map f))

/-- Entrywise application of a continuous ring homomorphism between complete normed `ℚ`-algebras
commutes with `Matrix.sin`. -/
theorem map_ringHom_sin [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [NormedRing 𝔹] [NormedAlgebra ℚ 𝔹] [CompleteSpace 𝔹]
    (f : 𝔸 →+* 𝔹) (hf : Continuous f) (A : Matrix m m 𝔸) :
    (Matrix.sin A).map f = Matrix.sin (A.map f) :=
  (hasSum_mapMatrix f hf A (Matrix.sin A) (hasSum_sin A)).unique (hasSum_sin (A.map f))

/-- Entrywise complexification `Complex.ofReal` commutes with `Matrix.cos`. -/
theorem map_ofReal_cos (A : Matrix m m ℝ) :
    (Matrix.cos A).map Complex.ofReal = Matrix.cos (A.map Complex.ofReal) :=
  map_ringHom_cos Complex.ofRealHom Complex.continuous_ofReal A

/-- Entrywise complexification `Complex.ofReal` commutes with `Matrix.sin`. -/
theorem map_ofReal_sin (A : Matrix m m ℝ) :
    (Matrix.sin A).map Complex.ofReal = Matrix.sin (A.map Complex.ofReal) :=
  map_ringHom_sin Complex.ofRealHom Complex.continuous_ofReal A

/-- The matrix cosine of a complex diagonal matrix applies `Complex.cos` entrywise. -/
@[simp, grind =]
theorem cos_diagonal_complex (d : m → ℂ) :
    Matrix.cos (diagonal d) = diagonal fun i ↦ Complex.cos (d i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq]
    refine (hasSum_of_forall_eq (hasSum_cos_apply (diagonal d) i i) fun k ↦ ?_).unique
      (Complex.hasSum_cos (d i))
    rw [diagonal_pow, diagonal_apply_eq, Pi.pow_apply, Rat.smul_def]; push_cast; ring
  · rw [diagonal_apply_ne _ hij]
    refine (hasSum_of_forall_eq (hasSum_cos_apply (diagonal d) i j) fun k ↦ ?_).unique hasSum_zero
    rw [diagonal_pow, diagonal_apply_ne _ hij, smul_zero]

/-- The matrix sine of a complex diagonal matrix applies `Complex.sin` entrywise. -/
@[simp, grind =]
theorem sin_diagonal_complex (d : m → ℂ) :
    Matrix.sin (diagonal d) = diagonal fun i ↦ Complex.sin (d i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq]
    refine (hasSum_of_forall_eq (hasSum_sin_apply (diagonal d) i i) fun k ↦ ?_).unique
      (Complex.hasSum_sin (d i))
    rw [diagonal_pow, diagonal_apply_eq, Pi.pow_apply, Rat.smul_def]; push_cast; ring
  · rw [diagonal_apply_ne _ hij]
    refine (hasSum_of_forall_eq (hasSum_sin_apply (diagonal d) i j) fun k ↦ ?_).unique hasSum_zero
    rw [diagonal_pow, diagonal_apply_ne _ hij, smul_zero]

/-- The matrix cosine of a real diagonal matrix applies `Real.cos` entrywise. -/
@[simp, grind =]
theorem cos_diagonal (d : m → ℝ) :
    Matrix.cos (diagonal d) = diagonal fun i ↦ Real.cos (d i) := by
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [map_ofReal_cos, diagonal_map Complex.ofReal_zero, diagonal_map Complex.ofReal_zero,
    cos_diagonal_complex]
  simp only [Complex.ofReal_cos]

/-- The matrix sine of a real diagonal matrix applies `Real.sin` entrywise. -/
@[simp, grind =]
theorem sin_diagonal (d : m → ℝ) :
    Matrix.sin (diagonal d) = diagonal fun i ↦ Real.sin (d i) := by
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [map_ofReal_sin, diagonal_map Complex.ofReal_zero, diagonal_map Complex.ofReal_zero,
    sin_diagonal_complex]
  simp only [Complex.ofReal_sin]

/-- Over `[RCLike 𝕜]`, `Matrix.cos` on a real-valued diagonal matrix applies `Real.cos` entrywise.
-/
theorem cos_diagonal_ofReal {𝕜 : Type*} [RCLike 𝕜] (d : m → ℝ) :
    Matrix.cos (diagonal fun i ↦ (d i : 𝕜)) = diagonal fun i ↦ (Real.cos (d i) : 𝕜) := by
  have hmap := map_ringHom_cos (algebraMap ℝ 𝕜) RCLike.continuous_ofReal (diagonal d)
  rw [cos_diagonal] at hmap
  simpa only [diagonal_map (map_zero (algebraMap ℝ 𝕜)), RCLike.algebraMap_eq_ofReal] using hmap.symm

/-- Over `[RCLike 𝕜]`, `Matrix.sin` on a real-valued diagonal matrix applies `Real.sin` entrywise.
-/
theorem sin_diagonal_ofReal {𝕜 : Type*} [RCLike 𝕜] (d : m → ℝ) :
    Matrix.sin (diagonal fun i ↦ (d i : 𝕜)) = diagonal fun i ↦ (Real.sin (d i) : 𝕜) := by
  have hmap := map_ringHom_sin (algebraMap ℝ 𝕜) RCLike.continuous_ofReal (diagonal d)
  rw [sin_diagonal] at hmap
  simpa only [diagonal_map (map_zero (algebraMap ℝ 𝕜)), RCLike.algebraMap_eq_ofReal] using hmap.symm

/-- For an involutory complex matrix `M ^ 2 = 1`, `Matrix.cos (z • M) = Complex.cos z • 1`. -/
theorem cos_smul_of_sq_eq_one_complex {M : Matrix m m ℂ} (hM : M ^ 2 = 1) (z : ℂ) :
    Matrix.cos (z • M) = Complex.cos z • 1 := by
  let L : ℂ →+ Matrix m m ℂ := ⟨⟨fun c ↦ c • (1 : Matrix m m ℂ), zero_smul _ _⟩,
    fun a b ↦ add_smul a b _⟩
  refine (hasSum_cos (z • M)).unique (hasSum_of_forall_eq ((Complex.hasSum_cos z).map L
    (continuous_id.smul continuous_const)) fun k ↦ ?_)
  dsimp [L]; rw [smul_pow, pow_mul M 2 k, hM, one_pow]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul,
    smul_eq_mul]; push_cast; ring

/-- For an involutory complex matrix `M ^ 2 = 1`, `Matrix.sin (z • M) = Complex.sin z • M`. -/
theorem sin_smul_of_sq_eq_one_complex {M : Matrix m m ℂ} (hM : M ^ 2 = 1) (z : ℂ) :
    Matrix.sin (z • M) = Complex.sin z • M := by
  let L : ℂ →+ Matrix m m ℂ := ⟨⟨fun c ↦ c • M, zero_smul _ _⟩, fun a b ↦ add_smul a b _⟩
  refine (hasSum_sin (z • M)).unique (hasSum_of_forall_eq ((Complex.hasSum_sin z).map L
    (continuous_id.smul continuous_const)) fun k ↦ ?_)
  dsimp [L]; rw [smul_pow, pow_succ M, pow_mul M 2 k, hM, one_pow, Matrix.one_mul]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul,
    smul_eq_mul]; push_cast; ring

/-- For an involutory real matrix `M ^ 2 = 1`, `Matrix.cos (t • M) = Real.cos t • 1`. -/
theorem cos_smul_of_sq_eq_one {M : Matrix m m ℝ} (hM : M ^ 2 = 1) (t : ℝ) :
    Matrix.cos (t • M) = Real.cos t • 1 := by
  have hMc : (M.map Complex.ofReal) ^ 2 = 1 := by
    change (Complex.ofRealHom.mapMatrix M) ^ 2 = 1; rw [← map_pow, hM, map_one]
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [map_ofReal_cos, show (t • M).map Complex.ofReal = (t : ℂ) • M.map Complex.ofReal by
    ext i j; simp, cos_smul_of_sq_eq_one_complex hMc]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- For an involutory real matrix `M ^ 2 = 1`, `Matrix.sin (t • M) = Real.sin t • M`. -/
theorem sin_smul_of_sq_eq_one {M : Matrix m m ℝ} (hM : M ^ 2 = 1) (t : ℝ) :
    Matrix.sin (t • M) = Real.sin t • M := by
  have hMc : (M.map Complex.ofReal) ^ 2 = 1 := by
    change (Complex.ofRealHom.mapMatrix M) ^ 2 = 1; rw [← map_pow, hM, map_one]
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [map_ofReal_sin, show (t • M).map Complex.ofReal = (t : ℂ) • M.map Complex.ofReal by
    ext i j; simp, sin_smul_of_sq_eq_one_complex hMc]
  ext i j; simp

end RingHomAndDiagonal

/-! ### Complex Euler Decomposition -/

section Euler

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Matrix Euler formula**: for `A : Matrix m m ℂ`, `exp (I • A) = cos A + I • sin A`. -/
theorem exp_I_smul (A : Matrix m m ℂ) :
    NormedSpace.exp (Complex.I • A) = Matrix.cos A + Complex.I • Matrix.sin A := by
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹) • (Complex.I • A) ^ n)
      (NormedSpace.exp (Complex.I • A)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (Complex.I • A)
  have heven : HasSum (fun k : ℕ ↦ (((2 * k).factorial : ℚ)⁻¹) • (Complex.I • A) ^ (2 * k))
      (Matrix.cos A) :=
    hasSum_of_forall_eq (hasSum_cos A) fun k ↦ by
      rw [smul_pow, pow_mul Complex.I 2 k, Complex.I_sq]; ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, Rat.smul_def,
        smul_eq_mul]; push_cast; ring
  let smulI : Matrix m m ℂ →+ Matrix m m ℂ := ⟨⟨fun X ↦ Complex.I • X, smul_zero _⟩, smul_add _⟩
  have hodd : HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℚ)⁻¹) • (Complex.I • A) ^ (2 * k + 1))
      (Complex.I • Matrix.sin A) :=
    hasSum_of_forall_eq ((hasSum_sin A).map smulI (continuous_const_smul Complex.I)) fun k ↦ by
      dsimp [smulI]; rw [smul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
      ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def,
        Rat.smul_def, smul_eq_mul, smul_eq_mul]; push_cast; ring
  exact hexp.unique (heven.even_add_odd hodd)

/-- **Conjugate matrix Euler formula**: `exp ((-I) • A) = cos A - I • sin A`. -/
theorem exp_neg_I_smul (A : Matrix m m ℂ) :
    NormedSpace.exp ((-Complex.I) • A) = Matrix.cos A - Complex.I • Matrix.sin A := by
  rw [show (-Complex.I) • A = Complex.I • (-A) by module, exp_I_smul, cos_neg, sin_neg, smul_neg,
    sub_eq_add_neg]

/-- Exponential formula for `Matrix.cos` on `Matrix m m ℂ`:
`cos A = 2⁻¹ • (exp (I • A) + exp ((-I) • A))`. -/
theorem cos_eq_half_exp_add_exp (A : Matrix m m ℂ) :
    Matrix.cos A =
      (2 : ℂ)⁻¹ • (NormedSpace.exp (Complex.I • A) + NormedSpace.exp ((-Complex.I) • A)) := by
  rw [exp_I_smul, exp_neg_I_smul, add_add_sub_cancel, ← two_smul ℂ (Matrix.cos A),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Exponential formula for `Matrix.sin` on `Matrix m m ℂ`:
`sin A = (2 * I)⁻¹ • (exp (I • A) - exp ((-I) • A))`. -/
theorem sin_eq_two_I_inv_exp_sub_exp (A : Matrix m m ℂ) :
    Matrix.sin A = (2 * Complex.I)⁻¹ •
      (NormedSpace.exp (Complex.I • A) - NormedSpace.exp ((-Complex.I) • A)) := by
  rw [exp_I_smul, exp_neg_I_smul, add_sub_sub_cancel, ← two_smul ℂ (Complex.I • Matrix.sin A),
    smul_smul, smul_smul, mul_assoc (2 * Complex.I)⁻¹ 2 Complex.I,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

/-- Euler decomposition of `exp (I • A.map Complex.ofReal)` for a real square matrix `A`. -/
theorem exp_I_smul_map_ofReal (A : Matrix m m ℝ) :
    NormedSpace.exp (Complex.I • A.map Complex.ofReal) =
      (Matrix.cos A).map Complex.ofReal + Complex.I • (Matrix.sin A).map Complex.ofReal := by
  rw [exp_I_smul, map_ofReal_cos, map_ofReal_sin]

/-- Conjugate Euler decomposition of `exp ((-I) • A.map Complex.ofReal)` for `A : Matrix m m ℝ`. -/
theorem exp_neg_I_smul_map_ofReal (A : Matrix m m ℝ) :
    NormedSpace.exp ((-Complex.I) • A.map Complex.ofReal) =
      (Matrix.cos A).map Complex.ofReal - Complex.I • (Matrix.sin A).map Complex.ofReal := by
  rw [exp_neg_I_smul, map_ofReal_cos, map_ofReal_sin]

end Euler

/-! ### Addition, Pythagorean, Double-Angle, and Dyadic Scaling Identities -/

section AdditionAndDoubleAngle

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

private def rclikeToComplexRingHom : 𝕜 →+* ℂ :=
  if h : RCLike.im (RCLike.I : 𝕜) = 1 then (RCLike.complexRingEquiv h).toRingHom
  else Complex.ofRealHom.comp
    (RCLike.realRingEquiv (RCLike.I_eq_zero_or_im_I_eq_one.resolve_right h)).toRingHom

private lemma continuous_rclikeToComplexRingHom :
    Continuous (rclikeToComplexRingHom (𝕜 := 𝕜)) := by
  unfold rclikeToComplexRingHom; split_ifs with h
  · exact (RCLike.complexLinearIsometryEquiv h).continuous
  · exact Complex.continuous_ofReal.comp
      (RCLike.realLinearIsometryEquiv (RCLike.I_eq_zero_or_im_I_eq_one.resolve_right h)).continuous

private lemma injective_rclikeToComplexRingHom :
    Function.Injective (rclikeToComplexRingHom (𝕜 := 𝕜)) := by
  unfold rclikeToComplexRingHom; split_ifs with h
  · exact (RCLike.complexRingEquiv h).injective
  · exact Complex.ofReal_injective.comp
      (RCLike.realRingEquiv (RCLike.I_eq_zero_or_im_I_eq_one.resolve_right h)).injective

private lemma exp_I_smul_add_of_commute_complex {A B : Matrix m m ℂ} (h : Commute A B) :
    NormedSpace.exp (Complex.I • (A + B)) =
      (Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B) +
        Complex.I • (Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B) := by
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _),
    exp_I_smul, exp_I_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
    Complex.I_mul_I]
  module

private lemma exp_neg_I_smul_add_of_commute_complex {A B : Matrix m m ℂ} (h : Commute A B) :
    NormedSpace.exp ((-Complex.I) • (A + B)) =
      (Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B) -
        Complex.I • (Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B) := by
  rw [show (-Complex.I) • (A + B) = Complex.I • (-A + -B) by module,
    exp_I_smul_add_of_commute_complex h.neg_left.neg_right]
  simp only [cos_neg, sin_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← neg_add, smul_neg,
    sub_eq_add_neg]

private lemma cos_add_of_commute_complex {A B : Matrix m m ℂ} (h : Commute A B) :
    Matrix.cos (A + B) = Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B := by
  rw [cos_eq_half_exp_add_exp, exp_I_smul_add_of_commute_complex h,
    exp_neg_I_smul_add_of_commute_complex h, add_add_sub_cancel, ← two_smul ℂ,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma sin_add_of_commute_complex {A B : Matrix m m ℂ} (h : Commute A B) :
    Matrix.sin (A + B) = Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B := by
  rw [sin_eq_two_I_inv_exp_sub_exp, exp_I_smul_add_of_commute_complex h,
    exp_neg_I_smul_add_of_commute_complex h, add_sub_sub_cancel, ← two_smul ℂ,
    smul_smul, smul_smul, mul_assoc (2 * Complex.I)⁻¹ 2 Complex.I,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

/-- **Cosine addition formula for commuting matrices** over `[RCLike 𝕜]`:
`cos (A + B) = cos A * cos B - sin A * sin B`. -/
theorem cos_add_of_commute {A B : Matrix m m 𝕜} (h : Commute A B) :
    Matrix.cos (A + B) = Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B := by
  let f : 𝕜 →+* ℂ := rclikeToComplexRingHom
  have hf : Continuous f := continuous_rclikeToComplexRingHom
  have hcomm : Commute (A.map f) (B.map f) := h.map f.mapMatrix
  have hadd : (A + B).map f = A.map f + B.map f := map_add f.mapMatrix A B
  apply Matrix.map_injective injective_rclikeToComplexRingHom (f := f); dsimp only
  rw [map_ringHom_cos f hf, hadd, cos_add_of_commute_complex hcomm, ← map_ringHom_cos f hf,
    ← map_ringHom_cos f hf, ← map_ringHom_sin f hf, ← map_ringHom_sin f hf]
  change f.mapMatrix (Matrix.cos A) * f.mapMatrix (Matrix.cos B) -
      f.mapMatrix (Matrix.sin A) * f.mapMatrix (Matrix.sin B) =
    f.mapMatrix (Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B)
  rw [map_sub, map_mul, map_mul]

/-- **Sine addition formula for commuting matrices** over `[RCLike 𝕜]`:
`sin (A + B) = sin A * cos B + cos A * sin B`. -/
theorem sin_add_of_commute {A B : Matrix m m 𝕜} (h : Commute A B) :
    Matrix.sin (A + B) = Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B := by
  let f : 𝕜 →+* ℂ := rclikeToComplexRingHom
  have hf : Continuous f := continuous_rclikeToComplexRingHom
  have hcomm : Commute (A.map f) (B.map f) := h.map f.mapMatrix
  have hadd : (A + B).map f = A.map f + B.map f := map_add f.mapMatrix A B
  apply Matrix.map_injective injective_rclikeToComplexRingHom (f := f); dsimp only
  rw [map_ringHom_sin f hf, hadd, sin_add_of_commute_complex hcomm, ← map_ringHom_sin f hf,
    ← map_ringHom_cos f hf, ← map_ringHom_cos f hf, ← map_ringHom_sin f hf]
  change f.mapMatrix (Matrix.sin A) * f.mapMatrix (Matrix.cos B) +
      f.mapMatrix (Matrix.cos A) * f.mapMatrix (Matrix.sin B) =
    f.mapMatrix (Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B)
  rw [map_add, map_mul, map_mul]

/-- **Cosine subtraction formula for commuting matrices** over `[RCLike 𝕜]`. -/
theorem cos_sub_of_commute {A B : Matrix m m 𝕜} (h : Commute A B) :
    Matrix.cos (A - B) = Matrix.cos A * Matrix.cos B + Matrix.sin A * Matrix.sin B := by
  rw [sub_eq_add_neg, cos_add_of_commute h.neg_right, cos_neg, sin_neg, Matrix.mul_neg,
    sub_neg_eq_add]

/-- **Sine subtraction formula for commuting matrices** over `[RCLike 𝕜]`. -/
theorem sin_sub_of_commute {A B : Matrix m m 𝕜} (h : Commute A B) :
    Matrix.sin (A - B) = Matrix.sin A * Matrix.cos B - Matrix.cos A * Matrix.sin B := by
  rw [sub_eq_add_neg, sin_add_of_commute h.neg_right, cos_neg, sin_neg, Matrix.mul_neg,
    ← sub_eq_add_neg]

/-- **Matrix Pythagorean identity** over `[RCLike 𝕜]`: `cos A ^ 2 + sin A ^ 2 = 1`. -/
@[simp, grind =]
theorem cos_sq_add_sin_sq (A : Matrix m m 𝕜) : Matrix.cos A ^ 2 + Matrix.sin A ^ 2 = 1 := by
  simpa only [sub_self, cos_zero, sq] using (cos_sub_of_commute (Commute.refl A)).symm

/-- Commuted matrix Pythagorean identity: `sin A ^ 2 + cos A ^ 2 = 1`. -/
theorem sin_sq_add_cos_sq (A : Matrix m m 𝕜) : Matrix.sin A ^ 2 + Matrix.cos A ^ 2 = 1 := by
  rw [add_comm, cos_sq_add_sin_sq]

/-- **Matrix cosine double-angle formula**: `cos ((2 : 𝕜) • A) = (2 : 𝕜) • (cos A ^ 2) - 1`. -/
theorem cos_two_smul (A : Matrix m m 𝕜) :
    Matrix.cos ((2 : 𝕜) • A) = (2 : 𝕜) • (Matrix.cos A ^ 2) - 1 := by
  rw [two_smul 𝕜 A, cos_add_of_commute (Commute.refl A), ← sq, ← sq,
    eq_sub_of_add_eq' (cos_sq_add_sin_sq A), two_smul 𝕜]; abel

/-- **Matrix cosine double-angle formula**: `cos ((2 : 𝕜) • A) = 1 - (2 : 𝕜) • (sin A ^ 2)`. -/
theorem cos_two_smul_eq_one_sub (A : Matrix m m 𝕜) :
    Matrix.cos ((2 : 𝕜) • A) = 1 - (2 : 𝕜) • (Matrix.sin A ^ 2) := by
  rw [two_smul 𝕜 A, cos_add_of_commute (Commute.refl A), ← sq, ← sq,
    eq_sub_of_add_eq (cos_sq_add_sin_sq A), two_smul 𝕜]; abel

/-- **Matrix sine double-angle formula**: `sin ((2 : 𝕜) • A) = (2 : 𝕜) • (sin A * cos A)`. -/
theorem sin_two_smul (A : Matrix m m 𝕜) :
    Matrix.sin ((2 : 𝕜) • A) = (2 : 𝕜) • (Matrix.sin A * Matrix.cos A) := by
  rw [two_smul 𝕜 A, sin_add_of_commute (Commute.refl A), (commute_cos_sin A).eq, two_smul 𝕜]

/-- **Iterated dyadic scaling of the matrix exponential** over `[RCLike 𝕜]`:
`exp A = (exp (((2 : 𝕜) ^ s)⁻¹ • A)) ^ (2 ^ s)`. -/
theorem exp_dyadic_pow (A : Matrix m m 𝕜) (s : ℕ) :
    NormedSpace.exp A = (NormedSpace.exp (((2 : 𝕜) ^ s)⁻¹ • A)) ^ (2 ^ s) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (pow_ne_zero s two_ne_zero), one_smul]

end AdditionAndDoubleAngle

/-! ### Hermitian Spectral and Functional Calculus Bridge -/

section HermitianCFC

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

private def unitaryToMatrixUnits (U : unitaryGroup m 𝕜) : (Matrix m m 𝕜)ˣ :=
  ⟨U, star (U : Matrix m m 𝕜), Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
/-- For Hermitian `A`, `Matrix.cos A` agrees with the continuous functional calculus `cfc Real.cos
A`. -/
theorem IsHermitian.cos_eq_cfc {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    Matrix.cos A = cfc Real.cos A := by
  let u := unitaryToMatrixUnits hA.eigenvectorUnitary
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  change Matrix.cos ((u : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
    ((u⁻¹ : (Matrix m m 𝕜)ˣ) : Matrix m m 𝕜)) = cfc Real.cos A
  rw [cos_units_conj, Function.comp_def, cos_diagonal_ofReal, hA.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]; rfl

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
/-- For Hermitian `A`, `Matrix.sin A` agrees with the continuous functional calculus `cfc Real.sin
A`. -/
theorem IsHermitian.sin_eq_cfc {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    Matrix.sin A = cfc Real.sin A := by
  let u := unitaryToMatrixUnits hA.eigenvectorUnitary
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  change Matrix.sin ((u : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
    ((u⁻¹ : (Matrix m m 𝕜)ˣ) : Matrix m m 𝕜)) = cfc Real.sin A
  rw [sin_units_conj, Function.comp_def, sin_diagonal_ofReal, hA.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]; rfl

/-- For a complex Hermitian matrix `A`, the oscillatory propagator `exp (I • A)` is unitary. -/
theorem IsHermitian.exp_I_smul_mem_unitaryGroup {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp (Complex.I • A) ∈ Matrix.unitaryGroup m ℂ := by
  rw [Unitary.mem_iff, NormedSpace.star_exp, star_smul, Complex.star_def, Complex.conj_I,
    star_eq_conjTranspose, hA.eq, neg_smul]
  exact ⟨Matrix.exp_neg_mul_exp _, Matrix.exp_mul_exp_neg _⟩

/-- For a complex Hermitian matrix `A`, the oscillatory propagator `exp ((-I) • A)` is unitary. -/
theorem IsHermitian.exp_neg_I_smul_mem_unitaryGroup {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp ((-Complex.I) • A) ∈ Matrix.unitaryGroup m ℂ := by
  rw [show (-Complex.I) • A = Complex.I • (-A) by module]
  exact hA.neg.exp_I_smul_mem_unitaryGroup

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- For Hermitian `A`, the Euclidean `ℓ²` operator norm satisfies `‖Matrix.cos A‖ ≤ 1`. -/
theorem IsHermitian.l2_opNorm_cos_le_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    ‖Matrix.cos A‖ ≤ 1 := by
  rw [hA.cos_eq_cfc, hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  simpa only [Function.comp_apply, RCLike.norm_ofReal] using Real.abs_cos_le_one (hA.eigenvalues i)

/-- For Hermitian `A`, the Euclidean `ℓ²` operator norm satisfies `‖Matrix.sin A‖ ≤ 1`. -/
theorem IsHermitian.l2_opNorm_sin_le_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    ‖Matrix.sin A‖ ≤ 1 := by
  rw [hA.sin_eq_cfc, hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  simpa only [Function.comp_apply, RCLike.norm_ofReal] using Real.abs_sin_le_one (hA.eigenvalues i)

/-- On a nonempty index type, `‖exp (I • A)‖ = 1` in the `ℓ²` operator norm for Hermitian `A`. -/
theorem IsHermitian.l2_opNorm_exp_I_smul [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ‖NormedSpace.exp (Complex.I • A)‖ = 1 :=
  CStarRing.norm_of_mem_unitary hA.exp_I_smul_mem_unitaryGroup

/-- On a nonempty index type, `‖exp ((-I) • A)‖ = 1` in the `ℓ²` operator norm for Hermitian `A`.
-/
theorem IsHermitian.l2_opNorm_exp_neg_I_smul [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ‖NormedSpace.exp ((-Complex.I) • A)‖ = 1 :=
  CStarRing.norm_of_mem_unitary hA.exp_neg_I_smul_mem_unitaryGroup

private lemma aeval_diagonal_complex (d : m → ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (diagonal d) P = diagonal fun i ↦ P.eval (d i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq, ← diagonal_add]
  | monomial n c =>
    ext i j
    by_cases hij : i = j <;>
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, diagonal_pow, hij]

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
private lemma l2_opNorm_aeval_sub_exp_smul_eq_pi_norm {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (c : ℂ) (P : Polynomial ℂ) :
    ‖Polynomial.aeval A P - NormedSpace.exp (c • A)‖ =
      ‖fun i : m ↦ P.eval (hA.eigenvalues i : ℂ) - Complex.exp (c * hA.eigenvalues i)‖ := by
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) hA.eigenvectorUnitary
  let d : m → ℂ := fun i ↦ (hA.eigenvalues i : ℂ)
  have hA_eq : A = Φ (diagonal d) := hA.spectral_theorem
  have haeval : Polynomial.aeval A P = Φ (diagonal fun i ↦ P.eval (d i)) := by
    have halg := Polynomial.aeval_algHom_apply Φ.toAlgEquiv.toAlgHom (diagonal d) P
    dsimp at halg; rw [hA_eq, halg, aeval_diagonal_complex]
  let u := unitaryToMatrixUnits hA.eigenvectorUnitary
  have hexp : NormedSpace.exp (c • A) = Φ (diagonal fun i ↦ Complex.exp (c * d i)) := by
    have hcA : c • A = (u : Matrix m m ℂ) * diagonal (fun i ↦ c * d i) *
        ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by
      rw [hA_eq, ← map_smul Φ c (diagonal d), Unitary.conjStarAlgAut_apply, ← diagonal_smul]; rfl
    rw [hcA, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
    simp only [Φ, Unitary.conjStarAlgAut_apply, ← Complex.exp_eq_exp_ℂ]; rfl
  rw [haeval, hexp, ← map_sub Φ,
    diagonal_sub (fun i ↦ P.eval (d i)) (fun i ↦ Complex.exp (c * d i))]
  simp only [Φ, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal, d]

private lemma pi_norm_eq_univ_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℂ) :
    ‖g‖ = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖g i‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg <| (norm_nonneg (g i₀)).trans
      (Finset.le_sup' (fun i ↦ ‖g i‖) (Finset.mem_univ i₀))).mpr fun i ↦
      Finset.le_sup' (fun j ↦ ‖g j‖) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ norm_le_pi_norm g i)

/-- **Exact spectral error formula for polynomial approximation of `exp ((-I) • A)`** on a nonempty
index type. -/
theorem IsHermitian.l2_opNorm_aeval_sub_exp_neg_I_smul_eq_sup' [Nonempty m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (P : Polynomial ℂ) :
    ‖Polynomial.aeval A P - NormedSpace.exp ((-Complex.I) • A)‖ =
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ ‖P.eval (hA.eigenvalues i : ℂ) - Complex.exp (-Complex.I * hA.eigenvalues i)‖ :=
  (l2_opNorm_aeval_sub_exp_smul_eq_pi_norm hA (-Complex.I) P).trans (pi_norm_eq_univ_sup' _)

/-- **Uniform spectral-interval error bound for polynomial approximation of `exp ((-I) • A)`**. -/
theorem IsHermitian.l2_opNorm_aeval_sub_exp_neg_I_smul_le {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (P : Polynomial ℂ) {a b ε : ℝ} (hε : 0 ≤ ε)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc a b)
    (hbound : ∀ y ∈ Set.Icc a b, ‖P.eval (y : ℂ) - Complex.exp (-Complex.I * y)‖ ≤ ε) :
    ‖Polynomial.aeval A P - NormedSpace.exp ((-Complex.I) • A)‖ ≤ ε := by
  rw [l2_opNorm_aeval_sub_exp_smul_eq_pi_norm hA (-Complex.I) P]
  exact (pi_norm_le_iff_of_nonneg hε).mpr fun i ↦ hbound (hA.eigenvalues i) (hspec i)

/-- **Exact spectral error formula for polynomial approximation of `exp (I • A)`** on a nonempty
index type. -/
theorem IsHermitian.l2_opNorm_aeval_sub_exp_I_smul_eq_sup' [Nonempty m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (P : Polynomial ℂ) :
    ‖Polynomial.aeval A P - NormedSpace.exp (Complex.I • A)‖ =
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ ‖P.eval (hA.eigenvalues i : ℂ) - Complex.exp (Complex.I * hA.eigenvalues i)‖ :=
  (l2_opNorm_aeval_sub_exp_smul_eq_pi_norm hA Complex.I P).trans (pi_norm_eq_univ_sup' _)

/-- **Uniform spectral-interval error bound for polynomial approximation of `exp (I • A)`**. -/
theorem IsHermitian.l2_opNorm_aeval_sub_exp_I_smul_le {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (P : Polynomial ℂ) {a b ε : ℝ} (hε : 0 ≤ ε)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc a b)
    (hbound : ∀ y ∈ Set.Icc a b, ‖P.eval (y : ℂ) - Complex.exp (Complex.I * y)‖ ≤ ε) :
    ‖Polynomial.aeval A P - NormedSpace.exp (Complex.I • A)‖ ≤ ε := by
  rw [l2_opNorm_aeval_sub_exp_smul_eq_pi_norm hA Complex.I P]
  exact (pi_norm_le_iff_of_nonneg hε).mpr fun i ↦ hbound (hA.eigenvalues i) (hspec i)

end L2OpNorm

end HermitianCFC

/-! ### Non-Commuting Sharpness Witness -/

section NonCommWitness

/-- Concrete `2 × 2` real nilpotent matrices `A = Matrix.of ![![0, π], ![0, 0]]` and
`B = Matrix.of ![![0, 0], ![π, 0]]` witnessing `¬ Commute A B` and failure of both trigonometric
addition formulas. -/
theorem not_commute_and_cos_add_ne_and_sin_add_ne_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, Real.pi], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![Real.pi, 0]]
    ¬ Commute A B ∧
      Matrix.cos (A + B) ≠ Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B ∧
      Matrix.sin (A + B) ≠ Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B := by
  intro A B
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hAsq : A ^ 2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, A]
  have hBsq : B ^ 2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, B]
  have hPsq : P ^ 2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, P]
  have hAB : A + B = Real.pi • P := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, P]
  have hcosAB : Matrix.cos (A + B) = -1 := by
    rw [hAB, cos_smul_of_sq_eq_one hPsq, Real.cos_pi, neg_one_smul]
  have hsinAB : Matrix.sin (A + B) = 0 := by
    rw [hAB, sin_smul_of_sq_eq_one hPsq, Real.sin_pi, zero_smul]
  refine ⟨fun hcomm ↦ ?_, fun hcos ↦ ?_, fun hsin ↦ ?_⟩
  · have h00 : (A * B) 0 0 = (B * A) 0 0 := congrArg (fun M ↦ M 0 0) hcomm.eq
    rw [show (A * B) 0 0 = Real.pi * Real.pi by simp [A, B],
      show (B * A) 0 0 = 0 by simp [A, B]] at h00
    exact mul_self_ne_zero.mpr Real.pi_ne_zero h00
  · rw [hcosAB, cos_eq_one_of_sq_eq_zero hAsq, cos_eq_one_of_sq_eq_zero hBsq,
      sin_eq_self_of_sq_eq_zero hAsq, sin_eq_self_of_sq_eq_zero hBsq, Matrix.mul_one] at hcos
    have h11 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (1 - A * B) 1 1 :=
      congrArg (fun M ↦ M 1 1) hcos
    rw [show (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 by simp,
      show (1 - A * B) 1 1 = 1 by simp [A, B]] at h11
    norm_num at h11
  · rw [hsinAB, sin_eq_self_of_sq_eq_zero hAsq, cos_eq_one_of_sq_eq_zero hBsq,
      cos_eq_one_of_sq_eq_zero hAsq, sin_eq_self_of_sq_eq_zero hBsq, Matrix.mul_one,
      Matrix.one_mul] at hsin
    have h01 : (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (A + B) 0 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsin
    rw [show (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 from rfl,
      show (A + B) 0 1 = Real.pi by simp [A, B]] at h01
    exact Real.pi_ne_zero h01.symm

/-- Existential `2 × 2` real sharpness witness for `Matrix.cos_add_of_commute` and
`Matrix.sin_add_of_commute`. -/
theorem exists_not_commute_cos_add_ne_and_sin_add_ne_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ Commute A B ∧
        Matrix.cos (A + B) ≠ Matrix.cos A * Matrix.cos B - Matrix.sin A * Matrix.sin B ∧
        Matrix.sin (A + B) ≠ Matrix.sin A * Matrix.cos B + Matrix.cos A * Matrix.sin B :=
  ⟨Matrix.of ![![0, Real.pi], ![0, 0]], Matrix.of ![![0, 0], ![Real.pi, 0]],
    not_commute_and_cos_add_ne_and_sin_add_ne_fin_two⟩

end NonCommWitness

end Matrix

end
