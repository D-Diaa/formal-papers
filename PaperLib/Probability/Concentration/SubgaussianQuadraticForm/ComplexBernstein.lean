module

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Complex Bernstein Inequality for Hermitian Quadratic-Linear Forms

This module formalizes the Bechar (2009) / Wang–So (2014) Bernstein-type sub-gamma concentration
inequality for Hermitian quadratic-plus-linear forms of a circularly symmetric complex standard
Gaussian random vector $v \sim \mathcal{CN}(0, I)$, under the standard Lean axioms:

1. **Hermitian quadratic-linear forms**:
   `PaperLib.ProbabilityTheory.complexHermQuadLinear` defining
   $v \mapsto \mathrm{Re}(v^H A v) + 2\,\mathrm{Re}(v^H q) + c$, with definitional, linearity,
   unitary congruence, and continuity/measurability APIs.
2. **BTI Frobenius-vector norm**:
   `PaperLib.ProbabilityTheory.btiFrobeniusVecNorm` defining $\sqrt{2 \|q\|_2^2 + \|A\|_F^2}$ as
   a single Euclidean $\ell_2$ norm on $\iota \oplus (\iota \times \iota)$, together with trace and
   scoped `Matrix.Norms.Frobenius` bridges.
3. **Sub-gamma MGF bound and tail probabilities**:
   `PaperLib.ProbabilityTheory.hasSubGammaMGF_complexHermQuadLinear`,
   `PaperLib.ProbabilityTheory.measureReal_complexHermQuadLinear_ge_of_bti`,
   `PaperLib.ProbabilityTheory.HasLaw.measureReal_complexHermQuadLinear_ge_of_bti`, and
   Frobenius-free trace-form corollaries.
4. **Non-vacuity and sharpness witnesses**:
   `PaperLib.ProbabilityTheory.exists_bti_complexHermQuadLinear_witness_fin_two` and
   `PaperLib.ProbabilityTheory.exists_bti_eigenvalue_lower_bound_sharpness_fin_two`.

## Main declarations

- `PaperLib.ProbabilityTheory.complexHermQuadLinear`,
  `PaperLib.ProbabilityTheory.btiFrobeniusVecNorm`.
- `PaperLib.ProbabilityTheory.hasSubGammaMGF_complexHermQuadLinear`.
- `PaperLib.ProbabilityTheory.measureReal_complexHermQuadLinear_ge_of_bti`,
  `PaperLib.ProbabilityTheory.HasLaw.measureReal_complexHermQuadLinear_ge_of_bti`,
  `PaperLib.ProbabilityTheory.measureReal_complexHermQuadLinear_ge_of_trace_le`.
- `PaperLib.ProbabilityTheory.exists_bti_complexHermQuadLinear_witness_fin_two`,
  `PaperLib.ProbabilityTheory.exists_bti_eigenvalue_lower_bound_sharpness_fin_two`.
-/

public section

open MeasureTheory _root_.ProbabilityTheory _root_.Real Set
open scoped BigOperators ENNReal NNReal _root_.Matrix ComplexOrder

namespace PaperLib.ProbabilityTheory

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-! ### 1. Complex Hermitian quadratic-linear forms -/

section ComplexHermQuadLinear

/-- Real-valued complex quadratic-plus-linear form
$v \mapsto \mathrm{Re}(v^H A v) + 2\,\mathrm{Re}(v^H q) + c$. -/
noncomputable def complexHermQuadLinear {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (q : ι → ℂ) (c : ℝ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re + c

/-- Definitional unfolding of `complexHermQuadLinear`. -/
theorem complexHermQuadLinear_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (c : ℝ) :
    complexHermQuadLinear A q c =
      fun v ↦ (star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re + c := by rfl

@[simp]
theorem complexHermQuadLinear_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (c : ℝ) (v : ι → ℂ) :
    complexHermQuadLinear A q c v = (star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re + c := by rfl

/-- Evaluation of `complexHermQuadLinear` with zero parameters vanishes everywhere. -/
theorem complexHermQuadLinear_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    complexHermQuadLinear (0 : Matrix ι ι ℂ) 0 0 v = 0 := by
  simp

/-- Evaluation of `complexHermQuadLinear` at the zero vector equals the constant offset `c`. -/
theorem complexHermQuadLinear_zero_vec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (c : ℝ) :
    complexHermQuadLinear A q c 0 = c := by
  simp

/-- Additivity of `complexHermQuadLinear` in `(A, q, c)`. -/
theorem complexHermQuadLinear_add {ι : Type*} [Fintype ι] (A₁ A₂ : Matrix ι ι ℂ)
    (q₁ q₂ : ι → ℂ) (c₁ c₂ : ℝ) (v : ι → ℂ) :
    complexHermQuadLinear (A₁ + A₂) (q₁ + q₂) (c₁ + c₂) v =
      complexHermQuadLinear A₁ q₁ c₁ v + complexHermQuadLinear A₂ q₂ c₂ v := by
  simp only [complexHermQuadLinear_apply, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  ring

/-- Negation of `(A, q, c)` negates `complexHermQuadLinear`. -/
theorem complexHermQuadLinear_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (c : ℝ) (v : ι → ℂ) :
    complexHermQuadLinear (-A) (-q) (-c) v = -complexHermQuadLinear A q c v := by
  simp only [complexHermQuadLinear_apply, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
  ring

/-- Subtraction of `complexHermQuadLinear` in `(A, q, c)`. -/
theorem complexHermQuadLinear_sub {ι : Type*} [Fintype ι] (A₁ A₂ : Matrix ι ι ℂ)
    (q₁ q₂ : ι → ℂ) (c₁ c₂ : ℝ) (v : ι → ℂ) :
    complexHermQuadLinear (A₁ - A₂) (q₁ - q₂) (c₁ - c₂) v =
      complexHermQuadLinear A₁ q₁ c₁ v - complexHermQuadLinear A₂ q₂ c₂ v := by
  simp only [complexHermQuadLinear_apply, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  ring

/-- Real scalar multiplication of `(A, q, c)` scales `complexHermQuadLinear`. -/
theorem complexHermQuadLinear_smul {ι : Type*} [Fintype ι] (r : ℝ) (A : Matrix ι ι ℂ)
    (q : ι → ℂ) (c : ℝ) (v : ι → ℂ) :
    complexHermQuadLinear (r • A) (r • q) (r * c) v = r * complexHermQuadLinear A q c v := by
  simp only [complexHermQuadLinear_apply, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  ring

/-- Negating the input vector `v` negates the linear term `q`. -/
theorem complexHermQuadLinear_neg_vec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (c : ℝ) (v : ι → ℂ) :
    complexHermQuadLinear A q c (-v) = complexHermQuadLinear A (-q) c v := by
  simp only [complexHermQuadLinear_apply, Matrix.mulVec_neg, star_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, Complex.neg_re]

/-- Congruence of `complexHermQuadLinear` under linear change of variables `v = U *ᵥ w`. -/
theorem complexHermQuadLinear_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (q : ι → ℂ) (c : ℝ) (U : Matrix ι κ ℂ) (w : κ → ℂ) :
    complexHermQuadLinear A q c (U *ᵥ w) =
      complexHermQuadLinear (Uᴴ * A * U) (Uᴴ *ᵥ q) c w := by
  simp only [complexHermQuadLinear_apply, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Diagonal evaluation of `complexHermQuadLinear` for a real diagonal matrix. -/
theorem complexHermQuadLinear_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (q : ι → ℂ) (c : ℝ) (w : ι → ℂ) :
    complexHermQuadLinear (Matrix.diagonal (Complex.ofReal ∘ μ)) q c w =
      ∑ i, μ i * ‖w i‖ ^ 2 + 2 * (star w ⬝ᵥ q).re + c := by
  simp only [complexHermQuadLinear_apply, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal,
    Function.comp_apply]
  congr 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : star (w i) * ((μ i : ℂ) * w i) = (μ i : ℂ) * (star (w i) * w i) := by ring
  rw [hmul, Complex.re_ofReal_mul, re_star_mul_self]

/-- Spectral diagonalization of `complexHermQuadLinear` for a complex Hermitian matrix `A`. -/
theorem complexHermQuadLinear_isHermitian_eigenvectorUnitary {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) (c : ℝ) (w : ι → ℂ) :
    complexHermQuadLinear A q c ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ w) =
      ∑ i, hA.eigenvalues i * ‖w i‖ ^ 2 +
        2 * (star w ⬝ᵥ ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ q)).re + c := by
  rw [complexHermQuadLinear_mulVec]
  have hdiag :
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * A * (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
        Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
    have hspec := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [Matrix.star_eq_conjTranspose] using hspec
  rw [hdiag, complexHermQuadLinear_diagonal]

/-- Continuity of `complexHermQuadLinear A q c`. -/
theorem continuous_complexHermQuadLinear {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (q : ι → ℂ) (c : ℝ) :
    Continuous (complexHermQuadLinear A q c) := by
  rw [complexHermQuadLinear_def]
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- Measurability of `complexHermQuadLinear A q c`. -/
theorem measurable_complexHermQuadLinear {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (q : ι → ℂ) (c : ℝ) :
    Measurable (complexHermQuadLinear A q c) :=
  (continuous_complexHermQuadLinear A q c).measurable

end ComplexHermQuadLinear

/-! ### 2. BTI Frobenius-vector norm -/

section BTIFrobeniusVecNorm

/-- The Bechar–Toh–Ip norm $\sqrt{2 \|q\|_2^2 + \|A\|_F^2}$ realized as the $\ell_2$ norm of
the concatenated complex vector $(\sqrt{2}\, q,\, \mathrm{vec}(A))$. -/
noncomputable def btiFrobeniusVecNorm {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (A : Matrix ι ι ℂ) : ℝ :=
  ‖WithLp.toLp 2 (Sum.elim ((Real.sqrt 2 : ℂ) • q) (fun p : ι × ι ↦ A p.1 p.2))‖

/-- Definitional unfolding of `btiFrobeniusVecNorm`. -/
theorem btiFrobeniusVecNorm_def {ι : Type*} [Fintype ι] (q : ι → ℂ) (A : Matrix ι ι ℂ) :
    btiFrobeniusVecNorm q A =
      ‖WithLp.toLp 2 (Sum.elim ((Real.sqrt 2 : ℂ) • q) (fun p : ι × ι ↦ A p.1 p.2))‖ := by
  rfl

/-- Nonnegativity of `btiFrobeniusVecNorm`. -/
theorem btiFrobeniusVecNorm_nonneg {ι : Type*} [Fintype ι] (q : ι → ℂ) (A : Matrix ι ι ℂ) :
    0 ≤ btiFrobeniusVecNorm q A :=
  norm_nonneg _

/-- `btiFrobeniusVecNorm` vanishes at `(0, 0)`. -/
@[simp]
theorem btiFrobeniusVecNorm_zero {ι : Type*} [Fintype ι] :
    btiFrobeniusVecNorm (0 : ι → ℂ) (0 : Matrix ι ι ℂ) = 0 := by
  rw [btiFrobeniusVecNorm_def, norm_eq_zero]
  ext k
  cases k <;> simp

private lemma norm_toLp_complex_sq {κ : Type*} [Fintype κ] (x : κ → ℂ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ k : κ, ‖x k‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : κ ↦ ℂ) (WithLp.toLp 2 x)

private lemma re_dotProduct_star_self {ι : Type*} [Fintype ι] (q : ι → ℂ) :
    (star q ⬝ᵥ q).re = ∑ i : ι, ‖q i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_star_mul_self (q i)

private lemma re_trace_conjTranspose_mul_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    RCLike.re (Aᴴ * A).trace = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  rw [RCLike.re_eq_complex_re, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ re_star_mul_self (A i j)

open scoped Matrix.Norms.Frobenius in
private lemma re_trace_conjTranspose_mul_eq_frobenius_sq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    RCLike.re (Aᴴ * A).trace = ‖A‖ ^ 2 := by
  rw [re_trace_conjTranspose_mul_self, Matrix.frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (Complex.normSq_eq_norm_sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
private lemma re_trace_conjTranspose_mul_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    RCLike.re ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace = RCLike.re (Aᴴ * A).trace := by
  rw [re_trace_conjTranspose_mul_eq_frobenius_sq, re_trace_conjTranspose_mul_eq_frobenius_sq,
    Matrix.frobenius_norm_sq_conj_unitary U A hU]

/-- Squared `btiFrobeniusVecNorm` in terms of Hermitian inner product and trace `Re tr(Aᴴ A)`. -/
theorem btiFrobeniusVecNorm_sq {ι : Type*} [Fintype ι] (q : ι → ℂ) (A : Matrix ι ι ℂ) :
    btiFrobeniusVecNorm q A ^ 2 = 2 * (star q ⬝ᵥ q).re + RCLike.re (Aᴴ * A).trace := by
  rw [btiFrobeniusVecNorm_def, norm_toLp_complex_sq, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt zero_le_two, ← Finset.mul_sum, re_dotProduct_star_self,
    re_trace_conjTranspose_mul_self]

/-- Squared `btiFrobeniusVecNorm` in terms of `‖WithLp.toLp 2 q‖ ^ 2` and `Re tr(Aᴴ A)`. -/
theorem btiFrobeniusVecNorm_sq_eq_norm_sq {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (A : Matrix ι ι ℂ) :
    btiFrobeniusVecNorm q A ^ 2 = 2 * ‖WithLp.toLp 2 q‖ ^ 2 + RCLike.re (Aᴴ * A).trace := by
  rw [btiFrobeniusVecNorm_sq, norm_toLp_complex_sq, re_dotProduct_star_self]

open scoped Matrix.Norms.Frobenius in
/-- Squared `btiFrobeniusVecNorm` in terms of `‖WithLp.toLp 2 q‖ ^ 2` and the scoped
Frobenius matrix norm `‖A‖ ^ 2`. -/
theorem btiFrobeniusVecNorm_sq_eq_frobenius {ι : Type*} [Fintype ι] (q : ι → ℂ)
    (A : Matrix ι ι ℂ) :
    btiFrobeniusVecNorm q A ^ 2 = 2 * ‖WithLp.toLp 2 q‖ ^ 2 + ‖A‖ ^ 2 := by
  rw [btiFrobeniusVecNorm_sq_eq_norm_sq, re_trace_conjTranspose_mul_eq_frobenius_sq]

/-- Equivalence characterizing `btiFrobeniusVecNorm q A ≤ a` for `0 ≤ a`. -/
theorem btiFrobeniusVecNorm_le_iff {ι : Type*} [Fintype ι] (q : ι → ℂ) (A : Matrix ι ι ℂ)
    {a : ℝ} (ha : 0 ≤ a) :
    btiFrobeniusVecNorm q A ≤ a ↔
      2 * ‖WithLp.toLp 2 q‖ ^ 2 + RCLike.re (Aᴴ * A).trace ≤ a ^ 2 := by
  rw [← btiFrobeniusVecNorm_sq_eq_norm_sq]
  exact ⟨fun h ↦ sq_le_sq' (by linarith [btiFrobeniusVecNorm_nonneg q A]) h,
    fun h ↦ (abs_le_of_sq_le_sq' h ha).2⟩

/-- Unitary invariance of `btiFrobeniusVecNorm`. -/
theorem btiFrobeniusVecNorm_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℂ)
    (A : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    btiFrobeniusVecNorm ((U : Matrix ι ι ℂ)ᴴ *ᵥ q)
        ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) =
      btiFrobeniusVecNorm q A := by
  have hsq :
      btiFrobeniusVecNorm ((U : Matrix ι ι ℂ)ᴴ *ᵥ q)
          ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) ^ 2 =
        btiFrobeniusVecNorm q A ^ 2 := by
    have hq :
        (star ((U : Matrix ι ι ℂ)ᴴ *ᵥ q) ⬝ᵥ ((U : Matrix ι ι ℂ)ᴴ *ᵥ q)) = star q ⬝ᵥ q := by
      have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    have hA :
        RCLike.re ((((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ))ᴴ *
            ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ))).trace) =
          RCLike.re (Aᴴ * A).trace :=
      re_trace_conjTranspose_mul_conj_unitary (U : Matrix ι ι ℂ) A U.2
    rw [btiFrobeniusVecNorm_sq, btiFrobeniusVecNorm_sq, hq, hA]
  exact le_antisymm
    ((btiFrobeniusVecNorm_le_iff _ _ (btiFrobeniusVecNorm_nonneg q A)).mpr
      (by rw [← btiFrobeniusVecNorm_sq_eq_norm_sq, hsq]))
    ((btiFrobeniusVecNorm_le_iff _ _ (btiFrobeniusVecNorm_nonneg _ _)).mpr
      (by rw [← btiFrobeniusVecNorm_sq_eq_norm_sq, hsq]))

end BTIFrobeniusVecNorm

/-! ### 3. Sub-gamma MGF bound for complex Hermitian quadratic-linear forms -/

section SubGammaMGF

private lemma neg_half_log_one_add_add_half_le {x w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hxw : -w ≤ x) :
    -(1 / 2 : ℝ) * Real.log (1 + x) + x / 2 ≤ x ^ 2 / (4 * (1 - w)) := by
  rcases le_total 0 x with hx0 | hx0
  · let g : ℝ → ℝ := fun r ↦ r ^ 2 / 2 + Real.log (1 + r) - r
    have hg_der : ∀ r ∈ Icc 0 x, HasDerivAt g (r ^ 2 / (1 + r)) r := fun r hr ↦ by
      have h1r : 0 < 1 + r := by linarith [hr.1]
      exact ((((hasDerivAt_id' r).pow 2).div_const 2).add
        (((hasDerivAt_id' r).const_add 1).log h1r.ne')).sub (hasDerivAt_id' r)
        |>.congr_deriv (by field_simp [h1r.ne']; ring)
    have hmono : MonotoneOn g (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun r hr ↦ (hg_der r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hg_der r (interior_subset hr)).hasDerivWithinAt)
        (fun r hr ↦ div_nonneg (sq_nonneg r) (by linarith [(interior_subset hr).1]))
    have h0x : 0 ≤ g x := by
      have h0 : g 0 = 0 := by simp [g]
      simpa [h0] using hmono (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
    have hbound4 : -(1 / 2 : ℝ) * Real.log (1 + x) + x / 2 ≤ x ^ 2 / 4 := by
      dsimp only [g] at h0x
      linarith
    exact hbound4.trans (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith))
  · let u : ℝ := -x
    have hu0 : 0 ≤ u := neg_nonneg.mpr hx0
    have huw : u ≤ w := by dsimp [u]; linarith
    have hu1 : u < 1 := huw.trans_lt hw1
    have hlog : -(1 / 2 : ℝ) * Real.log (1 + x) ≤ (-x) / 2 + (-x) ^ 2 / (4 * (1 + x)) := by
      simpa only [u, sub_neg_eq_add] using PaperLib.Real.neg_half_log_one_sub_le hu0 hu1
    have hsub : -(1 / 2 : ℝ) * Real.log (1 + x) + x / 2 ≤ x ^ 2 / (4 * (1 + x)) := by
      linarith [show (-x) ^ 2 / (4 * (1 + x)) = x ^ 2 / (4 * (1 + x)) by ring]
    exact hsub.trans (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith))

private lemma properComplexGaussianMeasure_zero_one_eq_map_pi {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        (fun y : ι ⊕ ι → ℝ ↦
          (TauCeti.complexToRealEuclidean ι).symm ((Real.sqrt 2)⁻¹ • WithLp.toLp 2 y)) := by
  have hcov :
      TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
        ((Real.sqrt 2)⁻¹ ^ 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one,
      inv_pow, Real.sq_sqrt zero_le_two]
  have hsmul :
      multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) =
        (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
          (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ (Real.sqrt 2)⁻¹ • z) := by
    rw [hcov, ← multivariateGaussian_zero_one]
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) Matrix.PosSemidef.one 0 (Real.sqrt 2)⁻¹
    simpa only [smul_zero, zero_add] using h.symm
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero, hsmul,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma eigenvalues_add_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {b : ℝ}
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) (i : ι) :
    0 ≤ b + hA.eigenvalues i := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hconj : (Uᴴ * (b • (1 : Matrix ι ι ℂ) + A) * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hbA.mul_mul_conjTranspose_same Uᴴ
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hdiagA : Uᴴ * A * U = Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
    have hspec := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [U, Matrix.star_eq_conjTranspose] using hspec
  have hdiag :
      Uᴴ * (b • (1 : Matrix ι ι ℂ) + A) * U =
        Matrix.diagonal (fun j ↦ ((b + hA.eigenvalues j : ℝ) : ℂ)) := by
    calc Uᴴ * (b • (1 : Matrix ι ι ℂ) + A) * U
        = Uᴴ * (b • (1 : Matrix ι ι ℂ)) * U + Uᴴ * A * U := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = b • (Uᴴ * U) + Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hdiagA]
      _ = b • (1 : Matrix ι ι ℂ) + Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
            rw [hUU]
      _ = Matrix.diagonal (fun j ↦ ((b + hA.eigenvalues j : ℝ) : ℂ)) := by
            ext j k
            by_cases hjk : j = k
            · subst hjk
              simp [Complex.real_smul]
            · simp [hjk]
  rw [hdiag, Matrix.posSemidef_diagonal_iff] at hconj
  exact (Complex.nonneg_iff.mp (hconj i)).1

/-- **Sub-gamma MGF bound for Hermitian quadratic-linear forms**: for $v \sim \mathcal{CN}(0, I)$,
Hermitian $A$, $q \in \mathbb{C}^\iota$, and $b \ge 0$ with $b I + A \succeq 0$, the centered form
$v \mapsto \mathrm{Re}(\mathrm{tr}(A)) - (\mathrm{Re}(v^H A v) + 2\,\mathrm{Re}(v^H q))$ has a
right-tail sub-gamma MGF with variance factor $2\|q\|_2^2 + \|A\|_F^2$ and scale $b$. -/
theorem hasSubGammaMGF_complexHermQuadLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) {b : ℝ} (hb0 : 0 ≤ b)
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) :
    HasSubGammaMGF
      (fun v : ι → ℂ ↦ A.trace.re - ((star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re))
      (Real.toNNReal (btiFrobeniusVecNorm q A ^ 2)) (Real.toNNReal b)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1) := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let μ : ι → ℝ := hA.eigenvalues
  let q' : ι → ℂ := Uᴴ *ᵥ q
  let μpi : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  let T : (ι ⊕ ι → ℝ) → (ι → ℂ) := fun y ↦
    (TauCeti.complexToRealEuclidean ι).symm ((Real.sqrt 2)⁻¹ • WithLp.toLp 2 y)
  let S : (ι ⊕ ι → ℝ) → (ι → ℂ) := fun y ↦ U *ᵥ T y
  have hS_meas : Measurable S := by fun_prop
  have hmapU :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun w ↦ U *ᵥ w) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
    have hUU : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    simpa [Matrix.mulVec_zero, add_zero, hUU] using
      TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : ι → ℂ)
        Matrix.PosSemidef.one U 0
  have hlaw :
      TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 = μpi.map S := by
    calc TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1
        = (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1).map
            (fun w ↦ U *ᵥ w) := hmapU.symm
      _ = (μpi.map T).map (fun w ↦ U *ᵥ w) := by
            rw [properComplexGaussianMeasure_zero_one_eq_map_pi]
      _ = μpi.map S := Measure.map_map (by fun_prop) (by fun_prop)
  have htr : A.trace.re = ∑ i, μ i := by
    have ht := hA.trace_eq_sum_eigenvalues
    simpa [μ] using congrArg Complex.re ht
  have hq'_norm : (star q' ⬝ᵥ q').re = (star q ⬝ᵥ q).re := by
    have hUU : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    dsimp [q']
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
  have hA_tr : RCLike.re (Aᴴ * A).trace = ∑ i, μ i ^ 2 := by
    have hspec : Uᴴ * A * U = Matrix.diagonal (Complex.ofReal ∘ μ) := by
      have hs := hA.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, μ, Matrix.star_eq_conjTranspose] using hs
    have hF :
        RCLike.re (Aᴴ * A).trace =
          RCLike.re ((Matrix.diagonal (Complex.ofReal ∘ μ))ᴴ *
            Matrix.diagonal (Complex.ofReal ∘ μ)).trace := by
      rw [← hspec]
      exact (re_trace_conjTranspose_mul_conj_unitary U A hA.eigenvectorUnitary.2).symm
    rw [hF, re_trace_conjTranspose_mul_self]
    simp only [Matrix.diagonal_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm]) (by simp)]
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hX_eq : ∀ y : ι ⊕ ι → ℝ,
      A.trace.re - ((star (S y) ⬝ᵥ A *ᵥ (S y)).re + 2 * (star (S y) ⬝ᵥ q).re) =
        (∑ i, μ i) - (∑ i, μ i * ((2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2) +
          ∑ i, (Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
            Real.sqrt 2 * (q' i).im * y (Sum.inr i))) := fun y ↦ by
    have hcomp :
        (star (U *ᵥ T y) ⬝ᵥ A *ᵥ (U *ᵥ T y)).re + 2 * (star (U *ᵥ T y) ⬝ᵥ q).re =
          ∑ i, μ i * ‖T y i‖ ^ 2 + 2 * (star (T y) ⬝ᵥ q').re := by
      simpa only [complexHermQuadLinear_apply, add_zero] using
        complexHermQuadLinear_isHermitian_eigenvectorUnitary hA q 0 (T y)
    have hre : ∀ i : ι, (T y i).re = (Real.sqrt 2)⁻¹ * y (Sum.inl i) := fun i ↦ by
      dsimp only [T]
      rw [TauCeti.complexToRealEuclidean_symm_apply_re]
      simp only [PiLp.smul_apply, smul_eq_mul]
    have him : ∀ i : ι, (T y i).im = (Real.sqrt 2)⁻¹ * y (Sum.inr i) := fun i ↦ by
      dsimp only [T]
      rw [TauCeti.complexToRealEuclidean_symm_apply_im]
      simp only [PiLp.smul_apply, smul_eq_mul]
    have hnorm_Ty : ∀ i : ι,
        ‖T y i‖ ^ 2 = (2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2 := fun i ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre i, him i]
      have hinv : (Real.sqrt 2)⁻¹ ^ 2 = (2⁻¹ : ℝ) := by
        rw [inv_pow, Real.sq_sqrt zero_le_two]
      calc ((Real.sqrt 2)⁻¹ * y (Sum.inl i)) * ((Real.sqrt 2)⁻¹ * y (Sum.inl i)) +
            ((Real.sqrt 2)⁻¹ * y (Sum.inr i)) * ((Real.sqrt 2)⁻¹ * y (Sum.inr i))
          = (Real.sqrt 2)⁻¹ ^ 2 * y (Sum.inl i) ^ 2 +
              (Real.sqrt 2)⁻¹ ^ 2 * y (Sum.inr i) ^ 2 := by ring
        _ = (2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2 := by rw [hinv]
    have hlin_Ty :
        2 * (star (T y) ⬝ᵥ q').re =
          ∑ i, (Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
            Real.sqrt 2 * (q' i).im * y (Sum.inr i)) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul_re : (star (T y i) * q' i).re =
          (T y i).re * (q' i).re + (T y i).im * (q' i).im := by
        rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have h2inv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hs]
        rw [Real.sq_sqrt zero_le_two]
      rw [hmul_re, hre i, him i]
      calc 2 * ((Real.sqrt 2)⁻¹ * y (Sum.inl i) * (q' i).re +
            (Real.sqrt 2)⁻¹ * y (Sum.inr i) * (q' i).im)
          = (2 * (Real.sqrt 2)⁻¹) * (q' i).re * y (Sum.inl i) +
              (2 * (Real.sqrt 2)⁻¹) * (q' i).im * y (Sum.inr i) := by ring
        _ = Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
              Real.sqrt 2 * (q' i).im * y (Sum.inr i) := by rw [h2inv]
    dsimp only [S]
    rw [htr, hcomp, hlin_Ty]
    simp_rw [hnorm_Ty]
  have hb_coe : ((Real.toNNReal b : ℝ)) = b := Real.coe_toNNReal b hb0
  have hv_coe : ((Real.toNNReal (btiFrobeniusVecNorm q A ^ 2) : ℝ)) = btiFrobeniusVecNorm q A ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hindep : iIndepFun (fun (k : ι ⊕ ι) (y : ι ⊕ ι → ℝ) ↦ y k) μpi :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hz : ∀ k : ι ⊕ ι, HasLaw (fun y : ι ⊕ ι → ℝ ↦ y k) (gaussianReal 0 1) μpi := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  let α : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ -μ i / 2) (fun i ↦ -μ i / 2)
  have hμ_bound : ∀ i : ι, -μ i ≤ b := fun i ↦ by
    have hpos := eigenvalues_add_nonneg_of_posSemidef hA hbA i
    dsimp [μ]
    linarith
  have hX_sg :
      HasSubGammaMGF
        (fun y : ι ⊕ ι → ℝ ↦
          A.trace.re - ((star (S y) ⬝ᵥ A *ᵥ (S y)).re + 2 * (star (S y) ⬝ᵥ q).re))
        (Real.toNNReal (btiFrobeniusVecNorm q A ^ 2)) (Real.toNNReal b) μpi := by
    rw [hasSubGammaMGF_iff]
    refine ⟨fun t ht0 hbt ↦ ?_, fun t ht0 hbt ↦ ?_⟩
    · rw [hb_coe] at hbt
      let β : ι ⊕ ι → ℝ := Sum.elim
        (fun i ↦ -(t * Real.sqrt 2 * (q' i).re))
        (fun i ↦ -(t * Real.sqrt 2 * (q' i).im))
      have hlam : ∀ k : ι ⊕ ι, 2 * α k * t < 1 := fun k ↦ by
        cases k with
        | inl i =>
          have hk : 2 * α (Sum.inl i) * t = (-μ i) * t := by dsimp [α]; ring
          rw [hk]
          exact (mul_le_mul_of_nonneg_right (hμ_bound i) ht0).trans_lt hbt
        | inr i =>
          have hk : 2 * α (Sum.inr i) * t = (-μ i) * t := by dsimp [α]; ring
          rw [hk]
          exact (mul_le_mul_of_nonneg_right (hμ_bound i) ht0).trans_lt hbt
      let Y : ι ⊕ ι → (ι ⊕ ι → ℝ) → ℝ := fun k y ↦ t * α k * y k ^ 2 + β k * y k
      have hindY : iIndepFun Y μpi :=
        hindep.comp (fun k x ↦ t * α k * x ^ 2 + β k * x) (fun _ ↦ by fun_prop)
      have hY_int : ∀ k ∈ (Finset.univ : Finset (ι ⊕ ι)),
          Integrable (fun y ↦ Real.exp (1 * Y k y)) μpi := fun k _ ↦ by
        simp only [one_mul, Y]
        have hi := integrable_exp_quad_add_linear_gaussianReal (α := α k) (β := β k) (lam := t)
          (hlam k)
        have hcont : Continuous fun x : ℝ ↦ Real.exp (t * α k * x ^ 2 + β k * x) :=
          Real.continuous_exp.comp
            ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
        rw [← (hz k).map_eq] at hi
        exact (integrable_map_measure hcont.aestronglyMeasurable (hz k).aemeasurable).mp hi
      have hint_sum : Integrable (fun y ↦ Real.exp (1 * ∑ k, Y k y)) μpi := by
        have h := hindY.integrable_exp_mul_sum (t := 1) (fun k ↦ by fun_prop) hY_int
        simpa only [Finset.sum_apply] using h
      have heq_fn :
          (fun y ↦ Real.exp (t * (A.trace.re - ((star (S y) ⬝ᵥ A *ᵥ (S y)).re +
              2 * (star (S y) ⬝ᵥ q).re)))) =
            fun y ↦ Real.exp (t * ∑ i, μ i) * Real.exp (1 * ∑ k, Y k y) := by
        ext y
        rw [← Real.exp_add]
        congr 1
        rw [hX_eq y, one_mul]
        have hlhs :
            t * (∑ i, μ i - (∑ i, μ i * ((2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 +
                (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2) +
              ∑ i, (Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
                Real.sqrt 2 * (q' i).im * y (Sum.inr i)))) =
              t * ∑ i, μ i +
                ∑ i, -(t * (μ i * ((2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 +
                    (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2) +
                  (Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
                    Real.sqrt 2 * (q' i).im * y (Sum.inr i)))) := by
          rw [mul_sub, mul_add, sub_eq_add_neg]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hlhs]
        congr 1
        simp only [Y, α, β, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq_fn]
      exact hint_sum.const_mul _
    · rw [hb_coe] at hbt
      rw [hb_coe, hv_coe]
      let β : ι ⊕ ι → ℝ := Sum.elim
        (fun i ↦ -(t * Real.sqrt 2 * (q' i).re))
        (fun i ↦ -(t * Real.sqrt 2 * (q' i).im))
      have hlam : ∀ k : ι ⊕ ι, 2 * α k * t < 1 := fun k ↦ by
        cases k with
        | inl i =>
          have hk : 2 * α (Sum.inl i) * t = (-μ i) * t := by dsimp [α]; ring
          rw [hk]
          exact (mul_le_mul_of_nonneg_right (hμ_bound i) ht0).trans_lt hbt
        | inr i =>
          have hk : 2 * α (Sum.inr i) * t = (-μ i) * t := by dsimp [α]; ring
          rw [hk]
          exact (mul_le_mul_of_nonneg_right (hμ_bound i) ht0).trans_lt hbt
      let Y : ι ⊕ ι → (ι ⊕ ι → ℝ) → ℝ := fun k y ↦ t * α k * y k ^ 2 + β k * y k
      have hindY : iIndepFun Y μpi :=
        hindep.comp (fun k x ↦ t * α k * x ^ 2 + β k * x) (fun _ ↦ by fun_prop)
      have hY_int : ∀ k ∈ (Finset.univ : Finset (ι ⊕ ι)),
          Integrable (fun y ↦ Real.exp (1 * Y k y)) μpi := fun k _ ↦ by
        simp only [one_mul, Y]
        have hi := integrable_exp_quad_add_linear_gaussianReal (α := α k) (β := β k) (lam := t)
          (hlam k)
        have hcont : Continuous fun x : ℝ ↦ Real.exp (t * α k * x ^ 2 + β k * x) :=
          Real.continuous_exp.comp
            ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
        rw [← (hz k).map_eq] at hi
        exact (integrable_map_measure hcont.aestronglyMeasurable (hz k).aemeasurable).mp hi
      have hint_sum : Integrable (fun y ↦ Real.exp (1 * ∑ k, Y k y)) μpi := by
        have h := hindY.integrable_exp_mul_sum (t := 1) (fun k ↦ by fun_prop) hY_int
        simpa only [Finset.sum_apply] using h
      have hint_lin : Integrable (fun y ↦ Real.exp (1 * (t * ∑ k, α k * y k ^ 2 + ∑ k, β k * y k)))
          μpi := by
        refine hint_sum.congr (.of_forall fun y ↦ ?_)
        simp only [Y, Finset.mul_sum, ← Finset.sum_add_distrib, mul_assoc]
      have hmgf_pos : 0 < mgf (fun y ↦ t * ∑ k, α k * y k ^ 2 + ∑ k, β k * y k) μpi 1 :=
        mgf_pos hint_lin
      have hcgf := PaperLib.ProbabilityTheory.iIndepFun.cgf_sum_quad_add_linear_gaussianReal
        hindep hz (α := α) (β := β) (lam := t) hlam
      have hmgf_eq :
          mgf (fun y ↦ A.trace.re - ((star (S y) ⬝ᵥ A *ᵥ (S y)).re +
              2 * (star (S y) ⬝ᵥ q).re)) μpi t =
            Real.exp (t * ∑ i, μ i +
              cgf (fun y ↦ t * ∑ k, α k * y k ^ 2 + ∑ k, β k * y k) μpi 1) := by
        rw [mgf]
        have hfn :
            (fun y ↦ Real.exp (t * (A.trace.re - ((star (S y) ⬝ᵥ A *ᵥ (S y)).re +
                2 * (star (S y) ⬝ᵥ q).re)))) =
              fun y ↦ Real.exp (t * ∑ i, μ i) *
                Real.exp (1 * (t * ∑ k, α k * y k ^ 2 + ∑ k, β k * y k)) := by
          ext y
          rw [← Real.exp_add]
          congr 1
          rw [hX_eq y, one_mul]
          have hlhs :
              t * (∑ i, μ i - (∑ i, μ i * ((2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 +
                  (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2) +
                ∑ i, (Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
                  Real.sqrt 2 * (q' i).im * y (Sum.inr i)))) =
                t * ∑ i, μ i +
                  ∑ i, -(t * (μ i * ((2⁻¹ : ℝ) * y (Sum.inl i) ^ 2 +
                      (2⁻¹ : ℝ) * y (Sum.inr i) ^ 2) +
                    (Real.sqrt 2 * (q' i).re * y (Sum.inl i) +
                      Real.sqrt 2 * (q' i).im * y (Sum.inr i)))) := by
            rw [mul_sub, mul_add, sub_eq_add_neg]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hlhs]
          congr 1
          simp only [α, β, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfn, integral_const_mul, Real.exp_add]
        congr 1
        rw [cgf, Real.exp_log hmgf_pos, mgf]
      rw [hmgf_eq, hcgf]
      refine Real.exp_le_exp.mpr ?_
      have h1bt : 0 < 1 - b * t := sub_pos.mpr hbt
      have hlin_bound :
          (1 / 2 : ℝ) * ∑ k : ι ⊕ ι, β k ^ 2 / (1 - 2 * α k * t) ≤
            2 * (star q ⬝ᵥ q).re * t ^ 2 / (2 * (1 - b * t)) := by
        rw [Fintype.sum_sum_type]
        have hsum_eq :
            (1 / 2 : ℝ) *
                ((∑ i : ι, β (Sum.inl i) ^ 2 / (1 - 2 * α (Sum.inl i) * t)) +
                  (∑ i : ι, β (Sum.inr i) ^ 2 / (1 - 2 * α (Sum.inr i) * t))) =
              ∑ i : ι, (t ^ 2 * ‖q' i‖ ^ 2) / (1 + μ i * t) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have ha_in : 1 - 2 * α (Sum.inl i) * t = 1 + μ i * t := by dsimp [α]; ring
          have ha_rn : 1 - 2 * α (Sum.inr i) * t = 1 + μ i * t := by dsimp [α]; ring
          have hqnorm : ‖q' i‖ ^ 2 = (q' i).re ^ 2 + (q' i).im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          rw [ha_in, ha_rn, hqnorm]
          dsimp [β]
          rw [← add_div]
          simp only [neg_sq, mul_pow, hsq2]
          ring
        rw [hsum_eq]
        calc ∑ i : ι, (t ^ 2 * ‖q' i‖ ^ 2) / (1 + μ i * t)
            ≤ ∑ i : ι, (t ^ 2 * ‖q' i‖ ^ 2) / (1 - b * t) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg t) (sq_nonneg _)) h1bt ?_
              nlinarith [hμ_bound i, ht0]
          _ = (∑ i : ι, ‖q' i‖ ^ 2) * t ^ 2 / (1 - b * t) := by
              rw [← Finset.sum_div, ← Finset.mul_sum]; ring
          _ = 2 * (star q ⬝ᵥ q).re * t ^ 2 / (2 * (1 - b * t)) := by
              rw [← hq'_norm, re_dotProduct_star_self]
              field_simp [h1bt.ne']
      have hquad_bound :
          t * ∑ i, μ i - (1 / 2 : ℝ) * ∑ k : ι ⊕ ι, Real.log (1 - 2 * α k * t) ≤
            RCLike.re (Aᴴ * A).trace * t ^ 2 / (2 * (1 - b * t)) := by
        rw [Fintype.sum_sum_type, hA_tr]
        have hlhs :
            t * ∑ i, μ i - (1 / 2 : ℝ) *
                ((∑ i : ι, Real.log (1 - 2 * α (Sum.inl i) * t)) +
                  (∑ i : ι, Real.log (1 - 2 * α (Sum.inr i) * t))) =
              ∑ i : ι, 2 * (-(1 / 2 : ℝ) * Real.log (1 + μ i * t) + (μ i * t) / 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have ha_in : 1 - 2 * α (Sum.inl i) * t = 1 + μ i * t := by dsimp [α]; ring
          have ha_rn : 1 - 2 * α (Sum.inr i) * t = 1 + μ i * t := by dsimp [α]; ring
          rw [ha_in, ha_rn]
          ring
        rw [hlhs]
        calc ∑ i : ι, 2 * (-(1 / 2 : ℝ) * Real.log (1 + μ i * t) + (μ i * t) / 2)
            ≤ ∑ i : ι, 2 * ((μ i * t) ^ 2 / (4 * (1 - b * t))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              exact neg_half_log_one_add_add_half_le (mul_nonneg hb0 ht0) hbt
                (by nlinarith [hμ_bound i, ht0])
          _ = (∑ i : ι, μ i ^ 2) * t ^ 2 / (2 * (1 - b * t)) := by
              rw [← Finset.mul_sum, ← Finset.sum_div]
              have hsq : ∑ i : ι, (μ i * t) ^ 2 = (∑ i : ι, μ i ^ 2) * t ^ 2 := by
                simp_rw [mul_pow, ← Finset.sum_mul]
              rw [hsq]
              field_simp [h1bt.ne']
              ring
      rw [btiFrobeniusVecNorm_sq, add_mul, add_div]
      linarith
  rw [hlaw, hasSubGammaMGF_iff]
  have hX_meas : ∀ t : ℝ, Continuous fun v : ι → ℂ ↦
      Real.exp (t * (A.trace.re - ((star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re))) := fun t ↦ by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  refine ⟨fun t ht0 hbt ↦ (integrable_map_measure (hX_meas t).aestronglyMeasurable
      hS_meas.aemeasurable).mpr (hX_sg.integrable_exp_mul ht0 hbt), fun t ht0 hbt ↦ ?_⟩
  rw [mgf_map hS_meas.aemeasurable (hX_meas t).aestronglyMeasurable]
  exact hX_sg.mgf_le ht0 hbt

/-- `HasLaw` variant of `hasSubGammaMGF_complexHermQuadLinear`. -/
theorem HasLaw.hasSubGammaMGF_complexHermQuadLinear {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {V : Ω → ι → ℂ}
    (hV : HasLaw V (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1) P)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) {b : ℝ} (hb0 : 0 ≤ b)
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) :
    HasSubGammaMGF
      (fun ω ↦ A.trace.re - ((star (V ω) ⬝ᵥ A *ᵥ V ω).re + 2 * (star (V ω) ⬝ᵥ q).re))
      (Real.toNNReal (btiFrobeniusVecNorm q A ^ 2)) (Real.toNNReal b) P := by
  have hmap :
      HasSubGammaMGF
        (fun v : ι → ℂ ↦ A.trace.re - ((star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re))
        (Real.toNNReal (btiFrobeniusVecNorm q A ^ 2)) (Real.toNNReal b) (P.map V) := by
    rw [hV.map_eq]
    exact PaperLib.ProbabilityTheory.hasSubGammaMGF_complexHermQuadLinear hA q hb0 hbA
  exact HasSubGammaMGF.of_map
    (X := fun v : ι → ℂ ↦ A.trace.re - ((star v ⬝ᵥ A *ᵥ v).re + 2 * (star v ⬝ᵥ q).re))
    hV.aemeasurable hmap

end SubGammaMGF

/-! ### 4. Complex Bernstein tail probability bounds -/

section ComplexBernsteinTail

/-- **Complex Bernstein Inequality (Bechar 2009 / Wang–So 2014)** for a random vector distributed as
`properComplexGaussianMeasure 0 1` (`HasLaw` form). -/
theorem HasLaw.measureReal_complexHermQuadLinear_ge_of_bti {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {V : Ω → ι → ℂ}
    (hV : HasLaw V (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1) P)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) (c : ℝ) {ρ a b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hb0 : 0 ≤ b)
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) (ha : btiFrobeniusVecNorm q A ≤ a)
    (hc : 0 ≤ A.trace.re - Real.sqrt (-2 * Real.log ρ) * a + Real.log ρ * b + c) :
    1 - ρ ≤ P.real {ω | 0 ≤ complexHermQuadLinear A q c (V ω)} := by
  have hsg := HasLaw.hasSubGammaMGF_complexHermQuadLinear hV hA q hb0 hbA
  have : IsFiniteMeasure P := hsg.isFiniteMeasure
  have hP1 : IsProbabilityMeasure P := hV.isProbabilityMeasure
  let s : ℝ := -Real.log ρ
  have hs : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hρ0.le hρ1)
  have htail := hsg.measureReal_gt_quantile_le hs
  have hv_coe : ((Real.toNNReal (btiFrobeniusVecNorm q A ^ 2) : ℝ)) =
      btiFrobeniusVecNorm q A ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hb_coe : ((Real.toNNReal b : ℝ)) = b := Real.coe_toNNReal b hb0
  have hsqrt_v :
      √(2 * ((Real.toNNReal (btiFrobeniusVecNorm q A ^ 2) : ℝ)) * s) =
        Real.sqrt (2 * s) * btiFrobeniusVecNorm q A := by
    rw [hv_coe, show 2 * btiFrobeniusVecNorm q A ^ 2 * s =
        (2 * s) * btiFrobeniusVecNorm q A ^ 2 by ring,
      Real.sqrt_mul (by positivity),
      Real.sqrt_sq (btiFrobeniusVecNorm_nonneg q A)]
  have hthresh :
      √(2 * ((Real.toNNReal (btiFrobeniusVecNorm q A ^ 2) : ℝ)) * s) +
          ((Real.toNNReal b : ℝ)) * s ≤ A.trace.re + c := by
    rw [hsqrt_v, hb_coe]
    have hmul : Real.sqrt (2 * s) * btiFrobeniusVecNorm q A ≤ Real.sqrt (2 * s) * a :=
      mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
    have h2s : 2 * s = -2 * Real.log ρ := by dsimp [s]; ring
    rw [h2s] at hmul ⊢
    linarith [show b * s = -(Real.log ρ * b) by dsimp [s]; ring]
  have hsub :
      {ω | complexHermQuadLinear A q c (V ω) < 0} ⊆
        {ω | √(2 * ((Real.toNNReal (btiFrobeniusVecNorm q A ^ 2) : ℝ)) * s) +
            ((Real.toNNReal b : ℝ)) * s <
          A.trace.re - ((star (V ω) ⬝ᵥ A *ᵥ V ω).re + 2 * (star (V ω) ⬝ᵥ q).re)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, complexHermQuadLinear_apply] at hω ⊢
    linarith
  have hlt_le : P.real {ω | complexHermQuadLinear A q c (V ω) < 0} ≤ ρ := by
    have hexp : Real.exp (-s) = ρ := by
      simp only [s, neg_neg, Real.exp_log hρ0]
    exact (measureReal_mono hsub).trans (htail.trans_eq hexp)
  have hS_meas : NullMeasurableSet {ω | complexHermQuadLinear A q c (V ω) < 0} P := by
    refine (measurableSet_lt
      ((measurable_complexHermQuadLinear A q c).comp hV.aemeasurable.measurable_mk)
      (measurable_const (a := (0 : ℝ)))).nullMeasurableSet.congr ?_
    filter_upwards [hV.aemeasurable.ae_eq_mk] with ω hω
    dsimp only [Function.comp_apply]
    rw [hω]
  have hcompl :
      {ω | 0 ≤ complexHermQuadLinear A q c (V ω)} =
        {ω | complexHermQuadLinear A q c (V ω) < 0}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, measureReal_compl₀ hS_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

/-- **Complex Bernstein Inequality (Bechar 2009 / Wang–So 2014)** under
`TauCeti.Probability.properComplexGaussianMeasure 0 1`. -/
theorem measureReal_complexHermQuadLinear_ge_of_bti {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) (c : ℝ) {ρ a b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hb0 : 0 ≤ b)
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) (ha : btiFrobeniusVecNorm q A ≤ a)
    (hc : 0 ≤ A.trace.re - Real.sqrt (-2 * Real.log ρ) * a + Real.log ρ * b + c) :
    1 - ρ ≤ (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1).real
      {v : ι → ℂ | 0 ≤ complexHermQuadLinear A q c v} :=
  HasLaw.measureReal_complexHermQuadLinear_ge_of_bti
    ⟨aemeasurable_id, Measure.map_id⟩ hA q c hρ0 hρ1 hb0 hbA ha hc

/-- Frobenius-free trace-form `HasLaw` variant of the complex Bernstein inequality. -/
theorem HasLaw.measureReal_complexHermQuadLinear_ge_of_trace_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {V : Ω → ι → ℂ}
    (hV : HasLaw V (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1) P)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) (c : ℝ) {ρ a b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hb0 : 0 ≤ b)
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) (ha0 : 0 ≤ a)
    (ha : 2 * ‖WithLp.toLp 2 q‖ ^ 2 + RCLike.re (Aᴴ * A).trace ≤ a ^ 2)
    (hc : 0 ≤ A.trace.re - Real.sqrt (-2 * Real.log ρ) * a + Real.log ρ * b + c) :
    1 - ρ ≤ P.real {ω | 0 ≤ complexHermQuadLinear A q c (V ω)} :=
  HasLaw.measureReal_complexHermQuadLinear_ge_of_bti hV hA q c hρ0 hρ1 hb0 hbA
    ((btiFrobeniusVecNorm_le_iff q A ha0).mpr ha) hc

/-- Frobenius-free trace-form variant of `measureReal_complexHermQuadLinear_ge_of_bti`. -/
theorem measureReal_complexHermQuadLinear_ge_of_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ι → ℂ) (c : ℝ) {ρ a b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hb0 : 0 ≤ b)
    (hbA : (b • (1 : Matrix ι ι ℂ) + A).PosSemidef) (ha0 : 0 ≤ a)
    (ha : 2 * ‖WithLp.toLp 2 q‖ ^ 2 + RCLike.re (Aᴴ * A).trace ≤ a ^ 2)
    (hc : 0 ≤ A.trace.re - Real.sqrt (-2 * Real.log ρ) * a + Real.log ρ * b + c) :
    1 - ρ ≤ (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1).real
      {v : ι → ℂ | 0 ≤ complexHermQuadLinear A q c v} :=
  measureReal_complexHermQuadLinear_ge_of_bti hA q c hρ0 hρ1 hb0 hbA
    ((btiFrobeniusVecNorm_le_iff q A ha0).mpr ha) hc

end ComplexBernsteinTail

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- **Non-vacuity witness (`Fin 2`)**: the non-diagonal indefinite complex Hermitian matrix
`[[1, 2i], [-2i, 1]]` (eigenvalues `3` and `-1`), nonzero vector `q = ![1, i]`, `b = 1`, `a = 4`,
`ρ = 1/10`, and `c = 15` satisfy all hypotheses and the tail probability lower bound of the
complex Bernstein inequality. -/
theorem exists_bti_complexHermQuadLinear_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (q : Fin 2 → ℂ) (c a b : ℝ),
      (∃ i j : Fin 2, 0 < hA.eigenvalues i ∧ hA.eigenvalues j < 0) ∧
      q ≠ 0 ∧ 0 < b ∧ (b • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A).PosSemidef ∧
      btiFrobeniusVecNorm q A ≤ a ∧
      0 ≤ A.trace.re - Real.sqrt (-2 * Real.log (1 / 10 : ℝ)) * a +
        Real.log (1 / 10 : ℝ) * b + c ∧
      1 - (1 / 10 : ℝ) ≤
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).real
          {v : Fin 2 → ℂ | 0 ≤ complexHermQuadLinear A q c v} := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : ℂ) else if i = 0 then (2 * Complex.I : ℂ) else (-2 * Complex.I : ℂ)
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have htr : A.trace.re = 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [A]
    norm_num
  have heig_pos : ∃ i : Fin 2, 0 < hA.eigenvalues i := by
    by_contra! hnonpos
    have hsum : ∑ i : Fin 2, hA.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnonpos i
    have htr_le : A.trace.re ≤ 0 := by
      have ht := congrArg Complex.re hA.trace_eq_sum_eigenvalues
      simpa using ht.symm ▸ hsum
    linarith
  have heig_neg : ∃ j : Fin 2, hA.eigenvalues j < 0 := by
    by_contra! hnonneg
    have hpsd : A.PosSemidef := by
      have hdiag : (Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues)).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact Complex.nonneg_iff.mpr ⟨hnonneg i, rfl⟩
      have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
          (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hA.spectral_theorem
      rw [hspec]
      exact hdiag.mul_mul_conjTranspose_same _
    let x : Fin 2 → ℂ := ![1, Complex.I]
    have hx_nonneg : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
      have hx := hpsd.dotProduct_mulVec_nonneg x
      exact (Complex.nonneg_iff.mp hx).1
    have hx_val : (star x ⬝ᵥ A *ᵥ x).re = -2 := by
      simp [A, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re]
      ring
    linarith
  obtain ⟨i, hi⟩ := heig_pos
  obtain ⟨j, hj⟩ := heig_neg
  let q : Fin 2 → ℂ := ![1, Complex.I]
  have hq : q ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [q] at h0
  have hbA : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext u v
      fin_cases u <;> fin_cases v <;> simp [A]
    · rw [Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · have hre :
            (star x ⬝ᵥ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A) *ᵥ x).re =
              2 * ((x 0).re - (x 1).im) ^ 2 + 2 * ((x 0).im + (x 1).re) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A]
          ring
        rw [hre]
        positivity
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A]
        ring
  have hnorm_le : btiFrobeniusVecNorm q A ≤ 4 := by
    rw [btiFrobeniusVecNorm_le_iff q A (by norm_num)]
    have hq_sq : ‖WithLp.toLp 2 q‖ ^ 2 = 2 := by
      rw [norm_toLp_complex_sq, Fin.sum_univ_two]
      simp [q]
      norm_num
    have hA_sq : RCLike.re (Aᴴ * A).trace = 10 := by
      rw [re_trace_conjTranspose_mul_self, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A]
      norm_num
    rw [hq_sq, hA_sq]
    norm_num
  have hlog10 : Real.log 10 < 3 := by
    have hexp : (10 : ℝ) < Real.exp 3 := by
      have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have hpow : (3 / 2 : ℝ) ^ 6 ≤ Real.exp (1 / 2) ^ 6 := pow_le_pow_left₀ (by norm_num) hhalf 6
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    exact (Real.log_lt_log (by norm_num) hexp).trans_eq (Real.log_exp 3)
  have hc_ge :
      0 ≤ A.trace.re - Real.sqrt (-2 * Real.log (1 / 10 : ℝ)) * 4 +
        Real.log (1 / 10 : ℝ) * 1 + 15 := by
    have hlog_inv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by simp
    have hsqrt_le : Real.sqrt (-2 * Real.log (1 / 10 : ℝ)) ≤ 3 := by
      rw [hlog_inv, neg_mul, mul_neg, neg_neg]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hsqrt4 : Real.sqrt (-2 * Real.log (1 / 10 : ℝ)) * 4 ≤ 12 := by linarith
    rw [hlog_inv] at hsqrt4
    rw [htr, hlog_inv]
    linarith
  exact ⟨A, hA, q, 15, 4, 1, ⟨i, j, hi, hj⟩, hq, zero_lt_one, hbA, hnorm_le, hc_ge,
    measureReal_complexHermQuadLinear_ge_of_bti hA q 15 (by norm_num) (by norm_num)
      zero_le_one hbA hnorm_le hc_ge⟩

/-- **Sharpness witness (`Fin 2`)**: for $A = \mathrm{diag}(1, -1)$ (so $\lambda_{\min}(A) = -1$)
and $q = 0$, every $b$ with $0 \le b < 1 = -\lambda_{\min}(A)$ fails both `(b • 1 + A).PosSemidef`
and `HasSubGammaMGF` (the exponential moment at $t = 1$ with $b \cdot 1 < 1$ diverges). -/
theorem exists_bti_eigenvalue_lower_bound_sharpness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (q : Fin 2 → ℂ),
      (∃ j : Fin 2, hA.eigenvalues j = -1) ∧
      ∀ b : ℝ, 0 ≤ b → b < 1 →
        ¬ (b • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A).PosSemidef ∧
        ∀ v : ℝ≥0,
          ¬ HasSubGammaMGF
              (fun z : Fin 2 → ℂ ↦ A.trace.re - ((star z ⬝ᵥ A *ᵥ z).re + 2 * (star z ⬝ᵥ q).re))
              v (Real.toNNReal b)
              (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have heig_neg : ∃ j : Fin 2, hA.eigenvalues j = -1 := by
    by_contra hno
    have hdet : A.det = -1 := by
      rw [Matrix.det_fin_two]
      simp [A]
    have hprod : ∏ j : Fin 2, hA.eigenvalues j = -1 := by
      have hd := hA.det_eq_prod_eigenvalues
      rw [hdet] at hd
      exact Complex.ofReal_injective (by simpa [Fin.prod_univ_two] using hd.symm)
    have hsum : ∑ j : Fin 2, hA.eigenvalues j = 0 := by
      have ht := congrArg Complex.re hA.trace_eq_sum_eigenvalues
      have htrA : A.trace.re = 0 := by
        rw [Matrix.trace, Fin.sum_univ_two]
        simp [A]
      simpa [htrA] using ht.symm
    rw [Fin.sum_univ_two] at hsum
    rw [Fin.prod_univ_two] at hprod
    have hsq : hA.eigenvalues 0 ^ 2 = 1 := by
      have h1 : hA.eigenvalues 1 = -hA.eigenvalues 0 := by linarith
      rw [h1] at hprod
      linarith
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · exact hno ⟨1, by linarith⟩
    · exact hno ⟨0, h0⟩
  refine ⟨A, hA, 0, heig_neg, fun b hb0 hb1 ↦ ⟨fun hpsd ↦ ?_, fun v hsg ↦ ?_⟩⟩
  · have hx := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    have hval : (star ![0, 1] ⬝ᵥ (b • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A) *ᵥ ![0, 1]) =
        ((b - 1 : ℝ) : ℂ) := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval, Complex.nonneg_iff] at hx
    simp only [Complex.ofReal_re] at hx
    linarith
  · have hbt : ((Real.toNNReal b : ℝ)) * 1 < 1 := by
      rw [Real.coe_toNNReal b hb0, mul_one]
      exact hb1
    have hint := hsg.integrable_exp_mul zero_le_one hbt
    let μpi : Measure (Fin 2 ⊕ Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let T : (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 → ℂ) := fun y ↦
      (TauCeti.complexToRealEuclidean (Fin 2)).symm ((Real.sqrt 2)⁻¹ • WithLp.toLp 2 y)
    have hT_meas : Measurable T := by fun_prop
    rw [properComplexGaussianMeasure_zero_one_eq_map_pi] at hint
    have hint_pi := (integrable_map_measure (by fun_prop) hT_meas.aemeasurable).mp hint
    let w : Fin 2 ⊕ Fin 2 → ℝ :=
      Sum.elim ![-2⁻¹, 2⁻¹] ![-2⁻¹, 2⁻¹]
    have hcomp :
        (fun y ↦ Real.exp (1 * (A.trace.re - ((star (T y) ⬝ᵥ A *ᵥ T y).re +
            2 * (star (T y) ⬝ᵥ (0 : Fin 2 → ℂ)).re)))) =
          fun y ↦ Real.exp (1 * ∑ k, w k * y k ^ 2) := by
      ext y
      congr 1
      have htr0 : A.trace.re = 0 := by
        rw [Matrix.trace, Fin.sum_univ_two]
        simp [A]
      have hq0 : (star (T y) ⬝ᵥ (0 : Fin 2 → ℂ)).re = 0 := by simp
      have hquad : (star (T y) ⬝ᵥ A *ᵥ T y).re =
          (2⁻¹ : ℝ) * y (Sum.inl 0) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr 0) ^ 2 -
            ((2⁻¹ : ℝ) * y (Sum.inl 1) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr 1) ^ 2) := by
        have h0_re : (T y 0).re = (Real.sqrt 2)⁻¹ * y (Sum.inl 0) := by
          dsimp only [T]
          rw [TauCeti.complexToRealEuclidean_symm_apply_re]
          simp only [PiLp.smul_apply, smul_eq_mul]
        have h0_im : (T y 0).im = (Real.sqrt 2)⁻¹ * y (Sum.inr 0) := by
          dsimp only [T]
          rw [TauCeti.complexToRealEuclidean_symm_apply_im]
          simp only [PiLp.smul_apply, smul_eq_mul]
        have h1_re : (T y 1).re = (Real.sqrt 2)⁻¹ * y (Sum.inl 1) := by
          dsimp only [T]
          rw [TauCeti.complexToRealEuclidean_symm_apply_re]
          simp only [PiLp.smul_apply, smul_eq_mul]
        have h1_im : (T y 1).im = (Real.sqrt 2)⁻¹ * y (Sum.inr 1) := by
          dsimp only [T]
          rw [TauCeti.complexToRealEuclidean_symm_apply_im]
          simp only [PiLp.smul_apply, smul_eq_mul]
        have hinv : (Real.sqrt 2)⁻¹ ^ 2 = (2⁻¹ : ℝ) := by
          rw [inv_pow, Real.sq_sqrt zero_le_two]
        simp only [A, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re]
        have hn0 : (star (T y 0) * T y 0).re =
            (2⁻¹ : ℝ) * y (Sum.inl 0) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr 0) ^ 2 := by
          rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, h0_re, h0_im]
          calc ((Real.sqrt 2)⁻¹ * y (Sum.inl 0)) * ((Real.sqrt 2)⁻¹ * y (Sum.inl 0)) -
                (-((Real.sqrt 2)⁻¹ * y (Sum.inr 0))) * ((Real.sqrt 2)⁻¹ * y (Sum.inr 0))
              = (Real.sqrt 2)⁻¹ ^ 2 * y (Sum.inl 0) ^ 2 +
                  (Real.sqrt 2)⁻¹ ^ 2 * y (Sum.inr 0) ^ 2 := by ring
            _ = (2⁻¹ : ℝ) * y (Sum.inl 0) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr 0) ^ 2 := by rw [hinv]
        have hn1 : (star (T y 1) * T y 1).re =
            (2⁻¹ : ℝ) * y (Sum.inl 1) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr 1) ^ 2 := by
          rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, h1_re, h1_im]
          calc ((Real.sqrt 2)⁻¹ * y (Sum.inl 1)) * ((Real.sqrt 2)⁻¹ * y (Sum.inl 1)) -
                (-((Real.sqrt 2)⁻¹ * y (Sum.inr 1))) * ((Real.sqrt 2)⁻¹ * y (Sum.inr 1))
              = (Real.sqrt 2)⁻¹ ^ 2 * y (Sum.inl 1) ^ 2 +
                  (Real.sqrt 2)⁻¹ ^ 2 * y (Sum.inr 1) ^ 2 := by ring
            _ = (2⁻¹ : ℝ) * y (Sum.inl 1) ^ 2 + (2⁻¹ : ℝ) * y (Sum.inr 1) ^ 2 := by rw [hinv]
        simp only [one_mul, neg_mul, mul_neg, Complex.neg_re, hn0, hn1]
        ring
      rw [htr0, hq0, mul_zero, add_zero, zero_sub, hquad]
      simp only [one_mul, w, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hint_w : Integrable (fun y ↦ Real.exp (1 * ∑ k, w k * y k ^ 2)) μpi :=
      hint_pi.congr (.of_forall fun y ↦ congrFun hcomp y)
    have hmem : (1 : ℝ) ∈ integrableExpSet (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ ∑ k, w k * y k ^ 2) μpi :=
      hint_w
    rw [TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff] at hmem
    have hbad := hmem (Sum.inl 1)
    simp [w] at hbad

end Witnesses

end PaperLib.ProbabilityTheory
