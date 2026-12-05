module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Matrix Khintchine Laplace Transforms and Tropp's Spectral-Norm Tail Bounds

Sub-Gaussian trace-exponential MGF bounds, spectral-norm tail bounds, and Loewner square
corollaries for finite symmetric Rademacher and Gaussian matrix series `S(ξ) = ∑ i, ξ i • Q i`
(with scalar hyperbolic-cosine bounds `cosh_le_exp_sq_div_two` and `cosh_lt_exp_sq_div_two`),
proved under standard Lean axioms via Lieb's concavity theorem (Lieb, *Adv. Math.* 11 (1973),
267–288; Tropp, *Found. Trends Mach. Learn.* 8 (2015), Theorems 4.1.1 and 4.6.1).
-/

public section
noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure NormedSpace Set TauCeti.Probability Topology
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### 1. Hyperbolic Cosine Sub-Gaussian Bounds -/

/-- For every real `u`, `Real.cosh u ≤ Real.exp (u ^ 2 / 2)`. -/
theorem cosh_le_exp_sq_div_two (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq u

/-- For every nonzero real `u`, `Real.cosh u < Real.exp (u ^ 2 / 2)`. -/
theorem cosh_lt_exp_sq_div_two {u : ℝ} (hu : u ≠ 0) : Real.cosh u < Real.exp (u ^ 2 / 2) := by
  have hhexp : HasSum (fun k : ℕ ↦ (u ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (u ^ 2 / 2)) :=
    by simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (u ^ 2 / 2)
  refine hasSum_lt (i := 2) (fun k ↦ ?_) ?_ u.hasSum_cosh hhexp
  · simp only [div_pow, pow_mul]; rw [div_div]; gcongr
    exact_mod_cast Nat.two_pow_mul_factorial_le_factorial_two_mul k
  · have hu4 : 0 < u ^ 4 := by positivity
    norm_num [Nat.factorial]; linarith

/-! ### 2. Symmetric Matrix Series and Matrix Variance Proxy -/

section SeriesDefs
variable {ι n : Type*} [Fintype ι]
/-- Finite real matrix series `∑ i, ξ i • Q i` formed from `Q i` and scalar weights `ξ i`. -/
def symmMatrixSeries (Q : ι → Matrix n n ℝ) (ξ : ι → ℝ) : Matrix n n ℝ := ∑ i, ξ i • Q i

/-- Explicit sum formula for `symmMatrixSeries`. -/
theorem symmMatrixSeries_def (Q : ι → Matrix n n ℝ) (ξ : ι → ℝ) :
    symmMatrixSeries Q ξ = ∑ i, ξ i • Q i := by rfl

@[simp, grind =] theorem symmMatrixSeries_apply (Q : ι → Matrix n n ℝ) (ξ : ι → ℝ) (a b : n) :
    symmMatrixSeries Q ξ a b = ∑ i, ξ i * Q i a b := by simp [symmMatrixSeries, Matrix.sum_apply]

@[simp, grind =] theorem symmMatrixSeries_zero_left (ξ : ι → ℝ) :
    symmMatrixSeries (0 : ι → Matrix n n ℝ) ξ = 0 := by simp [symmMatrixSeries]

@[simp, grind =] theorem symmMatrixSeries_zero_right (Q : ι → Matrix n n ℝ) :
    symmMatrixSeries Q 0 = 0 := by simp [symmMatrixSeries]

/-- If every `Q i` is symmetric, then `symmMatrixSeries Q ξ` is symmetric for every `ξ`. -/
theorem isSymm_symmMatrixSeries {Q : ι → Matrix n n ℝ} (hQ : ∀ i, (Q i).IsSymm) (ξ : ι → ℝ) :
    (symmMatrixSeries Q ξ).IsSymm := by
  ext a b; simp only [transpose_apply, symmMatrixSeries_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(hQ i).apply a b]
end SeriesDefs

private lemma isSymm_smul {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) (c : ℝ) : (c • A).IsSymm :=
  by ext a b; simp [hA.apply a b]

private lemma isSymm_add_sum_smul {ι n : Type*} (s : Finset ι) {M : Matrix n n ℝ} (hM : M.IsSymm)
    {Q : ι → Matrix n n ℝ} (hQ : ∀ i, (Q i).IsSymm) (c : ι → ℝ) :
    (M + ∑ j ∈ s, c j • Q j).IsSymm :=
  hM.add (Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) isSymm_zero
    fun j _ ↦ isSymm_smul (hQ j) _)

private lemma posSemidef_mul_self {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) : (M * M).PosSemidef := by
  nth_rw 1 [← (isHermitian_iff_isSymm.mpr hM).eq]; exact posSemidef_conjTranspose_mul_self M

private lemma isSymm_mul_self {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A * A).IsSymm := isHermitian_iff_isSymm.mp (posSemidef_mul_self hA).isHermitian

private lemma posSemidef_sum {α n : Type*} (s : Finset α) {F : α → Matrix n n ℝ}
    (hF : ∀ i ∈ s, (F i).PosSemidef) : (∑ i ∈ s, F i).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero hF

private lemma continuous_trace_matrix {n : Type*} [Fintype n] :
    Continuous (Matrix.trace : Matrix n n ℝ → ℝ) := by
  change Continuous fun M : Matrix n n ℝ ↦ ∑ a : n, M a a; fun_prop

section VarianceAndOrder
variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
/-- Matrix variance proxy `‖∑ i, Q i * Q i‖` in the Euclidean `ℓ²` operator norm. -/
noncomputable def symmMatrixVariance (Q : ι → Matrix n n ℝ) : ℝ := ‖∑ i, Q i * Q i‖

/-- Explicit operator-norm formula for `symmMatrixVariance`. -/
theorem symmMatrixVariance_def (Q : ι → Matrix n n ℝ) : symmMatrixVariance Q = ‖∑ i, Q i * Q i‖ :=
  by rfl

@[simp, grind =] theorem symmMatrixVariance_zero : symmMatrixVariance (0 : ι → Matrix n n ℝ) = 0 :=
  by simp [symmMatrixVariance]

/-- Equivalence of `symmMatrixVariance` with the operator norm of `toEuclideanLin`. -/
theorem symmMatrixVariance_eq_opNorm_toEuclideanLin (Q : ι → Matrix n n ℝ) :
    symmMatrixVariance Q = ‖(toEuclideanLin (∑ i, Q i * Q i)).toContinuousLinearMap‖ := by rfl

/-- Equivalence of `symmMatrixVariance` with `‖Matrix.toEuclideanCLM (∑ i, Q i * Q i)‖`. -/
theorem symmMatrixVariance_eq_opNorm_toEuclideanCLM (Q : ι → Matrix n n ℝ) :
    symmMatrixVariance Q = ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (∑ i, Q i * Q i)‖ := by rfl

/-- The matrix variance proxy `symmMatrixVariance Q` is nonnegative. -/
theorem symmMatrixVariance_nonneg (Q : ι → Matrix n n ℝ) : 0 ≤ symmMatrixVariance Q := norm_nonneg _

private lemma opNorm_le_of_le_smul_one {S : Matrix n n ℝ} (hS : S.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    (hle : S ≤ v • (1 : Matrix n n ℝ)) : ‖S‖ ≤ v := by
  rw [hS.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hv).mpr fun a ↦ ?_
  rw [Real.norm_of_nonneg (hS.eigenvalues_nonneg a)]; set u := hS.isHermitian.eigenvectorBasis a
  have hquad := (Matrix.le_iff.mp hle).re_dotProduct_nonneg u.ofLp
  have hSu : S *ᵥ u.ofLp = hS.isHermitian.eigenvalues a • u.ofLp := by
    simpa using hS.isHermitian.mulVec_eigenvectorBasis a
  have huu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by rw [hS.isHermitian.eigenvectorBasis.norm_eq_one a, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hn
  simpa only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hSu,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, huu, mul_one, sub_nonneg] using hquad

private lemma le_opNorm_smul_one {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    S ≤ ‖S‖ • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_iff_isSymm.mpr (isSymm_smul isSymm_one ‖S‖)).sub hS.isHermitian) fun x ↦ ?_
  let xlp : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hnx : x ⬝ᵥ x = ‖xlp‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [xlp, dotProduct, sq]
  have hcs : x ⬝ᵥ S *ᵥ x ≤ ‖S‖ * ‖xlp‖ ^ 2 := by
    rw [← inner_toEuclideanCLM S xlp xlp]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm _ xlp) (norm_nonneg xlp)).trans_eq
        (by rw [l2_opNorm_toEuclideanCLM]; ring))
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hnx, sub_nonneg] using hcs

/-- Loewner bound `∑ i, Q i * Q i ≤ v • 1` implies `symmMatrixVariance Q ≤ v`. -/
theorem symmMatrixVariance_le_of_sum_sq_le_smul_one {Q : ι → Matrix n n ℝ} (hQ : ∀ i, (Q i).IsSymm)
    {v : ℝ} (hv : 0 ≤ v) (hsum : ∑ i, Q i * Q i ≤ v • (1 : Matrix n n ℝ)) :
    symmMatrixVariance Q ≤ v :=
  opNorm_le_of_le_smul_one (posSemidef_sum Finset.univ fun i _ ↦ posSemidef_mul_self (hQ i)) hv hsum

/-- For symmetric `M : Matrix n n ℝ` and `0 ≤ r`, `M * M ≤ r • 1` iff `‖M‖ ≤ √r`. -/
theorem mul_self_le_smul_one_iff_opNorm_le_sqrt {M : Matrix n n ℝ} (hM : M.IsSymm) {r : ℝ}
    (hr : 0 ≤ r) : M * M ≤ r • (1 : Matrix n n ℝ) ↔ ‖M‖ ≤ Real.sqrt r := by
  have hMM : ‖M * M‖ = ‖M‖ ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self M, isHermitian_iff_isSymm.mpr hM]
  refine ⟨fun hle ↦
      Real.le_sqrt_of_sq_le (hMM ▸ opNorm_le_of_le_smul_one (posSemidef_mul_self hM) hr hle),
    fun hle ↦ (le_opNorm_smul_one (posSemidef_mul_self hM)).trans (Matrix.le_iff.mpr ?_)⟩
  rw [← sub_smul]; exact PosDef.one.posSemidef.smul
    (sub_nonneg.mpr ((hMM ▸ pow_le_pow_left₀ (norm_nonneg M) hle 2).trans_eq (Real.sq_sqrt hr)))
end VarianceAndOrder

/-! ### 3. Single-Matrix Exponential Average and Inductive Laplace-Transform Engine -/

section LaplaceEngine
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma cfc_real_exp_eq_exp {A : Matrix n n ℝ} (hA : A.IsSymm) : cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp (isHermitian_iff_isSymm.mpr hA).isSelfAdjoint

private lemma cfc_exp_mul_eq {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (c : ℝ) :
    cfc (fun x : ℝ ↦ Real.exp (c * x)) Q = exp (c • Q) := by
  rw [← cfc_real_exp_eq_exp (isSymm_smul hQ c), ← cfc_comp_smul c Real.exp Q
    Real.continuous_exp.continuousOn (isHermitian_iff_isSymm.mpr hQ).isSelfAdjoint]; rfl

private lemma cfc_exp_sq_eq {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (c : ℝ) :
    cfc (fun x : ℝ ↦ Real.exp (c * x ^ 2)) Q = exp (c • (Q * Q)) := by
  have hQH := isHermitian_iff_isSymm.mpr hQ; have hfin := Q.finite_real_spectrum
  have hsq : c • (Q * Q) = cfc (fun x : ℝ ↦ c * x ^ 2) Q := by
    rw [cfc_const_mul c (fun x : ℝ ↦ x ^ 2) Q (hfin.continuousOn _),
      cfc_pow_id Q 2 hQH.isSelfAdjoint, sq]
  change cfc (Real.exp ∘ fun x : ℝ ↦ c * x ^ 2) Q = _
  rw [cfc_comp Real.exp (fun x : ℝ ↦ c * x ^ 2) Q (ha := hQH.isSelfAdjoint), ← hsq,
    cfc_real_exp_eq_exp (isSymm_smul (isSymm_mul_self hQ) c)]

/-- **Matrix hyperbolic-cosine inequality** in the Loewner order for symmetric `Q`. -/
theorem half_smul_exp_add_exp_neg_le_exp_sq {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (θ : ℝ) :
    (1 / 2 : ℝ) • exp (θ • Q) + (1 / 2 : ℝ) • exp ((-θ) • Q) ≤ exp ((θ ^ 2 / 2) • (Q * Q)) := by
  have hfin := Q.finite_real_spectrum
  rw [← cfc_exp_mul_eq hQ θ, ← cfc_exp_mul_eq hQ (-θ),
    ← cfc_const_mul (1 / 2 : ℝ) _ Q (hfin.continuousOn _),
    ← cfc_const_mul (1 / 2 : ℝ) _ Q (hfin.continuousOn _),
    ← cfc_add Q _ _ (hfin.continuousOn _) (hfin.continuousOn _), ← cfc_exp_sq_eq hQ (θ ^ 2 / 2)]
  refine cfc_mono (fun x _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  have hc := cosh_le_exp_sq_div_two (θ * x)
  rw [Real.cosh_eq, ← neg_mul, show (θ * x) ^ 2 / 2 = θ ^ 2 / 2 * x ^ 2 by ring] at hc; linarith

private def eigenProj {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (a : n) : Matrix n n ℝ :=
  let U : Matrix n n ℝ := (isHermitian_iff_isSymm.mpr hQ).eigenvectorUnitary
  U * diagonal (Pi.single a 1) * Uᴴ

private lemma eigenProj_posSemidef {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (a : n) :
    (eigenProj hQ a).PosSemidef := by
  let U : Matrix n n ℝ := (isHermitian_iff_isSymm.mpr hQ).eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal (Pi.single a (1 : ℝ))
  have hDD : D * D = D := by
    ext i j; by_cases h : i = j
    · subst h; by_cases ha : i = a <;> simp [D, ha]
    · simp [D, h]
  have hDU : (D * Uᴴ)ᴴ * (D * Uᴴ) = eigenProj hQ a := by
    have hDh : Dᴴ = D := by
      ext i j; by_cases h : i = j
      · subst h; simp [D]
      · simp [D, h, Ne.symm h]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hDh, Matrix.mul_assoc,
      ← Matrix.mul_assoc D D Uᴴ, hDD, ← Matrix.mul_assoc]; rfl
  exact hDU ▸ posSemidef_conjTranspose_mul_self (D * Uᴴ)

private lemma cfc_eq_sum_eigenProj {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (f : ℝ → ℝ) :
    cfc f Q = ∑ a : n, f ((isHermitian_iff_isSymm.mpr hQ).eigenvalues a) • eigenProj hQ a := by
  set hQH := isHermitian_iff_isSymm.mpr hQ
  have hdiag : diagonal (fun a : n ↦ f (hQH.eigenvalues a)) =
      ∑ a : n, f (hQH.eigenvalues a) • diagonal (Pi.single a (1 : ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.sum_apply, Pi.single_apply]
  rw [hQH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [eigenProj]

private lemma continuous_exp_matrix : Continuous (exp : Matrix n n ℝ → Matrix n n ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) {r : ℝ} (hr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hAH := isHermitian_iff_isSymm.mpr hA; rw [← cfc_real_exp_eq_exp hA]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [hAH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨a, rfl⟩ := hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hle : |hAH.eigenvalues a| ≤ ‖A‖ := by
    simpa [hAH.l2_opNorm_eq_norm_eigenvalues] using norm_le_pi_norm hAH.eigenvalues a
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hle.trans hr))

private lemma trace_exp_nonneg {A : Matrix n n ℝ} (hA : A.IsSymm) : 0 ≤ (exp A).trace := by
  have hpos := (isHermitian_iff_isSymm.mpr hA).posDef_exp.posSemidef
  have htr := hpos.isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr; rw [htr]
  exact Finset.sum_nonneg fun a _ ↦ hpos.eigenvalues_nonneg a

private lemma trace_exp_le_card_exp {A : Matrix n n ℝ} (hA : A.IsSymm) {r : ℝ} (hr : ‖A‖ ≤ r) :
    (exp A).trace ≤ (Fintype.card n : ℝ) * Real.exp r := by
  have h1 := norm_trace_le_card_mul_l2_opNorm (exp A)
  rw [Real.norm_of_nonneg (trace_exp_nonneg hA)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_exp_le_of_isSymm hA hr) (Nat.cast_nonneg _))

private lemma trace_exp_smul_one (c : ℝ) :
    (exp (c • (1 : Matrix n n ℝ))).trace = (Fintype.card n : ℝ) * Real.exp c := by
  rw [show c • (1 : Matrix n n ℝ) = diagonal (fun _ : n ↦ c) by
    ext a b; by_cases h : a = b <;> simp [h], Matrix.exp_diagonal]
  simp [Matrix.trace, Real.exp_eq_exp_ℝ]

private lemma continuous_trace_exp_series {ι : Type*} [Fintype ι] (Q : ι → Matrix n n ℝ) (θ : ℝ) :
    Continuous (fun x : ι → ℝ ↦ (exp (θ • symmMatrixSeries Q x)).trace) := by
  have := continuous_exp_matrix (n := n); have := continuous_trace_matrix (n := n)
  simp only [symmMatrixSeries_def]; fun_prop

private lemma integrable_trace_exp_finset {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {φ : ι → ℝ → ℝ} (hφc : ∀ i, Continuous (φ i)) {B : ι → ℝ}
    (hB : ∀ i, ∀ᵐ y ∂ν i, |φ i y| ≤ B i) (Q : ι → Matrix n n ℝ) (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ)
    (M : Matrix n n ℝ) (hM : M.IsSymm) (s : Finset ι) :
    Integrable (fun x ↦ (exp (M + ∑ j ∈ s, (θ * φ j (x j)) • Q j)).trace) (Measure.pi ν) := by
  have hae : ∀ᵐ x : ι → ℝ ∂Measure.pi ν, ∀ j : ι, |φ j (x j)| ≤ B j :=
    Filter.eventually_all.mpr fun j ↦ (measurePreserving_eval ν j).quasiMeasurePreserving.ae (hB j)
  have hcont : Continuous (fun x : ι → ℝ ↦ (exp (M + ∑ j ∈ s, (θ * φ j (x j)) • Q j)).trace) := by
    have := continuous_exp_matrix (n := n); have := continuous_trace_matrix (n := n); fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((Fintype.card n : ℝ) * Real.exp (‖M‖ + ∑ j ∈ s, |θ| * max 0 (B j) * ‖Q j‖)) ?_
  filter_upwards [hae] with x hx; have hS := isSymm_add_sum_smul s hM hQ (fun j ↦ θ * φ j (x j))
  rw [Real.norm_of_nonneg (trace_exp_nonneg hS)]
  refine trace_exp_le_card_exp hS ((norm_add_le _ _).trans ?_); gcongr
  refine (norm_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hx j).trans (le_max_right 0 (B j))) (abs_nonneg θ)) (norm_nonneg _)

private lemma integral_trace_exp_finset_pi_le {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {φ : ι → ℝ → ℝ} (hφc : ∀ i, Continuous (φ i)) {B : ι → ℝ}
    (hB : ∀ i, ∀ᵐ y ∂ν i, |φ i y| ≤ B i) {Q : ι → Matrix n n ℝ} (hQ : ∀ i, (Q i).IsSymm) {θ : ℝ}
    (hmgf : ∀ i, ∫ y, exp ((θ * φ i y) • Q i) ∂ν i ≤ exp ((θ ^ 2 / 2) • (Q i * Q i)))
    (s : Finset ι) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    ∫ x : ι → ℝ, (exp (M + ∑ j ∈ s, (θ * φ j (x j)) • Q j)).trace ∂Measure.pi ν ≤
      (exp (M + ∑ j ∈ s, (θ ^ 2 / 2) • (Q j * Q j))).trace := by
  classical
  induction s using Finset.induction generalizing M with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    let f (x : ι → ℝ) : ℝ := (exp (M + ∑ j ∈ insert i₀ s, (θ * φ j (x j)) • Q j)).trace
    have hf_int := integrable_trace_exp_finset hφc hB Q hQ θ M hM (insert i₀ s)
    rw [show ∫ x, f x ∂Measure.pi ν = ∫ x, (∫ y, f (Function.update x i₀ y) ∂ν i₀) ∂Measure.pi ν
      from (TauCeti.integral_integral_update_pi ν i₀ hf_int).symm]
    have hQsq := isSymm_smul (isSymm_mul_self (hQ i₀)) (θ ^ 2 / 2); have hM' := hM.add hQsq
    let g (x : ι → ℝ) : ℝ :=
      (exp ((M + (θ ^ 2 / 2) • (Q i₀ * Q i₀)) + ∑ j ∈ s, (θ * φ j (x j)) • Q j)).trace
    have hg_int := integrable_trace_exp_finset hφc hB Q hQ θ _ hM' s
    have hinner := ((TauCeti.measurePreserving_update_prod_pi ν i₀).integrable_comp_of_integrable
      hf_int).integral_prod_left
    have hstep (x : ι → ℝ) : ∫ y, f (Function.update x i₀ y) ∂ν i₀ ≤ g x := by
      let Hx : Matrix n n ℝ := M + ∑ j ∈ s, (θ * φ j (x j)) • Q j
      have hHx := isSymm_add_sum_smul s hM hQ (fun j ↦ θ * φ j (x j))
      let Z (y : ℝ) : Matrix n n ℝ := (θ * φ i₀ y) • Q i₀
      have hZ_eq (y : ℝ) : f (Function.update x i₀ y) = (exp (Hx + Z y)).trace := by
        simp only [f, Hx, Z, Finset.sum_insert hi₀, Function.update_self]
        rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi₀)]]
        exact congrArg (fun A : Matrix n n ℝ ↦ (exp A).trace) (by abel)
      simp_rw [hZ_eq]; have hZm : AEMeasurable Z (ν i₀) := by dsimp [Z]; have := hφc i₀; fun_prop
      have hZs : ∀ᵐ y ∂ν i₀, (Z y).IsSymm := ae_of_all _ fun _ ↦ isSymm_smul (hQ i₀) _
      have hZb : ∀ᵐ y ∂ν i₀, ‖Z y‖ ≤ |θ| * max 0 (B i₀) * ‖Q i₀‖ := by
        filter_upwards [hB i₀] with y hy; rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hy.trans (le_max_right _ _)) (abs_nonneg θ)) (norm_nonneg _)
      have hlog := Matrix.cfc_log_le_cfc_log_of_le (Matrix.posDef_integral_exp_real hZm hZs hZb)
        (hmgf i₀)
      rw [(isHermitian_iff_isSymm.mpr hQsq).cfc_log_exp] at hlog
      have hsum_symm : (Hx + cfc Real.log (∫ y, exp (Z y) ∂ν i₀)).IsSymm := hHx.add
        (isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)))
      exact (Matrix.integral_trace_exp_add_le_real hHx hZm hZs hZb).trans
        ((Matrix.trace_exp_le_of_le_real hsum_symm (add_le_add_right hlog Hx)).trans_eq
          (congrArg (fun A : Matrix n n ℝ ↦ (exp A).trace) (by dsimp only [Hx]; abel)))
    refine (integral_mono hinner hg_int hstep).trans ((ih hM').trans_eq ?_)
    rw [Finset.sum_insert hi₀]; exact congrArg (fun A : Matrix n n ℝ ↦ (exp A).trace) (by abel)

private lemma integral_trace_exp_bounded_pi_le {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {φ : ι → ℝ → ℝ} (hφc : ∀ i, Continuous (φ i)) {B : ι → ℝ}
    (hB : ∀ i, ∀ᵐ y ∂ν i, |φ i y| ≤ B i) {Q : ι → Matrix n n ℝ} (hQ : ∀ i, (Q i).IsSymm) {θ : ℝ}
    (hmgf : ∀ i, ∫ y, exp ((θ * φ i y) • Q i) ∂ν i ≤ exp ((θ ^ 2 / 2) • (Q i * Q i))) :
    ∫ x : ι → ℝ, (exp (θ • symmMatrixSeries Q (fun i ↦ φ i (x i)))).trace ∂Measure.pi ν ≤
      (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace := by
  simpa only [zero_add, symmMatrixSeries_def, Finset.smul_sum, smul_smul] using
    integral_trace_exp_finset_pi_le hφc hB hQ hmgf Finset.univ isSymm_zero

private lemma trace_exp_sum_sq_le_card_mul_exp {ι : Type*} [Fintype ι] {Q : ι → Matrix n n ℝ}
    (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) : (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2) := by
  have hpsd := posSemidef_sum Finset.univ fun i _ ↦ posSemidef_mul_self (hQ i)
  have hle : (θ ^ 2 / 2) • ∑ i, Q i * Q i ≤
      (θ ^ 2 * symmMatrixVariance Q / 2) • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff, show (θ ^ 2 * symmMatrixVariance Q / 2) • (1 : Matrix n n ℝ) -
      (θ ^ 2 / 2) • ∑ i, Q i * Q i = (θ ^ 2 / 2) • (‖∑ i, Q i * Q i‖ • 1 - ∑ i, Q i * Q i) by
        rw [smul_sub, smul_smul, symmMatrixVariance_def]; ring_nf]
    exact (Matrix.le_iff.mp (le_opNorm_smul_one hpsd)).smul (by positivity)
  have hsymm := isSymm_smul (isHermitian_iff_isSymm.mp hpsd.isHermitian) (θ ^ 2 / 2)
  exact (Matrix.trace_exp_le_of_le_real hsymm hle).trans_eq (trace_exp_smul_one _)
end LaplaceEngine

/-! ### 4. Rademacher and Gaussian Matrix Laplace-Transform Bounds -/

section LaplaceBounds
variable {Ω ι n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Fintype n] [DecidableEq n] {Q : ι → Matrix n n ℝ} {ξ : ι → Ω → ℝ}
private lemma ae_abs_le_one_rademacher : ∀ᵐ y ∂rademacherMeasure, |y| ≤ (1 : ℝ) := by
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id] with y hy
  rcases hy with rfl | rfl <;> norm_num

private lemma integral_exp_rademacher_le {A : Matrix n n ℝ} (hA : A.IsSymm) (θ : ℝ) :
    ∫ y, exp ((θ * y) • A) ∂rademacherMeasure ≤ exp ((θ ^ 2 / 2) • (A * A)) := by
  rw [integral_rademacherMeasure]; simp only [mul_neg, mul_one, add_comm (_ • exp ((-θ) • A))]
  exact half_smul_exp_add_exp_neg_le_exp_sq hA θ

/-- **Rademacher matrix Laplace-transform bound on product space.** -/
theorem integral_trace_exp_rademacherMatrixSeries_pi_le (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) :
    ∫ x : ι → ℝ, (exp (θ • symmMatrixSeries Q x)).trace
      ∂Measure.pi (fun _ : ι ↦ rademacherMeasure) ≤ (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace :=
  integral_trace_exp_bounded_pi_le (φ := fun _ ↦ id) (fun _ ↦ continuous_id)
    (fun _ ↦ ae_abs_le_one_rademacher) hQ (fun i ↦ integral_exp_rademacher_le (hQ i) θ)

/-- Scalar variance-proxy form of `integral_trace_exp_rademacherMatrixSeries_pi_le`. -/
theorem integral_trace_exp_rademacherMatrixSeries_pi_le_exp (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) :
    ∫ x : ι → ℝ, (exp (θ • symmMatrixSeries Q x)).trace
        ∂Measure.pi (fun _ : ι ↦ rademacherMeasure) ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2) :=
  (integral_trace_exp_rademacherMatrixSeries_pi_le hQ θ).trans
    (trace_exp_sum_sq_le_card_mul_exp hQ θ)

private lemma integrable_trace_exp_rademacher_pi (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) :
    Integrable (fun x : ι → ℝ ↦ (exp (θ • symmMatrixSeries Q x)).trace)
      (Measure.pi fun _ : ι ↦ rademacherMeasure) :=
  (integrable_trace_exp_finset (ν := fun _ : ι ↦ rademacherMeasure) (φ := fun _ ↦ id)
    (fun _ ↦ continuous_id) (fun _ ↦ ae_abs_le_one_rademacher) Q hQ θ 0 isSymm_zero
    Finset.univ).congr <| ae_of_all _ fun _ ↦ by
      simp [symmMatrixSeries_def, Finset.smul_sum, smul_smul]

/-- Integrability of `(exp (θ • S_Q(ξ))).trace` for mutually independent Rademacher `ξ i`. -/
theorem integrable_trace_exp_rademacherMatrixSeries (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P) (θ : ℝ) :
    Integrable (fun ω ↦ (exp (θ • symmMatrixSeries Q (fun i ↦ ξ i ω))).trace) P :=
  (hindep.hasLaw_pi hlaw).integrable_fun_comp (integrable_trace_exp_rademacher_pi hQ θ)

/-- **Rademacher matrix Laplace-transform bound** for mutually independent Rademacher `ξ i`. -/
theorem integral_trace_exp_rademacherMatrixSeries_le
    (hQ : ∀ i, (Q i).IsSymm) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P) (θ : ℝ) :
    ∫ ω, (exp (θ • symmMatrixSeries Q (fun i ↦ ξ i ω))).trace ∂P ≤
      (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace := by
  change ∫ ω, ((fun x : ι → ℝ ↦ (exp (θ • symmMatrixSeries Q x)).trace) ∘ fun ω i ↦ ξ i ω) ω ∂P ≤ _
  rw [(hindep.hasLaw_pi hlaw).integral_comp (continuous_trace_exp_series Q θ).aestronglyMeasurable]
  exact integral_trace_exp_rademacherMatrixSeries_pi_le hQ θ

/-- Scalar variance-proxy form of `integral_trace_exp_rademacherMatrixSeries_le`. -/
theorem integral_trace_exp_rademacherMatrixSeries_le_exp
    (hQ : ∀ i, (Q i).IsSymm) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P) (θ : ℝ) :
    ∫ ω, (exp (θ • symmMatrixSeries Q (fun i ↦ ξ i ω))).trace ∂P ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2) :=
  (integral_trace_exp_rademacherMatrixSeries_le hQ hindep hlaw θ).trans
    (trace_exp_sum_sq_le_card_mul_exp hQ θ)

private def clamp (B x : ℝ) : ℝ := max (-B) (min B x)

private lemma continuous_clamp (B : ℝ) : Continuous (clamp B) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp_eq_ite {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    clamp B x = if x < -B then -B else if B < x then B else x := by
  simp only [clamp]; split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left h1.le]
  · rw [min_eq_left h2.le, max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma clamp_neg {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : clamp B (-x) = -clamp B x := by
  rw [clamp_eq_ite hB, clamp_eq_ite hB]; split_ifs <;> linarith

private lemma abs_clamp_le_bound {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clamp B x| ≤ B := by
  rw [clamp_eq_ite hB, abs_le]; split_ifs <;> constructor <;> linarith

private lemma abs_clamp_le_abs {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clamp B x| ≤ |x| := by
  rw [clamp_eq_ite hB, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self x, neg_le_abs x]

private lemma clamp_eq_of_abs_le {B x : ℝ} (hx : |x| ≤ B) : clamp B x = x := by
  rw [clamp_eq_ite ((abs_nonneg x).trans hx)]; rw [abs_le] at hx; split_ifs <;> linarith

private lemma integrable_exp_clamp_gauss (c B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun u : ℝ ↦ Real.exp (c * clamp B u)) (gaussianReal 0 1) := by
  refine Integrable.of_bound (Real.continuous_exp.comp
    (continuous_const.mul (continuous_clamp B))).aestronglyMeasurable (Real.exp (|c| * B))
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (abs_clamp_le_bound hB u) (abs_nonneg _)))

private lemma integral_exp_clamp_gauss_le (c : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∫ u : ℝ, Real.exp (c * clamp B u) ∂gaussianReal 0 1 ≤ Real.exp (c ^ 2 / 2) := by
  have hp := integrable_exp_clamp_gauss c B hB; have hn := integrable_exp_clamp_gauss (-c) B hB
  have hsym : ∫ u, Real.exp (c * clamp B u) ∂gaussianReal 0 1 =
      ∫ u, Real.exp ((-c) * clamp B u) ∂gaussianReal 0 1 := by
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨(MeasurableEquiv.neg ℝ).measurable, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
    rw [← hmp.integral_comp']
    exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [clamp_neg hB u])
  have hmgf (r : ℝ) : ∫ u : ℝ, Real.exp (r * u) ∂gaussianReal 0 1 = Real.exp (r ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) r
  have hle : ∫ u, (Real.exp (c * clamp B u) + Real.exp ((-c) * clamp B u)) / 2 ∂gaussianReal 0 1 ≤
      ∫ u, (Real.exp (c * u) + Real.exp ((-c) * u)) / 2 ∂gaussianReal 0 1 := by
    refine integral_mono ((hp.add hn).div_const 2) (((integrable_exp_mul_gaussianReal c).add
      (integrable_exp_mul_gaussianReal (-c))).div_const 2) fun u ↦ ?_
    have hc : Real.cosh (c * clamp B u) ≤ Real.cosh (c * u) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_clamp_le_abs hB u) (abs_nonneg c)
    simpa only [Real.cosh_eq, neg_mul] using hc
  rw [integral_div, integral_add hp hn, ← hsym, integral_div,
    integral_add (integrable_exp_mul_gaussianReal c) (integrable_exp_mul_gaussianReal (-c)),
    hmgf c, hmgf (-c), neg_sq] at hle; linarith

private lemma integral_exp_clamp_matrix_le {A : Matrix n n ℝ} (hA : A.IsSymm) {B : ℝ} (hB : 0 ≤ B)
    (θ : ℝ) : ∫ u, exp ((θ * clamp B u) • A) ∂gaussianReal 0 1 ≤ exp ((θ ^ 2 / 2) • (A * A)) := by
  set hAH := isHermitian_iff_isSymm.mpr hA
  have hpt (u : ℝ) : exp ((θ * clamp B u) • A) =
      ∑ a : n, Real.exp ((θ * hAH.eigenvalues a) * clamp B u) • eigenProj hA a := by
    rw [← cfc_exp_mul_eq hA (θ * clamp B u), cfc_eq_sum_eigenProj hA]
    exact Finset.sum_congr rfl fun a _ ↦ by ring_nf
  simp_rw [hpt, ← cfc_exp_sq_eq hA (θ ^ 2 / 2), cfc_eq_sum_eigenProj hA]
  rw [integral_finsetSum Finset.univ fun a _ ↦ (integrable_exp_clamp_gauss _ B hB).smul_const _,
    Matrix.le_iff, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun a _ ↦ ?_; rw [integral_smul_const, ← sub_smul]
  exact (eigenProj_posSemidef hA a).smul (sub_nonneg.mpr
    ((integral_exp_clamp_gauss_le (θ * hAH.eigenvalues a) hB).trans_eq
      (congrArg Real.exp (by ring))))

private def gaussMajorant (Q : ι → Matrix n n ℝ) (θ : ℝ) (x : ι → ℝ) : ℝ :=
  (Fintype.card n : ℝ) *
    ∏ i : ι, (Real.exp ((|θ| * ‖Q i‖) * x i) + Real.exp ((-(|θ| * ‖Q i‖)) * x i))

private lemma integrable_gaussMajorant (Q : ι → Matrix n n ℝ) (θ : ℝ) :
    Integrable (gaussMajorant Q θ) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (Integrable.fintype_prod fun i ↦ (integrable_exp_mul_gaussianReal (|θ| * ‖Q i‖)).add
    (integrable_exp_mul_gaussianReal (-(|θ| * ‖Q i‖)))).const_mul _

private lemma trace_exp_series_le_majorant (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) {x y : ι → ℝ}
    (hyx : ∀ i, |y i| ≤ |x i|) :
    ‖(exp (θ • symmMatrixSeries Q y)).trace‖ ≤ gaussMajorant Q θ x := by
  have hsymm := isSymm_smul (isSymm_symmMatrixSeries hQ y) θ
  rw [Real.norm_of_nonneg (trace_exp_nonneg hsymm)]
  have hnorm : ‖θ • symmMatrixSeries Q y‖ ≤ ∑ i : ι, (|θ| * ‖Q i‖) * |x i| := by
    rw [symmMatrixSeries_def, Finset.smul_sum]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hyx i) (abs_nonneg θ))
      (norm_nonneg (Q i))).trans_eq (by ring)
  refine (trace_exp_le_card_exp hsymm hnorm).trans ?_
  rw [Real.exp_sum, gaussMajorant]; gcongr with i
  rcases le_total 0 (x i) with hxi | hxi
  · rw [abs_of_nonneg hxi]; linarith [Real.exp_pos ((-(|θ| * ‖Q i‖)) * x i)]
  · rw [abs_of_nonpos hxi, mul_neg, ← neg_mul]; linarith [Real.exp_pos ((|θ| * ‖Q i‖) * x i)]

/-- **Gaussian matrix Laplace-transform bound on product space.** -/
theorem integral_trace_exp_gaussianMatrixSeries_pi_le (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) :
    ∫ x : ι → ℝ, (exp (θ • symmMatrixSeries Q x)).trace
      ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) ≤ (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace := by
  let μG : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let f (x : ι → ℝ) : ℝ := (exp (θ • symmMatrixSeries Q x)).trace
  let F (k : ℕ) (x : ι → ℝ) : ℝ := f (fun i ↦ clamp k (x i))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μG :=
    ((continuous_trace_exp_series Q θ).comp (continuous_pi fun i ↦
      (continuous_clamp k).comp (continuous_apply i))).aestronglyMeasurable
  have hF_le (k : ℕ) : ∫ x, F k x ∂μG ≤ (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace :=
    integral_trace_exp_bounded_pi_le (fun _ ↦ continuous_clamp k)
      (fun _ ↦ ae_of_all _ (abs_clamp_le_bound (Nat.cast_nonneg k))) hQ
      (fun i ↦ integral_exp_clamp_matrix_le (hQ i) (Nat.cast_nonneg k) θ)
  have hlim : ∀ᵐ x ∂μG, Tendsto (fun k : ℕ ↦ F k x) atTop (𝓝 (f x)) := by
    refine ae_of_all _ fun x ↦ tendsto_atTop_of_eventually_const (i₀ := ∑ i : ι, ⌈|x i|⌉₊)
      fun k hk ↦ ?_
    have hcl (i : ι) : clamp k (x i) = x i := clamp_eq_of_abs_le ((Nat.le_ceil |x i|).trans
      (by exact_mod_cast (Finset.single_le_sum (fun j _ ↦ Nat.zero_le ⌈|x j|⌉₊)
        (Finset.mem_univ i)).trans hk))
    simp only [F, hcl]
  exact le_of_tendsto' (tendsto_integral_of_dominated_convergence (gaussMajorant Q θ) hF_meas
    (integrable_gaussMajorant Q θ) (fun k ↦ ae_of_all _ fun x ↦
      trace_exp_series_le_majorant hQ θ fun i ↦ abs_clamp_le_abs (Nat.cast_nonneg k) (x i)) hlim)
    hF_le

/-- Scalar variance-proxy form of `integral_trace_exp_gaussianMatrixSeries_pi_le`. -/
theorem integral_trace_exp_gaussianMatrixSeries_pi_le_exp (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) :
    ∫ x : ι → ℝ, (exp (θ • symmMatrixSeries Q x)).trace ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2) :=
  (integral_trace_exp_gaussianMatrixSeries_pi_le hQ θ).trans (trace_exp_sum_sq_le_card_mul_exp hQ θ)

private lemma integrable_trace_exp_gaussian_pi (hQ : ∀ i, (Q i).IsSymm) (θ : ℝ) :
    Integrable (fun x : ι → ℝ ↦ (exp (θ • symmMatrixSeries Q x)).trace)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_gaussMajorant Q θ).mono' (continuous_trace_exp_series Q θ).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ trace_exp_series_le_majorant hQ θ fun _ ↦ le_rfl)

/-- Integrability of `(exp (θ • S_Q(ξ))).trace` for mutually independent standard Gaussian `ξ i`. -/
theorem integrable_trace_exp_symmGaussianSeries (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (θ : ℝ) :
    Integrable (fun ω ↦ (exp (θ • symmMatrixSeries Q (fun i ↦ ξ i ω))).trace) P :=
  (hindep.hasLaw_pi hlaw).integrable_fun_comp (integrable_trace_exp_gaussian_pi hQ θ)

/-- **Gaussian matrix Laplace-transform bound** for mutually independent standard Gaussian `ξ i`. -/
theorem integral_trace_exp_symmGaussianSeries_le
    (hQ : ∀ i, (Q i).IsSymm) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (θ : ℝ) :
    ∫ ω, (exp (θ • symmMatrixSeries Q (fun i ↦ ξ i ω))).trace ∂P ≤
      (exp ((θ ^ 2 / 2) • ∑ i, Q i * Q i)).trace := by
  change ∫ ω, ((fun x : ι → ℝ ↦ (exp (θ • symmMatrixSeries Q x)).trace) ∘ fun ω i ↦ ξ i ω) ω ∂P ≤ _
  rw [(hindep.hasLaw_pi hlaw).integral_comp (continuous_trace_exp_series Q θ).aestronglyMeasurable]
  exact integral_trace_exp_gaussianMatrixSeries_pi_le hQ θ

/-- Scalar variance-proxy form of `integral_trace_exp_symmGaussianSeries_le`. -/
theorem integral_trace_exp_gaussianMatrixSeries_le_exp
    (hQ : ∀ i, (Q i).IsSymm) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (θ : ℝ) :
    ∫ ω, (exp (θ • symmMatrixSeries Q (fun i ↦ ξ i ω))).trace ∂P ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2) :=
  (integral_trace_exp_symmGaussianSeries_le hQ hindep hlaw θ).trans
    (trace_exp_sum_sq_le_card_mul_exp hQ θ)
end LaplaceBounds

/-! ### 5. Tropp's Spectral-Norm Tail Bounds and Loewner Square Corollaries -/

section SpectralTails
variable {Ω ι n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [Fintype n] [DecidableEq n] {Q : ι → Matrix n n ℝ} {ξ : ι → Ω → ℝ} {v t s γ : ℝ}
private lemma exp_opNorm_le_trace_exp_add [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSymm) (θ : ℝ) :
    Real.exp (θ * ‖M‖) ≤ (exp (θ • M)).trace + (exp ((-θ) • M)).trace := by
  have hMH := isHermitian_iff_isSymm.mpr hM; let U : Matrix n n ℝ := hMH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have htr_cfc (c : ℝ) : (exp (c • M)).trace = ∑ a : n, Real.exp (c * hMH.eigenvalues a) := by
    rw [← cfc_exp_mul_eq hM c, hMH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose, trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    simp [Matrix.trace]
  rw [htr_cfc θ, htr_cfc (-θ), ← Finset.sum_add_distrib]
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun a : n ↦ ‖hMH.eigenvalues a‖₊)
  have hsup : ‖M‖ = |hMH.eigenvalues a₀| := by
    rw [hMH.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def, ha₀, coe_nnNorm, Real.norm_eq_abs]
  have hterm : Real.exp (θ * ‖M‖) ≤
      Real.exp (θ * hMH.eigenvalues a₀) + Real.exp (-θ * hMH.eigenvalues a₀) := by
    rw [hsup]; rcases le_total 0 (hMH.eigenvalues a₀) with ha | ha
    · rw [abs_of_nonneg ha]; linarith [Real.exp_pos (-θ * hMH.eigenvalues a₀)]
    · rw [abs_of_nonpos ha, mul_neg, ← neg_mul]; linarith [Real.exp_pos (θ * hMH.eigenvalues a₀)]
  exact hterm.trans (Finset.single_le_sum
    (f := fun a : n ↦ Real.exp (θ * hMH.eigenvalues a) + Real.exp (-θ * hMH.eigenvalues a))
    (fun _ _ ↦ by positivity) (Finset.mem_univ a₀))

private lemma tail_ge_mgf_pos {S : Ω → Matrix n n ℝ} (hSs : ∀ ω, (S ω).IsSymm) (hv : 0 < v)
    (ht : 0 < t) (hint : ∀ θ : ℝ, Integrable (fun ω ↦ (exp (θ • S ω)).trace) P)
    (hmgf : ∀ θ : ℝ, ∫ ω, (exp (θ • S ω)).trace ∂P ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * v / 2)) :
    P.real {ω | t ≤ ‖S ω‖} ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) := by
  by_cases hn : Nonempty n
  · let _ : Nonempty n := hn; set θ := t / v; have hθ : 0 ≤ θ := div_nonneg ht.le hv.le
    let Y (ω : Ω) : ℝ := (exp (θ • S ω)).trace + (exp ((-θ) • S ω)).trace
    have hY_nn : 0 ≤ᵐ[P] Y := ae_of_all _ fun ω ↦ add_nonneg
      (trace_exp_nonneg (isSymm_smul (hSs ω) θ)) (trace_exp_nonneg (isSymm_smul (hSs ω) (-θ)))
    have hsub : {ω | t ≤ ‖S ω‖} ⊆ {ω | Real.exp (θ * t) ≤ Y ω} := fun ω (hω : t ≤ _) ↦
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)).trans
        (exp_opNorm_le_trace_exp_add (hSs ω) θ)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hY_nn ((hint θ).add (hint (-θ)))
      (Real.exp (θ * t))
    have hint_le : ∫ ω, Y ω ∂P ≤ 2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * v / 2) := by
      rw [integral_add (hint θ) (hint (-θ))]
      have h1 := hmgf θ; have h2 := hmgf (-θ); rw [neg_sq] at h2; linarith
    refine ((le_div_iff₀' (Real.exp_pos _)).mpr
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
        (hmarkov.trans hint_le))).trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; simp only [θ]; field_simp [hv.ne']; ring
  · have _ : IsEmpty n := not_nonempty_iff.mp hn
    have hempty : {ω | t ≤ ‖S ω‖} = ∅ := by ext ω; simp [Subsingleton.elim (S ω) 0, not_le_of_gt ht]
    rw [hempty, measureReal_empty, Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul]

private lemma series_eq_zero_of_var_le_zero (hQ : ∀ i, (Q i).IsSymm) (hv0 : v ≤ 0)
    (hvar : symmMatrixVariance Q ≤ v) (x : ι → ℝ) : symmMatrixSeries Q x = 0 := by
  classical
  have hsum_zero : ∑ i, Q i * Q i = 0 := norm_le_zero_iff.mp (hvar.trans hv0)
  have hQi_zero (i : ι) : Q i = 0 := by
    have herase : ∑ j, Q j * Q j - Q i * Q i = ∑ j ∈ Finset.univ.erase i, Q j * Q j :=
      sub_eq_of_eq_add (Finset.sum_erase_add Finset.univ (fun j ↦ Q j * Q j)
        (Finset.mem_univ i)).symm
    have hle : Q i * Q i ≤ 0 := hsum_zero ▸ Matrix.le_iff.mpr
      (herase ▸ posSemidef_sum _ fun j _ ↦ posSemidef_mul_self (hQ j))
    have hn0 := opNorm_le_of_le_smul_one (posSemidef_mul_self (hQ i)) le_rfl (by simpa using hle)
    nth_rw 1 [← isHermitian_iff_isSymm.mpr (hQ i)] at hn0
    rw [l2_opNorm_conjTranspose_mul_self] at hn0
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (Q i)])
  simp [symmMatrixSeries_def, hQi_zero]

private lemma tail_ge_mgf [Nonempty n] (hQ : ∀ i, (Q i).IsSymm) {η : Ω → ι → ℝ} (hv : 0 < v)
    (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t)
    (hint : ∀ θ : ℝ, Integrable (fun ω ↦ (exp (θ • symmMatrixSeries Q (η ω))).trace) P)
    (hmgf : ∀ θ : ℝ, ∫ ω, (exp (θ • symmMatrixSeries Q (η ω))).trace ∂P ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2)) :
    P.real {ω | t ≤ ‖symmMatrixSeries Q (η ω)‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hcard : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]; exact (measureReal_le_one (μ := P)).trans (by linarith)
  · refine tail_ge_mgf_pos (fun _ ↦ isSymm_symmMatrixSeries hQ _) hv ht_pos hint fun θ ↦
      (hmgf θ).trans (by gcongr)

private lemma tail_gt_mgf (hQ : ∀ i, (Q i).IsSymm) {η : Ω → ι → ℝ} (hv : 0 ≤ v)
    (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t)
    (hint : ∀ θ : ℝ, Integrable (fun ω ↦ (exp (θ • symmMatrixSeries Q (η ω))).trace) P)
    (hmgf : ∀ θ : ℝ, ∫ ω, (exp (θ • symmMatrixSeries Q (η ω))).trace ∂P ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2)) :
    P.real {ω | t < ‖symmMatrixSeries Q (η ω)‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hempty : {ω | t < ‖symmMatrixSeries Q (η ω)‖} = ∅ := by
      ext ω; simp [series_eq_zero_of_var_le_zero hQ le_rfl hvar, not_lt_of_ge ht]
    rw [hempty, measureReal_empty]; positivity
  · by_cases hn : Nonempty n
    · let _ : Nonempty n := hn
      have hsub : {ω | t < ‖symmMatrixSeries Q (η ω)‖} ⊆ {ω | t ≤ ‖symmMatrixSeries Q (η ω)‖} :=
        fun _ (hω : t < _) ↦ le_of_lt hω
      exact (measureReal_mono hsub).trans (tail_ge_mgf hQ hv_pos hvar ht hint hmgf)
    · have _ : IsEmpty n := not_nonempty_iff.mp hn
      have hempty : {ω | t < ‖symmMatrixSeries Q (η ω)‖} = ∅ := by
        ext ω; simp [Subsingleton.elim (symmMatrixSeries Q (η ω)) 0, not_lt_of_ge ht]
      rw [hempty, measureReal_empty]; positivity

private lemma tail_not_sq_mgf (hQ : ∀ i, (Q i).IsSymm) {η : Ω → ι → ℝ} (hs : 0 ≤ s) (hγ : 0 < γ)
    (hsum : ∑ i, Q i * Q i ≤ s • (1 : Matrix n n ℝ))
    (hint : ∀ θ : ℝ, Integrable (fun ω ↦ (exp (θ • symmMatrixSeries Q (η ω))).trace) P)
    (hmgf : ∀ θ : ℝ, ∫ ω, (exp (θ • symmMatrixSeries Q (η ω))).trace ∂P ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * symmMatrixVariance Q / 2)) :
    P.real {ω | ¬ (symmMatrixSeries Q (η ω) * symmMatrixSeries Q (η ω) ≤
      (γ * s) • (1 : Matrix n n ℝ))} ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-γ / 2) := by
  have hvar := symmMatrixVariance_le_of_sum_sq_le_smul_one hQ hs hsum
  have hset : {ω | ¬ (symmMatrixSeries Q (η ω) * symmMatrixSeries Q (η ω) ≤
      (γ * s) • (1 : Matrix n n ℝ))} = {ω | Real.sqrt (γ * s) < ‖symmMatrixSeries Q (η ω)‖} := by
    ext ω; change ¬ (symmMatrixSeries Q (η ω) * symmMatrixSeries Q (η ω) ≤ _) ↔
      Real.sqrt (γ * s) < ‖symmMatrixSeries Q (η ω)‖
    rw [mul_self_le_smul_one_iff_opNorm_le_sqrt (isSymm_symmMatrixSeries hQ _)
      (mul_nonneg hγ.le hs), not_le]
  rw [hset]; rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hempty : {ω | Real.sqrt (γ * 0) < ‖symmMatrixSeries Q (η ω)‖} = ∅ := by
      ext ω; simp [series_eq_zero_of_var_le_zero hQ le_rfl hvar]
    rw [hempty, measureReal_empty]; positivity
  · refine (tail_gt_mgf hQ hs hvar (Real.sqrt_nonneg _) hint hmgf).trans_eq ?_
    congr 2; rw [Real.sq_sqrt (mul_nonneg hγ.le hs)]; field_simp [hs_pos.ne']

/-- **Tropp's Rademacher matrix Khintchine tail bound (`t < ‖S(ξ)‖`)** for `0 ≤ v`, `0 ≤ t`. -/
theorem measureReal_opNorm_rademacherMatrixSeries_gt_le (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P)
    (hv : 0 ≤ v) (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t) :
    P.real {ω | t < ‖symmMatrixSeries Q (fun i ↦ ξ i ω)‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) :=
  tail_gt_mgf hQ hv hvar ht (integrable_trace_exp_rademacherMatrixSeries hQ hindep hlaw)
    (integral_trace_exp_rademacherMatrixSeries_le_exp hQ hindep hlaw)

/-- **Tropp's Rademacher matrix Khintchine tail bound (`t ≤ ‖S(ξ)‖`)** for `[Nonempty n]`. -/
theorem measureReal_opNorm_rademacherMatrixSeries_ge_le [Nonempty n] (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P)
    (hv : 0 < v) (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖symmMatrixSeries Q (fun i ↦ ξ i ω)‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) :=
  tail_ge_mgf hQ hv hvar ht (integrable_trace_exp_rademacherMatrixSeries hQ hindep hlaw)
    (integral_trace_exp_rademacherMatrixSeries_le_exp hQ hindep hlaw)

/-- Product-space specialization of `measureReal_opNorm_rademacherMatrixSeries_ge_le`. -/
theorem measureReal_opNorm_rademacherMatrixSeries_pi_ge_le [Nonempty n] (hQ : ∀ i, (Q i).IsSymm)
    (hv : 0 < v) (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ rademacherMeasure).real {x | t ≤ ‖symmMatrixSeries Q x‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) :=
  tail_ge_mgf (η := id) hQ hv hvar ht (integrable_trace_exp_rademacher_pi hQ)
    (integral_trace_exp_rademacherMatrixSeries_pi_le_exp hQ)

/-- **Tropp's Gaussian matrix Khintchine tail bound (`t < ‖S(ξ)‖`)** for `0 ≤ v`, `0 ≤ t`. -/
theorem measureReal_opNorm_gaussianMatrixSeries_gt_le (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hv : 0 ≤ v) (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t) :
    P.real {ω | t < ‖symmMatrixSeries Q (fun i ↦ ξ i ω)‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) :=
  tail_gt_mgf hQ hv hvar ht (integrable_trace_exp_symmGaussianSeries hQ hindep hlaw)
    (integral_trace_exp_gaussianMatrixSeries_le_exp hQ hindep hlaw)

/-- **Tropp's Gaussian matrix Khintchine tail bound (`t ≤ ‖S(ξ)‖`)** for `[Nonempty n]`. -/
theorem measureReal_opNorm_symmGaussianSeries_ge_le [Nonempty n] (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hv : 0 < v) (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖symmMatrixSeries Q (fun i ↦ ξ i ω)‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) :=
  tail_ge_mgf hQ hv hvar ht (integrable_trace_exp_symmGaussianSeries hQ hindep hlaw)
    (integral_trace_exp_gaussianMatrixSeries_le_exp hQ hindep hlaw)

/-- Product-space specialization of `measureReal_opNorm_symmGaussianSeries_ge_le`. -/
theorem measureReal_opNorm_gaussianMatrixSeries_pi_ge_le [Nonempty n] (hQ : ∀ i, (Q i).IsSymm)
    (hv : 0 < v) (hvar : symmMatrixVariance Q ≤ v) (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {x | t ≤ ‖symmMatrixSeries Q x‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * v)) :=
  tail_ge_mgf (η := id) hQ hv hvar ht (integrable_trace_exp_gaussian_pi hQ)
    (integral_trace_exp_gaussianMatrixSeries_pi_le_exp hQ)

/-- **Loewner square tail bound for Rademacher matrix series.** -/
theorem measureReal_not_sq_rademacherMatrixSeries_le (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P)
    (hs : 0 ≤ s) (hγ : 0 < γ) (hsum : ∑ i, Q i * Q i ≤ s • (1 : Matrix n n ℝ)) :
    P.real {ω | ¬ (symmMatrixSeries Q (fun i ↦ ξ i ω) * symmMatrixSeries Q (fun i ↦ ξ i ω) ≤
      (γ * s) • (1 : Matrix n n ℝ))} ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-γ / 2) :=
  tail_not_sq_mgf hQ hs hγ hsum (integrable_trace_exp_rademacherMatrixSeries hQ hindep hlaw)
    (integral_trace_exp_rademacherMatrixSeries_le_exp hQ hindep hlaw)

/-- Product-space specialization of `measureReal_not_sq_rademacherMatrixSeries_le`. -/
theorem measureReal_not_sq_rademacherMatrixSeries_pi_le (hQ : ∀ i, (Q i).IsSymm)
    (hs : 0 ≤ s) (hγ : 0 < γ) (hsum : ∑ i, Q i * Q i ≤ s • (1 : Matrix n n ℝ)) :
    (Measure.pi fun _ : ι ↦ rademacherMeasure).real {x | ¬ (symmMatrixSeries Q x *
      symmMatrixSeries Q x ≤ (γ * s) • (1 : Matrix n n ℝ))} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-γ / 2) :=
  tail_not_sq_mgf (η := id) hQ hs hγ hsum (integrable_trace_exp_rademacher_pi hQ)
    (integral_trace_exp_rademacherMatrixSeries_pi_le_exp hQ)

/-- **Loewner square tail bound for Gaussian matrix series.** -/
theorem measureReal_not_sq_gaussianMatrixSeries_le (hQ : ∀ i, (Q i).IsSymm)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hs : 0 ≤ s) (hγ : 0 < γ) (hsum : ∑ i, Q i * Q i ≤ s • (1 : Matrix n n ℝ)) :
    P.real {ω | ¬ (symmMatrixSeries Q (fun i ↦ ξ i ω) * symmMatrixSeries Q (fun i ↦ ξ i ω) ≤
      (γ * s) • (1 : Matrix n n ℝ))} ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-γ / 2) :=
  tail_not_sq_mgf hQ hs hγ hsum (integrable_trace_exp_symmGaussianSeries hQ hindep hlaw)
    (integral_trace_exp_gaussianMatrixSeries_le_exp hQ hindep hlaw)

/-- Product-space specialization of `measureReal_not_sq_gaussianMatrixSeries_le`. -/
theorem measureReal_not_sq_gaussianMatrixSeries_pi_le (hQ : ∀ i, (Q i).IsSymm)
    (hs : 0 ≤ s) (hγ : 0 < γ) (hsum : ∑ i, Q i * Q i ≤ s • (1 : Matrix n n ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {x | ¬ (symmMatrixSeries Q x *
      symmMatrixSeries Q x ≤ (γ * s) • (1 : Matrix n n ℝ))} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-γ / 2) :=
  tail_not_sq_mgf (η := id) hQ hs hγ hsum (integrable_trace_exp_gaussian_pi hQ)
    (integral_trace_exp_gaussianMatrixSeries_pi_le_exp hQ)
end SpectralTails

/-! ### 6. Concrete `2 × 2` Witnesses and Variance-Scaling Sharpness -/

section Witnesses
private def pauliPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
  | 1 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

private lemma norm_smul_one_fin_two (c : ℝ) : ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
  rw [show c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun _ : Fin 2 ↦ c) by
    ext a b; fin_cases a <;> fin_cases b <;> simp, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun _ ↦ by simp) ?_
  have h0 := norm_le_pi_norm (fun _ : Fin 2 ↦ c) 0; rwa [Real.norm_eq_abs] at h0

/-- **Non-commuting `2 × 2` Rademacher matrix series witness** on Pauli matrices. -/
theorem rademacherMatrixSeries_witness_fin_two :
    ∃ Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, (∀ i, (Q i).IsSymm) ∧ Q 0 * Q 1 ≠ Q 1 * Q 0 ∧
      symmMatrixVariance Q = 2 ∧ ∫ x : Fin 2 → ℝ, (exp ((1 : ℝ) • symmMatrixSeries Q x)).trace
        ∂Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure) ≤ 2 * Real.exp 1 ∧
      (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure).real {x | (2 : ℝ) ≤ ‖symmMatrixSeries Q x‖} ≤
        4 * Real.exp (-1) := by
  have hsymm : ∀ i, (pauliPair i).IsSymm := fun i ↦ by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl
  have hnc : pauliPair 0 * pauliPair 1 ≠ pauliPair 1 * pauliPair 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [pauliPair, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hvar : symmMatrixVariance pauliPair = 2 := by
    have hsum : ∑ i : Fin 2, pauliPair i * pauliPair i = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      by ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauliPair, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [symmMatrixVariance_def, hsum, norm_smul_one_fin_two]; norm_num
  refine ⟨pauliPair, hsymm, hnc, hvar, ?_, ?_⟩
  · have hm := integral_trace_exp_rademacherMatrixSeries_pi_le_exp hsymm 1
    rw [hvar, Fintype.card_fin] at hm; simpa using hm
  · have ht := measureReal_opNorm_rademacherMatrixSeries_pi_ge_le hsymm (v := 2) (t := 2)
      (by norm_num) (le_of_eq hvar) (by norm_num)
    rw [Fintype.card_fin] at ht; exact ht.trans_eq (by norm_num)

/-- **Sharpness of linear variance scaling** in `exp (-t ^ 2 / (2 * v))`. -/
theorem counterexample_rademacherMatrixSeries_variance_scaling :
    ∃ (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (v t : ℝ),
      (∀ i, (Q i).IsSymm) ∧ 0 < v ∧ symmMatrixVariance Q ≤ v ∧ 0 ≤ t ∧
      2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-t ^ 2 / (2 * v ^ 2)) <
        (Measure.pi fun _ : Fin 1 ↦ rademacherMeasure).real {x | t ≤ ‖symmMatrixSeries Q x‖} := by
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 4 : ℝ) • 1
  have hsymm : ∀ i, (Q i).IsSymm := fun _ ↦ isSymm_smul isSymm_one _
  have hvar : symmMatrixVariance Q ≤ 1 / 16 := by
    have hsum : ∑ i : Fin 1, Q i * Q i = (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [Q, smul_smul]; norm_num
    rw [symmMatrixVariance_def, hsum, norm_smul_one_fin_two]; norm_num
  refine ⟨Q, 1 / 16, 1 / 4, hsymm, by norm_num, hvar, by norm_num, ?_⟩
  let μR := Measure.pi fun _ : Fin 1 ↦ rademacherMeasure
  have hae : ∀ᵐ x : Fin 1 → ℝ ∂μR, (1 / 4 : ℝ) ≤ ‖symmMatrixSeries Q x‖ := by
    filter_upwards [(measurePreserving_eval (fun _ : Fin 1 ↦ rademacherMeasure)
      0).quasiMeasurePreserving.ae (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        Measure.map_id)] with x hx
    have hnorm : ‖symmMatrixSeries Q x‖ = |x 0 * (1 / 4)| := by
      rw [show symmMatrixSeries Q x = (x 0 * (1 / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        simp [symmMatrixSeries_def, Q, smul_smul], norm_smul_one_fin_two]
    rw [hnorm]; rcases hx with hx1 | hx1 <;> (change x 0 = _ at hx1; rw [hx1]; norm_num)
  have hprob1 : μR.real {x | (1 / 4 : ℝ) ≤ ‖symmMatrixSeries Q x‖} = 1 := by
    rw [measureReal_def, measure_congr (ae_eq_univ.mpr hae), measure_univ, ENNReal.toReal_one]
  rw [hprob1, Fintype.card_fin]
  have hexp8 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hexp_arg : -(1 / 4 : ℝ) ^ 2 / (2 * (1 / 16 : ℝ) ^ 2) = -8 := by norm_num
  rw [Nat.cast_ofNat, hexp_arg, Real.exp_neg, show 2 * (2 : ℝ) * (Real.exp 8)⁻¹ = 4 / Real.exp 8
    by ring, div_lt_one (Real.exp_pos 8)]; linarith
end Witnesses

end ProbabilityTheory
