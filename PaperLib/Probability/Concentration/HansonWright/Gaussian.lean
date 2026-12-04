module

public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.Concentration.HansonWright.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sharp Gaussian Hanson–Wright Inequalities

Sharp `(2 * ∑∑ A i j ^ 2, 2 * ‖A‖₊)` two-sided sub-gamma MGF bounds and `1/8`-constant
Rudelson–Vershynin Hanson–Wright tail inequalities for arbitrary (possibly non-symmetric) square
real matrices evaluated on independent standard real Gaussian coordinates or `stdGaussian` vectors:

1. **Coordinate-to-Euclidean Gaussian bridge**:
   `ProbabilityTheory.hasLaw_toLp_stdGaussian_of_iIndepFun` equips an independent family
   `Z : n → Ω → ℝ` with `Z i ~ N(0, 1)` with its joint law `stdGaussian (EuclideanSpace ℝ n)` via
   `WithLp.toLp 2`.
2. **Sharp two-sided sub-gamma MGF bounds for arbitrary matrices**: symmetrizing
   `S = (1 / 2) • (A + Aᵀ)` preserves quadratic forms and traces while contracting both Frobenius
   and Euclidean operator norms, transferring the exact spectral MGF bound of
   `GaussianQuadraticForm` from symmetric matrices to arbitrary `A : Matrix n n ℝ`.
3. **Explicit `1/8`-constant Gaussian Hanson–Wright tail bounds**: both `v₀, c₀` majorized bounds
   (handling `A = 0` cleanly without division by zero) and exact `(∑∑ A i j ^ 2, ‖A‖)` two-regime
   `min`-exponent bounds with constant `1 / 8`, in one-sided (`≤` and `<`) and two-sided forms.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for non-diagonal and diagonal
   Gaussian quadratic forms.

## Main declarations

* `ProbabilityTheory.hasLaw_toLp_stdGaussian_of_iIndepFun`.
* `ProbabilityTheory.HasLaw.hasTwoSidedSubGammaMGF_inner_sub_trace_stdGaussian`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian_sharp`,
  `ProbabilityTheory.hasSubGammaMGF_quadForm_sub_trace_gaussian_sharp`.
* `ProbabilityTheory.HasLaw.measureReal_inner_sub_trace_ge_le_stdGaussian_of_bounds`,
  `ProbabilityTheory.HasLaw.measureReal_inner_sub_trace_gt_le_stdGaussian_of_bounds`,
  `ProbabilityTheory.HasLaw.measureReal_abs_inner_sub_trace_ge_le_stdGaussian_of_bounds`,
  `ProbabilityTheory.measureReal_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds`,
  `ProbabilityTheory.measureReal_quadForm_sub_trace_gt_le_gaussian_sharp_of_bounds`,
  `ProbabilityTheory.measureReal_abs_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds`,
  `ProbabilityTheory.measureReal_quadForm_sub_trace_ge_le_gaussian_sharp`,
  `ProbabilityTheory.measureReal_quadForm_sub_trace_gt_le_gaussian_sharp`,
  `ProbabilityTheory.measureReal_abs_quadForm_sub_trace_ge_le_gaussian_sharp`.
* `ProbabilityTheory.gaussian_hansonWright_sharp_finTwo_witness`,
  `ProbabilityTheory.gaussian_hansonWright_sharp_diagonal_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace ProbabilityTheory

section Helpers

private lemma sum_sq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ ∑ i : n, ∑ j : n, A i j ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sq_pos_of_ne_zero {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A ≠ 0) :
    0 < ∑ i : n, ∑ j : n, A i j ^ 2 := by
  by_contra hle
  push Not at hle
  apply hA
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).mp (le_antisymm hle (sum_sq_nonneg A)) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j
    (Finset.mem_univ j))

private lemma exp_neg_two_bernstein_le {v c t : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (2 * v + 2 * c * t))) ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v) (t / c)) := by
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_mul, neg_le_neg_iff]
  rcases le_total (c * t) v with hcv | hvc
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((le_of_eq (show (1 / 8 : ℝ) * (t ^ 2 / v) = t ^ 2 / (8 * v) by ring)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)))
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
        ((le_of_eq (show (1 / 8 : ℝ) * (t / c) = t ^ 2 / (8 * c * t) by field_simp)).trans
          (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)))

private lemma symmetrize_isHermitian {n : Type*} (A : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma symmetrize_trace {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ)).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma symmetrize_inner_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, ((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin x⟫ = ⟪x, A.toEuclideanLin x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.sum_mul]
  have hswap : ∑ i : n, ∑ j : n, A j i * x.ofLp j * x.ofLp i =
      ∑ i : n, ∑ j : n, A i j * x.ofLp j * x.ofLp i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc ∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (A i j + A j i) * x.ofLp j * x.ofLp i
      = (1 / 2 : ℝ) * ((∑ i : n, ∑ j : n, A i j * x.ofLp j * x.ofLp i) +
          ∑ i : n, ∑ j : n, A j i * x.ofLp j * x.ofLp i) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
    _ = ∑ i : n, ∑ j : n, A i j * x.ofLp j * x.ofLp i := by rw [hswap]; ring

private lemma symmetrize_trace_mul_self_le {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (((1 / 2 : ℝ) • (A + Aᵀ)) * ((1 / 2 : ℝ) • (A + Aᵀ))).trace ≤
      ∑ i : n, ∑ j : n, A i j ^ 2 := by
  let S := (1 / 2 : ℝ) • (A + Aᵀ)
  rw [(symmetrize_isHermitian A).trace_mul_self_eq_sum_sq]
  calc ∑ i : n, ∑ j : n, S i j ^ 2
      ≤ ∑ i : n, ∑ j : n, (A i j ^ 2 + A j i ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
          nlinarith [sq_nonneg (A i j - A j i)]
    _ = ∑ i : n, ∑ j : n, A i j ^ 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        rw [Finset.sum_comm (f := fun i j ↦ A j i ^ 2)]
        ring

private lemma symmetrize_l2_opNorm_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ‖(1 / 2 : ℝ) • (A + Aᵀ)‖ ≤ ‖A‖ := by
  have htrans : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  calc ‖(1 / 2 : ℝ) • (A + Aᵀ)‖ = (1 / 2 : ℝ) * ‖A + Aᵀ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖Aᵀ‖) := by gcongr; exact norm_add_le _ _
    _ = ‖A‖ := by rw [htrans]; ring

private lemma quadForm_eq_inner_toEuclideanLin {n Ω : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Z : n → Ω → ℝ) (ω : Ω) :
    quadForm A Z ω =
      ⟪WithLp.toLp 2 (fun i ↦ Z i ω), A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Z i ω))⟫ := by
  rw [quadForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Helpers

/-! ### 1. Coordinate-to-Euclidean Bridge and Sharp Sub-Gamma MGF Bounds -/

section SubGammaMGF

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}

omit [DecidableEq n] in
/-- **Coordinate-to-Euclidean standard Gaussian law bridge**: mutually independent coordinates
`Z : n → Ω → ℝ` with `HasLaw (Z i) (gaussianReal 0 1) P` assemble via `WithLp.toLp 2` into a
random vector with law `stdGaussian (EuclideanSpace ℝ n)`. -/
theorem hasLaw_toLp_stdGaussian_of_iIndepFun {Z : n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) (stdGaussian (EuclideanSpace ℝ n)) P := by
  classical
  have hmeas_vec : AEMeasurable (fun ω i ↦ Z i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hZ i).aemeasurable
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) := by fun_prop
  refine ⟨hmeas_toLp.comp_aemeasurable hmeas_vec, ?_⟩
  have hpi : P.map (fun ω i ↦ Z i ω) = Measure.pi fun _ : n ↦ gaussianReal 0 1 := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable]
    congr 1; funext i; exact (hZ i).map_eq
  have hstd : stdGaussian (EuclideanSpace ℝ n) =
      (Measure.pi fun _ : n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun n ℝ)]
    congr 1; funext g; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  change P.map (WithLp.toLp 2 ∘ fun ω i ↦ Z i ω) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas_toLp.aemeasurable hmeas_vec, hpi, hstd]

/-- **Sharp two-sided sub-gamma MGF bound for arbitrary Gaussian quadratic forms (`stdGaussian`
vector form)**: for any `g` with law `stdGaussian (EuclideanSpace ℝ n)` under `P` and any
(possibly non-symmetric) square matrix `A : Matrix n n ℝ`, `ω ↦ ⟪g ω, A.toEuclideanLin (g ω)⟫
- A.trace` satisfies `HasTwoSidedSubGammaMGF` with parameters `(2 * ∑∑ A i j ^ 2, 2 * ‖A‖₊)`. -/
theorem HasLaw.hasTwoSidedSubGammaMGF_inner_sub_trace_stdGaussian
    {g : Ω → EuclideanSpace ℝ n} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ n)) P)
    (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ⟪g ω, A.toEuclideanLin (g ω)⟫ - A.trace)
      (2 * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2)) (2 * ‖A‖₊) P := by
  let S : Matrix n n ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hbase := hg.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    (symmetrize_isHermitian A)
  have hcongr : (fun ω ↦ ⟪g ω, S.toEuclideanLin (g ω)⟫ - S.trace) =
      fun ω ↦ ⟪g ω, A.toEuclideanLin (g ω)⟫ - A.trace := by
    funext ω
    dsimp only [S]
    rw [symmetrize_inner_toEuclideanLin A (g ω), symmetrize_trace A]
  rw [hcongr] at hbase
  refine hbase.mono ?_ ?_
  · refine mul_le_mul_of_nonneg_left (Real.toNNReal_mono (symmetrize_trace_mul_self_le A))
      zero_le_two
  · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact_mod_cast symmetrize_l2_opNorm_le A

/-- **Sharp two-sided sub-gamma MGF bound for Gaussian quadratic forms**: for mutually independent
`Z : n → Ω → ℝ` with `Z i ~ gaussianReal 0 1` and any matrix `A : Matrix n n ℝ`, the centered
quadratic form `ω ↦ quadForm A Z ω - A.trace` satisfies `HasTwoSidedSubGammaMGF` with parameters
`(2 * ∑∑ A i j ^ 2, 2 * ‖A‖₊)`. -/
theorem hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian_sharp {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A Z ω - A.trace)
      (2 * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2)) (2 * ‖A‖₊) P := by
  have hvec := (hasLaw_toLp_stdGaussian_of_iIndepFun hindep hZ)
    |>.hasTwoSidedSubGammaMGF_inner_sub_trace_stdGaussian A
  refine hvec.congr (.of_forall fun ω ↦ ?_)
  simp [quadForm_eq_inner_toEuclideanLin]

/-- **Sharp right-tail sub-gamma MGF bound for Gaussian quadratic forms** with parameters
`(2 * ∑∑ A i j ^ 2, 2 * ‖A‖₊)`. -/
theorem hasSubGammaMGF_quadForm_sub_trace_gaussian_sharp {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ) :
    HasSubGammaMGF (fun ω ↦ quadForm A Z ω - A.trace)
      (2 * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2)) (2 * ‖A‖₊) P :=
  (hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian_sharp hindep hZ A).right

end SubGammaMGF

/-! ### 2. Explicit `1/8`-Constant Gaussian Hanson–Wright Tail Inequalities -/

section TailBounds

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}

/-- **Sharp `1/8`-constant one-sided weak Gaussian Hanson–Wright inequality (`stdGaussian` form
with majorants)**: allows any positive upper bounds `v₀ ≥ ∑∑ A i j ^ 2` and `c₀ ≥ ‖A‖`,
remaining valid when `A = 0`. -/
theorem HasLaw.measureReal_inner_sub_trace_ge_le_stdGaussian_of_bounds
    {g : Ω → EuclideanSpace ℝ n} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ n)) P)
    (A : Matrix n n ℝ) {v₀ c₀ t : ℝ} (hv₀ : 0 < v₀) (hc₀ : 0 < c₀)
    (hAv : ∑ i : n, ∑ j : n, A i j ^ 2 ≤ v₀) (hAc : ‖A‖ ≤ c₀) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ⟪g ω, A.toEuclideanLin (g ω)⟫ - A.trace} ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v₀) (t / c₀)) := by
  have hsg := (hg.hasTwoSidedSubGammaMGF_inner_sub_trace_stdGaussian A).right.mono
    (mul_le_mul_of_nonneg_left (Real.toNNReal_mono hAv) zero_le_two)
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mp
      (show ((‖A‖₊ : ℝ) ≤ (Real.toNNReal c₀ : ℝ)) by
        rw [coe_nnNorm, Real.coe_toNNReal c₀ hc₀.le]; exact hAc)) zero_le_two)
  have htail := hsg.measureReal_ge_le ht
  push_cast at htail
  rw [Real.coe_toNNReal _ hv₀.le, Real.coe_toNNReal _ hc₀.le] at htail
  exact htail.trans (exp_neg_two_bernstein_le hv₀ hc₀ ht)

/-- **Sharp `1/8`-constant one-sided strict Gaussian Hanson–Wright inequality (`stdGaussian` form
with majorants)**. -/
theorem HasLaw.measureReal_inner_sub_trace_gt_le_stdGaussian_of_bounds
    {g : Ω → EuclideanSpace ℝ n} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ n)) P)
    (A : Matrix n n ℝ) {v₀ c₀ t : ℝ} (hv₀ : 0 < v₀) (hc₀ : 0 < c₀)
    (hAv : ∑ i : n, ∑ j : n, A i j ^ 2 ≤ v₀) (hAc : ‖A‖ ≤ c₀) (ht : 0 ≤ t) :
    P.real {ω | t < ⟪g ω, A.toEuclideanLin (g ω)⟫ - A.trace} ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v₀) (t / c₀)) := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (hg.measureReal_inner_sub_trace_ge_le_stdGaussian_of_bounds A hv₀ hc₀ hAv hAc ht)

/-- **Sharp `1/8`-constant two-sided Gaussian Hanson–Wright inequality (`stdGaussian` form with
majorants)**. -/
theorem HasLaw.measureReal_abs_inner_sub_trace_ge_le_stdGaussian_of_bounds
    {g : Ω → EuclideanSpace ℝ n} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ n)) P)
    (A : Matrix n n ℝ) {v₀ c₀ t : ℝ} (hv₀ : 0 < v₀) (hc₀ : 0 < c₀)
    (hAv : ∑ i : n, ∑ j : n, A i j ^ 2 ≤ v₀) (hAc : ‖A‖ ≤ c₀) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |⟪g ω, A.toEuclideanLin (g ω)⟫ - A.trace|} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v₀) (t / c₀)) := by
  have hsg := (hg.hasTwoSidedSubGammaMGF_inner_sub_trace_stdGaussian A).mono
    (mul_le_mul_of_nonneg_left (Real.toNNReal_mono hAv) zero_le_two)
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mp
      (show ((‖A‖₊ : ℝ) ≤ (Real.toNNReal c₀ : ℝ)) by
        rw [coe_nnNorm, Real.coe_toNNReal c₀ hc₀.le]; exact hAc)) zero_le_two)
  have htail := hsg.measureReal_abs_ge_le ht
  push_cast at htail
  rw [Real.coe_toNNReal _ hv₀.le, Real.coe_toNNReal _ hc₀.le] at htail
  exact htail.trans (mul_le_mul_of_nonneg_left (exp_neg_two_bernstein_le hv₀ hc₀ ht) zero_le_two)

/-- **Sharp `1/8`-constant one-sided weak Gaussian Hanson–Wright inequality (coordinate form with
majorants)**. -/
theorem measureReal_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ)
    {v₀ c₀ t : ℝ} (hv₀ : 0 < v₀) (hc₀ : 0 < c₀)
    (hAv : ∑ i : n, ∑ j : n, A i j ^ 2 ≤ v₀) (hAc : ‖A‖ ≤ c₀) (ht : 0 ≤ t) :
    P.real {ω | t ≤ quadForm A Z ω - A.trace} ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v₀) (t / c₀)) := by
  have htail := (hasLaw_toLp_stdGaussian_of_iIndepFun hindep hZ)
    |>.measureReal_inner_sub_trace_ge_le_stdGaussian_of_bounds A hv₀ hc₀ hAv hAc ht
  refine (le_of_eq (congrArg P.real (Set.ext fun ω ↦ ?_))).trans htail
  simp [quadForm_eq_inner_toEuclideanLin]

/-- **Sharp `1/8`-constant one-sided strict Gaussian Hanson–Wright inequality (coordinate form with
majorants)**. -/
theorem measureReal_quadForm_sub_trace_gt_le_gaussian_sharp_of_bounds {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ)
    {v₀ c₀ t : ℝ} (hv₀ : 0 < v₀) (hc₀ : 0 < c₀)
    (hAv : ∑ i : n, ∑ j : n, A i j ^ 2 ≤ v₀) (hAc : ‖A‖ ≤ c₀) (ht : 0 ≤ t) :
    P.real {ω | t < quadForm A Z ω - A.trace} ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v₀) (t / c₀)) := by
  have htail := (hasLaw_toLp_stdGaussian_of_iIndepFun hindep hZ)
    |>.measureReal_inner_sub_trace_gt_le_stdGaussian_of_bounds A hv₀ hc₀ hAv hAc ht
  refine (le_of_eq (congrArg P.real (Set.ext fun ω ↦ ?_))).trans htail
  simp [quadForm_eq_inner_toEuclideanLin]

/-- **Sharp `1/8`-constant two-sided Gaussian Hanson–Wright inequality (coordinate form with
majorants)**. -/
theorem measureReal_abs_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (A : Matrix n n ℝ)
    {v₀ c₀ t : ℝ} (hv₀ : 0 < v₀) (hc₀ : 0 < c₀)
    (hAv : ∑ i : n, ∑ j : n, A i j ^ 2 ≤ v₀) (hAc : ‖A‖ ≤ c₀) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A Z ω - A.trace|} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / v₀) (t / c₀)) := by
  have htail := (hasLaw_toLp_stdGaussian_of_iIndepFun hindep hZ)
    |>.measureReal_abs_inner_sub_trace_ge_le_stdGaussian_of_bounds
      A hv₀ hc₀ hAv hAc ht
  refine (le_of_eq (congrArg P.real (Set.ext fun ω ↦ ?_))).trans htail
  simp [quadForm_eq_inner_toEuclideanLin]

/-- **Sharp `1/8`-constant one-sided weak Gaussian Hanson–Wright inequality** for nonzero matrices
`A : Matrix n n ℝ` and mutually independent standard Gaussian coordinates `Z : n → Ω → ℝ`. -/
theorem measureReal_quadForm_sub_trace_ge_le_gaussian_sharp {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {A : Matrix n n ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ quadForm A Z ω - A.trace} ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / ∑ i : n, ∑ j : n, A i j ^ 2) (t / ‖A‖)) :=
  measureReal_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds hindep hZ A
    (sum_sq_pos_of_ne_zero hA) (norm_pos_iff.mpr hA) le_rfl le_rfl ht

/-- **Sharp `1/8`-constant one-sided strict Gaussian Hanson–Wright inequality** for nonzero matrices
`A : Matrix n n ℝ` and mutually independent standard Gaussian coordinates `Z : n → Ω → ℝ`. -/
theorem measureReal_quadForm_sub_trace_gt_le_gaussian_sharp {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {A : Matrix n n ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < quadForm A Z ω - A.trace} ≤
      Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / ∑ i : n, ∑ j : n, A i j ^ 2) (t / ‖A‖)) :=
  measureReal_quadForm_sub_trace_gt_le_gaussian_sharp_of_bounds hindep hZ A
    (sum_sq_pos_of_ne_zero hA) (norm_pos_iff.mpr hA) le_rfl le_rfl ht

/-- **Sharp `1/8`-constant two-sided Gaussian Hanson–Wright inequality** for nonzero matrices
`A : Matrix n n ℝ` and mutually independent standard Gaussian coordinates `Z : n → Ω → ℝ`. -/
theorem measureReal_abs_quadForm_sub_trace_ge_le_gaussian_sharp {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {A : Matrix n n ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A Z ω - A.trace|} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * min (t ^ 2 / ∑ i : n, ∑ j : n, A i j ^ 2) (t / ‖A‖)) :=
  measureReal_abs_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds hindep hZ A
    (sum_sq_pos_of_ne_zero hA) (norm_pos_iff.mpr hA) le_rfl le_rfl ht

end TailBounds

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete non-symmetric `Fin 2` non-vacuity and sharpness witness**: on `(Fin 2 → ℝ)` under
the standard bivariate Gaussian product measure `γ₂`, the non-symmetric upper-triangular matrix
`A = Matrix.of (fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = j then 1 else 0)` has `A ≠ 0`,
`∑∑ A i j ^ 2 = 6`, `‖A‖ ≤ √6`, and satisfies the sharp `1/8` one-sided bound at `t = 4`, which
is strictly tighter than the decoupled `1/128` bound. -/
theorem gaussian_hansonWright_sharp_finTwo_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Z : Fin 2 → Ω → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧ iIndepFun Z P ∧
        (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) ∧ A ≠ 0 ∧ A ≠ Aᵀ ∧
        P.real {ω | 4 ≤ quadForm A Z ω - A.trace} ≤
          Real.exp (-(1 / 8 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) ∧
        Real.exp (-(1 / 8 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) <
          2 * Real.exp (-(1 / 128 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = j then 1 else 0
  have hind : iIndepFun Z P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ (i : Fin 2) : HasLaw (Z i) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hA0 : A ≠ 0 := by
    intro h
    have := congr_fun (congr_fun h 0) 0
    simp [A] at this
  have hAn : A ≠ Aᵀ := by
    intro h
    have := congr_fun (congr_fun h 0) 1
    simp [A] at this
  have htail := measureReal_quadForm_sub_trace_ge_le_gaussian_sharp hind hZ hA0 (t := 4)
    (by norm_num)
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 = 6 := by
    simp [A, Fin.sum_univ_two]
    norm_num
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hmin_pos : 0 < min ((4 : ℝ) ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖) :=
    lt_min (by rw [hfrob]; norm_num) (div_pos (by norm_num) hnorm_pos)
  have hlt : Real.exp (-(1 / 8 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) <
      2 * Real.exp (-(1 / 128 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) := by
    have hexp : Real.exp (-(1 / 8 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) <
        Real.exp (-(1 / 128 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-(1 / 128 : ℝ) * min (4 ^ 2 / ∑ i, ∑ j, A i j ^ 2) (4 / ‖A‖))]
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, Z, A, inferInstance, hind, hZ, hA0, hAn,
    htail, hlt⟩

/-- **Concrete diagonal and zero-matrix upper-bound witness**: for `A = diagonal ![1, 2]`,
`quadForm A Z - A.trace` satisfies the `(2 * 5, 2 * 2) = (10, 4)` sub-gamma MGF bound; and for
`A = 0` with `v₀ = 1, c₀ = 1`, the majorized tail bound holds non-vacuously at `t = 2`. -/
theorem gaussian_hansonWright_sharp_diagonal_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Z : Fin 2 → Ω → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) ∧
        HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A Z ω - A.trace) 10 4 P ∧
        P.real {ω | 2 ≤ quadForm (0 : Matrix (Fin 2) (Fin 2) ℝ) Z ω -
          (0 : Matrix (Fin 2) (Fin 2) ℝ).trace} ≤
          Real.exp (-(1 / 8 : ℝ) * min (2 ^ 2 / 1) (2 / 1)) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hind : iIndepFun Z P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ (i : Fin 2) : HasLaw (Z i) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hsg := hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian_sharp hind hZ A
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 = 5 := by
    simp [A, Fin.sum_univ_two]
    norm_num
  have hnorm : ‖A‖₊ = 2 := by
    apply NNReal.eq
    change ‖A‖ = 2
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      fun i ↦ by fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![1, 2] : Fin 2 → ℝ) 1)
  rw [hfrob, hnorm] at hsg
  have hv10 : (2 * Real.toNNReal 5 : ℝ≥0) = 10 := by ext; push_cast; norm_num
  have hc4 : (2 * (2 : ℝ≥0)) = 4 := by norm_num
  rw [hv10, hc4] at hsg
  have hzero := measureReal_quadForm_sub_trace_ge_le_gaussian_sharp_of_bounds hind hZ
    (0 : Matrix (Fin 2) (Fin 2) ℝ) (v₀ := 1) (c₀ := 1) (t := 2) zero_lt_one zero_lt_one
    (by simp) (by simp) (by norm_num)
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, Z, A, inferInstance, hind, hZ, hsg, hzero⟩

end Witnesses

end ProbabilityTheory
