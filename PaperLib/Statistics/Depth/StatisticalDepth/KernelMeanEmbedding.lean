module

public import PaperLib.Statistics.Depth.StatisticalDepth.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Mean Embeddings and Maximum Mean Discrepancy

Foundational theory connecting kernel depth (`PaperLib.ProbabilityTheory.kernelDepth`), Maximum
Mean Discrepancy (MMD), and reproducing kernel Hilbert space (RKHS) kernel mean embeddings:

1. **Squared MMD and Kernel Depth Identity (`PaperLib.ProbabilityTheory.mmdSq`,
   `PaperLib.ProbabilityTheory.mmdSq_eq_kernelDepth`)**: squared MMD between measures $P$ and $Q$
   with respect to a kernel $k : E \times E \to \mathbb{R}$, self-vanishing (`mmdSq_self`),
   symmetry under product integrability (`mmdSq_symm`), and exact decomposition into expected
   self-depths minus expected cross-depths:
   $$\mathrm{MMD}^2(k; P, Q) = \int D_k(x; P)\,dP(x) + \int D_k(y; Q)\,dQ(y)
     - \int D_k(x; Q)\,dP(x) - \int D_k(y; P)\,dQ(y).$$
2. **RKHS Kernel Mean Embedding and Supremum Representation
   (`PaperLib.ProbabilityTheory.kernelMeanEmbedding`,
   `PaperLib.ProbabilityTheory.rkhsMmdSup`)**: Bochner integral embedding
   $\mu_P = \int K(x, \cdot)\,dP(x)$ in a real RKHS (`RKHS ℝ H X ℝ`), reproducing identity for
   Bochner integrals (`integral_rkhs_eval_eq_inner`), unit-ball supremum representation
   `rkhsMmdSup H P Q = ‖kernelMeanEmbedding H P - kernelMeanEmbedding H Q‖`
   (`rkhsMmdSup_eq_norm_sub`), squared-MMD identity (`rkhsMmdSup_sq_eq_mmdSq`), and nonnegativity
   (`mmdSq_nonneg_of_rkhs`).
3. **Scalar Kernel Bridge and Standard Gaussian RKHS
   (`PaperLib.ProbabilityTheory.realScalarKernelMatrix`,
   `PaperLib.ProbabilityTheory.StdGaussianRKHS`)**: equivalence between positive semidefiniteness
   of a scalar kernel `k : X → X → ℝ` and its scalar-multiplication operator matrix
   (`posSemidef_realScalarKernelMatrix_iff`), construction of `StdGaussianRKHS d` from
   `posSemidef_stdGaussianKernel d`, integrability of canonical Gaussian features for finite
   measures (`integrable_kerFun_stdGaussianRKHS`), squared-MMD equivalence
   (`rkhsMmdSup_sq_stdGaussianRKHS_eq_mmdSq`), kernel depth decomposition
   (`mmdSq_stdGaussianKernel_eq_kernelDepth`), and Dirac point-mass separation benchmarks.

## Main declarations

* `PaperLib.ProbabilityTheory.mmdSq`, `PaperLib.ProbabilityTheory.mmdSq_def`,
  `PaperLib.ProbabilityTheory.mmdSq_self`, `PaperLib.ProbabilityTheory.mmdSq_symm`,
  `PaperLib.ProbabilityTheory.mmdSq_eq_kernelDepth`: squared MMD and its decomposition in terms
  of kernel depth.
* `PaperLib.ProbabilityTheory.kernelMeanEmbedding`,
  `PaperLib.ProbabilityTheory.kernelMeanEmbedding_def`, `PaperLib.ProbabilityTheory.rkhsMmdSup`,
  `PaperLib.ProbabilityTheory.rkhsMmdSup_def`, `PaperLib.ProbabilityTheory.rkhsMmdSup_nonneg`,
  `PaperLib.ProbabilityTheory.integral_rkhs_eval_eq_inner`,
  `PaperLib.ProbabilityTheory.rkhsMmdSup_eq_norm_sub`,
  `PaperLib.ProbabilityTheory.rkhsMmdSup_sq_eq_mmdSq`,
  `PaperLib.ProbabilityTheory.mmdSq_nonneg_of_rkhs`: canonical RKHS kernel mean embedding and
  unit-ball supremum MMD identities.
* `PaperLib.ProbabilityTheory.realScalarKernelMatrix`,
  `PaperLib.ProbabilityTheory.realScalarKernelMatrix_def`,
  `PaperLib.ProbabilityTheory.realScalarKernelMatrix_apply`,
  `PaperLib.ProbabilityTheory.posSemidef_realScalarKernelMatrix_iff`,
  `PaperLib.ProbabilityTheory.posSemidef_realScalarKernelMatrix_stdGaussianKernel`,
  `PaperLib.ProbabilityTheory.StdGaussianRKHS`, `PaperLib.ProbabilityTheory.StdGaussianRKHS_def`,
  `PaperLib.ProbabilityTheory.integrable_kerFun_stdGaussianRKHS`,
  `PaperLib.ProbabilityTheory.rkhsMmdSup_sq_stdGaussianRKHS_eq_mmdSq`,
  `PaperLib.ProbabilityTheory.mmdSq_stdGaussianKernel_eq_kernelDepth`: scalar-to-operator kernel
  bridge and standard Gaussian RKHS instantiation.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. Smola, *A kernel two-sample
  test*, J. Mach. Learn. Res. 13 (2012), 723–773, doi:10.5555/2188385.2188410.
* K. Muandet, K. Fukumizu, B. Sriperumbudur, and B. Schölkopf, *Kernel Mean Embedding of
  Distributions: A Review and Beyond*, Found. Trends Mach. Learn. 10 (2017), no. 1–2, 1–141,
  doi:10.1561/2200000060.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer, 1996, doi:10.1007/978-1-4757-2545-2.
* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, 2004,
  doi:10.1007/978-0-387-21736-9.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Squared MMD and Kernel Depth Identity -/

section MmdSq

/-- Squared Maximum Mean Discrepancy (MMD) between two measures `P` and `Q` on a measurable space
`E` with respect to a kernel `k : E → E → ℝ`, defined by
`\mathrm{MMD}^2(k; P, Q) = \iint k(x, x')\,dP(x')\,dP(x) + \iint k(y, y')\,dQ(y')\,dQ(y)
- 2 \iint k(x, y)\,dQ(y)\,dP(x)`. -/
noncomputable def mmdSq {E : Type*} [MeasurableSpace E] (k : E → E → ℝ)
    (P Q : Measure E) : ℝ :=
  (∫ x, ∫ x', k x x' ∂P ∂P) + (∫ y, ∫ y', k y y' ∂Q ∂Q) -
    2 * (∫ x, ∫ y, k x y ∂Q ∂P)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.mmdSq`. -/
theorem mmdSq_def {E : Type*} [MeasurableSpace E] (k : E → E → ℝ)
    (P Q : Measure E) :
    mmdSq k P Q =
      (∫ x, ∫ x', k x x' ∂P ∂P) + (∫ y, ∫ y', k y y' ∂Q ∂Q) -
        2 * (∫ x, ∫ y, k x y ∂Q ∂P) := by
  rfl

/-- Squared MMD between a measure and itself vanishes identically. -/
@[simp]
theorem mmdSq_self {E : Type*} [MeasurableSpace E] (k : E → E → ℝ)
    (P : Measure E) :
    mmdSq k P P = 0 := by
  rw [mmdSq_def]
  ring

private lemma integral_integral_swap_of_symm {E : Type*} [MeasurableSpace E]
    {k : E → E → ℝ} (P Q : Measure E) [SFinite P] [SFinite Q]
    (hsymm : ∀ x y, k x y = k y x)
    (hint : Integrable (Function.uncurry k) (P.prod Q)) :
    (∫ x, ∫ y, k x y ∂Q ∂P) = ∫ y, ∫ x, k y x ∂P ∂Q := by
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all Q fun y => ?_)
  exact integral_congr_ae (ae_of_all P fun x => hsymm x y)

/-- Symmetry of `PaperLib.ProbabilityTheory.mmdSq` in its two measure arguments when `k` is
symmetric and integrable with respect to `P.prod Q`. -/
theorem mmdSq_symm {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    {P Q : Measure E} [SFinite P] [SFinite Q]
    (hsymm : ∀ x y, k x y = k y x)
    (hint : Integrable (Function.uncurry k) (P.prod Q)) :
    mmdSq k P Q = mmdSq k Q P := by
  rw [mmdSq_def, mmdSq_def, integral_integral_swap_of_symm P Q hsymm hint]
  ring

/-- Kernel Depth MMD Identity: for any symmetric kernel `k` integrable under `P.prod Q`, the squared
MMD decomposes into expected self-depths minus expected cross-depths:
`\mathrm{MMD}^2(k; P, Q) = \int D_k(x; P)\,dP(x) + \int D_k(y; Q)\,dQ(y)
- \int D_k(x; Q)\,dP(x) - \int D_k(y; P)\,dQ(y)`. -/
theorem mmdSq_eq_kernelDepth {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    {P Q : Measure E} [SFinite P] [SFinite Q]
    (hsymm : ∀ x y, k x y = k y x)
    (hint : Integrable (Function.uncurry k) (P.prod Q)) :
    mmdSq k P Q =
      (∫ x, kernelDepth k x P ∂P) + (∫ y, kernelDepth k y Q ∂Q) -
        (∫ x, kernelDepth k x Q ∂P) - (∫ y, kernelDepth k y P ∂Q) := by
  have hswap := integral_integral_swap_of_symm P Q hsymm hint
  rw [mmdSq_def]
  simp_rw [kernelDepth_def]
  linarith

end MmdSq

/-! ### Canonical RKHS Kernel Mean Embedding and Supremum Representation -/

section KernelMeanEmbedding

/-- Kernel mean embedding of a measure `P` into a real reproducing kernel Hilbert space `H`
(`RKHS ℝ H X ℝ`), defined as the Bochner integral `∫ x, RKHS.kerFun H x 1 ∂P`. -/
noncomputable def kernelMeanEmbedding {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (P : Measure X) : H :=
  ∫ x, RKHS.kerFun H x (1 : ℝ) ∂P

/-- Unfolding equation for `PaperLib.ProbabilityTheory.kernelMeanEmbedding`. -/
theorem kernelMeanEmbedding_def {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (P : Measure X) :
    kernelMeanEmbedding H P = ∫ x, RKHS.kerFun H x (1 : ℝ) ∂P := by
  rfl

/-- Maximum Mean Discrepancy (MMD) between two measures `P` and `Q` over the unit ball of a real
reproducing kernel Hilbert space `H` (`RKHS ℝ H X ℝ`), defined as
`\sup \{|\int f\,dP - \int f\,dQ| : f \in H,\ \|f\| \le 1\}`. -/
noncomputable def rkhsMmdSup {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (P Q : Measure X) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂P - ∫ y, f y ∂Q|}

/-- Unfolding equation for `PaperLib.ProbabilityTheory.rkhsMmdSup`. -/
theorem rkhsMmdSup_def {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (P Q : Measure X) :
    rkhsMmdSup H P Q =
      sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂P - ∫ y, f y ∂Q|} := by
  rfl

/-- The RKHS unit-ball supremum MMD is always nonnegative. -/
theorem rkhsMmdSup_nonneg {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (P Q : Measure X) :
    0 ≤ rkhsMmdSup H P Q := by
  rw [rkhsMmdSup_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨f, -, rfl⟩
  exact abs_nonneg _

/-- The RKHS unit-ball supremum MMD between a measure and itself vanishes. -/
@[simp]
theorem rkhsMmdSup_self {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (P : Measure X) :
    rkhsMmdSup H P P = 0 := by
  rw [rkhsMmdSup_def]
  have hset : {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂P - ∫ y, f y ∂P|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  rw [hset, csSup_singleton]

/-- Symmetry of `PaperLib.ProbabilityTheory.rkhsMmdSup` in its two measure arguments. -/
theorem rkhsMmdSup_symm {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (P Q : Measure X) :
    rkhsMmdSup H P Q = rkhsMmdSup H Q P := by
  rw [rkhsMmdSup_def, rkhsMmdSup_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, abs_sub_comm]

/-- Reproducing property for Bochner integrals: if `x ↦ RKHS.kerFun H x 1` is `P`-integrable,
then every `f : H` is `P`-integrable and `∫ x, f x ∂P = ⟪kernelMeanEmbedding H P, f⟫_ℝ`. -/
theorem integral_rkhs_eval_eq_inner {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {P : Measure X}
    (hP : Integrable (fun x => RKHS.kerFun H x (1 : ℝ)) P) (f : H) :
    Integrable f P ∧ ∫ x, f x ∂P = ⟪kernelMeanEmbedding H P, f⟫_ℝ := by
  have hfun : (f : X → ℝ) = fun x => (innerSL ℝ f) (RKHS.kerFun H x (1 : ℝ)) := by
    ext x
    simp
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (innerSL ℝ f).integrable_comp hP
  · rw [hfun, (innerSL ℝ f).integral_comp_comm hP, kernelMeanEmbedding_def]
    simp [real_inner_comm]

/-- Hilbert-space norm representation of the RKHS MMD: when the canonical kernel feature map
`x ↦ RKHS.kerFun H x 1` is integrable with respect to both `P` and `Q`, the unit-ball supremum
MMD equals the RKHS distance `‖kernelMeanEmbedding H P - kernelMeanEmbedding H Q‖`. -/
theorem rkhsMmdSup_eq_norm_sub {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {P Q : Measure X}
    (hP : Integrable (fun x => RKHS.kerFun H x (1 : ℝ)) P)
    (hQ : Integrable (fun y => RKHS.kerFun H y (1 : ℝ)) Q) :
    rkhsMmdSup H P Q = ‖kernelMeanEmbedding H P - kernelMeanEmbedding H Q‖ := by
  let μP := kernelMeanEmbedding H P
  let μQ := kernelMeanEmbedding H Q
  have hdiff : ∀ f : H, |∫ x, f x ∂P - ∫ y, f y ∂Q| = |⟪μP - μQ, f⟫_ℝ| := by
    intro f
    rw [(integral_rkhs_eval_eq_inner hP f).2, (integral_rkhs_eval_eq_inner hQ f).2,
      inner_sub_left]
  have hbdd : BddAbove {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂P - ∫ y, f y ∂Q|} := by
    refine ⟨‖μP - μQ‖, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    rw [hdiff f]
    exact (abs_real_inner_le_norm (μP - μQ) f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf)
  refine le_antisymm ?_ ?_
  · rw [rkhsMmdSup_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    rw [hdiff f]
    exact (abs_real_inner_le_norm (μP - μQ) f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf)
  · by_cases h0 : μP - μQ = 0
    · rw [h0, norm_zero]
      exact rkhsMmdSup_nonneg H P Q
    · let f₀ : H := (‖μP - μQ‖⁻¹) • (μP - μQ)
      have hnorm : ‖f₀‖ ≤ 1 := by
        have hpos : 0 < ‖μP - μQ‖ := norm_pos_iff.mpr h0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have heval : |∫ x, f₀ x ∂P - ∫ y, f₀ y ∂Q| = ‖μP - μQ‖ := by
        rw [hdiff f₀]
        simp only [f₀, inner_smul_right, real_inner_self_eq_norm_sq, abs_mul]
        have hpos : 0 < ‖μP - μQ‖ := norm_pos_iff.mpr h0
        rw [abs_of_pos (inv_pos.mpr hpos), abs_of_pos (sq_pos_of_pos hpos), sq,
          ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      rw [rkhsMmdSup_def, ← heval]
      exact le_csSup hbdd ⟨f₀, hnorm, rfl⟩

private lemma inner_kernelMeanEmbedding_right {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {P : Measure X}
    (hP : Integrable (fun x => RKHS.kerFun H x (1 : ℝ)) P) (v : H) :
    ⟪v, kernelMeanEmbedding H P⟫_ℝ = ∫ x, ⟪v, RKHS.kerFun H x (1 : ℝ)⟫_ℝ ∂P := by
  rw [kernelMeanEmbedding_def]
  exact ((innerSL ℝ v).integral_comp_comm hP).symm

/-- Inner product of two RKHS kernel mean embeddings expressed as the iterated kernel integral. -/
theorem inner_kernelMeanEmbedding {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {P Q : Measure X}
    (hP : Integrable (fun x => RKHS.kerFun H x (1 : ℝ)) P)
    (hQ : Integrable (fun y => RKHS.kerFun H y (1 : ℝ)) Q) :
    ⟪kernelMeanEmbedding H P, kernelMeanEmbedding H Q⟫_ℝ =
      ∫ x, ∫ y, ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ ∂Q ∂P := by
  rw [real_inner_comm, inner_kernelMeanEmbedding_right hP]
  refine integral_congr_ae (ae_of_all P fun x => ?_)
  dsimp only
  rw [real_inner_comm, inner_kernelMeanEmbedding_right hQ]
  refine integral_congr_ae (ae_of_all Q fun y => ?_)
  dsimp only
  rw [RKHS.kernel_inner, real_inner_comm]

/-- Squared-MMD identity for any real RKHS: when `x ↦ RKHS.kerFun H x 1` is integrable with
respect to `P` and `Q`, the squared unit-ball supremum MMD equals `mmdSq` of the scalar reproducing
kernel `(x, y) ↦ ⟪RKHS.kernel H x y 1, 1⟫_ℝ`. -/
theorem rkhsMmdSup_sq_eq_mmdSq {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {P Q : Measure X}
    (hP : Integrable (fun x => RKHS.kerFun H x (1 : ℝ)) P)
    (hQ : Integrable (fun y => RKHS.kerFun H y (1 : ℝ)) Q) :
    (rkhsMmdSup H P Q) ^ 2 =
      mmdSq (fun x y => ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ) P Q := by
  rw [rkhsMmdSup_eq_norm_sub hP hQ, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right,
    inner_kernelMeanEmbedding hP hP, inner_kernelMeanEmbedding hQ hQ,
    inner_kernelMeanEmbedding hP hQ, inner_kernelMeanEmbedding hQ hP,
    mmdSq_def]
  have hswap : (∫ y, ∫ x, ⟪RKHS.kernel H y x 1, (1 : ℝ)⟫_ℝ ∂P ∂Q) =
      ∫ x, ∫ y, ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ ∂Q ∂P := by
    rw [← inner_kernelMeanEmbedding hQ hP, real_inner_comm,
      inner_kernelMeanEmbedding hP hQ]
  linarith

/-- Nonnegativity of `mmdSq` for the scalar reproducing kernel of any real RKHS whenever the
canonical kernel feature map is integrable with respect to `P` and `Q`. -/
theorem mmdSq_nonneg_of_rkhs {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {P Q : Measure X}
    (hP : Integrable (fun x => RKHS.kerFun H x (1 : ℝ)) P)
    (hQ : Integrable (fun y => RKHS.kerFun H y (1 : ℝ)) Q) :
    0 ≤ mmdSq (fun x y => ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ) P Q := by
  rw [← rkhsMmdSup_sq_eq_mmdSq hP hQ]
  exact sq_nonneg _

end KernelMeanEmbedding

/-! ### Scalar Kernel Bridge and Standard Gaussian RKHS -/

section StdGaussianRKHS

/-- Operator-valued kernel matrix `Matrix X X (ℝ →L[ℝ] ℝ)` induced by a real-valued scalar kernel
`k : X → X → ℝ`, sending `(x, y)` to scalar multiplication `k x y • id`. -/
def realScalarKernelMatrix {X : Type*} (k : X → X → ℝ) :
    Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y => k x y • ContinuousLinearMap.id ℝ ℝ

/-- Unfolding equation for `PaperLib.ProbabilityTheory.realScalarKernelMatrix`. -/
theorem realScalarKernelMatrix_def {X : Type*} (k : X → X → ℝ) :
    realScalarKernelMatrix k =
      Matrix.of fun x y => k x y • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.realScalarKernelMatrix`. -/
@[grind =]
theorem realScalarKernelMatrix_apply {X : Type*} (k : X → X → ℝ) (x y : X) :
    realScalarKernelMatrix k x y = k x y • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- A scalar kernel `k : X → X → ℝ` yields a positive semidefinite operator matrix
`realScalarKernelMatrix k : Matrix X X (ℝ →L[ℝ] ℝ)` if and only if `Matrix.of k` is positive
semidefinite. -/
theorem posSemidef_realScalarKernelMatrix_iff {X : Type*} (k : X → X → ℝ) :
    (realScalarKernelMatrix k).PosSemidef ↔ (Matrix.of k).PosSemidef := by
  have htfae : (realScalarKernelMatrix k).PosSemidef ↔
      (realScalarKernelMatrix k).IsHermitian ∧ ∀ (vv : X →₀ ℝ),
        0 ≤ RCLike.re (vv.sum fun x w => vv.sum fun x' w' =>
          ⟪realScalarKernelMatrix k x' x w, w'⟫_ℝ) :=
    (RKHS.posSemidef_tfae (K := realScalarKernelMatrix k)).out 1 3
  rw [htfae, Matrix.PosSemidef]
  refine and_congr ?_ ?_
  · have hid : star (ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
    constructor
    · intro h
      refine Matrix.IsHermitian.ext fun x y => ?_
      have hxy := congrArg (fun T : ℝ →L[ℝ] ℝ => T (1 : ℝ)) (h.apply x y)
      simpa [realScalarKernelMatrix_apply, hid] using hxy
    · intro h
      refine Matrix.IsHermitian.ext fun x y => ?_
      have hxy : k y x = k x y := by simpa using h.apply x y
      simp [realScalarKernelMatrix_apply, hxy, hid]
  · refine forall_congr' fun vv => ?_
    have hsum : RCLike.re (vv.sum fun x w => vv.sum fun x' w' =>
        ⟪realScalarKernelMatrix k x' x w, w'⟫_ℝ) =
        vv.sum fun x w => vv.sum fun x' w' => star w * Matrix.of k x x' * w' := by
      simp only [RCLike.re_to_real, realScalarKernelMatrix_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
        RCLike.conj_to_real, star_trivial, Matrix.of_apply]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun x' _ => Finsupp.sum_congr fun x _ => ?_
      ring
    rw [hsum]

/-- Positive semidefiniteness of the operator-valued kernel matrix for the standard Gaussian
kernel on `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_realScalarKernelMatrix_stdGaussianKernel (d : ℕ) :
    (realScalarKernelMatrix (stdGaussianKernel d)).PosSemidef := by
  classical
  rw [posSemidef_realScalarKernelMatrix_iff]
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun v => ?_⟩
  · simpa using stdGaussianKernel_symm d y x
  · let s := v.support
    let e : s ≃ Fin s.card := s.equivFin
    let x : Fin s.card → EuclideanSpace ℝ (Fin d) :=
      fun i => (e.symm i : EuclideanSpace ℝ (Fin d))
    let w : Fin s.card →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => v (x i)
    have hpos := (posSemidef_stdGaussianKernel d x).2 w
    have hw_sum : (w.sum fun i wi => w.sum fun j wj =>
        star wi * (Matrix.of fun a b => stdGaussianKernel d (x a) (x b)) i j * wj) =
        ∑ i : Fin s.card, ∑ j : Fin s.card,
          v (x i) * stdGaussianKernel d (x i) (x j) * v (x j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [w]
    have hv_sum : (v.sum fun a va => v.sum fun b vb =>
        star va * Matrix.of (stdGaussianKernel d) a b * vb) =
        ∑ i : Fin s.card, ∑ j : Fin s.card,
          v (x i) * stdGaussianKernel d (x i) (x j) * v (x j) := by
      simp only [Finsupp.sum, Matrix.of_apply, star_trivial]
      calc (∑ a ∈ v.support, ∑ b ∈ v.support, v a * stdGaussianKernel d a b * v b)
        _ = ∑ a : s, ∑ b : s, v (a : EuclideanSpace ℝ (Fin d)) *
              stdGaussianKernel d (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d)) *
              v (b : EuclideanSpace ℝ (Fin d)) := by
            rw [← Finset.sum_coe_sort s]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact (Finset.sum_coe_sort s _).symm
        _ = ∑ i : Fin s.card, ∑ j : Fin s.card,
              v (x i) * stdGaussianKernel d (x i) (x j) * v (x j) := by
            refine Fintype.sum_equiv e _ _ fun a => ?_
            refine Fintype.sum_equiv e _ _ fun b => ?_
            simp [x]
    rw [hv_sum, ← hw_sum]
    exact hpos

/-- Canonical reproducing kernel Hilbert space associated with the standard Gaussian kernel on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def StdGaussianRKHS (d : ℕ) : Type :=
  @RKHS.OfKernel ℝ _ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
    (realScalarKernelMatrix (stdGaussianKernel d))
    ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩

noncomputable instance instNormedAddCommGroupStdGaussianRKHS (d : ℕ) :
    NormedAddCommGroup (StdGaussianRKHS d) :=
  let _ : Fact (realScalarKernelMatrix (stdGaussianKernel d)).PosSemidef :=
    ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩
  @UniformSpace.Completion.instNormedAddCommGroup
    (RKHS.H₀ (realScalarKernelMatrix (stdGaussianKernel d))) _

noncomputable instance instInnerProductSpaceStdGaussianRKHS (d : ℕ) :
    InnerProductSpace ℝ (StdGaussianRKHS d) :=
  let _ : Fact (realScalarKernelMatrix (stdGaussianKernel d)).PosSemidef :=
    ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩
  @UniformSpace.Completion.innerProductSpace ℝ
    (RKHS.H₀ (realScalarKernelMatrix (stdGaussianKernel d))) _ _ _

instance instCompleteSpaceStdGaussianRKHS (d : ℕ) :
    CompleteSpace (StdGaussianRKHS d) :=
  let _ : Fact (realScalarKernelMatrix (stdGaussianKernel d)).PosSemidef :=
    ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩
  @UniformSpace.Completion.completeSpace
    (RKHS.H₀ (realScalarKernelMatrix (stdGaussianKernel d))) _

noncomputable instance instRKHSStdGaussianRKHS (d : ℕ) :
    RKHS ℝ (StdGaussianRKHS d) (EuclideanSpace ℝ (Fin d)) ℝ :=
  let _ : Fact (realScalarKernelMatrix (stdGaussianKernel d)).PosSemidef :=
    ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩
  @RKHS.OfKernel.instRKHS ℝ _ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
    (realScalarKernelMatrix (stdGaussianKernel d)) _

/-- Unfolding equation for `PaperLib.ProbabilityTheory.StdGaussianRKHS`. -/
theorem StdGaussianRKHS_def (d : ℕ) :
    StdGaussianRKHS d =
      @RKHS.OfKernel ℝ _ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
        (realScalarKernelMatrix (stdGaussianKernel d))
        ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩ :=
  rfl

private lemma kernel_stdGaussianRKHS (d : ℕ) :
    RKHS.kernel (StdGaussianRKHS d) = realScalarKernelMatrix (stdGaussianKernel d) := by
  let _ : Fact (realScalarKernelMatrix (stdGaussianKernel d)).PosSemidef :=
    ⟨posSemidef_realScalarKernelMatrix_stdGaussianKernel d⟩
  exact @RKHS.OfKernel.kernel_ofKernel ℝ _ (EuclideanSpace ℝ (Fin d)) ℝ _ _ _
    (realScalarKernelMatrix (stdGaussianKernel d)) _

/-- For any finite measure `P` on `EuclideanSpace ℝ (Fin d)`, the canonical kernel feature map
`x ↦ RKHS.kerFun (StdGaussianRKHS d) x 1` is Bochner integrable with respect to `P`. -/
theorem integrable_kerFun_stdGaussianRKHS {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    Integrable (fun x => RKHS.kerFun (StdGaussianRKHS d) x (1 : ℝ)) P := by
  have hcontKernel : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      RKHS.kernel (StdGaussianRKHS d) p.1 p.2) := by
    rw [kernel_stdGaussianRKHS]
    simp only [realScalarKernelMatrix_apply, stdGaussianKernel_apply]
    have hgauss : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Real.exp (- ‖p.1 - p.2‖ ^ 2 / 2)) := by
      fun_prop
    exact hgauss.smul continuous_const
  have hcontKerFun : Continuous (RKHS.kerFun (StdGaussianRKHS d)) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun (StdGaussianRKHS d)).mp hcontKernel
  have hcont : Continuous (fun x => RKHS.kerFun (StdGaussianRKHS d) x (1 : ℝ)) :=
    hcontKerFun.clm_apply continuous_const
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all P fun x => ?_)
  calc ‖RKHS.kerFun (StdGaussianRKHS d) x (1 : ℝ)‖
    _ ≤ ‖RKHS.kerFun (StdGaussianRKHS d) x‖ * ‖(1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = √‖RKHS.kernel (StdGaussianRKHS d) x x‖ := by
      rw [RKHS.norm_kerFun_eq_sqrt_norm_kernel, norm_one, mul_one]
    _ ≤ 1 := by
      rw [kernel_stdGaussianRKHS, realScalarKernelMatrix_apply,
        stdGaussianKernel_self, one_smul]
      exact Real.sqrt_le_one.mpr ContinuousLinearMap.norm_id_le

/-- For any two finite measures `P` and `Q` on `EuclideanSpace ℝ (Fin d)`, the squared unit-ball
supremum MMD over `StdGaussianRKHS d` equals `mmdSq (stdGaussianKernel d) P Q`. -/
theorem rkhsMmdSup_sq_stdGaussianRKHS_eq_mmdSq {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (rkhsMmdSup (StdGaussianRKHS d) P Q) ^ 2 = mmdSq (stdGaussianKernel d) P Q := by
  rw [rkhsMmdSup_sq_eq_mmdSq (integrable_kerFun_stdGaussianRKHS P)
    (integrable_kerFun_stdGaussianRKHS Q)]
  have hk : (fun x y => ⟪RKHS.kernel (StdGaussianRKHS d) x y 1, (1 : ℝ)⟫_ℝ) =
      stdGaussianKernel d := by
    ext x y
    rw [kernel_stdGaussianRKHS, realScalarKernelMatrix_apply]
    simp
  rw [hk]

/-- Kernel Depth MMD Identity for the standard Gaussian kernel on `EuclideanSpace ℝ (Fin d)`:
for any finite measures `P` and `Q`,
`\mathrm{MMD}^2(k_{\mathrm{Gauss}}; P, Q) = \int D_{k_{\mathrm{Gauss}}}(x; P)\,dP(x)
+ \int D_{k_{\mathrm{Gauss}}}(y; Q)\,dQ(y) - \int D_{k_{\mathrm{Gauss}}}(x; Q)\,dP(x)
- \int D_{k_{\mathrm{Gauss}}}(y; P)\,dQ(y)`. -/
theorem mmdSq_stdGaussianKernel_eq_kernelDepth {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    mmdSq (stdGaussianKernel d) P Q =
      (∫ x, kernelDepth (stdGaussianKernel d) x P ∂P) +
        (∫ y, kernelDepth (stdGaussianKernel d) y Q ∂Q) -
        (∫ x, kernelDepth (stdGaussianKernel d) x Q ∂P) -
        (∫ y, kernelDepth (stdGaussianKernel d) y P ∂Q) := by
  have hint : Integrable (Function.uncurry (stdGaussianKernel d)) (P.prod Q) := by
    have hcont : Continuous (Function.uncurry (stdGaussianKernel d)) := by
      simp only [Function.uncurry_def, stdGaussianKernel_apply]
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all (P.prod Q) fun z => ?_)
    rw [Function.uncurry_apply_pair,
      Real.norm_of_nonneg (stdGaussianKernel_pos d z.1 z.2).le]
    exact stdGaussianKernel_le_one d z.1 z.2
  exact mmdSq_eq_kernelDepth (stdGaussianKernel_symm d) hint

/-- Direct representation of the squared standard Gaussian RKHS MMD in terms of expected standard
Gaussian kernel depths. -/
theorem rkhsMmdSup_sq_stdGaussianRKHS_eq_kernelDepth {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (rkhsMmdSup (StdGaussianRKHS d) P Q) ^ 2 =
      (∫ x, kernelDepth (stdGaussianKernel d) x P ∂P) +
        (∫ y, kernelDepth (stdGaussianKernel d) y Q ∂Q) -
        (∫ x, kernelDepth (stdGaussianKernel d) x Q ∂P) -
        (∫ y, kernelDepth (stdGaussianKernel d) y P ∂Q) :=
  (rkhsMmdSup_sq_stdGaussianRKHS_eq_mmdSq P Q).trans
    (mmdSq_stdGaussianKernel_eq_kernelDepth P Q)

/-- Nonnegativity of the squared MMD for the standard Gaussian kernel on finite measures. -/
theorem mmdSq_stdGaussianKernel_nonneg {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    0 ≤ mmdSq (stdGaussianKernel d) P Q := by
  rw [← rkhsMmdSup_sq_stdGaussianRKHS_eq_mmdSq P Q]
  exact sq_nonneg _

end StdGaussianRKHS

/-! ### Canonical Benchmarks and Separation Witnesses -/

section Witnesses

/-- Kernel mean embedding of a Dirac point mass `Measure.dirac x₀` equals the reproducing kernel
feature `RKHS.kerFun H x₀ 1`. -/
@[simp]
theorem kernelMeanEmbedding_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x₀ : X) :
    kernelMeanEmbedding H (Measure.dirac x₀) = RKHS.kerFun H x₀ (1 : ℝ) := by
  rw [kernelMeanEmbedding_def, integral_dirac]

/-- Closed-form squared MMD between two Dirac point masses `Measure.dirac x` and
`Measure.dirac y`. -/
theorem mmdSq_dirac_dirac {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (k : E → E → ℝ) (x y : E) :
    mmdSq k (Measure.dirac x) (Measure.dirac y) = k x x + k y y - 2 * k x y := by
  rw [mmdSq_def]
  simp

/-- For distinct points `x ≠ y` in `EuclideanSpace ℝ (Fin d)`, the standard Gaussian RKHS MMD
between `Measure.dirac x` and `Measure.dirac y` is strictly positive. -/
theorem rkhsMmdSup_stdGaussianRKHS_dirac_pos {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hne : x ≠ y) :
    0 < rkhsMmdSup (StdGaussianRKHS d) (Measure.dirac x) (Measure.dirac y) := by
  have hnonneg := rkhsMmdSup_nonneg (StdGaussianRKHS d) (Measure.dirac x) (Measure.dirac y)
  have hsq : 0 < (rkhsMmdSup (StdGaussianRKHS d) (Measure.dirac x) (Measure.dirac y)) ^ 2 := by
    rw [rkhsMmdSup_sq_stdGaussianRKHS_eq_mmdSq, mmdSq_dirac_dirac,
      stdGaussianKernel_self, stdGaussianKernel_self, stdGaussianKernel_apply]
    have hnorm : 0 < ‖x - y‖ ^ 2 / 2 := by
      have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    have hexp : Real.exp (- ‖x - y‖ ^ 2 / 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  nlinarith

end Witnesses

end PaperLib.ProbabilityTheory
