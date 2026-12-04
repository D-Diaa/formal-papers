module

public import PaperLib.Analysis.OrthogonalPolynomials.PolynomialExponential.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.InnerProductSpace.L2.Pi

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Multivariate Tensor-Product Polynomial-Exponential Hilbert Bases

This module extends the one-dimensional polynomial-exponential basis of
`PaperLib.Analysis.OrthogonalPolynomials.PolynomialExponential.Basic` to open coordinate boxes
$\mathcal{B}(a, b) = \prod_{i \in \iota} (a_i, b_i) \subseteq \mathbb{R}^\iota$ over an arbitrary
finite index type `ι`, establishing coordinatewise inner-product factorization, `HilbertBasis`
completeness in $L^2(\mathcal{B}(a, b))$, Parseval and finite-set Bessel/projection identities,
Euclidean gradient and Laplacian formulas, and universal non-vanishing of all coordinate partial
derivatives and (whenever `Nonempty ι`) the full Laplacian.

## Main declarations

* `PaperLib.MeasureTheory.polyExpBox`, `PaperLib.MeasureTheory.polyExpBoxMeasure`,
  `PaperLib.MeasureTheory.isOpen_polyExpBox`, `PaperLib.MeasureTheory.nonempty_polyExpBox`,
  `PaperLib.MeasureTheory.isFiniteMeasure_polyExpBoxMeasure`,
  `PaperLib.MeasureTheory.polyExpBoxMeasure_eq_restrict`.
* `PaperLib.MeasureTheory.tensorPolyExpBasisFun`,
  `PaperLib.MeasureTheory.tensorPolyExpBasisFun_empty`,
  `PaperLib.MeasureTheory.contDiff_tensorPolyExpBasisFun`,
  `PaperLib.MeasureTheory.continuous_tensorPolyExpBasisFun`,
  `PaperLib.MeasureTheory.memLp_tensorPolyExpBasisFun`,
  `PaperLib.MeasureTheory.tensorPolyExpBasisLp`,
  `PaperLib.MeasureTheory.coeFn_tensorPolyExpBasisLp`.
* `PaperLib.MeasureTheory.integral_polyExpBox_tensorPolyExpBasisFun_mul`,
  `PaperLib.MeasureTheory.tensorPolyExpHilbertBasis`,
  `PaperLib.MeasureTheory.tensorPolyExpHilbertBasis_apply`,
  `PaperLib.MeasureTheory.coeFn_tensorPolyExpHilbertBasis`,
  `PaperLib.MeasureTheory.hasSum_sq_inner_tensorPolyExpHilbertBasis`,
  `PaperLib.MeasureTheory.sum_sq_inner_tensorPolyExpHilbertBasis_le`,
  `PaperLib.MeasureTheory.norm_sub_sum_inner_tensorPolyExpHilbertBasis_sq`,
  `PaperLib.MeasureTheory.inner_sub_sum_inner_tensorPolyExpHilbertBasis_eq_zero`,
  `PaperLib.MeasureTheory.norm_sub_sum_inner_tensorPolyExpHilbertBasis_le`.
* `PaperLib.MeasureTheory.tensorPolyExpCoordDeriv`,
  `PaperLib.MeasureTheory.iteratedDeriv_update_tensorPolyExpBasisFun`,
  `PaperLib.MeasureTheory.iteratedFDeriv_tensorPolyExpBasisFun_single`,
  `PaperLib.MeasureTheory.tensorPolyExpEuclidean`,
  `PaperLib.MeasureTheory.contDiff_tensorPolyExpEuclidean`,
  `PaperLib.MeasureTheory.gradient_tensorPolyExpEuclidean`,
  `PaperLib.MeasureTheory.laplacian_tensorPolyExpEuclidean`,
  `PaperLib.MeasureTheory.exists_mem_polyExpBox_tensorPolyExpCoordDeriv_ne_zero`,
  `PaperLib.MeasureTheory.integral_polyExpBox_tensorPolyExpCoordDeriv_sq`,
  `PaperLib.MeasureTheory.integral_polyExpBox_tensorPolyExpCoordDeriv_sq_pos`,
  `PaperLib.MeasureTheory.exists_mem_polyExpBox_sum_second_deriv_ne_zero`,
  `PaperLib.MeasureTheory.integral_polyExpBox_sum_second_deriv_sq_pos`,
  `PaperLib.MeasureTheory.exists_laplacian_tensorPolyExpEuclidean_ne_zero`,
  `PaperLib.MeasureTheory.laplacian_tensorPolyExpEuclidean_fin_zero`.
-/

public section

open Finset InnerProductSpace Laplacian MeasureTheory Polynomial Set
open scoped ENNReal Gradient Topology

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### 1. Open coordinate box, product measure, and restriction identity -/

/-- The open coordinate box $\mathcal{B}(a, b) = \prod_{i \in \iota} (a_i, b_i) \subseteq
\mathbb{R}^\iota$. -/
def polyExpBox {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)

theorem polyExpBox_def {ι : Type*} (a b : ι → ℝ) :
    polyExpBox a b = Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := by rfl

@[simp, grind =] theorem mem_polyExpBox {ι : Type*} {a b y : ι → ℝ} :
    y ∈ polyExpBox a b ↔ ∀ i, a i < y i ∧ y i < b i := by
  simp [polyExpBox_def]

/-- Over a finite index type `ι`, the coordinate box `polyExpBox a b` is open in `ι → ℝ`. -/
theorem isOpen_polyExpBox {ι : Type*} [Finite ι] (a b : ι → ℝ) : IsOpen (polyExpBox a b) := by
  rw [polyExpBox_def]
  exact isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo

/-- When $a_i < b_i$ for every $i \in \iota$, `polyExpBox a b` is nonempty (witnessed by the
coordinate midpoint $(a_i + b_i) / 2$). -/
theorem nonempty_polyExpBox {ι : Type*} {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    (polyExpBox a b).Nonempty := by
  refine ⟨fun i ↦ (a i + b i) / 2, mem_polyExpBox.mpr fun i ↦ ?_⟩
  have hi := hab i
  constructor <;> linarith

/-- Product Lebesgue measure $\bigotimes_{i \in \iota} \mathrm{vol}|_{(a_i, b_i)}$ on the open box
$\mathcal{B}(a, b)$. -/
@[expose] def polyExpBoxMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ volume.restrict (Set.Ioo (a i) (b i))

theorem polyExpBoxMeasure_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    polyExpBoxMeasure a b = Measure.pi fun i ↦ volume.restrict (Set.Ioo (a i) (b i)) := by rfl

/-- On each coordinate $(a_i, b_i)$, restricted Lebesgue measure is finite, so
`polyExpBoxMeasure a b` is a finite measure on `ι → ℝ`. -/
instance isFiniteMeasure_polyExpBoxMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    IsFiniteMeasure (polyExpBoxMeasure a b) := by
  rw [polyExpBoxMeasure_def]
  have _ : ∀ i : ι, IsFiniteMeasure (volume.restrict (Set.Ioo (a i) (b i))) := fun i ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  infer_instance

/-- The product of restricted interval measures equals the restriction of product Lebesgue measure
`volume` on `ι → ℝ` to `polyExpBox a b`. -/
theorem polyExpBoxMeasure_eq_restrict {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    polyExpBoxMeasure a b = volume.restrict (polyExpBox a b) := by
  rw [polyExpBoxMeasure_def, polyExpBox_def]
  exact (Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ))
    fun i ↦ Set.Ioo (a i) (b i)).symm

private lemma setIntegral_polyExpBox_pos_of_continuous_nonneg_ne_zero {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} {f : (ι → ℝ) → ℝ} {y₀ : ι → ℝ} (hf : Continuous f) (hnn : ∀ y, 0 ≤ f y)
    (hy₀ : y₀ ∈ polyExpBox a b) (hfy₀ : f y₀ ≠ 0) :
    0 < ∫ y in polyExpBox a b, f y := by
  have hcpt : IsCompact (Set.pi Set.univ fun i : ι ↦ Set.Icc (a i) (b i)) :=
    isCompact_univ_pi fun i ↦ isCompact_Icc
  have hsub : polyExpBox a b ⊆ Set.pi Set.univ fun i : ι ↦ Set.Icc (a i) (b i) := by
    intro y hy i _
    exact ⟨(mem_polyExpBox.mp hy i).1.le, (mem_polyExpBox.mp hy i).2.le⟩
  have hint : IntegrableOn f (polyExpBox a b) :=
    (hf.continuousOn.integrableOn_compact hcpt).mono_set hsub
  rw [integral_pos_iff_support_of_nonneg hnn hint,
    Measure.restrict_apply hf.isOpen_support.measurableSet]
  exact (hf.isOpen_support.inter (isOpen_polyExpBox a b)).measure_pos volume ⟨y₀, hfy₀, hy₀⟩

/-! ### 2. Tensor-product polynomial-exponential modes -/

/-- Multivariate tensor-product polynomial-exponential mode
$P_{\mathbf{n}}^{(a,b)}(y) = \prod_{i \in \iota} \Psi_{n_i}^{(a_i, b_i)}(y_i)$. -/
def tensorPolyExpBasisFun {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) (y : ι → ℝ) : ℝ :=
  ∏ i, polyExpBasisFun (a i) (b i) (n i) (y i)

theorem tensorPolyExpBasisFun_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) :
    tensorPolyExpBasisFun a b n = fun y ↦ ∏ i, polyExpBasisFun (a i) (b i) (n i) (y i) := by rfl

@[simp, grind =] theorem tensorPolyExpBasisFun_apply {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (n : ι → ℕ) (y : ι → ℝ) :
    tensorPolyExpBasisFun a b n y = ∏ i, polyExpBasisFun (a i) (b i) (n i) (y i) := by rfl

/-- Over an empty index type `ι`, every tensor-product mode is identically `1`. -/
theorem tensorPolyExpBasisFun_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (a b : ι → ℝ)
    (n : ι → ℕ) (y : ι → ℝ) : tensorPolyExpBasisFun a b n y = 1 := by
  simp [tensorPolyExpBasisFun_apply]

/-- Smoothness ($C^\infty$) of `tensorPolyExpBasisFun a b n` on `ι → ℝ`. -/
theorem contDiff_tensorPolyExpBasisFun {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) :
    ContDiff ℝ ⊤ (tensorPolyExpBasisFun a b n) := by
  rw [tensorPolyExpBasisFun_def]
  exact contDiff_prod fun i _ ↦
    (contDiff_polyExpBasisFun (a i) (b i) (n i)).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Continuity of `tensorPolyExpBasisFun a b n` on `ι → ℝ`. -/
theorem continuous_tensorPolyExpBasisFun {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) :
    Continuous (tensorPolyExpBasisFun a b n) :=
  (contDiff_tensorPolyExpBasisFun a b n).continuous

/-- Every `tensorPolyExpBasisFun a b n` belongs to `Lp ℝ 2 (polyExpBoxMeasure a b)`. -/
theorem memLp_tensorPolyExpBasisFun {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) :
    MemLp (tensorPolyExpBasisFun a b n) 2 (polyExpBoxMeasure a b) := by
  rw [tensorPolyExpBasisFun_def, polyExpBoxMeasure_def]
  exact TauCeti.memLp_pi_prod fun i ↦ memLp_polyExpBasisFun (a i) (b i) (n i)

/-- For $a_i < b_i$ ($i \in \iota$), the multi-indexed mode $P_{\mathbf{n}}^{(a,b)}$ as an element
of `Lp ℝ 2 (polyExpBoxMeasure a b)`, defined via `TauCeti.L2piMul`. -/
def tensorPolyExpBasisLp {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (n : ι → ℕ) : Lp ℝ 2 (polyExpBoxMeasure a b) :=
  TauCeti.L2piMul (μ := fun i ↦ volume.restrict (Set.Ioo (a i) (b i)))
    fun i ↦ polyExpHilbertBasis (hab i) (n i)

theorem tensorPolyExpBasisLp_def {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (n : ι → ℕ) :
    tensorPolyExpBasisLp hab n =
      TauCeti.L2piMul (μ := fun i ↦ volume.restrict (Set.Ioo (a i) (b i)))
        fun i ↦ polyExpHilbertBasis (hab i) (n i) := by rfl

/-- Almost-everywhere identification of `tensorPolyExpBasisLp hab n` with
`tensorPolyExpBasisFun a b n` on `polyExpBoxMeasure a b`. -/
theorem coeFn_tensorPolyExpBasisLp {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (n : ι → ℕ) :
    ⇑(tensorPolyExpBasisLp hab n) =ᵐ[polyExpBoxMeasure a b] tensorPolyExpBasisFun a b n := by
  have hcoord : ∀ i : ι, ∀ᵐ y : ι → ℝ ∂(polyExpBoxMeasure a b),
      polyExpHilbertBasis (hab i) (n i) (y i) =
        polyExpBasisFun (a i) (b i) (n i) (y i) := fun i ↦ by
    rw [polyExpBoxMeasure_def]
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun j ↦ volume.restrict (Set.Ioo (a j) (b j))) (i := i)).eventually
      (coeFn_polyExpHilbertBasis (hab i) (n i))
  have hprod : ⇑(tensorPolyExpBasisLp hab n) =ᵐ[polyExpBoxMeasure a b]
      fun y : ι → ℝ ↦ ∏ i, polyExpHilbertBasis (hab i) (n i) (y i) :=
    TauCeti.coeFn_L2piMul (fun i ↦ polyExpHilbertBasis (hab i) (n i))
  filter_upwards [hprod, ae_all_iff.mpr hcoord] with y hy hall
  rw [hy, tensorPolyExpBasisFun_apply]
  exact Finset.prod_congr rfl fun i _ ↦ hall i

/-! ### 3. Coordinatewise factorization and complete `HilbertBasis` -/

/-- Orthonormality of the tensor-product modes on `polyExpBox a b` for $a_i < b_i$:
$\int_{\mathcal{B}(a,b)} P_{\mathbf{m}}^{(a,b)}(y) P_{\mathbf{n}}^{(a,b)}(y)\,\mathrm{d}y =
\delta_{\mathbf{m}, \mathbf{n}}$. -/
theorem integral_polyExpBox_tensorPolyExpBasisFun_mul {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (m n : ι → ℕ) :
    ∫ y in polyExpBox a b, tensorPolyExpBasisFun a b m y * tensorPolyExpBasisFun a b n y =
      if m = n then 1 else 0 := by
  classical
  rw [← polyExpBoxMeasure_eq_restrict]
  have hinner : ∫ y, tensorPolyExpBasisFun a b m y * tensorPolyExpBasisFun a b n y
      ∂(polyExpBoxMeasure a b) =
        inner ℝ (tensorPolyExpBasisLp hab m) (tensorPolyExpBasisLp hab n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_tensorPolyExpBasisLp hab m, coeFn_tensorPolyExpBasisLp hab n]
      with y hym hyn
    rw [hym, hyn, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  have hprod_inner : inner ℝ (tensorPolyExpBasisLp hab m) (tensorPolyExpBasisLp hab n) =
      ∏ i, inner ℝ (polyExpHilbertBasis (hab i) (m i))
        (polyExpHilbertBasis (hab i) (n i)) :=
    TauCeti.inner_L2piMul (μ := fun i ↦ volume.restrict (Set.Ioo (a i) (b i)))
      (fun i ↦ polyExpHilbertBasis (hab i) (m i))
      (fun i ↦ polyExpHilbertBasis (hab i) (n i))
  rw [hinner, hprod_inner]
  have hfac : ∀ i : ι, inner ℝ (polyExpHilbertBasis (hab i) (m i))
      (polyExpHilbertBasis (hab i) (n i)) = if m i = n i then 1 else 0 := fun i ↦
    orthonormal_iff_ite.mp (polyExpHilbertBasis (hab i)).orthonormal (m i) (n i)
  simp_rw [hfac]
  simp [Fintype.prod_boole, funext_iff]

/-- Complete orthonormal `HilbertBasis` of `Lp ℝ 2 (polyExpBoxMeasure a b)` formed by the
tensor-product polynomial-exponential modes $\{P_{\mathbf{n}}^{(a,b)}\}_{\mathbf{n} \in
\mathbb{N}^\iota}$. -/
def tensorPolyExpHilbertBasis {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    HilbertBasis (ι → ℕ) ℝ (Lp ℝ 2 (polyExpBoxMeasure a b)) :=
  TauCeti.piHilbertBasis (μ := fun i ↦ volume.restrict (Set.Ioo (a i) (b i)))
    fun i ↦ polyExpHilbertBasis (hab i)

@[simp, grind =] theorem tensorPolyExpHilbertBasis_apply {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (n : ι → ℕ) :
    tensorPolyExpHilbertBasis hab n = tensorPolyExpBasisLp hab n :=
  TauCeti.piHilbertBasis_apply (μ := fun i ↦ volume.restrict (Set.Ioo (a i) (b i)))
    (fun i ↦ polyExpHilbertBasis (hab i)) n

/-- Characterization of `tensorPolyExpHilbertBasis hab` as a multi-indexed family in `Lp`. -/
theorem tensorPolyExpHilbertBasis_def {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) :
    ⇑(tensorPolyExpHilbertBasis hab) = tensorPolyExpBasisLp hab :=
  funext (tensorPolyExpHilbertBasis_apply hab)

/-- Almost-everywhere representative of `tensorPolyExpHilbertBasis hab n` on
`polyExpBoxMeasure a b`. -/
theorem coeFn_tensorPolyExpHilbertBasis {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (n : ι → ℕ) :
    ⇑(tensorPolyExpHilbertBasis hab n) =ᵐ[polyExpBoxMeasure a b]
      tensorPolyExpBasisFun a b n := by
  rw [tensorPolyExpHilbertBasis_apply]
  exact coeFn_tensorPolyExpBasisLp hab n

/-- Parseval identity for `tensorPolyExpHilbertBasis`: the squared Fourier coefficients of any
`f : Lp ℝ 2 (polyExpBoxMeasure a b)` sum to `‖f‖ ^ 2`. -/
theorem hasSum_sq_inner_tensorPolyExpHilbertBasis {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (f : Lp ℝ 2 (polyExpBoxMeasure a b)) :
    HasSum (fun n : ι → ℕ ↦ inner ℝ (tensorPolyExpHilbertBasis hab n) f ^ 2) (‖f‖ ^ 2) := by
  have h := (tensorPolyExpHilbertBasis hab).hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [real_inner_comm f, sq]

/-- Finite-set Bessel bound for `tensorPolyExpHilbertBasis` over any finite multi-index set
`S : Finset (ι → ℕ)`. -/
theorem sum_sq_inner_tensorPolyExpHilbertBasis_le {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (S : Finset (ι → ℕ)) (f : Lp ℝ 2 (polyExpBoxMeasure a b)) :
    ∑ n ∈ S, inner ℝ (tensorPolyExpHilbertBasis hab n) f ^ 2 ≤ ‖f‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (tensorPolyExpHilbertBasis hab).orthonormal.sum_inner_products_le (s := S) f

/-- Exact Pythagorean truncation residual for any finite multi-index set `S : Finset (ι → ℕ)`:
`‖f - ∑ n ∈ S, ⟪P_n, f⟫ • P_n‖ ^ 2 + ∑ n ∈ S, ⟪P_n, f⟫ ^ 2 = ‖f‖ ^ 2`. -/
theorem norm_sub_sum_inner_tensorPolyExpHilbertBasis_sq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (S : Finset (ι → ℕ)) (f : Lp ℝ 2 (polyExpBoxMeasure a b)) :
    ‖f - ∑ n ∈ S, inner ℝ (tensorPolyExpHilbertBasis hab n) f •
        tensorPolyExpHilbertBasis hab n‖ ^ 2 +
      ∑ n ∈ S, inner ℝ (tensorPolyExpHilbertBasis hab n) f ^ 2 = ‖f‖ ^ 2 := by
  set B := tensorPolyExpHilbertBasis hab
  have horth : ∀ m ∈ S, inner ℝ (f - ∑ n ∈ S, inner ℝ (B n) f • B n) (B m) = 0 := by
    intro m hm
    classical
    rw [inner_sub_left, sum_inner]
    have hsum : ∑ n ∈ S, inner ℝ (inner ℝ (B n) f • B n) (B m) = inner ℝ (B m) f := by
      simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp B.orthonormal]
      simp [hm]
    rw [hsum, real_inner_comm f (B m), sub_self]
  have hperp : inner ℝ (f - ∑ n ∈ S, inner ℝ (B n) f • B n)
      (∑ n ∈ S, inner ℝ (B n) f • B n) = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by rw [real_inner_smul_right, horth m hm, mul_zero]
  have hnorm_proj : ‖∑ n ∈ S, inner ℝ (B n) f • B n‖ ^ 2 =
      ∑ n ∈ S, inner ℝ (B n) f ^ 2 := by
    classical
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp B.orthonormal]
    simp [hm, sq]
  have hsplit : f = (f - ∑ n ∈ S, inner ℝ (B n) f • B n) +
      ∑ n ∈ S, inner ℝ (B n) f • B n := (sub_add_cancel _ _).symm
  conv_rhs => rw [hsplit, norm_add_sq_real, hperp, mul_zero, add_zero, hnorm_proj]

/-- Orthogonal-projection residual identity: for any finite multi-index set `S : Finset (ι → ℕ)`,
`f - ∑ n ∈ S, ⟪P_n, f⟫ • P_n` is orthogonal to every element in the span of
`tensorPolyExpHilbertBasis hab '' S`. -/
theorem inner_sub_sum_inner_tensorPolyExpHilbertBasis_eq_zero {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (S : Finset (ι → ℕ))
    (f u : Lp ℝ 2 (polyExpBoxMeasure a b))
    (hu : u ∈ Submodule.span ℝ (tensorPolyExpHilbertBasis hab '' (S : Set (ι → ℕ)))) :
    inner ℝ (f - ∑ n ∈ S, inner ℝ (tensorPolyExpHilbertBasis hab n) f •
      tensorPolyExpHilbertBasis hab n) u = 0 := by
  set B := tensorPolyExpHilbertBasis hab
  refine Submodule.span_induction (p := fun u _ ↦
      inner ℝ (f - ∑ n ∈ S, inner ℝ (B n) f • B n) u = 0) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hu
  rintro _ ⟨m, hm, rfl⟩
  classical
  rw [Finset.mem_coe] at hm
  rw [inner_sub_left, sum_inner]
  simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp B.orthonormal]
  simp [hm, real_inner_comm f (B m)]

/-- Best $L^2$-approximation property of the truncated expansion over any finite multi-index set
`S : Finset (ι → ℕ)`. -/
theorem norm_sub_sum_inner_tensorPolyExpHilbertBasis_le {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (S : Finset (ι → ℕ))
    (f u : Lp ℝ 2 (polyExpBoxMeasure a b))
    (hu : u ∈ Submodule.span ℝ (tensorPolyExpHilbertBasis hab '' (S : Set (ι → ℕ)))) :
    ‖f - ∑ n ∈ S, inner ℝ (tensorPolyExpHilbertBasis hab n) f •
      tensorPolyExpHilbertBasis hab n‖ ≤ ‖f - u‖ := by
  set P_f := ∑ n ∈ S, inner ℝ (tensorPolyExpHilbertBasis hab n) f •
    tensorPolyExpHilbertBasis hab n
  have hP_mem : P_f ∈ Submodule.span ℝ (tensorPolyExpHilbertBasis hab '' (S : Set (ι → ℕ))) :=
    Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  have horth : inner ℝ (f - P_f) (P_f - u) = 0 :=
    inner_sub_sum_inner_tensorPolyExpHilbertBasis_eq_zero hab S f (P_f - u)
      (Submodule.sub_mem _ hP_mem hu)
  have hsq : ‖f - P_f‖ ^ 2 ≤ ‖f - u‖ ^ 2 := by
    have hsplit : f - u = (f - P_f) + (P_f - u) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖P_f - u‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-! ### 4. Coordinate partial derivatives, Euclidean Laplacian, and universal non-vanishing -/

/-- The $k$-th coordinate partial derivative $\partial_{y_i}^k P_{\mathbf{n}}^{(a,b)}(y) =
(\Psi_{n_i}^{(a_i, b_i)})^{(k)}(y_i) \prod_{j \ne i} \Psi_{n_j}^{(a_j, b_j)}(y_j)$, defined without
requiring `[DecidableEq ι]` in the signature. -/
def tensorPolyExpCoordDeriv {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) (i : ι) (k : ℕ)
    (y : ι → ℝ) : ℝ := by
  classical
  exact iteratedDeriv k (polyExpBasisFun (a i) (b i) (n i)) (y i) *
    ∏ j ∈ Finset.univ.erase i, polyExpBasisFun (a j) (b j) (n j) (y j)

theorem tensorPolyExpCoordDeriv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (n : ι → ℕ) (i : ι) (k : ℕ) :
    tensorPolyExpCoordDeriv a b n i k = fun y ↦
      iteratedDeriv k (polyExpBasisFun (a i) (b i) (n i)) (y i) *
        ∏ j ∈ Finset.univ.erase i, polyExpBasisFun (a j) (b j) (n j) (y j) := by
  ext y
  rw [tensorPolyExpCoordDeriv]
  congr 1; congr 1; congr
  exact Subsingleton.elim _ _

@[simp, grind =] theorem tensorPolyExpCoordDeriv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (n : ι → ℕ) (i : ι) (k : ℕ) (y : ι → ℝ) :
    tensorPolyExpCoordDeriv a b n i k y =
      iteratedDeriv k (polyExpBasisFun (a i) (b i) (n i)) (y i) *
        ∏ j ∈ Finset.univ.erase i, polyExpBasisFun (a j) (b j) (n j) (y j) :=
  congrFun (tensorPolyExpCoordDeriv_def a b n i k) y

/-- Order-`0` coordinate derivative recovers `tensorPolyExpBasisFun a b n y`. -/
@[simp, grind =] theorem tensorPolyExpCoordDeriv_zero {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (n : ι → ℕ) (i : ι) (y : ι → ℝ) :
    tensorPolyExpCoordDeriv a b n i 0 y = tensorPolyExpBasisFun a b n y := by
  classical
  rw [tensorPolyExpCoordDeriv_apply, iteratedDeriv_zero, tensorPolyExpBasisFun_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]

/-- Smoothness ($C^\infty$) of `tensorPolyExpCoordDeriv a b n i k` on `ι → ℝ`. -/
theorem contDiff_tensorPolyExpCoordDeriv {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ)
    (i : ι) (k : ℕ) : ContDiff ℝ ⊤ (tensorPolyExpCoordDeriv a b n i k) := by
  classical
  rw [tensorPolyExpCoordDeriv_def]
  have h1d : ContDiff ℝ ⊤ (iteratedDeriv k (polyExpBasisFun (a i) (b i) (n i))) := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (LinearIsometryEquiv.contDiff _).comp
      ((contDiff_polyExpBasisFun (a i) (b i) (n i)).iteratedFDeriv_right (by simp))
  exact (h1d.comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)).mul (contDiff_prod fun j _ ↦
    (contDiff_polyExpBasisFun (a j) (b j) (n j)).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j))

/-- Continuity of `tensorPolyExpCoordDeriv a b n i k` on `ι → ℝ`. -/
theorem continuous_tensorPolyExpCoordDeriv {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ)
    (i : ι) (k : ℕ) : Continuous (tensorPolyExpCoordDeriv a b n i k) :=
  (contDiff_tensorPolyExpCoordDeriv a b n i k).continuous

private lemma iteratedDeriv_mul_const_real (g : ℝ → ℝ) (c : ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t ↦ g t * c) s = iteratedDeriv k g s * c := by
  have hfn : iteratedDeriv k (fun t ↦ g t * c) = fun t ↦ iteratedDeriv k g t * c := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      ext t
      exact deriv_mul_const_field c
  exact congrFun hfn s

/-- Differentiating `tensorPolyExpBasisFun a b n` $k$ times with respect to the $i$-th coordinate
via `Function.update` equals `tensorPolyExpCoordDeriv a b n i k y`. -/
theorem iteratedDeriv_update_tensorPolyExpBasisFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (n : ι → ℕ) (i : ι) (k : ℕ) (y : ι → ℝ) :
    iteratedDeriv k (fun s ↦ tensorPolyExpBasisFun a b n (Function.update y i s)) (y i) =
      tensorPolyExpCoordDeriv a b n i k y := by
  have hfun : (fun s ↦ tensorPolyExpBasisFun a b n (Function.update y i s)) =
      fun s ↦ polyExpBasisFun (a i) (b i) (n i) s *
        ∏ j ∈ Finset.univ.erase i, polyExpBasisFun (a j) (b j) (n j) (y j) := by
    ext s
    rw [tensorPolyExpBasisFun_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun, iteratedDeriv_mul_const_real, tensorPolyExpCoordDeriv_apply]

private lemma iteratedFDeriv_const_eq_iteratedDeriv_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (x v : E) (k : ℕ) :
    iteratedFDeriv ℝ k f x (fun _ : Fin k ↦ v) =
      iteratedDeriv k (fun t : ℝ ↦ f (x + t • v)) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hshift : ContDiff ℝ ⊤ (fun z : E ↦ f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun t : ℝ ↦ f (x + t • v)) = (fun z : E ↦ f (x + z)) ∘ L := rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    L.iteratedFDeriv_comp_right hshift 0 (le_top : (k : WithTop ℕ∞) ≤ ⊤),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h0 : L 0 = 0 := map_zero L
  have h1 : (fun _ : Fin k ↦ L 1) = fun _ : Fin k ↦ v := by
    ext m; simp [L]
  rw [h0, h1, iteratedFDeriv_comp_add_left k x 0, add_zero]

/-- Iterated directional Fréchet derivative of `tensorPolyExpBasisFun a b n` of order `k` along the
coordinate vector `Pi.single i 1`. -/
theorem iteratedFDeriv_tensorPolyExpBasisFun_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (n : ι → ℕ) (i : ι) (k : ℕ) (y : ι → ℝ) :
    iteratedFDeriv ℝ k (tensorPolyExpBasisFun a b n) y (fun _ : Fin k ↦ Pi.single i (1 : ℝ)) =
      tensorPolyExpCoordDeriv a b n i k y := by
  rw [iteratedFDeriv_const_eq_iteratedDeriv_line (contDiff_tensorPolyExpBasisFun a b n)]
  have hline : (fun t : ℝ ↦ tensorPolyExpBasisFun a b n (y + t • Pi.single i (1 : ℝ))) =
      fun t : ℝ ↦ tensorPolyExpBasisFun a b n (Function.update y i (t + y i)) := by
    ext t
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [add_comm]
    · simp [hji]
  rw [hline, congrFun (iteratedDeriv_comp_add_const k
    (fun s ↦ tensorPolyExpBasisFun a b n (Function.update y i s)) (y i)) 0, zero_add,
    iteratedDeriv_update_tensorPolyExpBasisFun]

/-- Euclidean-space realization of `tensorPolyExpBasisFun` on `EuclideanSpace ℝ ι`. -/
def tensorPolyExpEuclidean {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  tensorPolyExpBasisFun a b n x.ofLp

theorem tensorPolyExpEuclidean_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) :
    tensorPolyExpEuclidean a b n = fun x : EuclideanSpace ℝ ι ↦
      tensorPolyExpBasisFun a b n x.ofLp := by rfl

@[simp, grind =] theorem tensorPolyExpEuclidean_apply {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (n : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    tensorPolyExpEuclidean a b n x = tensorPolyExpBasisFun a b n x.ofLp := by rfl

/-- Smoothness ($C^\infty$) of `tensorPolyExpEuclidean a b n` on `EuclideanSpace ℝ ι`. -/
theorem contDiff_tensorPolyExpEuclidean {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ) :
    ContDiff ℝ ⊤ (tensorPolyExpEuclidean a b n) :=
  (contDiff_tensorPolyExpBasisFun a b n).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).contDiff

/-- Exact coordinate formula for the Euclidean gradient $\nabla P_{\mathbf{n}}^{(a,b)}(x)$. -/
theorem gradient_tensorPolyExpEuclidean {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    (∇ (tensorPolyExpEuclidean a b n) x).ofLp i =
      tensorPolyExpCoordDeriv a b n i 1 x.ofLp := by
  classical
  have hinner : (∇ (tensorPolyExpEuclidean a b n) x).ofLp i =
      fderiv ℝ (tensorPolyExpEuclidean a b n) x (EuclideanSpace.basisFun ι ℝ i) := by
    rw [← EuclideanSpace.inner_basisFun_real, ← InnerProductSpace.toDual_apply_apply,
      toDual_gradient]
  have hf1 : fderiv ℝ (tensorPolyExpEuclidean a b n) x (EuclideanSpace.basisFun ι ℝ i) =
      iteratedFDeriv ℝ 1 (tensorPolyExpEuclidean a b n) x
        (fun _ : Fin 1 ↦ EuclideanSpace.basisFun ι ℝ i) :=
    (iteratedFDeriv_one_apply (fun _ : Fin 1 ↦ EuclideanSpace.basisFun ι ℝ i)).symm
  rw [hinner, hf1, iteratedFDeriv_const_eq_iteratedDeriv_line
    (contDiff_tensorPolyExpEuclidean a b n)]
  have hline : (fun t : ℝ ↦ tensorPolyExpEuclidean a b n
      (x + t • EuclideanSpace.basisFun ι ℝ i)) =
        fun t : ℝ ↦ tensorPolyExpBasisFun a b n (Function.update x.ofLp i (t + x.ofLp i)) := by
    ext t
    rw [tensorPolyExpEuclidean_apply, EuclideanSpace.basisFun_apply]
    congr 1; ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [add_comm]
    · simp [hji]
  rw [hline, congrFun (iteratedDeriv_comp_add_const 1
    (fun s ↦ tensorPolyExpBasisFun a b n (Function.update x.ofLp i s)) (x.ofLp i)) 0, zero_add,
    iteratedDeriv_update_tensorPolyExpBasisFun]

/-- Exact coordinate formula for the Euclidean Laplacian
$\Delta P_{\mathbf{n}}^{(a,b)}(x) = \sum_{i \in \iota} \partial_{x_i}^2 P_{\mathbf{n}}^{(a,b)}(x)$.
-/
theorem laplacian_tensorPolyExpEuclidean {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n : ι → ℕ)
    (x : EuclideanSpace ℝ ι) :
    Δ (tensorPolyExpEuclidean a b n) x = ∑ i, tensorPolyExpCoordDeriv a b n i 2 x.ofLp := by
  classical
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (tensorPolyExpEuclidean a b n) (EuclideanSpace.basisFun ι ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : ![EuclideanSpace.basisFun ι ℝ i, EuclideanSpace.basisFun ι ℝ i] =
      fun _ : Fin 2 ↦ EuclideanSpace.basisFun ι ℝ i := by
    ext m; fin_cases m <;> rfl
  rw [hvec, iteratedFDeriv_const_eq_iteratedDeriv_line (contDiff_tensorPolyExpEuclidean a b n)]
  have hline : (fun t : ℝ ↦ tensorPolyExpEuclidean a b n
      (x + t • EuclideanSpace.basisFun ι ℝ i)) =
        fun t : ℝ ↦ tensorPolyExpBasisFun a b n (Function.update x.ofLp i (t + x.ofLp i)) := by
    ext t
    rw [tensorPolyExpEuclidean_apply, EuclideanSpace.basisFun_apply]
    congr 1; ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [add_comm]
    · simp [hji]
  rw [hline, congrFun (iteratedDeriv_comp_add_const 2
    (fun s ↦ tensorPolyExpBasisFun a b n (Function.update x.ofLp i s)) (x.ofLp i)) 0, zero_add,
    iteratedDeriv_update_tensorPolyExpBasisFun]

/-- Universal non-vanishing of coordinate partial derivatives: for $a_j < b_j$ ($j \in \iota$) and
every $n \in \mathbb{N}^\iota$, $i \in \iota$, and $k \in \mathbb{N}$,
`tensorPolyExpCoordDeriv a b n i k` does not vanish identically on `polyExpBox a b`. -/
theorem exists_mem_polyExpBox_tensorPolyExpCoordDeriv_ne_zero {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (n : ι → ℕ) (i : ι) (k : ℕ) :
    ∃ y ∈ polyExpBox a b, tensorPolyExpCoordDeriv a b n i k y ≠ 0 := by
  classical
  obtain ⟨s_i, hsi_mem, hsi_ne⟩ :=
    exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero (hab i) (n i) k
  have hrest : ∀ j : ι, ∃ s_j ∈ Set.Ioo (a j) (b j),
      polyExpBasisFun (a j) (b j) (n j) s_j ≠ 0 := fun j ↦ by
    simpa only [iteratedDeriv_zero] using
      exists_mem_Ioo_iteratedDeriv_polyExpBasisFun_ne_zero (hab j) (n j) 0
  choose s_rest hs_mem hs_ne using hrest
  let y : ι → ℝ := Function.update s_rest i s_i
  refine ⟨y, mem_polyExpBox.mpr fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · simpa [y] using hsi_mem
    · simpa [y, hji] using hs_mem j
  · rw [tensorPolyExpCoordDeriv_apply]
    have hyi : y i = s_i := Function.update_self i s_i s_rest
    rw [hyi]
    refine mul_ne_zero hsi_ne (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    dsimp only [y]
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact hs_ne j

/-- Exact coordinatewise factorization of the squared $L^2(\mathcal{B}(a, b))$ norm of
`tensorPolyExpCoordDeriv a b n i k` for $a_j < b_j$. -/
theorem integral_polyExpBox_tensorPolyExpCoordDeriv_sq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ j, a j < b j) (n : ι → ℕ) (i : ι) (k : ℕ) :
    ∫ y in polyExpBox a b, (tensorPolyExpCoordDeriv a b n i k y) ^ 2 =
      ∫ s in Set.Ioo (a i) (b i),
        (iteratedDeriv k (polyExpBasisFun (a i) (b i) (n i)) s) ^ 2 := by
  classical
  rw [← polyExpBoxMeasure_eq_restrict, polyExpBoxMeasure_def]
  let g : ∀ j : ι, ℝ → ℝ := fun j s ↦
    if j = i then (iteratedDeriv k (polyExpBasisFun (a i) (b i) (n i)) s) ^ 2
    else (polyExpBasisFun (a j) (b j) (n j) s) ^ 2
  have hpt : ∀ y : ι → ℝ, (tensorPolyExpCoordDeriv a b n i k y) ^ 2 = ∏ j : ι, g j (y j) := by
    intro y
    rw [tensorPolyExpCoordDeriv_apply, mul_pow, ← Finset.prod_pow,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (y j)) (Finset.mem_univ i)]
    simp only [g, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [Finset.ne_of_mem_erase hj]
  simp_rw [hpt, integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hone : ∏ j ∈ Finset.univ.erase i,
      ∫ s in Set.Ioo (a j) (b j), g j s = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [g, hji, ↓reduceIte, sq]
    simpa using integral_Ioo_polyExpBasisFun_mul (hab j) (n j) (n j)
  rw [hone, mul_one]
  simp [g]

/-- Strict positivity of the squared $L^2(\mathcal{B}(a, b))$ norm of every coordinate partial
derivative `tensorPolyExpCoordDeriv a b n i k` when $a_j < b_j$. -/
theorem integral_polyExpBox_tensorPolyExpCoordDeriv_sq_pos {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (n : ι → ℕ) (i : ι) (k : ℕ) :
    0 < ∫ y in polyExpBox a b, (tensorPolyExpCoordDeriv a b n i k y) ^ 2 := by
  rw [integral_polyExpBox_tensorPolyExpCoordDeriv_sq hab n i k]
  exact integral_Ioo_iteratedDeriv_polyExpBasisFun_sq_pos (hab i) (n i) k

/-- Affine-diagonal non-vanishing of the sum of second coordinate partial derivatives: whenever
`Nonempty ι` and $a_j < b_j$ for all $j \in \iota$, $\sum_{i \in \iota} \partial_{y_i}^2
P_{\mathbf{n}}^{(a,b)}$ does not vanish identically on `polyExpBox a b`. -/
theorem exists_mem_polyExpBox_sum_second_deriv_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (n : ι → ℕ) :
    ∃ y ∈ polyExpBox a b, (∑ i, tensorPolyExpCoordDeriv a b n i 2 y) ≠ 0 := by
  classical
  let γ : ℝ → ι → ℝ := fun τ j ↦ a j + τ * (b j - a j)
  have hγ_mem : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, γ τ ∈ polyExpBox a b := fun τ hτ ↦
    mem_polyExpBox.mpr fun j ↦ by
      have hlen : 0 < b j - a j := sub_pos.mpr (hab j)
      exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  let L : ι → Polynomial ℝ := fun j ↦
    Polynomial.C (a j) + Polynomial.C (b j - a j) * Polynomial.X
  have hL_eval : ∀ (j : ι) (τ : ℝ), (L j).eval τ = γ τ j := fun j τ ↦ by
    simp [L, γ, mul_comm]
  have hL_deg : ∀ j : ι, (L j).natDegree = 1 := fun j ↦ by
    have hne : b j - a j ≠ 0 := (sub_pos.mpr (hab j)).ne'
    dsimp only [L]
    rw [add_comm]
    exact Polynomial.natDegree_eq_of_degree_eq_some (by
      rw [Polynomial.degree_add_C (by rw [Polynomial.degree_C_mul_X hne]; exact zero_lt_one),
        Polynomial.degree_C_mul_X hne, Nat.cast_one])
  have hL_lc : ∀ j : ι, (L j).leadingCoeff = b j - a j := fun j ↦ by
    rw [Polynomial.leadingCoeff, hL_deg j]
    simp [L]
  let R : ι → ℕ → Polynomial ℝ := fun j k ↦
    (polyExpIterDerivPoly (a j) (b j) (n j) k).comp (L j)
  let d : ι → ℝ := fun j ↦
    (Real.sqrt (polyExpNormSq (a j) (b j) (n j)))⁻¹ * (b j - a j) ^ n j
  have hd_pos : ∀ j : ι, 0 < d j := fun j ↦
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (polyExpNormSq_pos (hab j) (n j))))
      (pow_pos (sub_pos.mpr (hab j)) _)
  have hR_deg : ∀ (j : ι) (k : ℕ), (R j k).natDegree = n j := fun j k ↦ by
    rw [Polynomial.natDegree_comp, natDegree_polyExpIterDerivPoly (hab j) (n j) k, hL_deg j,
      mul_one]
  have hR_lc : ∀ (j : ι) (k : ℕ), (R j k).leadingCoeff = d j := fun j k ↦ by
    have h1 : (L j).natDegree ≠ 0 := by rw [hL_deg j]; exact one_ne_zero
    rw [Polynomial.leadingCoeff_comp h1, leadingCoeff_polyExpIterDerivPoly (hab j) (n j) k,
      natDegree_polyExpIterDerivPoly (hab j) (n j) k, hL_lc j]
  have hR_ne : ∀ (j : ι) (k : ℕ), R j k ≠ 0 := fun j k h0 ↦ by
    have hlc := hR_lc j k
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact (hd_pos j).ne hlc
  let S : ι → Polynomial ℝ := fun i ↦ R i 2 * ∏ j ∈ Finset.univ.erase i, R j 0
  let N : ℕ := ∑ j : ι, n j
  have hS_coeff : ∀ i : ι, (S i).coeff N = ∏ j : ι, d j := fun i ↦ by
    have hdegS : (S i).natDegree = N := by
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, R j 0) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hR_ne j 0
      rw [Polynomial.natDegree_mul (hR_ne i 2) hprod_ne, hR_deg i 2,
        Polynomial.natDegree_prod _ _ fun j _ ↦ hR_ne j 0]
      simp_rw [hR_deg]
      exact Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    rw [← hdegS, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_prod, hR_lc i 2]
    simp_rw [hR_lc]
    exact Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
  let P : Polynomial ℝ := ∑ i : ι, S i
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff N = (Fintype.card ι : ℝ) * ∏ j : ι, d j := by
      simp [P, hS_coeff]
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    have hpos : 0 < (Fintype.card ι : ℝ) * ∏ j : ι, d j :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Finset.prod_pos fun j _ ↦ hd_pos j)
    exact hpos.ne hcoeff
  have hex_tau : ∃ τ ∈ Set.Ioo (0 : ℝ) 1, P.eval τ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne (Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.Ioo_infinite zero_lt_one).mono fun τ hτ ↦ hall τ hτ))
  obtain ⟨τ₀, hτ₀_mem, hτ₀_ne⟩ := hex_tau
  refine ⟨γ τ₀, hγ_mem τ₀ hτ₀_mem, ?_⟩
  have hsum_eval : (∑ i : ι, tensorPolyExpCoordDeriv a b n i 2 (γ τ₀)) =
      P.eval τ₀ * ∏ j : ι, polyExpEnvelope (a j) (b j) (γ τ₀ j) := by
    simp only [P, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorPolyExpCoordDeriv_apply, iteratedDeriv_polyExpBasisFun]
    have hrest_eq : (∏ j ∈ Finset.univ.erase i, polyExpBasisFun (a j) (b j) (n j) (γ τ₀ j)) =
        (∏ j ∈ Finset.univ.erase i, (R j 0).eval τ₀) *
          ∏ j ∈ Finset.univ.erase i, polyExpEnvelope (a j) (b j) (γ τ₀ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h0 := iteratedDeriv_polyExpBasisFun (a j) (b j) (n j) 0 (γ τ₀ j)
      rw [iteratedDeriv_zero] at h0
      rw [h0, ← hL_eval j τ₀, ← Polynomial.eval_comp]
    rw [hrest_eq]
    have hi_eq : (polyExpIterDerivPoly (a i) (b i) (n i) 2).eval (γ τ₀ i) = (R i 2).eval τ₀ := by
      rw [← hL_eval i τ₀, ← Polynomial.eval_comp]
    have henv_eq : polyExpEnvelope (a i) (b i) (γ τ₀ i) *
        (∏ j ∈ Finset.univ.erase i, polyExpEnvelope (a j) (b j) (γ τ₀ j)) =
          ∏ j : ι, polyExpEnvelope (a j) (b j) (γ τ₀ j) :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ polyExpEnvelope (a j) (b j) (γ τ₀ j))
        (Finset.mem_univ i)
    simp only [S, Polynomial.eval_mul, Polynomial.eval_prod, hi_eq]
    linear_combination ((R i 2).eval τ₀ * ∏ j ∈ Finset.univ.erase i, (R j 0).eval τ₀) * henv_eq
  rw [hsum_eval]
  exact mul_ne_zero hτ₀_ne
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ polyExpEnvelope_ne_zero (a j) (b j) (γ τ₀ j))

/-- Whenever `Nonempty ι` and $a_j < b_j$ for all $j \in \iota$, the sum of second coordinate
partial derivatives has strictly positive squared $L^2(\mathcal{B}(a, b))$ norm. -/
theorem integral_polyExpBox_sum_second_deriv_sq_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (n : ι → ℕ) :
    0 < ∫ y in polyExpBox a b, (∑ i, tensorPolyExpCoordDeriv a b n i 2 y) ^ 2 := by
  obtain ⟨y₀, hy₀, hne⟩ := exists_mem_polyExpBox_sum_second_deriv_ne_zero hab n
  have hcont : Continuous (fun y : ι → ℝ ↦ (∑ i, tensorPolyExpCoordDeriv a b n i 2 y) ^ 2) :=
    ((ContDiff.sum fun i _ ↦ contDiff_tensorPolyExpCoordDeriv a b n i 2).continuous).pow 2
  exact setIntegral_polyExpBox_pos_of_continuous_nonneg_ne_zero hcont
    (fun _ ↦ sq_nonneg _) hy₀ (pow_ne_zero 2 hne)

/-- Euclidean Laplacian non-vanishing: whenever `Nonempty ι` and $a_j < b_j$ for all $j \in \iota$,
there exists `x : EuclideanSpace ℝ ι` inside `polyExpBox a b` where
`Δ (tensorPolyExpEuclidean a b n) x ≠ 0`. -/
theorem exists_laplacian_tensorPolyExpEuclidean_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (n : ι → ℕ) :
    ∃ x : EuclideanSpace ℝ ι, x.ofLp ∈ polyExpBox a b ∧
      Δ (tensorPolyExpEuclidean a b n) x ≠ 0 := by
  obtain ⟨y, hy, hne⟩ := exists_mem_polyExpBox_sum_second_deriv_ne_zero hab n
  refine ⟨WithLp.toLp 2 y, hy, ?_⟩
  rwa [laplacian_tensorPolyExpEuclidean]

/-- Sharpness of `[Nonempty ι]`: on `EuclideanSpace ℝ (Fin 0)`, the Laplacian of
`tensorPolyExpEuclidean a b n` vanishes identically. -/
theorem laplacian_tensorPolyExpEuclidean_fin_zero (a b : Fin 0 → ℝ) (n : Fin 0 → ℕ)
    (x : EuclideanSpace ℝ (Fin 0)) :
    Δ (tensorPolyExpEuclidean a b n) x = 0 := by
  rw [laplacian_tensorPolyExpEuclidean]
  simp

end

end PaperLib.MeasureTheory
