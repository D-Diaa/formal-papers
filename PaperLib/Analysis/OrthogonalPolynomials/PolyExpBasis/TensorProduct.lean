module

public import PaperLib.Analysis.OrthogonalPolynomials.PolyExpBasis.Univariate

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Multivariate Tensor-Product Polynomial-Exponential Basis and Galerkin Truncation

Constructs the multivariate tensor-product polynomial-exponential orthonormal basis
$\{P_{\mathbf{n}}\}_{\mathbf{n} \in \mathbb{N}^d}$ on $\Omega_d(R) = (-R, R)^d \subseteq
\mathbb{R}^d$ ($R > 0$), proves Fubini factorization of separable integrals and
$L^2(\Omega_d(R))$ Hilbert-basis completeness via Stone–Weierstrass approximation, and develops
rectangular Galerkin truncation $S_{\mathbf{N}}$ with exact first- and second-order partial
derivatives, orthogonal projection and Bessel/best-approximation inequalities, bounded-degree
polynomial-exponential reproduction, non-vanishing partial derivatives of basis modes, and
slicewise Klibanov Gram coupling yielding zero-kernel injectivity of $\partial_{x_i}$.

## Main declarations

- **Hypercube and separable Fubini integration**: `PaperLib.PolyExpBasis.openBox`,
  `PaperLib.PolyExpBasis.openBox_def`, `PaperLib.PolyExpBasis.mem_openBox_iff`,
  `PaperLib.PolyExpBasis.isOpen_openBox`, `PaperLib.PolyExpBasis.nonempty_openBox`,
  `PaperLib.PolyExpBasis.volume_openBox`,
  `PaperLib.PolyExpBasis.instIsFiniteMeasureRestrictOpenBox`,
  `PaperLib.PolyExpBasis.integrableOn_fintype_prod_openBox`,
  `PaperLib.PolyExpBasis.integral_fintype_prod_openBox`.
- **Tensor-product modes and Hilbert-basis completeness**: `PaperLib.PolyExpBasis.tensorPolyExpFun`,
  `PaperLib.PolyExpBasis.tensorPolyExpFun_def`, `PaperLib.PolyExpBasis.tensorPolyExpFun_apply`,
  `PaperLib.PolyExpBasis.tensorPolyExpFun_zero`, `PaperLib.PolyExpBasis.tensorPolyExpFun_zero_rpow`,
  `PaperLib.PolyExpBasis.contDiff_tensorPolyExpFun`,
  `PaperLib.PolyExpBasis.continuous_tensorPolyExpFun`,
  `PaperLib.PolyExpBasis.differentiable_tensorPolyExpFun`,
  `PaperLib.PolyExpBasis.memLp_tensorPolyExpFun`,
  `PaperLib.PolyExpBasis.integral_tensorPolyExpFun_mul`,
  `PaperLib.PolyExpBasis.integral_tensorPolyExpFun_sq`, `PaperLib.PolyExpBasis.tensorPolyExpToLp`,
  `PaperLib.PolyExpBasis.orthonormal_tensorPolyExpToLp`,
  `PaperLib.PolyExpBasis.topologicalClosure_span_range_tensorPolyExpToLp`,
  `PaperLib.PolyExpBasis.tensorPolyExpHilbertBasis`,
  `PaperLib.PolyExpBasis.coe_tensorPolyExpHilbertBasis`, `PaperLib.PolyExpBasis.tensorPolyExpCoeff`,
  `PaperLib.PolyExpBasis.repr_tensorPolyExpHilbertBasis_toLp`,
  `PaperLib.PolyExpBasis.hasSum_tensorPolyExpHilbertBasis`,
  `PaperLib.PolyExpBasis.summable_tensorPolyExpCoeff_sq`,
  `PaperLib.PolyExpBasis.tsum_tensorPolyExpCoeff_sq`.
- **Galerkin truncation, partial derivatives, and $\partial_{x_i}$ injectivity**:
  `PaperLib.PolyExpBasis.truncIndexBox`, `PaperLib.PolyExpBasis.mem_truncIndexBox_iff`,
  `PaperLib.PolyExpBasis.card_truncIndexBox`, `PaperLib.PolyExpBasis.truncIndexBox_eq_empty_iff`,
  `PaperLib.PolyExpBasis.tensorPolyExpTruncSubspace`, `PaperLib.PolyExpBasis.tensorPolyExpTrunc`,
  `PaperLib.PolyExpBasis.contDiff_tensorPolyExpTrunc`,
  `PaperLib.PolyExpBasis.fderiv_tensorPolyExpFun_single`,
  `PaperLib.PolyExpBasis.secondPartial_tensorPolyExpFun_self`,
  `PaperLib.PolyExpBasis.secondPartial_tensorPolyExpFun_of_ne`,
  `PaperLib.PolyExpBasis.secondPartial_tensorPolyExpFun`,
  `PaperLib.PolyExpBasis.fderiv_tensorPolyExpTrunc_single`,
  `PaperLib.PolyExpBasis.secondPartial_tensorPolyExpTrunc`,
  `PaperLib.PolyExpBasis.integral_sub_tensorPolyExpTrunc_mul_eq_zero`,
  `PaperLib.PolyExpBasis.integral_tensorPolyExpTrunc_sq`,
  `PaperLib.PolyExpBasis.integral_tensorPolyExpTrunc_sq_le`,
  `PaperLib.PolyExpBasis.integral_sub_tensorPolyExpTrunc_sq_le`,
  `PaperLib.PolyExpBasis.tensorPolyExpTrunc_prod_polyExpEval`,
  `PaperLib.PolyExpBasis.tensorPolyExpTrunc_mvPolynomial_mul_exp`,
  `PaperLib.PolyExpBasis.integral_fderiv_tensorPolyExpFun_single_sq`,
  `PaperLib.PolyExpBasis.integral_fderiv_tensorPolyExpFun_single_sq_pos`,
  `PaperLib.PolyExpBasis.exists_fderiv_tensorPolyExpFun_single_ne_zero`,
  `PaperLib.PolyExpBasis.integral_secondPartial_tensorPolyExpFun_sq_pos`,
  `PaperLib.PolyExpBasis.exists_secondPartial_tensorPolyExpFun_ne_zero`,
  `PaperLib.PolyExpBasis.integral_iterate_fderiv_single_tensorPolyExpFun_sq`,
  `PaperLib.PolyExpBasis.integral_iterate_fderiv_single_tensorPolyExpFun_sq_pos`,
  `PaperLib.PolyExpBasis.exists_iterate_fderiv_single_tensorPolyExpFun_ne_zero`,
  `PaperLib.PolyExpBasis.integral_tensorPolyExpFun_mul_fderiv_truncSpan`,
  `PaperLib.PolyExpBasis.eq_zero_of_fderiv_truncSpan_ae_eq_zero`,
  `PaperLib.PolyExpBasis.eq_zero_of_fderiv_truncSpan_eqOn_zero`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace PaperLib.PolyExpBasis

/-! ### 1. Open Symmetric Hypercube and Separable Fubini Product Lemma -/

section OpenBoxAndFubini

/-- The open symmetric hypercube $\Omega_d(R) = (-R, R)^d \subseteq \mathbb{R}^d$. -/
def openBox (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioo (-R) R)

/-- Unfolding identity for `PaperLib.PolyExpBasis.openBox`. -/
theorem openBox_def (d : ℕ) (R : ℝ) :
    openBox d R = Set.pi Set.univ (fun _ ↦ Set.Ioo (-R) R) := by rfl

@[grind =]
theorem mem_openBox_iff {d : ℕ} {R : ℝ} {x : Fin d → ℝ} :
    x ∈ openBox d R ↔ ∀ k : Fin d, x k ∈ Set.Ioo (-R) R :=
  Set.mem_univ_pi

/-- The symmetric hypercube $\Omega_d(R)$ is an open subset of $\mathbb{R}^d$. -/
theorem isOpen_openBox (d : ℕ) (R : ℝ) : IsOpen (openBox d R) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- For $R > 0$, the open symmetric hypercube $\Omega_d(R)$ is nonempty. -/
theorem nonempty_openBox {d : ℕ} {R : ℝ} (hR : 0 < R) : (openBox d R).Nonempty :=
  ⟨0, mem_openBox_iff.mpr fun _ ↦ ⟨neg_lt_zero.mpr hR, hR⟩⟩

private lemma openBox_subset_pi_Icc (d : ℕ) (R : ℝ) :
    openBox d R ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R) :=
  Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self

/-- For $R \ge 0$, the $d$-dimensional Lebesgue volume of $\Omega_d(R)$ equals $(2R)^d$. -/
theorem volume_openBox (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume (openBox d R) = ENNReal.ofReal ((2 * R) ^ d) := by
  rw [openBox_def, Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg zero_le_two hR)]

/-- Lebesgue measure restricted to $\Omega_d(R)$ is finite for all $d \in \mathbb{N}$, $R \in
\mathbb{R}$. -/
instance instIsFiniteMeasureRestrictOpenBox (d : ℕ) (R : ℝ) :
    IsFiniteMeasure (volume.restrict (openBox d R)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, openBox_def, Real.volume_pi_Ioo]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma restrict_volume_openBox (d : ℕ) (R : ℝ) :
    volume.restrict (openBox d R) =
      Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ioo (-R) R)) := by
  rw [openBox_def, volume_pi, Measure.restrict_pi_pi]

/-- **Separable product integrability over $\Omega_d(R)$**: if each $g_k$ is Lebesgue integrable
on $(-R, R)$, then $\mathbf{x} \mapsto \prod_{k = 1}^d g_k(x_k)$ is integrable on $\Omega_d(R)$. -/
theorem integrableOn_fintype_prod_openBox {d : ℕ} {R : ℝ} {g : Fin d → ℝ → ℝ}
    (hg : ∀ k : Fin d, IntegrableOn (g k) (Set.Ioo (-R) R) volume) :
    IntegrableOn (fun x : Fin d → ℝ ↦ ∏ k : Fin d, g k (x k)) (openBox d R) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-R) R)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [IntegrableOn, restrict_volume_openBox]
  exact MeasureTheory.Integrable.fintype_prod hg

/-- **Fubini factorization of separable integrals over $\Omega_d(R)$**:
$\int_{\Omega_d(R)} \prod_{k = 1}^d g_k(x_k)\,d\mathbf{x} =
\prod_{k = 1}^d \int_{-R}^R g_k(t)\,dt$. -/
theorem integral_fintype_prod_openBox {d : ℕ} (R : ℝ) (g : Fin d → ℝ → ℝ) :
    (∫ x in openBox d R, ∏ k : Fin d, g k (x k)) =
      ∏ k : Fin d, ∫ t in Set.Ioo (-R) R, g k t := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-R) R)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [restrict_volume_openBox]
  exact MeasureTheory.integral_fintype_prod_eq_prod g

end OpenBoxAndFubini

/-! ### 2. Tensor-Product Polynomial-Exponential Modes and Hilbert-Basis Completeness -/

section TensorBasisAndCompleteness

/-- The multivariate tensor-product polynomial-exponential mode
$P_{R, \mathbf{n}}(\mathbf{x}) = \prod_{k = 1}^d \Psi_{R, n_k}(x_k)$. -/
def tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, polyExpBasisFun R (n k) (x k)

/-- Function-level unfolding identity for `PaperLib.PolyExpBasis.tensorPolyExpFun`. -/
theorem tensorPolyExpFun_def {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    tensorPolyExpFun R n = fun x ↦ ∏ k : Fin d, polyExpBasisFun R (n k) (x k) := by rfl

@[simp, grind =]
theorem tensorPolyExpFun_apply {d : ℕ} (R : ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorPolyExpFun R n x = ∏ k : Fin d, polyExpBasisFun R (n k) (x k) := by rfl

/-- Explicit ground mode $P_{R, \mathbf{0}}(\mathbf{x}) = (\sqrt{\sinh(2R)})^{-d}
\exp(\sum_{k = 1}^d x_k)$ ($R > 0$). -/
theorem tensorPolyExpFun_zero {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin d → ℝ) :
    tensorPolyExpFun R (0 : Fin d → ℕ) x =
      Real.exp (∑ k : Fin d, x k) / (Real.sqrt (Real.sinh (2 * R))) ^ d := by
  rw [tensorPolyExpFun_apply]
  simp_rw [Pi.zero_apply, polyExpBasisFun_zero hR]
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Real-power ground mode $P_{R, \mathbf{0}}(\mathbf{x}) = (\sinh(2R))^{-d / 2}
\exp(\sum_{k = 1}^d x_k)$ ($R > 0$). -/
theorem tensorPolyExpFun_zero_rpow {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin d → ℝ) :
    tensorPolyExpFun R (0 : Fin d → ℕ) x =
      (Real.sinh (2 * R)) ^ (-(d : ℝ) / 2) * Real.exp (∑ k : Fin d, x k) := by
  have hsinh : 0 < Real.sinh (2 * R) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by linarith : -(2 * R) < 2 * R)]
  rw [tensorPolyExpFun_zero hR, div_eq_inv_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (Real.sinh (2 * R) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul hsinh.le, ← Real.rpow_neg hsinh.le]
  congr 2; ring

/-- Every tensor-product mode $P_{R, \mathbf{n}}$ is $C^\infty$-smooth on $\mathbb{R}^d$. -/
theorem contDiff_tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    ContDiff ℝ ⊤ (tensorPolyExpFun R n) := by
  rw [tensorPolyExpFun_def]
  exact contDiff_prod fun k _ ↦
    (contDiff_polyExpBasisFun R (n k)).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k)

/-- Every tensor-product mode $P_{R, \mathbf{n}}$ is continuous on $\mathbb{R}^d$. -/
theorem continuous_tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    Continuous (tensorPolyExpFun R n) :=
  (contDiff_tensorPolyExpFun R n).continuous

/-- Every tensor-product mode $P_{R, \mathbf{n}}$ is differentiable on $\mathbb{R}^d$. -/
theorem differentiable_tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    Differentiable ℝ (tensorPolyExpFun R n) :=
  (contDiff_tensorPolyExpFun R n).differentiable (by simp)

/-- Every tensor-product mode $P_{R, \mathbf{n}}$ belongs to $L^2(\Omega_d(R))$. -/
theorem memLp_tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    MemLp (tensorPolyExpFun R n) 2 (volume.restrict (openBox d R)) := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_tensorPolyExpFun R n).continuousOn
  refine MemLp.of_bound (continuous_tensorPolyExpFun R n).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (isOpen_openBox d R).measurableSet] with x hx
  exact hC x (openBox_subset_pi_Icc d R hx)

/-- **Multivariate $L^2(\Omega_d(R))$ orthonormality ($R > 0$)**:
$\int_{\Omega_d(R)} P_{R, \mathbf{m}}(\mathbf{x}) P_{R, \mathbf{n}}(\mathbf{x})\,d\mathbf{x} =
\delta_{\mathbf{m}, \mathbf{n}}$. -/
theorem integral_tensorPolyExpFun_mul {d : ℕ} {R : ℝ} (hR : 0 < R) (m n : Fin d → ℕ) :
    (∫ x in openBox d R, tensorPolyExpFun R m x * tensorPolyExpFun R n x) =
      if m = n then 1 else 0 := by
  have hprod : (fun x : Fin d → ℝ ↦ tensorPolyExpFun R m x * tensorPolyExpFun R n x) =
      fun x ↦ ∏ k : Fin d, (polyExpBasisFun R (m k) (x k) * polyExpBasisFun R (n k) (x k)) := by
    ext x; rw [tensorPolyExpFun_apply, tensorPolyExpFun_apply, ← Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_openBox R
    (fun k t ↦ polyExpBasisFun R (m k) t * polyExpBasisFun R (n k) t)]
  simp_rw [integral_polyExpBasisFun_mul hR]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hmn
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Unit $L^2(\Omega_d(R))$ squared norm $\int_{\Omega_d(R)} P_{R, \mathbf{n}}^2 = 1$ ($R > 0$). -/
theorem integral_tensorPolyExpFun_sq {d : ℕ} {R : ℝ} (hR : 0 < R) (n : Fin d → ℕ) :
    (∫ x in openBox d R, (tensorPolyExpFun R n x) ^ 2) = 1 := by
  simpa only [sq, ↓reduceIte] using integral_tensorPolyExpFun_mul hR n n

/-- The $L^2(\Omega_d(R))$ equivalence class $[P_{R, \mathbf{n}}]$. -/
def tensorPolyExpToLp {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    Lp ℝ 2 (volume.restrict (openBox d R)) :=
  (memLp_tensorPolyExpFun R n).toLp (tensorPolyExpFun R n)

/-- Unfolding identity for `PaperLib.PolyExpBasis.tensorPolyExpToLp`. -/
theorem tensorPolyExpToLp_def {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    tensorPolyExpToLp R n = (memLp_tensorPolyExpFun R n).toLp (tensorPolyExpFun R n) := by rfl

/-- Almost-everywhere representative of `tensorPolyExpToLp R n` on $\Omega_d(R)$. -/
theorem coeFn_tensorPolyExpToLp {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    ⇑(tensorPolyExpToLp R n) =ᵐ[volume.restrict (openBox d R)] tensorPolyExpFun R n :=
  (memLp_tensorPolyExpFun R n).coeFn_toLp

/-- Orthonormality of $\{[P_{R, \mathbf{n}}]\}_{\mathbf{n} \in \mathbb{N}^d}$ in
$L^2(\Omega_d(R))$ ($R > 0$). -/
theorem orthonormal_tensorPolyExpToLp {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Orthonormal ℝ (tensorPolyExpToLp (d := d) R) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [MeasureTheory.L2.inner_def, ← integral_tensorPolyExpFun_mul hR m n]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorPolyExpToLp R m, coeFn_tensorPolyExpToLp R n] with x hm hn
  rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma prod_polyExpEval_eq_sum_piFinset {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {p : Fin d → Polynomial ℝ} (hp : ∀ k, ∀ m ≥ N k, (p k).coeff m = 0)
    (x : Fin d → ℝ) :
    (∏ k : Fin d, polyExpEval (p k) (x k)) =
      ∑ n ∈ Fintype.piFinset (fun k ↦ Finset.range (N k)),
        (∏ k : Fin d, polyExpCoeff R (polyExpEval (p k)) (n k)) * tensorPolyExpFun R n x := by
  have hexp : ∀ k : Fin d, polyExpEval (p k) (x k) =
      ∑ s ∈ Finset.range (N k),
        polyExpCoeff R (polyExpEval (p k)) s * polyExpBasisFun R s (x k) := fun k ↦ by
    simpa only [polyExpCoeff_def] using polyExpEval_eq_sum_range_polyExpBasisFun hR (hp k) (x k)
  simp_rw [hexp]; rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Finset.prod_mul_distrib, tensorPolyExpFun_apply]

private lemma memLp_mvPolynomial_mul_exp {d : ℕ} (R : ℝ) (Q : MvPolynomial (Fin d) ℝ) :
    MemLp (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) 2
      (volume.restrict (openBox d R)) := by
  have hcont : Continuous
      (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) := by
    have hQ : Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q) := by
      simp_rw [MvPolynomial.eval_eq']; fun_prop
    exact hQ.mul (by fun_prop)
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (isOpen_openBox d R).measurableSet] with x hx
  exact hC x (openBox_subset_pi_Icc d R hx)

private lemma coeFn_finset_sum_lp {d : ℕ} {ι : Type*} (R : ℝ) (s : Finset ι)
    (g : ι → Lp ℝ 2 (volume.restrict (openBox d R))) (g₀ : ι → (Fin d → ℝ) → ℝ)
    (hg : ∀ i ∈ s, ⇑(g i) =ᵐ[volume.restrict (openBox d R)] g₀ i) :
    ⇑(∑ i ∈ s, g i) =ᵐ[volume.restrict (openBox d R)] fun x ↦ ∑ i ∈ s, g₀ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (openBox d R))] with x hx
    rw [hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), hg a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))] with x hadd ha_eq hs_eq
    rw [hadd, Pi.add_apply, ha_eq, hs_eq, Finset.sum_insert ha]

private lemma toLp_mvPolynomial_mul_exp_mem_span {d : ℕ} {R : ℝ} (hR : 0 < R)
    (Q : MvPolynomial (Fin d) ℝ) :
    (memLp_mvPolynomial_mul_exp R Q).toLp
        (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) ∈
      Submodule.span ℝ (Set.range (tensorPolyExpToLp (d := d) R)) := by
  let box := fun α : Fin d →₀ ℕ ↦ Fintype.piFinset (fun k : Fin d ↦ Finset.range (α k + 1))
  let wt := fun (α : Fin d →₀ ℕ) (n : Fin d → ℕ) ↦
    ∏ k : Fin d, polyExpCoeff R (polyExpEval (Polynomial.X ^ (α k))) (n k)
  have hpt : ∀ x : Fin d → ℝ, MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k) =
      ∑ α ∈ Q.support, Q.coeff α * ∑ n ∈ box α, wt α n * tensorPolyExpFun R n x := fun x ↦ by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_assoc]; congr 1
    have hmon : (∏ k : Fin d, x k ^ α k) * Real.exp (∑ k : Fin d, x k) =
        ∏ k : Fin d, polyExpEval (Polynomial.X ^ (α k)) (x k) := by
      rw [Real.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ (polyExpEval_X_pow (α k) (x k)).symm
    rw [hmon]
    refine prod_polyExpEval_eq_sum_piFinset hR (N := fun k ↦ α k + 1) (fun k m hm ↦ ?_) x
    have hne : m ≠ α k := (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm).ne'
    simp [Polynomial.coeff_X_pow, hne]
  have hinner : ∀ α : Fin d →₀ ℕ,
      ⇑(∑ n ∈ box α, wt α n • tensorPolyExpToLp R n) =ᵐ[volume.restrict (openBox d R)]
        fun x ↦ ∑ n ∈ box α, wt α n * tensorPolyExpFun R n x := fun α ↦
    coeFn_finset_sum_lp R (box α) _ _ fun n _ ↦ by
      filter_upwards [Lp.coeFn_smul (wt α n) (tensorPolyExpToLp R n),
        coeFn_tensorPolyExpToLp R n] with x hsm hx
      rw [hsm, Pi.smul_apply, smul_eq_mul, hx]
  have heq : (memLp_mvPolynomial_mul_exp R Q).toLp
      (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) =
      ∑ α ∈ Q.support, Q.coeff α • ∑ n ∈ box α, wt α n • tensorPolyExpToLp R n := by
    apply Lp.ext
    have hS_ae := coeFn_finset_sum_lp R Q.support
      (fun α ↦ Q.coeff α • ∑ n ∈ box α, wt α n • tensorPolyExpToLp R n)
      (fun α x ↦ Q.coeff α * ∑ n ∈ box α, wt α n * tensorPolyExpFun R n x) fun α _ ↦ by
        filter_upwards [Lp.coeFn_smul (Q.coeff α)
          (∑ n ∈ box α, wt α n • tensorPolyExpToLp R n), hinner α] with x hsm hx
        rw [hsm, Pi.smul_apply, smul_eq_mul, hx]
    filter_upwards [(memLp_mvPolynomial_mul_exp R Q).coeFn_toLp, hS_ae] with x h1 h2
    rw [h1, h2, hpt x]
  rw [heq]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span ⟨n, rfl⟩

private lemma exists_mvPolynomial_near_on_pi_Icc {d : ℕ} (R : ℝ)
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : MvPolynomial (Fin d) ℝ,
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R),
        |MvPolynomial.eval x Q - h x| ≤ δ := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coord : Fin d → C(K, ℝ) := fun k ↦
    ⟨fun x : K ↦ x.1 k, (continuous_apply k).comp continuous_subtype_val⟩
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(K, ℝ) := MvPolynomial.aeval coord
  have hφ_apply : ∀ (Q : MvPolynomial (Fin d) ℝ) (x : K),
      φ Q x = MvPolynomial.eval x.1 Q := fun Q x ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      simp only [φ, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one, MvPolynomial.eval_C]
    | add p q hp hq => rw [map_add, ContinuousMap.add_apply, hp, hq, map_add]
    | mul_X p k hp =>
      rw [map_mul, ContinuousMap.mul_apply, hp, map_mul, MvPolynomial.eval_X]; simp [φ, coord]
  let A : Subalgebra ℝ C(K, ℝ) := φ.range
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hxy)
    refine ⟨⇑(φ (MvPolynomial.X k)), ⟨φ (MvPolynomial.X k), ⟨MvPolynomial.X k, rfl⟩, rfl⟩, ?_⟩
    simpa [hφ_apply] using hk
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let hC : C(K, ℝ) := ⟨fun x : K ↦ h x.1, hh.comp continuous_subtype_val⟩
  have hmem : hC ∈ (A.topologicalClosure : Set C(K, ℝ)) := by rw [htop]; trivial
  rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨_, ⟨Q, rfl⟩, hf₀_dist⟩ := hmem δ hδ
  refine ⟨Q, fun x hx ↦ ?_⟩
  have hpt := ContinuousMap.norm_coe_le_norm (φ Q - hC) ⟨x, hx⟩
  rw [ContinuousMap.sub_apply, hφ_apply Q ⟨x, hx⟩, Real.norm_eq_abs, ← dist_eq_norm,
    dist_comm] at hpt
  exact hpt.trans hf₀_dist.le

/-- **Multivariate Stone–Weierstrass completeness in $L^2(\Omega_d(R))$ ($R > 0$)**: the linear
span of $\{[P_{R, \mathbf{n}}]\}_{\mathbf{n} \in \mathbb{N}^d}$ is dense in $L^2(\Omega_d(R))$. -/
theorem topologicalClosure_span_range_tensorPolyExpToLp {d : ℕ} {R : ℝ} (hR : 0 < R) :
    (Submodule.span ℝ (Set.range (tensorPolyExpToLp (d := d) R))).topologicalClosure = ⊤ := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (openBox d R)
  rw [eq_top_iff]; rintro F -
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨g, hg_dist, hg_mem⟩ :=
    (Lp.memLp F).exists_boundedContinuous_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε4.ne'
  let G : Lp ℝ 2 μ := hg_mem.toLp g
  have hFG : dist F G < ε / 2 := by
    have hed : edist F G ≤ ENNReal.ofReal (ε / 4) := by
      rw [← Lp.toLp_coeFn F (Lp.memLp F), Lp.edist_toLp_toLp]; exact hg_dist
    rw [dist_edist]
    have hle : (edist F G).toReal ≤ ε / 4 := by
      rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 4)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    linarith
  let C : ℝ := Real.exp (d * R) * Real.sqrt ((2 * R) ^ d) + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := (ε / 2) / C
  have hδ : 0 < δ := div_pos (by linarith) hC
  have hcont : Continuous (fun x : Fin d → ℝ ↦ g x * Real.exp (-∑ k : Fin d, x k)) :=
    g.continuous.mul (by fun_prop)
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_near_on_pi_Icc R hcont hδ
  let H : Lp ℝ 2 μ :=
    (memLp_mvPolynomial_mul_exp R Q).toLp
      (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k))
  refine ⟨H, toLp_mvPolynomial_mul_exp_mem_span hR Q, ?_⟩
  have hGH : dist G H < ε / 2 := by
    rw [dist_eq_norm]
    have hae : ∀ᵐ x ∂μ, ‖(G - H) x‖ ≤ δ * Real.exp (d * R) := by
      filter_upwards [Lp.coeFn_sub G H, hg_mem.coeFn_toLp,
        (memLp_mvPolynomial_mul_exp R Q).coeFn_toLp,
        ae_restrict_mem (isOpen_openBox d R).measurableSet] with x hsub hg hH hx
      rw [hsub, Pi.sub_apply, hg, hH, Real.norm_eq_abs, abs_sub_comm]
      have hid : MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k) - g x =
          (MvPolynomial.eval x Q - g x * Real.exp (-∑ k : Fin d, x k)) *
            Real.exp (∑ k : Fin d, x k) := by
        rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hsum_le : ∑ k : Fin d, x k ≤ d * R := by
        calc ∑ k : Fin d, x k
            ≤ ∑ _ : Fin d, R := Finset.sum_le_sum fun k _ ↦ (mem_openBox_iff.mp hx k).2.le
          _ = d * R := by simp
      rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hQ x (openBox_subset_pi_Icc d R hx)) (Real.exp_le_exp.mpr hsum_le)
        (Real.exp_pos _).le hδ.le
    have hnorm := Lp.norm_le_of_ae_bound (f := G - H)
      (mul_nonneg hδ.le (Real.exp_pos _).le) hae
    have hmeas : (measureUnivNNReal μ : ℝ) = (2 * R) ^ d := by
      change ((μ Set.univ).toNNReal : ℝ) = (2 * R) ^ d
      rw [Measure.restrict_apply_univ, volume_openBox d hR.le]
      exact Real.coe_toNNReal ((2 * R) ^ d) (by positivity)
    simp only [ENNReal.toReal_ofNat, hmeas, ← one_div, ← Real.sqrt_eq_rpow] at hnorm
    have hstrict : Real.sqrt ((2 * R) ^ d) * (δ * Real.exp (d * R)) < ε / 2 := by
      have h1 : Real.exp (d * R) * Real.sqrt ((2 * R) ^ d) < C := by simp [C]
      calc Real.sqrt ((2 * R) ^ d) * (δ * Real.exp (d * R))
          = δ * (Real.exp (d * R) * Real.sqrt ((2 * R) ^ d)) := by ring
        _ < δ * C := mul_lt_mul_of_pos_left h1 hδ
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) hC.ne'
    exact lt_of_le_of_lt hnorm hstrict
  exact (dist_triangle F G H).trans_lt (add_lt_add hFG hGH |>.trans_eq (by ring))

/-- The multivariate tensor-product polynomial-exponential orthonormal Hilbert basis
$\{[P_{R, \mathbf{n}}]\}_{\mathbf{n} \in \mathbb{N}^d}$ of $L^2(\Omega_d(R))$ ($R > 0$). -/
def tensorPolyExpHilbertBasis {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (volume.restrict (openBox d R))) :=
  HilbertBasis.mk (orthonormal_tensorPolyExpToLp hR)
    (topologicalClosure_span_range_tensorPolyExpToLp hR).ge

@[simp]
theorem coe_tensorPolyExpHilbertBasis {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ⇑(tensorPolyExpHilbertBasis (d := d) hR) = tensorPolyExpToLp R :=
  HilbertBasis.coe_mk _ _

/-- The $\mathbf{n}$-th multivariate polynomial-exponential Fourier coefficient
$c_{\mathbf{n}}(f) = \int_{\Omega_d(R)} f(\mathbf{x}) P_{R, \mathbf{n}}(\mathbf{x})
\,d\mathbf{x}$. -/
def tensorPolyExpCoeff {d : ℕ} (R : ℝ) (f : (Fin d → ℝ) → ℝ) (n : Fin d → ℕ) : ℝ :=
  ∫ x in openBox d R, f x * tensorPolyExpFun R n x

/-- Unfolding identity for `PaperLib.PolyExpBasis.tensorPolyExpCoeff`. -/
theorem tensorPolyExpCoeff_def {d : ℕ} (R : ℝ) (f : (Fin d → ℝ) → ℝ) (n : Fin d → ℕ) :
    tensorPolyExpCoeff R f n = ∫ x in openBox d R, f x * tensorPolyExpFun R n x := by rfl

@[simp, grind =]
theorem tensorPolyExpCoeff_zero {d : ℕ} (R : ℝ) (n : Fin d → ℕ) :
    tensorPolyExpCoeff R 0 n = 0 := by simp [tensorPolyExpCoeff_def]

@[simp, grind =]
theorem tensorPolyExpCoeff_smul {d : ℕ} (R c : ℝ) (f : (Fin d → ℝ) → ℝ) (n : Fin d → ℕ) :
    tensorPolyExpCoeff R (c • f) n = c * tensorPolyExpCoeff R f n := by
  simp only [tensorPolyExpCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

@[simp, grind =]
theorem tensorPolyExpCoeff_tensorPolyExpFun {d : ℕ} {R : ℝ} (hR : 0 < R) (m n : Fin d → ℕ) :
    tensorPolyExpCoeff R (tensorPolyExpFun R m) n = if m = n then 1 else 0 :=
  integral_tensorPolyExpFun_mul hR m n

/-- Separable factorization of `tensorPolyExpCoeff` over product functions. -/
theorem tensorPolyExpCoeff_prod {d : ℕ} (R : ℝ) (g : Fin d → ℝ → ℝ) (n : Fin d → ℕ) :
    tensorPolyExpCoeff R (fun x ↦ ∏ k : Fin d, g k (x k)) n =
      ∏ k : Fin d, polyExpCoeff R (g k) (n k) := by
  rw [tensorPolyExpCoeff_def]
  have hprod : (fun x : Fin d → ℝ ↦ (∏ k : Fin d, g k (x k)) * tensorPolyExpFun R n x) =
      fun x ↦ ∏ k : Fin d, (g k (x k) * polyExpBasisFun R (n k) (x k)) := by
    ext x; rw [tensorPolyExpFun_apply, ← Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_openBox R (fun k t ↦ g k t * polyExpBasisFun R (n k) t)]
  simp_rw [polyExpCoeff_def]

/-- Coordinates of `hf.toLp f` in `tensorPolyExpHilbertBasis` equal `tensorPolyExpCoeff R f n`. -/
@[simp, grind =]
theorem repr_tensorPolyExpHilbertBasis_toLp {d : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openBox d R))) (n : Fin d → ℕ) :
    (tensorPolyExpHilbertBasis hR).repr (hf.toLp f) n = tensorPolyExpCoeff R f n := by
  rw [(tensorPolyExpHilbertBasis hR).repr_apply_apply, MeasureTheory.L2.inner_def,
    coe_tensorPolyExpHilbertBasis, tensorPolyExpCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorPolyExpToLp R n, hf.coeFn_toLp] with x hn hx
  rw [hn, hx, RCLike.inner_apply, conj_trivial]

/-- Unconditional $L^2(\Omega_d(R))$ Fourier–Galerkin series expansion
$[f] = \sum_{\mathbf{n} \in \mathbb{N}^d} c_{\mathbf{n}}(f) [P_{R, \mathbf{n}}]$ ($R > 0$). -/
theorem hasSum_tensorPolyExpHilbertBasis {d : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openBox d R))) :
    HasSum (fun n ↦ tensorPolyExpCoeff R f n • tensorPolyExpHilbertBasis hR n) (hf.toLp f) := by
  simpa only [repr_tensorPolyExpHilbertBasis_toLp hR hf] using
    (tensorPolyExpHilbertBasis hR).hasSum_repr (hf.toLp f)

private lemma hasSum_tensorPolyExpCoeff_sq {d : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openBox d R))) :
    HasSum (fun n : Fin d → ℕ ↦ (tensorPolyExpCoeff R f n) ^ 2)
      (∫ x in openBox d R, (f x) ^ 2) := by
  have h := (tensorPolyExpHilbertBasis hR).hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
  have hterm : (fun n ↦ inner ℝ (hf.toLp f) (tensorPolyExpHilbertBasis hR n) *
      inner ℝ (tensorPolyExpHilbertBasis hR n) (hf.toLp f)) =
      fun n ↦ (tensorPolyExpCoeff R f n) ^ 2 := by
    ext n; rw [real_inner_comm (tensorPolyExpHilbertBasis hR n) (hf.toLp f), ← sq,
      ← (tensorPolyExpHilbertBasis hR).repr_apply_apply,
      repr_tensorPolyExpHilbertBasis_toLp hR hf]
  have hrhs : inner ℝ (hf.toLp f) (hf.toLp f) = ∫ x in openBox d R, (f x) ^ 2 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
  rwa [hterm, hrhs] at h

/-- Square-summability of multivariate polynomial-exponential Fourier coefficients ($R > 0$). -/
theorem summable_tensorPolyExpCoeff_sq {d : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openBox d R))) :
    Summable (fun n : Fin d → ℕ ↦ (tensorPolyExpCoeff R f n) ^ 2) :=
  (hasSum_tensorPolyExpCoeff_sq hR hf).summable

/-- **Multivariate Parseval's identity ($R > 0$)**:
$\sum_{\mathbf{n} \in \mathbb{N}^d} c_{\mathbf{n}}(f)^2 =
\int_{\Omega_d(R)} f(\mathbf{x})^2\,d\mathbf{x}$ for $f \in L^2(\Omega_d(R))$. -/
theorem tsum_tensorPolyExpCoeff_sq {d : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openBox d R))) :
    (∑' n : Fin d → ℕ, (tensorPolyExpCoeff R f n) ^ 2) = ∫ x in openBox d R, (f x) ^ 2 :=
  (hasSum_tensorPolyExpCoeff_sq hR hf).tsum_eq

/-- Vanishing of all Fourier coefficients implies $f = 0$ almost everywhere on $\Omega_d(R)$
($R > 0$). -/
theorem ae_eq_zero_of_forall_tensorPolyExpCoeff_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict (openBox d R)))
    (hzero : ∀ n : Fin d → ℕ, tensorPolyExpCoeff R f n = 0) :
    f =ᵐ[volume.restrict (openBox d R)] 0 := by
  have hrepr : (tensorPolyExpHilbertBasis hR).repr (hf.toLp f) = 0 := by
    apply lp.ext; ext n; simp [repr_tensorPolyExpHilbertBasis_toLp hR hf n, hzero n]
  have hF0 : hf.toLp f = 0 :=
    (tensorPolyExpHilbertBasis hR).repr.injective (hrepr.trans (map_zero _).symm)
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hF0)

end TensorBasisAndCompleteness

/-! ### 3. Rectangular Galerkin Truncation and Partial-Derivative Calculus -/

section GalerkinTruncationAndCalculus

/-- The rectangular multi-index truncation box $\mathcal{I}(\mathbf{N}) = \{\mathbf{n} \in
\mathbb{N}^d : \forall k,\, n_k < N_k\}$. -/
def truncIndexBox {d : ℕ} (N : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun k ↦ Finset.range (N k))

/-- Unfolding identity for `PaperLib.PolyExpBasis.truncIndexBox`. -/
theorem truncIndexBox_def {d : ℕ} (N : Fin d → ℕ) :
    truncIndexBox N = Fintype.piFinset (fun k ↦ Finset.range (N k)) := by rfl

@[grind =]
theorem mem_truncIndexBox_iff {d : ℕ} {N n : Fin d → ℕ} :
    n ∈ truncIndexBox N ↔ ∀ k : Fin d, n k < N k := by
  simp [truncIndexBox_def, Fintype.mem_piFinset]

@[simp, grind =]
theorem card_truncIndexBox {d : ℕ} (N : Fin d → ℕ) :
    (truncIndexBox N).card = ∏ k : Fin d, N k := by
  simp [truncIndexBox_def, Fintype.card_piFinset]

/-- $\mathcal{I}(\mathbf{N}) = \emptyset$ if and only if $N_k = 0$ for some coordinate $k$. -/
theorem truncIndexBox_eq_empty_iff {d : ℕ} {N : Fin d → ℕ} :
    truncIndexBox N = ∅ ↔ ∃ k : Fin d, N k = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hpos
    exact h (fun _ ↦ 0) (mem_truncIndexBox_iff.mpr fun k ↦ Nat.pos_of_ne_zero (hpos k))
  · rintro ⟨k, hk⟩ n hn; have := (mem_truncIndexBox_iff.mp hn) k; omega

/-- The finite-dimensional rectangular Galerkin subspace $V_{\mathbf{N}}(R) =
\mathrm{span}_{\mathbb{R}}\{P_{R, \mathbf{n}} : \mathbf{n} \in \mathcal{I}(\mathbf{N})\}$. -/
def tensorPolyExpTruncSubspace {d : ℕ} (R : ℝ) (N : Fin d → ℕ) :
    Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ (tensorPolyExpFun R '' (truncIndexBox N : Set (Fin d → ℕ)))

/-- Unfolding identity for `PaperLib.PolyExpBasis.tensorPolyExpTruncSubspace`. -/
theorem tensorPolyExpTruncSubspace_def {d : ℕ} (R : ℝ) (N : Fin d → ℕ) :
    tensorPolyExpTruncSubspace R N =
      Submodule.span ℝ (tensorPolyExpFun R '' (truncIndexBox N : Set (Fin d → ℕ))) := by rfl

/-- Explicit expansion characterization of membership in `tensorPolyExpTruncSubspace R N`. -/
theorem mem_tensorPolyExpTruncSubspace_iff {d : ℕ} {R : ℝ} {N : Fin d → ℕ}
    {u : (Fin d → ℝ) → ℝ} :
    u ∈ tensorPolyExpTruncSubspace R N ↔
      ∃ a : (Fin d → ℕ) → ℝ, u = fun x ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x := by
  rw [tensorPolyExpTruncSubspace_def, Submodule.mem_span_image_iff_exists_fun]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, c, rfl⟩; classical
    let a : (Fin d → ℕ) → ℝ := fun n ↦ if hn : n ∈ s then c ⟨n, hn⟩ else 0
    refine ⟨a, ?_⟩
    have hcoe : (∑ i : s, c i • tensorPolyExpFun R i.1) =
        ∑ n ∈ s, a n • tensorPolyExpFun R n := by
      rw [← Finset.sum_coe_sort s (fun n ↦ a n • tensorPolyExpFun R n)]
      exact Fintype.sum_congr _ _ fun ⟨n, hn⟩ ↦ by simp [a, hn]
    ext x
    rw [hcoe, ← Finset.sum_subset hs (fun n _ hn ↦ by simp [a, hn]), Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  · rintro ⟨a, rfl⟩
    refine ⟨truncIndexBox N, Subset.rfl, fun n ↦ a n.1, ?_⟩
    ext x
    rw [Finset.sum_coe_sort (truncIndexBox N) (fun n ↦ a n • tensorPolyExpFun R n),
      Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]

/-- The rectangular Galerkin truncation operator $(S_{\mathbf{N}} f)(\mathbf{x}) =
\sum_{\mathbf{n} \in \mathcal{I}(\mathbf{N})} c_{\mathbf{n}}(f) P_{R, \mathbf{n}}(\mathbf{x})$. -/
def tensorPolyExpTrunc {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ truncIndexBox N, tensorPolyExpCoeff R f n * tensorPolyExpFun R n x

/-- Function-level unfolding identity for `PaperLib.PolyExpBasis.tensorPolyExpTrunc`. -/
theorem tensorPolyExpTrunc_def {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    tensorPolyExpTrunc R N f =
      fun x ↦ ∑ n ∈ truncIndexBox N, tensorPolyExpCoeff R f n * tensorPolyExpFun R n x := by rfl

/-- Pointwise unfolding identity for `PaperLib.PolyExpBasis.tensorPolyExpTrunc`. -/
theorem tensorPolyExpTrunc_apply {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    tensorPolyExpTrunc R N f x =
      ∑ n ∈ truncIndexBox N, tensorPolyExpCoeff R f n * tensorPolyExpFun R n x := by rfl

@[simp, grind =]
theorem tensorPolyExpTrunc_zero {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorPolyExpTrunc R N 0 x = 0 := by simp [tensorPolyExpTrunc_apply]

/-- Every Galerkin truncation $S_{\mathbf{N}} f$ belongs to $V_{\mathbf{N}}(R)$. -/
theorem tensorPolyExpTrunc_mem_subspace {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    tensorPolyExpTrunc R N f ∈ tensorPolyExpTruncSubspace R N :=
  mem_tensorPolyExpTruncSubspace_iff.mpr ⟨tensorPolyExpCoeff R f, rfl⟩

/-- Every rectangular Galerkin truncation $S_{\mathbf{N}} f$ is $C^\infty$-smooth on
$\mathbb{R}^d$. -/
theorem contDiff_tensorPolyExpTrunc {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    ContDiff ℝ ⊤ (tensorPolyExpTrunc R N f) := by
  rw [tensorPolyExpTrunc_def]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_tensorPolyExpFun R n)

/-- Every rectangular Galerkin truncation $S_{\mathbf{N}} f$ is continuous on $\mathbb{R}^d$. -/
theorem continuous_tensorPolyExpTrunc {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    Continuous (tensorPolyExpTrunc R N f) :=
  (contDiff_tensorPolyExpTrunc R N f).continuous

/-- Every rectangular Galerkin truncation $S_{\mathbf{N}} f$ is differentiable on $\mathbb{R}^d$. -/
theorem differentiable_tensorPolyExpTrunc {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    Differentiable ℝ (tensorPolyExpTrunc R N f) :=
  (contDiff_tensorPolyExpTrunc R N f).differentiable (by simp)

/-- Every rectangular Galerkin truncation $S_{\mathbf{N}} f$ belongs to $L^2(\Omega_d(R))$. -/
theorem memLp_tensorPolyExpTrunc {d : ℕ} (R : ℝ) (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    MemLp (tensorPolyExpTrunc R N f) 2 (volume.restrict (openBox d R)) := by
  rw [tensorPolyExpTrunc_def]
  exact memLp_finsetSum (truncIndexBox N) fun n _ ↦
    (memLp_tensorPolyExpFun R n).const_mul (tensorPolyExpCoeff R f n)

private lemma fderiv_single_eq_deriv_update {d : ℕ} {F : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    fderiv ℝ F x (Pi.single i 1) = deriv (fun t ↦ F (Function.update x i t)) (x i) := by
  have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv.symm

/-- **First coordinate partial derivative of $P_{R, \mathbf{n}}$**:
$\partial_{x_i} P_{R, \mathbf{n}}(\mathbf{x}) = \Psi_{R, n_i}'(x_i)
\prod_{k \neq i} \Psi_{R, n_k}(x_k)$. -/
theorem fderiv_tensorPolyExpFun_single {d : ℕ} (R : ℝ) (n : Fin d → ℕ) (i : Fin d)
    (x : Fin d → ℝ) :
    fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1) =
      deriv (polyExpBasisFun R (n i)) (x i) *
        ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k) := by
  rw [fderiv_single_eq_deriv_update (differentiable_tensorPolyExpFun R n x) i]
  have hslice : (fun t : ℝ ↦ tensorPolyExpFun R n (Function.update x i t)) =
      fun t ↦ polyExpBasisFun R (n i) t *
        ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k) := by
    ext t
    rw [tensorPolyExpFun_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hslice, deriv_mul_const (differentiable_polyExpBasisFun R (n i) (x i))]

private lemma contDiff_iterate_fderiv_single {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ ⊤ F) (i : Fin d) (r : ℕ) :
    ContDiff ℝ ⊤
      (((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r]) F) := by
  induction r generalizing F with
  | zero => exact hF
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hF.fderiv_right (m := ⊤) (by simp) |>.clm_apply contDiff_const)

/-- **Iterated $r$-th coordinate partial derivative of $P_{R, \mathbf{n}}$**:
$\partial_{x_i}^r P_{R, \mathbf{n}}(\mathbf{x}) = \Psi_{R, n_i}^{(r)}(x_i)
\prod_{k \neq i} \Psi_{R, n_k}(x_k)$. -/
theorem iterate_fderiv_single_tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) (i : Fin d)
    (r : ℕ) (x : Fin d → ℝ) :
    (((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
        (tensorPolyExpFun R n)) x =
      iteratedDeriv r (polyExpBasisFun R (n i)) (x i) *
        ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k) := by
  induction r generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero, tensorPolyExpFun_apply]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hdiff := (contDiff_iterate_fderiv_single (contDiff_tensorPolyExpFun R n) i r
      |>.differentiable (by simp)) x
    rw [fderiv_single_eq_deriv_update hdiff i]
    have hslice : (fun t : ℝ ↦
        (((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
          (tensorPolyExpFun R n)) (Function.update x i t)) =
        fun t ↦ iteratedDeriv r (polyExpBasisFun R (n i)) t *
          ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k) := by
      ext t; rw [ih (Function.update x i t), Function.update_self]; congr 1
      exact Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hdiff_iter : DifferentiableAt ℝ (iteratedDeriv r (polyExpBasisFun R (n i))) (x i) := by
      have heq : iteratedDeriv r (polyExpBasisFun R (n i)) =
          polyExpEval (polyExpShiftDeriv^[r] (polyExpOrthoPoly R (n i))) :=
        funext (iteratedDeriv_polyExpBasisFun R (n i) r)
      rw [heq]; exact differentiable_polyExpEval _ (x i)
    rw [hslice, deriv_mul_const hdiff_iter, ← iteratedDeriv_succ]

/-- **Unmixed second partial derivative of $P_{R, \mathbf{n}}$**:
$\partial_{x_i}^2 P_{R, \mathbf{n}}(\mathbf{x}) = \Psi_{R, n_i}''(x_i)
\prod_{k \neq i} \Psi_{R, n_k}(x_k)$. -/
theorem secondPartial_tensorPolyExpFun_self {d : ℕ} (R : ℝ) (n : Fin d → ℕ) (i : Fin d)
    (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single i 1)) x (Pi.single i 1) =
      iteratedDeriv 2 (polyExpBasisFun R (n i)) (x i) *
        ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k) :=
  iterate_fderiv_single_tensorPolyExpFun R n i 2 x

/-- **Mixed second partial derivative of $P_{R, \mathbf{n}}$ ($i \neq j$)**:
$\partial_{x_i}\partial_{x_j} P_{R, \mathbf{n}}(\mathbf{x}) =
\Psi_{R, n_i}'(x_i)\Psi_{R, n_j}'(x_j) \prod_{k \notin \{i, j\}} \Psi_{R, n_k}(x_k)$. -/
theorem secondPartial_tensorPolyExpFun_of_ne {d : ℕ} (R : ℝ) (n : Fin d → ℕ) {i j : Fin d}
    (hij : i ≠ j) (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x (Pi.single i 1) =
      deriv (polyExpBasisFun R (n i)) (x i) * deriv (polyExpBasisFun R (n j)) (x j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, polyExpBasisFun R (n k) (x k) := by
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x :=
    (contDiff_iterate_fderiv_single (contDiff_tensorPolyExpFun R n) j 1
      |>.differentiable (by simp)) x
  rw [fderiv_single_eq_deriv_update hdiff i]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hslice : (fun t : ℝ ↦
      fderiv ℝ (tensorPolyExpFun R n) (Function.update x i t) (Pi.single j 1)) =
      fun t ↦ polyExpBasisFun R (n i) t *
        (deriv (polyExpBasisFun R (n j)) (x j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, polyExpBasisFun R (n k) (x k)) := by
    ext t
    rw [fderiv_tensorPolyExpFun_single, Function.update_of_ne hij.symm,
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem, Function.update_self,
      Finset.erase_right_comm]
    have hprod : (∏ k ∈ (Finset.univ.erase i).erase j,
        polyExpBasisFun R (n k) (Function.update x i t k)) =
        ∏ k ∈ (Finset.univ.erase i).erase j, polyExpBasisFun R (n k) (x k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
    rw [hprod]; ring
  rw [hslice, deriv_mul_const (differentiable_polyExpBasisFun R (n i) (x i)), mul_assoc]

/-- **Unified second partial derivative formula for $P_{R, \mathbf{n}}$**. -/
theorem secondPartial_tensorPolyExpFun {d : ℕ} (R : ℝ) (n : Fin d → ℕ) (i j : Fin d)
    (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x (Pi.single i 1) =
      if i = j then
        iteratedDeriv 2 (polyExpBasisFun R (n i)) (x i) *
          ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k)
      else
        deriv (polyExpBasisFun R (n i)) (x i) * deriv (polyExpBasisFun R (n j)) (x j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, polyExpBasisFun R (n k) (x k) := by
  by_cases hij : i = j
  · subst hij; simp [secondPartial_tensorPolyExpFun_self]
  · simp [hij, secondPartial_tensorPolyExpFun_of_ne R n hij x]

/-- First coordinate partial derivative of a finite Galerkin expansion in $V_{\mathbf{N}}(R)$. -/
theorem fderiv_sum_truncIndexBox_single {d : ℕ} (R : ℝ) (N : Fin d → ℕ)
    (a : (Fin d → ℕ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) x (Pi.single i 1) =
      ∑ n ∈ truncIndexBox N, a n * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1) := by
  rw [fderiv_fun_sum fun n _ ↦ (differentiable_tensorPolyExpFun R n x).const_mul (a n),
    sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fderiv_const_mul (differentiable_tensorPolyExpFun R n x), smul_apply, smul_eq_mul]

/-- Second coordinate partial derivative of a finite Galerkin expansion in $V_{\mathbf{N}}(R)$. -/
theorem secondPartial_sum_truncIndexBox {d : ℕ} (R : ℝ) (N : Fin d → ℕ)
    (a : (Fin d → ℕ) → ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n z) y
          (Pi.single j 1)) x (Pi.single i 1) =
      ∑ n ∈ truncIndexBox N,
        a n * fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
          (Pi.single i 1) := by
  have hfun : (fun y ↦
      fderiv ℝ (fun z ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n z) y (Pi.single j 1)) =
      fun y ↦ ∑ n ∈ truncIndexBox N,
        a n * fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1) :=
    funext (fderiv_sum_truncIndexBox_single R N a j)
  have hdiff : ∀ n : Fin d → ℕ,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x :=
    fun n ↦ (contDiff_iterate_fderiv_single (contDiff_tensorPolyExpFun R n) j 1).differentiable
      (by simp) x
  rw [hfun, fderiv_fun_sum fun n _ ↦ (hdiff n).const_mul (a n), sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fderiv_const_mul (hdiff n), smul_apply, smul_eq_mul]

/-- **First coordinate partial derivative of $S_{\mathbf{N}} f$**. -/
theorem fderiv_tensorPolyExpTrunc_single {d : ℕ} (R : ℝ) (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (tensorPolyExpTrunc R N f) x (Pi.single i 1) =
      ∑ n ∈ truncIndexBox N,
        tensorPolyExpCoeff R f n *
          (deriv (polyExpBasisFun R (n i)) (x i) *
            ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k)) := by
  rw [tensorPolyExpTrunc_def, fderiv_sum_truncIndexBox_single]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [fderiv_tensorPolyExpFun_single]

/-- **Second coordinate partial derivative of $S_{\mathbf{N}} f$**. -/
theorem secondPartial_tensorPolyExpTrunc {d : ℕ} (R : ℝ) (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpTrunc R N f) y (Pi.single j 1)) x (Pi.single i 1) =
      ∑ n ∈ truncIndexBox N,
        tensorPolyExpCoeff R f n *
          fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
            (Pi.single i 1) :=
  secondPartial_sum_truncIndexBox R N (tensorPolyExpCoeff R f) i j x

/-- Expanded piecewise second partial derivative formula for $S_{\mathbf{N}} f$. -/
theorem secondPartial_tensorPolyExpTrunc_ite {d : ℕ} (R : ℝ) (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpTrunc R N f) y (Pi.single j 1)) x (Pi.single i 1) =
      ∑ n ∈ truncIndexBox N,
        tensorPolyExpCoeff R f n *
          (if i = j then
            iteratedDeriv 2 (polyExpBasisFun R (n i)) (x i) *
              ∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k)
          else
            deriv (polyExpBasisFun R (n i)) (x i) * deriv (polyExpBasisFun R (n j)) (x j) *
              ∏ k ∈ (Finset.univ.erase i).erase j, polyExpBasisFun R (n k) (x k)) := by
  rw [secondPartial_tensorPolyExpTrunc]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [secondPartial_tensorPolyExpFun]

/-! #### Orthogonal Projection, Best-$L^2$ Approximation, and Bessel Inequality -/

private lemma tensorPolyExpCoeff_sum_truncIndexBox {d : ℕ} {R : ℝ} (hR : 0 < R) (N : Fin d → ℕ)
    (a : (Fin d → ℕ) → ℝ) (m : Fin d → ℕ) :
    tensorPolyExpCoeff R (fun x ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x) m =
      if m ∈ truncIndexBox N then a m else 0 := by
  rw [tensorPolyExpCoeff_def]
  have hsum : (fun x ↦ (∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x) *
      tensorPolyExpFun R m x) =
      fun x ↦ ∑ n ∈ truncIndexBox N, a n * (tensorPolyExpFun R n x * tensorPolyExpFun R m x) := by
    ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _
  have hint : ∀ n ∈ truncIndexBox N,
      IntegrableOn (fun x ↦ a n * (tensorPolyExpFun R n x * tensorPolyExpFun R m x))
        (openBox d R) volume := fun n _ ↦
    ((memLp_tensorPolyExpFun R n).integrable_mul (memLp_tensorPolyExpFun R m) :
      Integrable (fun x ↦ tensorPolyExpFun R n x * tensorPolyExpFun R m x) _).const_mul (a n)
  rw [hsum, integral_finsetSum _ hint]
  have hterm : ∀ n ∈ truncIndexBox N,
      (∫ x in openBox d R, a n * (tensorPolyExpFun R n x * tensorPolyExpFun R m x)) =
        if n = m then a n else 0 := fun n _ ↦ by
    rw [integral_const_mul, integral_tensorPolyExpFun_mul hR n m]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (truncIndexBox N) m]

/-- **Galerkin orthogonality ($R > 0$)**: for $f \in L^2(\Omega_d(R))$ and
$\mathbf{m} \in \mathcal{I}(\mathbf{N})$, $f - S_{\mathbf{N}} f$ is orthogonal to
$P_{R, \mathbf{m}}$ in $L^2(\Omega_d(R))$. -/
theorem integral_sub_tensorPolyExpTrunc_mul_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openBox d R))) {m : Fin d → ℕ}
    (hm : m ∈ truncIndexBox N) :
    (∫ x in openBox d R, (f x - tensorPolyExpTrunc R N f x) * tensorPolyExpFun R m x) = 0 := by
  have hsub : (fun x ↦ (f x - tensorPolyExpTrunc R N f x) * tensorPolyExpFun R m x) =
      fun x ↦ f x * tensorPolyExpFun R m x -
        tensorPolyExpTrunc R N f x * tensorPolyExpFun R m x := funext fun _ ↦ sub_mul _ _ _
  have h1 : Integrable (fun x ↦ f x * tensorPolyExpFun R m x) (volume.restrict (openBox d R)) :=
    hf.integrable_mul (memLp_tensorPolyExpFun R m)
  have h2 : Integrable (fun x ↦ tensorPolyExpTrunc R N f x * tensorPolyExpFun R m x)
      (volume.restrict (openBox d R)) :=
    (memLp_tensorPolyExpTrunc R N f).integrable_mul (memLp_tensorPolyExpFun R m)
  rw [hsub, integral_sub h1 h2,
    ← tensorPolyExpCoeff_def, ← tensorPolyExpCoeff_def, tensorPolyExpTrunc_def,
    tensorPolyExpCoeff_sum_truncIndexBox hR N (tensorPolyExpCoeff R f) m]
  simp [hm]

/-- Exact $L^2(\Omega_d(R))$ squared norm of any finite expansion in `truncIndexBox N` ($R > 0$). -/
theorem integral_sum_truncIndexBox_sq {d : ℕ} {R : ℝ} (hR : 0 < R) (N : Fin d → ℕ)
    (a : (Fin d → ℕ) → ℝ) :
    (∫ x in openBox d R, (∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x) ^ 2) =
      ∑ n ∈ truncIndexBox N, (a n) ^ 2 := by
  let u : (Fin d → ℝ) → ℝ := fun x ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x
  have hexp : (fun x ↦ (u x) ^ 2) =
      fun x ↦ ∑ m ∈ truncIndexBox N, a m * (u x * tensorPolyExpFun R m x) := by
    ext x; rw [sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hmem : MemLp u 2 (volume.restrict (openBox d R)) :=
    memLp_finsetSum (truncIndexBox N) fun n _ ↦ (memLp_tensorPolyExpFun R n).const_mul (a n)
  have hint : ∀ m ∈ truncIndexBox N,
      IntegrableOn (fun x ↦ a m * (u x * tensorPolyExpFun R m x)) (openBox d R) volume :=
    fun m _ ↦ (hmem.integrable_mul (memLp_tensorPolyExpFun R m) :
      Integrable (fun x ↦ u x * tensorPolyExpFun R m x) _).const_mul (a m)
  change (∫ x in openBox d R, (u x) ^ 2) = _
  rw [hexp, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_const_mul, ← tensorPolyExpCoeff_def,
    tensorPolyExpCoeff_sum_truncIndexBox hR N a m]
  simp [hm, sq]

/-- Exact $L^2(\Omega_d(R))$ squared norm of $S_{\mathbf{N}} f$ ($R > 0$). -/
theorem integral_tensorPolyExpTrunc_sq {d : ℕ} {R : ℝ} (hR : 0 < R) (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    (∫ x in openBox d R, (tensorPolyExpTrunc R N f x) ^ 2) =
      ∑ n ∈ truncIndexBox N, (tensorPolyExpCoeff R f n) ^ 2 :=
  integral_sum_truncIndexBox_sq hR N (tensorPolyExpCoeff R f)

/-- **Bessel inequality for $S_{\mathbf{N}} f$ ($R > 0$)**:
$\int_{\Omega_d(R)} (S_{\mathbf{N}} f)^2 \le \int_{\Omega_d(R)} f^2$ for
$f \in L^2(\Omega_d(R))$. -/
theorem integral_tensorPolyExpTrunc_sq_le {d : ℕ} {R : ℝ} (hR : 0 < R) (N : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict (openBox d R))) :
    (∫ x in openBox d R, (tensorPolyExpTrunc R N f x) ^ 2) ≤
      ∫ x in openBox d R, (f x) ^ 2 := by
  rw [integral_tensorPolyExpTrunc_sq hR N f, ← tsum_tensorPolyExpCoeff_sq hR hf]
  exact (summable_tensorPolyExpCoeff_sq hR hf).sum_le_tsum (truncIndexBox N) fun _ _ ↦ sq_nonneg _

/-- **Pythagorean $L^2(\Omega_d(R))$ residual identity ($R > 0$)**. -/
theorem integral_sub_sum_truncIndexBox_sq {d : ℕ} {R : ℝ} (hR : 0 < R) (N : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict (openBox d R)))
    (a : (Fin d → ℕ) → ℝ) :
    (∫ x in openBox d R,
        (f x - ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x) ^ 2) =
      (∫ x in openBox d R, (f x - tensorPolyExpTrunc R N f x) ^ 2) +
        ∑ n ∈ truncIndexBox N, (tensorPolyExpCoeff R f n - a n) ^ 2 := by
  let r : (Fin d → ℝ) → ℝ := fun x ↦ f x - tensorPolyExpTrunc R N f x
  let w : (Fin d → ℝ) → ℝ := fun x ↦
    ∑ n ∈ truncIndexBox N, (tensorPolyExpCoeff R f n - a n) * tensorPolyExpFun R n x
  have hr : MemLp r 2 (volume.restrict (openBox d R)) := hf.sub (memLp_tensorPolyExpTrunc R N f)
  have hw : MemLp w 2 (volume.restrict (openBox d R)) :=
    memLp_finsetSum (truncIndexBox N) fun n _ ↦
      (memLp_tensorPolyExpFun R n).const_mul (tensorPolyExpCoeff R f n - a n)
  have hsplit : (fun x ↦ (f x - ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x) ^ 2) =
      fun x ↦ ((r x) ^ 2 + 2 * (r x * w x)) + (w x) ^ 2 := by
    ext x
    have hlin : f x - ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x = r x + w x := by
      simp only [r, w, tensorPolyExpTrunc_apply, sub_mul, Finset.sum_sub_distrib]; ring
    rw [hlin]; ring
  have hr2 : Integrable (fun x ↦ (r x) ^ 2) (volume.restrict (openBox d R)) := hr.integrable_sq
  have hrw : Integrable (fun x ↦ r x * w x) (volume.restrict (openBox d R)) := hr.integrable_mul hw
  have hw2 : Integrable (fun x ↦ (w x) ^ 2) (volume.restrict (openBox d R)) := hw.integrable_sq
  have hr2_add : Integrable (fun x ↦ (r x) ^ 2 + 2 * (r x * w x))
      (volume.restrict (openBox d R)) := hr2.add (hrw.const_mul 2)
  rw [hsplit, integral_add hr2_add hw2, integral_add hr2 (hrw.const_mul 2), integral_const_mul]
  have horth : (∫ x in openBox d R, r x * w x) = 0 := by
    have hsum : (fun x ↦ r x * w x) = fun x ↦ ∑ n ∈ truncIndexBox N,
        (tensorPolyExpCoeff R f n - a n) * (r x * tensorPolyExpFun R n x) := by
      ext x; simp only [w, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hint_rw : ∀ n ∈ truncIndexBox N,
        IntegrableOn (fun x ↦ (tensorPolyExpCoeff R f n - a n) * (r x * tensorPolyExpFun R n x))
          (openBox d R) volume := fun n _ ↦
      (hr.integrable_mul (memLp_tensorPolyExpFun R n) :
        Integrable (fun x ↦ r x * tensorPolyExpFun R n x) _).const_mul _
    rw [hsum, integral_finsetSum _ hint_rw]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [integral_const_mul, integral_sub_tensorPolyExpTrunc_mul_eq_zero hR hf hn, mul_zero]
  rw [horth, mul_zero, add_zero, integral_sum_truncIndexBox_sq hR N]

/-- **Best-$L^2(\Omega_d(R))$ approximation property of $S_{\mathbf{N}} f$ ($R > 0$)**. -/
theorem integral_sub_tensorPolyExpTrunc_sq_le {d : ℕ} {R : ℝ} (hR : 0 < R) (N : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict (openBox d R)))
    (a : (Fin d → ℕ) → ℝ) :
    (∫ x in openBox d R, (f x - tensorPolyExpTrunc R N f x) ^ 2) ≤
      ∫ x in openBox d R,
        (f x - ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n x) ^ 2 := by
  rw [integral_sub_sum_truncIndexBox_sq hR N hf a]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! #### Exact Reproduction on Coordinatewise Bounded-Degree Polynomial-Exponential Functions -/

/-- For $R > 0$, `tensorPolyExpTrunc R N` acts as the identity on
`tensorPolyExpTruncSubspace R N`. -/
theorem tensorPolyExpTrunc_eq_self_of_mem {d : ℕ} {R : ℝ} (hR : 0 < R) {N : Fin d → ℕ}
    {u : (Fin d → ℝ) → ℝ} (hu : u ∈ tensorPolyExpTruncSubspace R N) :
    tensorPolyExpTrunc R N u = u := by
  obtain ⟨a, rfl⟩ := mem_tensorPolyExpTruncSubspace_iff.mp hu
  ext x; rw [tensorPolyExpTrunc_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [tensorPolyExpCoeff_sum_truncIndexBox hR N a n]; simp [hn]

/-- Membership of separable bounded-degree polynomial-exponential products in $V_{\mathbf{N}}(R)$
($R > 0$). -/
theorem prod_polyExpEval_mem_truncSubspace {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {p : Fin d → Polynomial ℝ} (hp : ∀ k, ∀ m ≥ N k, (p k).coeff m = 0) :
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, polyExpEval (p k) (x k)) ∈
      tensorPolyExpTruncSubspace R N :=
  mem_tensorPolyExpTruncSubspace_iff.mpr
    ⟨fun n ↦ ∏ k : Fin d, polyExpCoeff R (polyExpEval (p k)) (n k),
      funext fun x ↦ prod_polyExpEval_eq_sum_piFinset hR hp x⟩

/-- **Separable polynomial-exponential reproduction ($R > 0$)**: if each $p_k \in \mathbb{R}[t]$
has vanishing coefficients at indices $m \ge N_k$, then $S_{\mathbf{N}}$ reproduces
$\mathbf{x} \mapsto \prod_{k = 1}^d E_{p_k}(x_k)$ identically on $\mathbb{R}^d$. -/
theorem tensorPolyExpTrunc_prod_polyExpEval {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {p : Fin d → Polynomial ℝ} (hp : ∀ k, ∀ m ≥ N k, (p k).coeff m = 0) :
    tensorPolyExpTrunc R N (fun x ↦ ∏ k : Fin d, polyExpEval (p k) (x k)) =
      fun x ↦ ∏ k : Fin d, polyExpEval (p k) (x k) :=
  tensorPolyExpTrunc_eq_self_of_mem hR (prod_polyExpEval_mem_truncSubspace hR hp)

/-- Membership of multivariate bounded-degree weighted polynomials in $V_{\mathbf{N}}(R)$
($R > 0$). -/
theorem mvPolynomial_mul_exp_mem_truncSubspace {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hQ : ∀ α ∈ Q.support, ∀ k : Fin d, α k < N k) :
    (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) ∈
      tensorPolyExpTruncSubspace R N := by
  have hdecomp : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) =
      ∑ α ∈ Q.support, Q.coeff α •
        (fun x : Fin d → ℝ ↦ ∏ k : Fin d, polyExpEval (Polynomial.X ^ (α k)) (x k)) := by
    ext x; rw [MvPolynomial.eval_eq', Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, Real.exp_sum, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ (polyExpEval_X_pow (α k) (x k)).symm
  rw [hdecomp]
  refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_
  refine prod_polyExpEval_mem_truncSubspace hR fun k m hm ↦ ?_
  have hne : m ≠ α k := (lt_of_lt_of_le (hQ α hα k) hm).ne'
  simp [Polynomial.coeff_X_pow, hne]

/-- **Multivariate polynomial-exponential reproduction ($R > 0$)**: if every monomial in the
support of $Q \in \mathbb{R}[x_1, \dots, x_d]$ has $\alpha_k < N_k$ for all $k$, then
$S_{\mathbf{N}}$ reproduces $\mathbf{x} \mapsto Q(\mathbf{x})\exp(\sum_{k = 1}^d x_k)$
identically on $\mathbb{R}^d$. -/
theorem tensorPolyExpTrunc_mvPolynomial_mul_exp {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hQ : ∀ α ∈ Q.support, ∀ k : Fin d, α k < N k) :
    tensorPolyExpTrunc R N
        (fun x ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k)) =
      fun x ↦ MvPolynomial.eval x Q * Real.exp (∑ k : Fin d, x k) :=
  tensorPolyExpTrunc_eq_self_of_mem hR (mvPolynomial_mul_exp_mem_truncSubspace hR hQ)

/-! #### Strict Non-Vanishing of Partial Derivatives of Basis Modes -/

/-- Exact $L^2(\Omega_d(R))$ reduction of the $r$-th coordinate partial derivative ($R > 0$):
$\int_{\Omega_d(R)} (\partial_{x_i}^r P_{R, \mathbf{n}})^2 =
\int_{-R}^R (\Psi_{R, n_i}^{(r)})^2$. -/
theorem integral_iterate_fderiv_single_tensorPolyExpFun_sq {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) (r : ℕ) :
    (∫ x in openBox d R,
        ((((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
          (tensorPolyExpFun R n)) x) ^ 2) =
      ∫ t in Set.Ioo (-R) R, (iteratedDeriv r (polyExpBasisFun R (n i)) t) ^ 2 := by
  let φ : Fin d → ℝ → ℝ := fun k t ↦
    if k = i then (iteratedDeriv r (polyExpBasisFun R (n i)) t) ^ 2
    else (polyExpBasisFun R (n k) t) ^ 2
  have hprod : (fun x : Fin d → ℝ ↦
      ((((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
        (tensorPolyExpFun R n)) x) ^ 2) = fun x ↦ ∏ k : Fin d, φ k (x k) := by
    ext x
    rw [iterate_fderiv_single_tensorPolyExpFun, mul_pow, ← Finset.prod_pow,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (x k)) (Finset.mem_univ i)]
    simp only [φ, ↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hprod, integral_fintype_prod_openBox R φ,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hones : (∏ k ∈ Finset.univ.erase i, ∫ t in Set.Ioo (-R) R, φ k t) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [φ, Finset.ne_of_mem_erase hk, integral_polyExpBasisFun_sq hR (n k)]
  rw [hones, mul_one]; simp [φ]

/-- Strict $L^2(\Omega_d(R))$ positivity of $\partial_{x_i}^r P_{R, \mathbf{n}}$ ($R > 0$). -/
theorem integral_iterate_fderiv_single_tensorPolyExpFun_sq_pos {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) (r : ℕ) :
    0 < ∫ x in openBox d R,
      ((((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
        (tensorPolyExpFun R n)) x) ^ 2 := by
  rw [integral_iterate_fderiv_single_tensorPolyExpFun_sq hR n i r]
  exact integral_iteratedDeriv_polyExpBasisFun_sq_pos hR (n i) r

/-- Pointwise non-vanishing on $\Omega_d(R)$ of $\partial_{x_i}^r P_{R, \mathbf{n}}$ ($R > 0$). -/
theorem exists_iterate_fderiv_single_tensorPolyExpFun_ne_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) (r : ℕ) :
    ∃ x ∈ openBox d R,
      (((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
        (tensorPolyExpFun R n)) x ≠ 0 := by
  by_contra h; push Not at h
  have hpos := integral_iterate_fderiv_single_tensorPolyExpFun_sq_pos hR n i r
  have hzero : (∫ x in openBox d R,
      ((((fun (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) ↦ fderiv ℝ g y (Pi.single i 1))^[r])
        (tensorPolyExpFun R n)) x) ^ 2) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [h x hx]; simp
  exact lt_irrefl 0 (hzero ▸ hpos)

/-- Exact $L^2(\Omega_d(R))$ reduction of $\partial_{x_i} P_{R, \mathbf{n}}$ ($R > 0$). -/
theorem integral_fderiv_tensorPolyExpFun_single_sq {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) :
    (∫ x in openBox d R, (fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1)) ^ 2) =
      ∫ t in Set.Ioo (-R) R, (deriv (polyExpBasisFun R (n i)) t) ^ 2 := by
  simpa only [Function.iterate_one, iteratedDeriv_one] using
    integral_iterate_fderiv_single_tensorPolyExpFun_sq hR n i 1

/-- Strict $L^2(\Omega_d(R))$ positivity of $\partial_{x_i} P_{R, \mathbf{n}}$ ($R > 0$). -/
theorem integral_fderiv_tensorPolyExpFun_single_sq_pos {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) :
    0 < ∫ x in openBox d R, (fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1)) ^ 2 := by
  rw [integral_fderiv_tensorPolyExpFun_single_sq hR]
  exact integral_deriv_polyExpBasisFun_sq_pos hR (n i)

/-- Every first coordinate partial derivative $\partial_{x_i} P_{R, \mathbf{n}}$ is nonzero at
some point of $\Omega_d(R)$ ($R > 0$). -/
theorem exists_fderiv_tensorPolyExpFun_single_ne_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) :
    ∃ x ∈ openBox d R, fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1) ≠ 0 := by
  simpa only [Function.iterate_one] using
    exists_iterate_fderiv_single_tensorPolyExpFun_ne_zero hR n i 1

/-- Exact $L^2(\Omega_d(R))$ reduction of $\partial_{x_i}^2 P_{R, \mathbf{n}}$ ($R > 0$). -/
theorem integral_secondPartial_tensorPolyExpFun_self_sq {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i : Fin d) :
    (∫ x in openBox d R,
        (fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single i 1)) x
          (Pi.single i 1)) ^ 2) =
      ∫ t in Set.Ioo (-R) R, (iteratedDeriv 2 (polyExpBasisFun R (n i)) t) ^ 2 :=
  integral_iterate_fderiv_single_tensorPolyExpFun_sq hR n i 2

/-- Exact $L^2(\Omega_d(R))$ factorization of $\partial_{x_i}\partial_{x_j} P_{R, \mathbf{n}}$
for $i \neq j$ ($R > 0$). -/
theorem integral_secondPartial_tensorPolyExpFun_of_ne_sq {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    (∫ x in openBox d R,
        (fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
          (Pi.single i 1)) ^ 2) =
      (∫ t in Set.Ioo (-R) R, (deriv (polyExpBasisFun R (n i)) t) ^ 2) *
        (∫ t in Set.Ioo (-R) R, (deriv (polyExpBasisFun R (n j)) t) ^ 2) := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let φ : Fin d → ℝ → ℝ := fun k t ↦
    if k = i ∨ k = j then (deriv (polyExpBasisFun R (n k)) t) ^ 2
    else (polyExpBasisFun R (n k) t) ^ 2
  have hprod : (fun x : Fin d → ℝ ↦
      (fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
        (Pi.single i 1)) ^ 2) = fun x ↦ ∏ k : Fin d, φ k (x k) := by
    ext x
    rw [secondPartial_tensorPolyExpFun_of_ne R n hij x, mul_pow, mul_pow, ← Finset.prod_pow,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (x k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ φ k (x k)) hj_mem]
    simp only [φ, true_or, or_true, ↓reduceIte, mul_assoc]; congr 2
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
  rw [hprod, integral_fintype_prod_openBox R φ,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hones : (∏ k ∈ (Finset.univ.erase i).erase j, ∫ t in Set.Ioo (-R) R, φ k t) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [φ, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
        integral_polyExpBasisFun_sq hR (n k)]
  rw [hones, mul_one]; simp [φ]

/-- Strict $L^2(\Omega_d(R))$ positivity of $\partial_{x_i}\partial_{x_j} P_{R, \mathbf{n}}$
($R > 0$). -/
theorem integral_secondPartial_tensorPolyExpFun_sq_pos {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i j : Fin d) :
    0 < ∫ x in openBox d R,
      (fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
        (Pi.single i 1)) ^ 2 := by
  by_cases hij : i = j
  · subst hij; rw [integral_secondPartial_tensorPolyExpFun_self_sq hR]
    exact integral_iteratedDeriv_two_polyExpBasisFun_sq_pos hR (n i)
  · rw [integral_secondPartial_tensorPolyExpFun_of_ne_sq hR n hij]
    exact mul_pos (integral_deriv_polyExpBasisFun_sq_pos hR (n i))
      (integral_deriv_polyExpBasisFun_sq_pos hR (n j))

/-- Pointwise non-vanishing on $\Omega_d(R)$ of $\partial_{x_i}\partial_{x_j} P_{R, \mathbf{n}}$
($R > 0$). -/
theorem exists_secondPartial_tensorPolyExpFun_ne_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    (n : Fin d → ℕ) (i j : Fin d) :
    ∃ x ∈ openBox d R,
      fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
        (Pi.single i 1) ≠ 0 := by
  by_contra h; push Not at h
  have hpos := integral_secondPartial_tensorPolyExpFun_sq_pos hR n i j
  have hzero : (∫ x in openBox d R,
      (fderiv ℝ (fun y ↦ fderiv ℝ (tensorPolyExpFun R n) y (Pi.single j 1)) x
        (Pi.single i 1)) ^ 2) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [h x hx]; simp
  exact lt_irrefl 0 (hzero ▸ hpos)

/-! #### Slicewise Klibanov Gram Coupling and Zero-Kernel Injectivity of $\partial_{x_i}$ -/

private lemma mul_fderiv_tensorPolyExpFun_eq_prod {d : ℕ} (R : ℝ) (m n : Fin d → ℕ)
    (i : Fin d) :
    (fun x ↦ tensorPolyExpFun R m x * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1)) =
      fun x ↦ ∏ k : Fin d,
        (if k = i then polyExpBasisFun R (m i) (x k) * deriv (polyExpBasisFun R (n i)) (x k)
        else polyExpBasisFun R (m k) (x k) * polyExpBasisFun R (n k) (x k)) := by
  let ψ : Fin d → ℝ → ℝ := fun k t ↦
    if k = i then polyExpBasisFun R (m i) t * deriv (polyExpBasisFun R (n i)) t
    else polyExpBasisFun R (m k) t * polyExpBasisFun R (n k) t
  ext x
  change _ = ∏ k : Fin d, ψ k (x k)
  rw [tensorPolyExpFun_apply, fderiv_tensorPolyExpFun_single,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ polyExpBasisFun R (m k) (x k))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ψ k (x k)) (Finset.mem_univ i)]
  have herase : (∏ k ∈ Finset.univ.erase i, ψ k (x k)) =
      (∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (m k) (x k)) *
        (∏ k ∈ Finset.univ.erase i, polyExpBasisFun R (n k) (x k)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [ψ, Finset.ne_of_mem_erase hk]
  rw [herase]; simp only [ψ, ↓reduceIte]; ring

private lemma integrableOn_tensorPolyExpFun_mul_fderiv_single {d : ℕ} (R : ℝ) (m n : Fin d → ℕ)
    (i : Fin d) :
    IntegrableOn
      (fun x ↦ tensorPolyExpFun R m x * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1))
      (openBox d R) volume := by
  rw [mul_fderiv_tensorPolyExpFun_eq_prod]
  refine integrableOn_fintype_prod_openBox
    (g := fun k t ↦
      if k = i then polyExpBasisFun R (m i) t * deriv (polyExpBasisFun R (n i)) t
      else polyExpBasisFun R (m k) t * polyExpBasisFun R (n k) t) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki; simpa using integrableOn_polyExpBasisFun_mul_deriv R (m k) (n k)
  · simpa [hki] using integrableOn_polyExpBasisFun_mul R (m k) (n k)

/-- Exact $L^2(\Omega_d(R))$ pairing between $P_{R, \mathbf{m}}$ and
$\partial_{x_i} P_{R, \mathbf{n}}$ ($R > 0$). -/
theorem integral_tensorPolyExpFun_mul_fderiv_single {d : ℕ} {R : ℝ} (hR : 0 < R)
    (m n : Fin d → ℕ) (i : Fin d) :
    (∫ x in openBox d R,
        tensorPolyExpFun R m x * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1)) =
      if ∀ k ≠ i, m k = n k then
        ∫ t in Set.Ioo (-R) R, polyExpBasisFun R (m i) t * deriv (polyExpBasisFun R (n i)) t
      else 0 := by
  let ψ : Fin d → ℝ → ℝ := fun k t ↦
    if k = i then polyExpBasisFun R (m i) t * deriv (polyExpBasisFun R (n i)) t
    else polyExpBasisFun R (m k) t * polyExpBasisFun R (n k) t
  rw [mul_fderiv_tensorPolyExpFun_eq_prod, integral_fintype_prod_openBox R ψ,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  split_ifs with hall
  · have hones : (∏ k ∈ Finset.univ.erase i, ∫ t in Set.Ioo (-R) R, ψ k t) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hki := Finset.ne_of_mem_erase hk
        have hψk : ψ k = fun t ↦ polyExpBasisFun R (m k) t * polyExpBasisFun R (n k) t := by
          ext t; simp [ψ, hki]
        rw [hψk, integral_polyExpBasisFun_mul hR (m k) (n k)]
        simp [hall k hki]
    rw [hones, mul_one]; simp [ψ]
  · push Not at hall; obtain ⟨k, hki, hmn⟩ := hall
    have hzero : (∏ j ∈ Finset.univ.erase i, ∫ t in Set.Ioo (-R) R, ψ j t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) <| by
        have hψk : ψ k = fun t ↦ polyExpBasisFun R (m k) t * polyExpBasisFun R (n k) t := by
          ext t; simp [ψ, hki]
        rw [hψk, integral_polyExpBasisFun_mul hR (m k) (n k)]
        simp [hmn]
    rw [hzero, mul_zero]

/-- **Slicewise Klibanov Gram coupling ($R > 0$)**: for
$u = \sum_{\mathbf{n} \in \mathcal{I}(\mathbf{N})} a_{\mathbf{n}} P_{R, \mathbf{n}}$ and
$\mathbf{m} \in \mathcal{I}(\mathbf{N})$,
$\int_{\Omega_d(R)} P_{R, \mathbf{m}}\,\partial_{x_i} u =
\sum_{s = 0}^{N_i - 1} (M_{N_i})_{s, m_i}\, a_{\mathbf{m}[i \mapsto s]}$. -/
theorem integral_tensorPolyExpFun_mul_fderiv_truncSpan {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} (a : (Fin d → ℕ) → ℝ) (i : Fin d) {m : Fin d → ℕ}
    (hm : m ∈ truncIndexBox N) :
    (∫ x in openBox d R,
        tensorPolyExpFun R m x *
          fderiv ℝ (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) x
            (Pi.single i 1)) =
      ∑ s : Fin (N i),
        derivGramMatrix R (N i) s ⟨m i, (mem_truncIndexBox_iff.mp hm) i⟩ *
          a (Function.update m i s) := by
  have hexp : (fun x ↦ tensorPolyExpFun R m x *
      fderiv ℝ (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) x (Pi.single i 1)) =
      fun x ↦ ∑ n ∈ truncIndexBox N,
        a n * (tensorPolyExpFun R m x * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1)) := by
    ext x; rw [fderiv_sum_truncIndexBox_single, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun n _ ↦
    (integrableOn_tensorPolyExpFun_mul_fderiv_single R m n i).const_mul (a n)]
  let emb : Fin (N i) ↪ (Fin d → ℕ) :=
    ⟨fun s ↦ Function.update m i s, fun s₁ s₂ hs ↦ by
      have h := congrFun hs i; simp only [Function.update_self] at h; exact Fin.ext h⟩
  have hemb : ∀ s : Fin (N i), emb s = Function.update m i s := fun _ ↦ rfl
  have hsub : Finset.map emb Finset.univ ⊆ truncIndexBox N := by
    intro n hn; rcases Finset.mem_map.mp hn with ⟨s, -, rfl⟩
    rw [hemb, mem_truncIndexBox_iff]; intro k
    by_cases hki : k = i
    · subst hki; simp
    · simpa [hki] using (mem_truncIndexBox_iff.mp hm) k
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, integral_tensorPolyExpFun_mul_fderiv_single hR m (emb s) i]
    split_ifs with hall
    · rw [hemb, Function.update_self,
        ← derivGramMatrix_apply R s ⟨m i, (mem_truncIndexBox_iff.mp hm) i⟩, mul_comm]
    · exact False.elim (hall fun k hki ↦ by rw [hemb, Function.update_of_ne hki])
  · intro n hn hnot
    rw [integral_const_mul, integral_tensorPolyExpFun_mul_fderiv_single hR m n i]
    split_ifs with hall
    · refine False.elim (hnot (Finset.mem_map.mpr
        ⟨⟨n i, (mem_truncIndexBox_iff.mp hn) i⟩, Finset.mem_univ _, ?_⟩))
      rw [hemb]; ext k
      by_cases hki : k = i
      · subst hki; exact Function.update_self k (n k) m
      · rw [Function.update_of_ne hki, hall k hki]
    · exact mul_zero _

/-- **Zero-kernel injectivity of $\partial_{x_i}$ on $V_{\mathbf{N}}(R)$ (a.e. version,
$R > 0$)**: if $\partial_{x_i} u = 0$ a.e. on $\Omega_d(R)$, then all coefficients $a_{\mathbf{n}}$
for $\mathbf{n} \in \mathcal{I}(\mathbf{N})$ vanish and $u = 0$ on $\mathbb{R}^d$. -/
theorem eq_zero_of_fderiv_truncSpan_ae_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {a : (Fin d → ℕ) → ℝ} {i : Fin d}
    (hzero :
      (fun x ↦ fderiv ℝ (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) x
        (Pi.single i 1)) =ᵐ[volume.restrict (openBox d R)] 0) :
    (∀ n ∈ truncIndexBox N, a n = 0) ∧
      (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) = 0 := by
  have ha : ∀ n ∈ truncIndexBox N, a n = 0 := fun n hn ↦ by
    let v : Fin (N i) → ℝ := fun s ↦ a (Function.update n i s)
    have hmul : (derivGramMatrix R (N i)).transpose.mulVec v = 0 := by
      ext r; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      have hr_mem : Function.update n i r ∈ truncIndexBox N := by
        rw [mem_truncIndexBox_iff]; intro k
        by_cases hki : k = i
        · subst hki; simp
        · simpa [hki] using (mem_truncIndexBox_iff.mp hn) k
      have hgram := integral_tensorPolyExpFun_mul_fderiv_truncSpan hR a i hr_mem
      have hrhs : (∑ s : Fin (N i),
          derivGramMatrix R (N i) s ⟨Function.update n i r i,
            (mem_truncIndexBox_iff.mp hr_mem) i⟩ *
            a (Function.update (Function.update n i r) i s)) =
          ∑ s : Fin (N i), (derivGramMatrix R (N i)).transpose r s * v s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hidx : (⟨Function.update n i r i, (mem_truncIndexBox_iff.mp hr_mem) i⟩ :
            Fin (N i)) = r := by ext; simp
        rw [hidx, Function.update_idem]; rfl
      have hae : (fun x ↦ tensorPolyExpFun R (Function.update n i r) x *
          fderiv ℝ (fun y ↦ ∑ m ∈ truncIndexBox N, a m * tensorPolyExpFun R m y) x
            (Pi.single i 1)) =ᵐ[volume.restrict (openBox d R)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hzero] with x hx; rw [hx, Pi.zero_apply, mul_zero]
      rw [← hrhs, ← hgram, integral_congr_ae hae, integral_zero]
    have hv0 : v = 0 := eq_zero_of_mulVec_transpose_derivGramMatrix_eq_zero hR hmul
    simpa [v, Function.update_eq_self] using congrFun hv0 ⟨n i, (mem_truncIndexBox_iff.mp hn) i⟩
  refine ⟨ha, ?_⟩
  ext y; rw [Pi.zero_apply]; exact Finset.sum_eq_zero fun n hn ↦ by rw [ha n hn, zero_mul]

/-- **Zero-kernel injectivity of $\partial_{x_i}$ on $V_{\mathbf{N}}(R)$ (pointwise on
$\Omega_d(R)$, $R > 0$)**. -/
theorem eq_zero_of_fderiv_truncSpan_eqOn_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {a : (Fin d → ℕ) → ℝ} {i : Fin d}
    (hzero : Set.EqOn
      (fun x ↦ fderiv ℝ (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) x
        (Pi.single i 1)) 0 (openBox d R)) :
    (∀ n ∈ truncIndexBox N, a n = 0) ∧
      (fun y ↦ ∑ n ∈ truncIndexBox N, a n * tensorPolyExpFun R n y) = 0 := by
  refine eq_zero_of_fderiv_truncSpan_ae_eq_zero (i := i) hR ?_
  filter_upwards [ae_restrict_mem (isOpen_openBox d R).measurableSet] with x hx
  exact hzero hx

/-- **Subspace injectivity of $\partial_{x_i}$ on `tensorPolyExpTruncSubspace R N` ($R > 0$)**. -/
theorem eq_of_fderiv_eqOn_of_mem_truncSubspace {d : ℕ} {R : ℝ} (hR : 0 < R)
    {N : Fin d → ℕ} {u v : (Fin d → ℝ) → ℝ}
    (hu : u ∈ tensorPolyExpTruncSubspace R N) (hv : v ∈ tensorPolyExpTruncSubspace R N)
    {i : Fin d}
    (heq : Set.EqOn (fun x ↦ fderiv ℝ u x (Pi.single i 1))
      (fun x ↦ fderiv ℝ v x (Pi.single i 1)) (openBox d R)) :
    u = v := by
  obtain ⟨a, rfl⟩ := mem_tensorPolyExpTruncSubspace_iff.mp hu
  obtain ⟨b, rfl⟩ := mem_tensorPolyExpTruncSubspace_iff.mp hv
  have hdiff_zero : Set.EqOn
      (fun x ↦ fderiv ℝ
        (fun y ↦ ∑ n ∈ truncIndexBox N, (a n - b n) * tensorPolyExpFun R n y) x (Pi.single i 1))
      0 (openBox d R) := fun x hx ↦ by
    dsimp only
    rw [fderiv_sum_truncIndexBox_single, Pi.zero_apply]
    have hx_eq : ∑ n ∈ truncIndexBox N,
        a n * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1) =
        ∑ n ∈ truncIndexBox N,
          b n * fderiv ℝ (tensorPolyExpFun R n) x (Pi.single i 1) := by
      simpa only [fderiv_sum_truncIndexBox_single] using heq hx
    simp_rw [sub_mul, Finset.sum_sub_distrib, hx_eq, sub_self]
  obtain ⟨hab, _⟩ := eq_zero_of_fderiv_truncSpan_eqOn_zero hR hdiff_zero
  ext x; exact Finset.sum_congr rfl fun n hn ↦ by rw [sub_eq_zero.mp (hab n hn)]

end GalerkinTruncationAndCalculus

end PaperLib.PolyExpBasis
