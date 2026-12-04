module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.PositiveDefinite.IntegralOperator
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Scalar Reproducing Kernel Inclusions, Covariance Operators, and Mean Embeddings

This module develops the foundational measure-theoretic and operator-theoretic API for real
scalar-valued reproducing kernel Hilbert spaces (`[RKHS ℝ ℋ E ℝ]`), including the canonical
feature map $\varphi(x) = k_x \in \mathscr{H}$ and scalar reproducing kernel $k(x, y) \in
\mathbb{R}$, topological separability and Pettis strong/Borel measurability criteria, the canonical
bounded and Hilbert–Schmidt $L^2(\mu)$-inclusion $i_\mu : \mathscr{H} \to L^2(\mu)$ and its
integral adjoint $i_\mu^*$, the self-adjoint positive trace-class kernel covariance operator
$C_\mu = i_\mu^* i_\mu : \mathscr{H} \to \mathscr{H}$, and the kernel mean embedding $\mu_\pi$,
maximum mean discrepancy (MMD) $d_k(\pi, \nu)$, and characteristicness predicate with sharp
two-point (`Bool`) positive and negative benchmark witnesses.

## Main declarations

- `PaperLib.RKHS.scalarFeatureMap`, `RKHS.scalarKernel`: the canonical feature map
  $\varphi(x) = K_x(1) \in \mathscr{H}$ and scalar reproducing kernel $k(x, y) = K(x, y)(1) \in
  \mathbb{R}$, together with reproducing inner-product identities, symmetry, diagonal
  nonnegativity, positive semidefiniteness, dense feature span, and `RKHS.OfKernel` evaluation.
- `PaperLib.RKHS.continuous_scalarFeatureMap_iff_continuous_scalarKernel`,
  `PaperLib.RKHS.separableSpace_of_continuous_scalarKernel`,
  `PaperLib.RKHS.stronglyMeasurable_scalarFeatureMap_iff`,
  `PaperLib.RKHS.measurable_scalarFeatureMap_iff`: continuity,
  separability, and strong/Borel measurability criteria for $\varphi$ and $k$.
- `PaperLib.RKHS.toL2CLM`, `PaperLib.RKHS.isHilbertSchmidt_toL2CLM`,
  `PaperLib.RKHS.hilbertSchmidtNorm_toL2CLM`,
  `PaperLib.RKHS.toL2CLM_adjoint_eq_integral`, `PaperLib.RKHS.toL2CLM_adjoint_apply`,
  `PaperLib.RKHS.denseRange_toL2CLM_iff_injective_adjoint`: the bounded $L^2(\mu)$-inclusion
  $i_\mu$, its Hilbert–Schmidt norm $\|i_\mu\|_{\mathrm{S}_2} = \|\varphi\|_{L^2(\mu;
  \mathscr{H})}$, its Bochner and kernel-integral adjoint formulas, and the $L^2(\mu)$-density
  criterion.
- `PaperLib.RKHS.covarianceCLM`, `PaperLib.RKHS.inner_covarianceCLM`,
  `PaperLib.RKHS.covarianceCLM_apply_eq_integral`,
  `PaperLib.RKHS.isSelfAdjoint_covarianceCLM`, `PaperLib.RKHS.isPositive_covarianceCLM`,
  `PaperLib.RKHS.isHilbertSchmidt_covarianceCLM`,
  `PaperLib.RKHS.nuclearENorm_covarianceCLM_lt_top`,
  `PaperLib.RKHS.operatorTrace_covarianceCLM`: the kernel covariance operator
  $C_\mu = i_\mu^* i_\mu$ and its spectral, Hilbert–Schmidt, nuclear, and trace identities.
- `PaperLib.RKHS.kernelMeanEmbedding`, `PaperLib.RKHS.inner_kernelMeanEmbedding`,
  `PaperLib.RKHS.kernelMmd`, `PaperLib.RKHS.kernelMmd_eq_sSup`,
  `PaperLib.RKHS.IsCharacteristic`, `PaperLib.RKHS.not_isCharacteristic_boolConstRKHS`,
  `PaperLib.RKHS.isCharacteristic_boolIdRKHS`: kernel mean embeddings, expectation reproduction, MMD
  pseudometric and unit-ball supremum duality, characteristicness, and `Bool` benchmarks.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, https://doi.org/10.1007/978-1-4419-9096-9.
* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. Smola, *A kernel two-sample
  test*, Journal of Machine Learning Research 13 (2012), 723–773,
  https://doi.org/10.5555/2188385.2188410.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, https://doi.org/10.1017/cbo9781316219232.
* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf, and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, Journal of Machine Learning Research 11
  (2010), 1517–1561, https://doi.org/10.5555/1756006.1859901.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.RKHS

open _root_.RKHS

/-! ### 1. Canonical feature map and scalar reproducing kernel -/

section FeatureMapAndKernel

variable {ℋ E : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [_root_.RKHS ℝ ℋ E ℝ]

variable (ℋ) in
/-- The **canonical feature map** $\varphi(x) \coloneqq K_x(1) \in \mathscr{H}$ of a real scalar
reproducing kernel Hilbert space $\mathscr{H}$ over $E$. -/
noncomputable def scalarFeatureMap (x : E) : ℋ :=
  _root_.RKHS.kerFun ℋ x 1

variable (ℋ) in
/-- Definitional formula for `PaperLib.RKHS.scalarFeatureMap`. -/
theorem scalarFeatureMap_def (x : E) : scalarFeatureMap ℋ x = _root_.RKHS.kerFun ℋ x 1 := by
  rfl

/-- Right reproducing identity $\langle f, \varphi(x) \rangle_{\mathscr{H}} = f(x)$. -/
@[simp, grind =]
theorem inner_scalarFeatureMap_right (f : ℋ) (x : E) : ⟪f, scalarFeatureMap ℋ x⟫_ℝ = f x := by
  simp [scalarFeatureMap]

/-- Left reproducing identity $\langle \varphi(x), f \rangle_{\mathscr{H}} = f(x)$. -/
@[simp, grind =]
theorem inner_scalarFeatureMap_left (x : E) (f : ℋ) : ⟪scalarFeatureMap ℋ x, f⟫_ℝ = f x := by
  simp [scalarFeatureMap]

/-- Pointwise evaluation of a feature vector: $(\varphi(y))(x) = k(x, y)$. -/
@[simp, grind =]
theorem scalarFeatureMap_apply (y x : E) : scalarFeatureMap ℋ y x = scalarKernel ℋ x y := by
  simp [scalarFeatureMap, _root_.RKHS.scalarKernel_def]

/-- The scalar reproducing kernel equals the inner product of feature vectors:
$\langle \varphi(x), \varphi(y) \rangle_{\mathscr{H}} = k(x, y)$. -/
theorem inner_scalarFeatureMap_scalarFeatureMap (x y : E) :
    ⟪scalarFeatureMap ℋ x, scalarFeatureMap ℋ y⟫_ℝ = scalarKernel ℋ x y := by
  rw [real_inner_comm, inner_scalarFeatureMap_right, scalarFeatureMap_apply]

/-- Symmetry of the real scalar reproducing kernel: $k(x, y) = k(y, x)$. -/
theorem scalarKernel_comm (x y : E) : scalarKernel ℋ x y = scalarKernel ℋ y x := by
  rw [← inner_scalarFeatureMap_scalarFeatureMap, real_inner_comm,
    inner_scalarFeatureMap_scalarFeatureMap]

/-- The squared norm of $\varphi(x)$ equals the diagonal kernel value $k(x, x)$. -/
theorem norm_scalarFeatureMap_sq (x : E) : ‖scalarFeatureMap ℋ x‖ ^ 2 = scalarKernel ℋ x x := by
  rw [← real_inner_self_eq_norm_sq, inner_scalarFeatureMap_scalarFeatureMap]

/-- Diagonal values of the scalar reproducing kernel are nonnegative: $0 \le k(x, x)$. -/
theorem scalarKernel_self_nonneg (x : E) : 0 ≤ scalarKernel ℋ x x := by
  rw [← norm_scalarFeatureMap_sq]
  positivity

/-- The norm of $\varphi(x)$ equals $\sqrt{k(x, x)}$. -/
theorem norm_scalarFeatureMap (x : E) :
    ‖scalarFeatureMap ℋ x‖ = Real.sqrt (scalarKernel ℋ x x) := by
  rw [← norm_scalarFeatureMap_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Squared distance between feature vectors in terms of the scalar kernel:
$\|\varphi(x) - \varphi(y)\|_{\mathscr{H}}^2 = k(x, x) - 2 k(x, y) + k(y, y)$. -/
theorem norm_scalarFeatureMap_sub_sq (x y : E) :
    ‖scalarFeatureMap ℋ x - scalarFeatureMap ℋ y‖ ^ 2 =
      scalarKernel ℋ x x - 2 * scalarKernel ℋ x y + scalarKernel ℋ y y := by
  rw [norm_sub_sq_real, norm_scalarFeatureMap_sq, norm_scalarFeatureMap_sq,
    inner_scalarFeatureMap_scalarFeatureMap]

/-- Pointwise Cauchy–Schwarz evaluation bound
$|f(x)| \le \|f\|_{\mathscr{H}}\,\|\varphi(x)\|_{\mathscr{H}}$. -/
theorem abs_apply_le_norm_mul_norm_scalarFeatureMap (f : ℋ) (x : E) :
    |f x| ≤ ‖f‖ * ‖scalarFeatureMap ℋ x‖ := by
  rw [← inner_scalarFeatureMap_right]
  exact abs_real_inner_le_norm f (scalarFeatureMap ℋ x)

/-- The scalar kernel $k$ of a real scalar RKHS $\mathscr{H}$ is a positive semidefinite matrix. -/
theorem posSemidef_scalarKernel : (Matrix.of (scalarKernel ℋ)).PosSemidef := by
  refine ⟨?_, fun c ↦ ?_⟩
  · ext x y
    simp [Matrix.conjTranspose_apply, scalarKernel_comm]
  · have hsum :
        (c.sum fun x a ↦ c.sum fun y b ↦ a * scalarKernel ℋ x y * b) =
          ‖c.sum fun x a ↦ a • scalarFeatureMap ℋ x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
      refine Finsupp.sum_congr fun x _ ↦ ?_
      rw [Finsupp.inner_sum]
      refine Finsupp.sum_congr fun y _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_scalarFeatureMap_scalarFeatureMap]
      ring
    simp only [star_trivial, Matrix.of_apply]
    rw [hsum]
    positivity

/-- The real linear span of the range of `PaperLib.RKHS.scalarFeatureMap ℋ` is dense in
$\mathscr{H}$. -/
theorem topologicalClosure_span_scalarFeatureMap :
    (Submodule.span ℝ (Set.range (scalarFeatureMap ℋ))).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span ℝ {_root_.RKHS.kerFun ℋ x v | (x : E) (v : ℝ)} =
        Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, v, rfl⟩
      have hv : _root_.RKHS.kerFun ℋ x v = v • scalarFeatureMap ℋ x := by
        rw [scalarFeatureMap_def, ← map_smul, smul_eq_mul, mul_one]
      rw [hv]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, 1, rfl⟩
  rw [← hspan]
  exact _root_.RKHS.kerFun_dense ℋ

end FeatureMapAndKernel

section OfKernelBridge

variable {E : Type*} {K : Matrix E E (ℝ →L[ℝ] ℝ)} [Fact K.PosSemidef]

/-- On `RKHS.OfKernel K`, `RKHS.scalarKernel` evaluates `K x y` at `1 : ℝ`. -/
@[simp]
theorem scalarKernel_ofKernel (x y : E) :
    scalarKernel (_root_.RKHS.OfKernel K) x y = K x y 1 := by
  simp [_root_.RKHS.scalarKernel_def]

end OfKernelBridge

/-! ### 2. Separability and measurability of the canonical feature map -/

section SeparabilityAndMeasurability

variable {ℋ E : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [_root_.RKHS ℝ ℋ E ℝ]

/-- On a topological space $E$, the canonical feature map $\varphi : E \to \mathscr{H}$ is
continuous if and only if the uncurried scalar kernel $(x, y) \mapsto k(x, y)$ is continuous on
$E \times E$. -/
theorem continuous_scalarFeatureMap_iff_continuous_scalarKernel [TopologicalSpace E] :
    Continuous (scalarFeatureMap ℋ) ↔ Continuous (Function.uncurry (scalarKernel ℋ)) := by
  refine ⟨fun hφ ↦ ?_, fun hk ↦ ?_⟩
  · have hinner : Continuous fun p : E × E ↦ ⟪scalarFeatureMap ℋ p.1, scalarFeatureMap ℋ p.2⟫_ℝ :=
      (hφ.comp continuous_fst).inner (hφ.comp continuous_snd)
    simpa only [Function.uncurry_def, inner_scalarFeatureMap_scalarFeatureMap] using hinner
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hd : Tendsto (fun x ↦ scalarKernel ℋ x x) (𝓝 x₀) (𝓝 (scalarKernel ℋ x₀ x₀)) :=
      (hk.comp (continuous_id.prodMk continuous_id)).tendsto x₀
    have ho : Tendsto (fun x ↦ scalarKernel ℋ x x₀) (𝓝 x₀) (𝓝 (scalarKernel ℋ x₀ x₀)) :=
      (hk.comp (continuous_id.prodMk continuous_const)).tendsto x₀
    have hsq : Tendsto (fun x ↦ ‖scalarFeatureMap ℋ x - scalarFeatureMap ℋ x₀‖ ^ 2)
        (𝓝 x₀) (𝓝 0) := by
      simp_rw [norm_scalarFeatureMap_sub_sq]
      convert (hd.sub (ho.const_mul 2)).add_const (scalarKernel ℋ x₀ x₀) using 2
      ring
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- If the uncurried scalar kernel is continuous on $E \times E$, every function $f \in
\mathscr{H}$ is continuous on $E$. -/
theorem continuous_of_continuous_scalarKernel [TopologicalSpace E]
    (hc : Continuous (Function.uncurry (scalarKernel ℋ))) (f : ℋ) : Continuous f := by
  have hφ := (continuous_scalarFeatureMap_iff_continuous_scalarKernel (ℋ := ℋ)).mpr hc
  have heq : (f : E → ℝ) = fun x ↦ ⟪f, scalarFeatureMap ℋ x⟫_ℝ := by
    ext x; exact (inner_scalarFeatureMap_right f x).symm
  rw [heq]
  exact continuous_const.inner hφ

/-- **Separability of RKHSs of continuous kernels.** If $E$ is a separable topological space and
$k : E \times E \to \mathbb{R}$ is jointly continuous, then $\mathscr{H}$ is separable. -/
theorem separableSpace_of_continuous_scalarKernel [TopologicalSpace E]
    [TopologicalSpace.SeparableSpace E]
    (hc : Continuous (Function.uncurry (scalarKernel ℋ))) :
    TopologicalSpace.SeparableSpace ℋ := by
  have hφ := (continuous_scalarFeatureMap_iff_continuous_scalarKernel (ℋ := ℋ)).mpr hc
  have hsep_span : IsSeparable (Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)) : Set ℋ) :=
    (isSeparable_range hφ).span
  have hsep_cl :
      IsSeparable (closure (Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)) : Set ℋ)) :=
    hsep_span.closure
  have hcl_univ :
      closure (Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)) : Set ℋ) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_scalarFeatureMap,
      Submodule.top_coe]
  rw [hcl_univ, isSeparable_univ_iff] at hsep_cl
  exact hsep_cl

/-- If `PaperLib.RKHS.scalarFeatureMap ℋ` is strongly measurable on $(E, \Sigma_E)$, then every
function $f \in \mathscr{H}$ is measurable on $E$. -/
theorem measurable_eval_of_stronglyMeasurable [MeasurableSpace E]
    (hm : StronglyMeasurable (scalarFeatureMap ℋ)) (f : ℋ) : Measurable f := by
  have hsm : StronglyMeasurable fun x ↦ ⟪f, scalarFeatureMap ℋ x⟫_ℝ :=
    stronglyMeasurable_const.inner hm
  simpa only [inner_scalarFeatureMap_right] using hsm.measurable

/-- If `PaperLib.RKHS.scalarFeatureMap ℋ` is strongly measurable on $(E, \Sigma_E)$, then the
uncurried scalar kernel $(x, y) \mapsto k(x, y)$ is measurable on $E \times E$. -/
theorem measurable_uncurry_scalarKernel_of_stronglyMeasurable [MeasurableSpace E]
    (hm : StronglyMeasurable (scalarFeatureMap ℋ)) :
    Measurable (Function.uncurry (scalarKernel ℋ)) := by
  have hsm : StronglyMeasurable fun p : E × E ↦
      ⟪scalarFeatureMap ℋ p.1, scalarFeatureMap ℋ p.2⟫_ℝ :=
    (hm.comp_measurable measurable_fst).inner (hm.comp_measurable measurable_snd)
  simpa only [Function.uncurry_def, inner_scalarFeatureMap_scalarFeatureMap] using hsm.measurable

/-- **Pettis measurability characterization for separable scalar RKHSs.** When $\mathscr{H}$ is
separable, `PaperLib.RKHS.scalarFeatureMap ℋ` is strongly measurable if and only if every kernel
section $y \mapsto k(x, y)$ ($x \in E$) is measurable. -/
theorem stronglyMeasurable_scalarFeatureMap_iff [MeasurableSpace E]
    [TopologicalSpace.SeparableSpace ℋ] :
    StronglyMeasurable (scalarFeatureMap ℋ) ↔ ∀ x : E, Measurable (scalarKernel ℋ x) := by
  refine ⟨fun hm x ↦ ?_, fun hk ↦ ?_⟩
  · have hm_fx := measurable_eval_of_stronglyMeasurable hm (scalarFeatureMap ℋ x)
    have heq : (scalarFeatureMap ℋ x : E → ℝ) = scalarKernel ℋ x := by
      ext y; rw [scalarFeatureMap_apply, scalarKernel_comm]
    rwa [heq] at hm_fx
  · have hmeas_span :
        ∀ g ∈ Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)), Measurable (g : E → ℝ) := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨x, rfl⟩
        have heq : (scalarFeatureMap ℋ x : E → ℝ) = scalarKernel ℋ x := by
          ext y; rw [scalarFeatureMap_apply, scalarKernel_comm]
        rw [heq]
        exact hk x
      · rw [_root_.RKHS.coe_zero]
        exact measurable_const
      · intro u v _ _ hu hv
        rw [_root_.RKHS.coe_add]
        exact hu.add hv
      · intro c u _ hu
        rw [_root_.RKHS.coe_smul]
        exact hu.const_smul c
    have hmeas_all : ∀ f : ℋ, Measurable (f : E → ℝ) := by
      intro f
      have hf_cl : f ∈ closure (Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)) : Set ℋ) := by
        rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_scalarFeatureMap]
        trivial
      obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hf_cl
      exact measurable_of_tendsto_metrizable (fun n ↦ hmeas_span (u n) (hu_mem n))
        (tendsto_pi_nhds.mpr fun y ↦
          (_root_.RKHS.continuous_eval_const y).tendsto f |>.comp hu_tendsto)
    obtain ⟨d, hd⟩ := exists_dense_seq ℋ
    set U : ℕ → Submodule ℝ ℋ := fun n ↦ Submodule.span ℝ (d '' Set.Iic n)
    have hU : Monotone U := fun _ _ hmn ↦
      Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 hmn))
    have hfin : ∀ n, FiniteDimensional ℝ (U n) := fun n ↦
      FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image d)
    have hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
      intro v _
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      refine closure_mono ?_ (hd v)
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨n, Set.self_mem_Iic, rfl⟩)
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_)
      (tendsto_pi_nhds.mpr fun y ↦
        Submodule.starProjection_tendsto_self U hU (scalarFeatureMap ℋ y) hdense)
    let b := stdOrthonormalBasis ℝ (U n)
    have hsum : (fun y ↦ (U n).starProjection (scalarFeatureMap ℋ y)) =
        fun y ↦ ∑ i, ((b i : ℋ) y) • (b i : ℋ) := by
      ext y
      rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum,
        Submodule.coe_sum]
      simp only [Submodule.coe_smul, inner_scalarFeatureMap_right]
    rw [hsum]
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hmeas_all (b i : ℋ)).stronglyMeasurable.smul_const (b i : ℋ)

/-- **Borel measurability characterization for separable scalar RKHSs.** When $\mathscr{H}$ is
separable and equipped with its Borel $\sigma$-algebra, `PaperLib.RKHS.scalarFeatureMap ℋ` is
measurable if and only if every kernel section $y \mapsto k(x, y)$ ($x \in E$) is measurable. -/
theorem measurable_scalarFeatureMap_iff [MeasurableSpace E] [MeasurableSpace ℋ] [BorelSpace ℋ]
    [TopologicalSpace.SeparableSpace ℋ] :
    Measurable (scalarFeatureMap ℋ) ↔ ∀ x : E, Measurable (scalarKernel ℋ x) :=
  stronglyMeasurable_iff_measurable.symm.trans stronglyMeasurable_scalarFeatureMap_iff

end SeparabilityAndMeasurability

/-! ### 3. Scalar $L^2(\mu)$-inclusion and kernel covariance operator -/

section L2InclusionAndCovariance

variable {ℋ E : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [_root_.RKHS ℝ ℋ E ℝ] [MeasurableSpace E] {μ : Measure E}

/-- If `PaperLib.RKHS.scalarFeatureMap ℋ` belongs to $L^p(\mu; \mathscr{H})$, then every
$f \in \mathscr{H}$ belongs to $L^p(\mu)$. -/
theorem memLp_eval_of_memLp_scalarFeatureMap {p : ℝ≥0∞} (hφ : MemLp (scalarFeatureMap ℋ) p μ)
    (f : ℋ) :
    MemLp f p μ := by
  simpa only [Function.comp_def, innerSL_apply_apply, inner_scalarFeatureMap_right] using
    (innerSL ℝ f).comp_memLp' hφ

/-- The canonical continuous linear **$L^2(\mu)$-inclusion operator**
$i_\mu : \mathscr{H} \to L^2(\mu)$ induced by a square-integrable feature map
$\varphi \in L^2(\mu; \mathscr{H})$. -/
noncomputable def toL2CLM (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) : ℋ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (innerSL ℝ f).compLp (hφ.toLp (scalarFeatureMap ℋ))
      map_add' := fun f g ↦ by
        rw [map_add, ContinuousLinearMap.add_compLp]
      map_smul' := fun c f ↦ by
        rw [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_compLp] }
    ‖hφ.toLp (scalarFeatureMap ℋ)‖ fun f ↦ by
      calc ‖(innerSL ℝ f).compLp (hφ.toLp (scalarFeatureMap ℋ))‖
          ≤ ‖innerSL ℝ f‖ * ‖hφ.toLp (scalarFeatureMap ℋ)‖ :=
            LipschitzWith.norm_compLp_le _ _ _
        _ = ‖hφ.toLp (scalarFeatureMap ℋ)‖ * ‖f‖ := by
            rw [innerSL_apply_norm, mul_comm]

/-- Almost-everywhere evaluation of `PaperLib.RKHS.toL2CLM`: $(i_\mu f)(x) = f(x)$ for
$\mu$-a.e. $x$. -/
theorem coeFn_toL2CLM (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (f : ℋ) :
    toL2CLM hφ f =ᵐ[μ] f := by
  filter_upwards [(innerSL ℝ f).coeFn_compLp (hφ.toLp (scalarFeatureMap ℋ)), hφ.coeFn_toLp]
    with x hx hφx
  change ((innerSL ℝ f).compLp (hφ.toLp (scalarFeatureMap ℋ))) x = f x
  rw [hx, hφx, innerSL_apply_apply, inner_scalarFeatureMap_right]

/-- `PaperLib.RKHS.toL2CLM hφ f` coincides with `MemLp.toLp f`. -/
theorem toL2CLM_eq_toLp (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (f : ℋ) :
    toL2CLM hφ f = (memLp_eval_of_memLp_scalarFeatureMap hφ f).toLp f := by
  rw [Lp.ext_iff]
  exact (coeFn_toL2CLM hφ f).trans (memLp_eval_of_memLp_scalarFeatureMap hφ f).coeFn_toLp.symm

/-- Operator-norm bound $\|i_\mu\| \le \|\varphi\|_{L^2(\mu; \mathscr{H})}$. -/
theorem norm_toL2CLM_le (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    ‖toL2CLM hφ‖ ≤ ‖hφ.toLp (scalarFeatureMap ℋ)‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

omit [CompleteSpace ℋ] in
private lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace ℋ] {ι : Type*}
    (b : HilbertBasis ι ℝ ℋ) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  have hnn : 0 ≤ dist (b i) (b j) := dist_nonneg
  nlinarith

private lemma hilbertSchmidtEnergy_toL2CLM_eq [TopologicalSpace.SeparableSpace ℋ] {ι : Type*}
    (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (b : HilbertBasis ι ℝ ℋ) :
    (toL2CLM hφ).hilbertSchmidtEnergy b = ‖hφ.toLp (scalarFeatureMap ℋ)‖ₑ ^ 2 := by
  have : Countable ι := countable_of_orthonormal b
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hcol (i : ι) :
      ‖toL2CLM hφ (b i)‖ₑ ^ 2 = ∫⁻ x, ‖⟪b i, scalarFeatureMap ℋ x⟫_ℝ‖ₑ ^ 2 ∂μ := by
    have hmem := memLp_eval_of_memLp_scalarFeatureMap hφ (b i)
    rw [toL2CLM_eq_toLp hφ (b i), Lp.eNorm_def, eLpNorm_congr_ae hmem.coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, Nat.cast_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
      ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_two, inner_scalarFeatureMap_right]
  simp_rw [hcol]
  have haem (i : ι) : AEMeasurable (fun x ↦ ‖⟪b i, scalarFeatureMap ℋ x⟫_ℝ‖ₑ ^ 2) μ := by
    simp_rw [inner_scalarFeatureMap_right]
    exact (memLp_eval_of_memLp_scalarFeatureMap hφ (b i)).aestronglyMeasurable.eNorm.pow_const 2
  rw [← lintegral_tsum haem]
  simp_rw [b.tsum_enorm_sq_inner]
  rw [Lp.eNorm_def, eLpNorm_congr_ae hφ.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hφ.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]
  simp_rw [ENNReal.rpow_two]

/-- When $\mathscr{H}$ is separable and $\varphi \in L^2(\mu; \mathscr{H})$, the
$L^2(\mu)$-inclusion `PaperLib.RKHS.toL2CLM hφ` is a Hilbert–Schmidt operator. -/
theorem isHilbertSchmidt_toL2CLM [TopologicalSpace.SeparableSpace ℋ]
    (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) : (toL2CLM hφ).IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis ℝ ℋ).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff, hilbertSchmidtEnergy_toL2CLM_eq hφ b₀]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- When $\mathscr{H}$ is separable and $\varphi \in L^2(\mu; \mathscr{H})$, the Hilbert–Schmidt
norm of `PaperLib.RKHS.toL2CLM hφ` equals $\|\varphi\|_{L^2(\mu; \mathscr{H})}$. -/
theorem hilbertSchmidtNorm_toL2CLM [TopologicalSpace.SeparableSpace ℋ]
    (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    (toL2CLM hφ).hilbertSchmidtNorm = ‖hφ.toLp (scalarFeatureMap ℋ)‖ := by
  let b₀ := (exists_hilbertBasis ℝ ℋ).choose_spec.choose
  rw [(toL2CLM hφ).hilbertSchmidtNorm_eq_sqrt b₀, hilbertSchmidtEnergy_toL2CLM_eq hφ b₀,
    ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg _)]

/-- Bochner $\mu$-integrability of $x \mapsto g(x) \cdot \varphi(x)$ for $g \in L^2(\mu)$ and
$\varphi \in L^2(\mu; \mathscr{H})$. -/
theorem integrable_smul_scalarFeatureMap (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ g x • scalarFeatureMap ℋ x) μ := by
  refine ⟨(Lp.aestronglyMeasurable g).smul hφ.aestronglyMeasurable, ?_⟩
  have hmul : Integrable (fun x ↦ ‖g x‖ * ‖scalarFeatureMap ℋ x‖) μ :=
    (Lp.memLp g).norm.integrable_mul hφ.norm
  rw [← hasFiniteIntegral_norm_iff]
  simpa only [norm_smul] using hmul.hasFiniteIntegral

/-- Scalar $\mu$-integrability of $x' \mapsto k(x, x')\,g(x')$ for $g \in L^2(\mu)$ and
$\varphi \in L^2(\mu; \mathscr{H})$. -/
theorem integrable_scalarKernel_mul (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (g : Lp ℝ 2 μ) (x : E) :
    Integrable (fun x' ↦ scalarKernel ℋ x x' * g x') μ := by
  have hev := (_root_.RKHS.eval ℋ x).integrable_comp (integrable_smul_scalarFeatureMap hφ g)
  simpa only [Function.comp_def, _root_.RKHS.eval_apply, _root_.RKHS.coe_smul, Pi.smul_apply,
    smul_eq_mul, scalarFeatureMap_apply, mul_comm] using hev

/-- **Bochner integral representation of the adjoint $i_\mu^*$.** For every $g \in L^2(\mu)$,
$i_\mu^* g = \int_E g(x)\,\varphi(x)\,\mathrm{d}\mu(x)$. -/
theorem toL2CLM_adjoint_eq_integral (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (g : Lp ℝ 2 μ) :
    (toL2CLM hφ).adjoint g = ∫ x, g x • scalarFeatureMap ℋ x ∂μ := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← integral_inner (integrable_smul_scalarFeatureMap hφ g) f, L2.inner_def]
  refine integral_congr_ae ((coeFn_toL2CLM hφ f).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, real_inner_smul_right, inner_scalarFeatureMap_right]
  simp

/-- **Kernel integral operator formula for $i_\mu^*$.** For every $g \in L^2(\mu)$ and $x \in E$,
$(i_\mu^* g)(x) = \int_E k(x, x')\,g(x')\,\mathrm{d}\mu(x')$. -/
theorem toL2CLM_adjoint_apply (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (g : Lp ℝ 2 μ) (x : E) :
    (toL2CLM hφ).adjoint g x = ∫ x', scalarKernel ℋ x x' * g x' ∂μ := by
  rw [← _root_.RKHS.eval_apply, toL2CLM_adjoint_eq_integral hφ g,
    ← (_root_.RKHS.eval ℋ x).integral_comp_comm (integrable_smul_scalarFeatureMap hφ g)]
  refine integral_congr_ae (.of_forall fun x' ↦ ?_)
  dsimp only
  simp [scalarFeatureMap_apply, mul_comm]

/-- **$L^2(\mu)$-density characterization.** The range of $i_\mu$ is dense in $L^2(\mu)$ if and
only if its integral adjoint $i_\mu^* : L^2(\mu) \to \mathscr{H}$ is injective. -/
theorem denseRange_toL2CLM_iff_injective_adjoint (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    DenseRange (toL2CLM hφ) ↔ Function.Injective (toL2CLM hφ).adjoint := by
  change Dense ((LinearMap.range (toL2CLM hφ).toLinearMap : Submodule ℝ (Lp ℝ 2 μ)) :
    Set (Lp ℝ 2 μ)) ↔ _
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    ContinuousLinearMap.orthogonal_range, LinearMap.ker_eq_bot]
  exact Iff.rfl

/-- The **kernel covariance operator** $C_\mu \coloneqq i_\mu^* i_\mu : \mathscr{H} \to \mathscr{H}$
associated with $\varphi \in L^2(\mu; \mathscr{H})$. -/
noncomputable def covarianceCLM (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) : ℋ →L[ℝ] ℋ :=
  (toL2CLM hφ).adjoint.comp (toL2CLM hφ)

/-- Definitional formula for `PaperLib.RKHS.covarianceCLM`. -/
theorem covarianceCLM_def (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    covarianceCLM hφ = (toL2CLM hφ).adjoint.comp (toL2CLM hφ) := by
  rfl

/-- Matrix-element identity
$\langle h, C_\mu f \rangle_{\mathscr{H}} = \int_E f(x)\,h(x)\,\mathrm{d}\mu(x)$. -/
theorem inner_covarianceCLM (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (h f : ℋ) :
    ⟪h, covarianceCLM hφ f⟫_ℝ = ∫ x, f x * h x ∂μ := by
  rw [covarianceCLM_def, comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae
    (((coeFn_toL2CLM hφ h).and (coeFn_toL2CLM hφ f)).mono fun x ⟨hh, hf⟩ ↦ ?_)
  dsimp only
  rw [hh, hf]
  simp [mul_comm]

/-- Bochner integral representation $C_\mu f = \int_E f(x)\,\varphi(x)\,\mathrm{d}\mu(x)$. -/
theorem covarianceCLM_apply_eq_integral (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) (f : ℋ) :
    covarianceCLM hφ f = ∫ x, f x • scalarFeatureMap ℋ x ∂μ := by
  rw [covarianceCLM_def, comp_apply, toL2CLM_adjoint_eq_integral hφ (toL2CLM hφ f)]
  refine integral_congr_ae ((coeFn_toL2CLM hφ f).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- The kernel covariance operator $C_\mu$ is self-adjoint. -/
theorem isSelfAdjoint_covarianceCLM (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    IsSelfAdjoint (covarianceCLM hφ) := by
  rw [covarianceCLM_def, ContinuousLinearMap.isSelfAdjoint_iff']
  simp

/-- The kernel covariance operator $C_\mu$ is positive
($\langle C_\mu f, f \rangle_{\mathscr{H}} \ge 0$). -/
theorem isPositive_covarianceCLM (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    (covarianceCLM hφ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_covarianceCLM hφ, fun f ↦ ?_⟩
  rw [covarianceCLM_def, comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  positivity

/-- When $\mathscr{H}$ is separable, the kernel covariance operator $C_\mu$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_covarianceCLM [TopologicalSpace.SeparableSpace ℋ]
    (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) : (covarianceCLM hφ).IsHilbertSchmidt :=
  (isHilbertSchmidt_toL2CLM hφ).comp_left (toL2CLM hφ).adjoint

/-- When $\mathscr{H}$ is separable, the kernel covariance operator $C_\mu$ is trace-class (has
finite nuclear singular-value gauge). -/
theorem nuclearENorm_covarianceCLM_lt_top [TopologicalSpace.SeparableSpace ℋ]
    (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) : (covarianceCLM hφ).nuclearENorm < ∞ :=
  (isHilbertSchmidt_toL2CLM hφ).nuclearENorm_adjoint_comp_lt_top (isHilbertSchmidt_toL2CLM hφ)

/-- When $\mathscr{H}$ is separable, the canonical operator trace of $C_\mu$ equals
$\int_E k(x, x)\,\mathrm{d}\mu(x)$. -/
theorem operatorTrace_covarianceCLM [TopologicalSpace.SeparableSpace ℋ]
    (hφ : MemLp (scalarFeatureMap ℋ) 2 μ) :
    (covarianceCLM hφ).operatorTrace = ∫ x, scalarKernel ℋ x x ∂μ := by
  have htr : (covarianceCLM hφ).operatorTrace =
      (toL2CLM hφ).hilbertSchmidtInner (toL2CLM hφ) := by
    rw [covarianceCLM_def, ContinuousLinearMap.operatorTrace_def,
      ContinuousLinearMap.hilbertSchmidtInner_def]
    simp_rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [htr, ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
    RCLike.ofReal_real_eq_id, id_eq, hilbertSchmidtNorm_toL2CLM hφ]
  have hsq : ‖hφ.toLp (scalarFeatureMap ℋ)‖ ^ 2 = ∫ x, ‖scalarFeatureMap ℋ x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hφ.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, real_inner_self_eq_norm_sq]
  rw [hsq]
  simp_rw [norm_scalarFeatureMap_sq]

end L2InclusionAndCovariance

/-! ### 4. Kernel mean embedding, maximum mean discrepancy, and characteristicness -/

section MeanEmbeddingAndMMD

variable {ℋ E : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [_root_.RKHS ℝ ℋ E ℝ] [MeasurableSpace E]

variable (ℋ) in
/-- The **kernel mean embedding** $\mu_\pi \coloneqq \int_E \varphi(x)\,\mathrm{d}\pi(x) \in
\mathscr{H}$ of a measure $\pi$ on $E$. -/
noncomputable def kernelMeanEmbedding (μ : Measure E) : ℋ :=
  ∫ x, scalarFeatureMap ℋ x ∂μ

variable (ℋ) in
/-- Definitional formula for `PaperLib.RKHS.kernelMeanEmbedding`. -/
theorem kernelMeanEmbedding_def (μ : Measure E) :
    kernelMeanEmbedding ℋ μ = ∫ x, scalarFeatureMap ℋ x ∂μ := by
  rfl

@[simp]
theorem kernelMeanEmbedding_zero : kernelMeanEmbedding ℋ (0 : Measure E) = 0 := by
  simp [kernelMeanEmbedding]

/-- On a measurable singleton space, the kernel mean embedding of a Dirac mass $\delta_x$ is the
feature vector $\varphi(x)$. -/
@[simp]
theorem kernelMeanEmbedding_dirac [MeasurableSingletonClass E] (x : E) :
    kernelMeanEmbedding ℋ (Measure.dirac x) = scalarFeatureMap ℋ x := by
  simp [kernelMeanEmbedding]

/-- If `PaperLib.RKHS.scalarFeatureMap ℋ` is Bochner $\mu$-integrable, then every function
$f \in \mathscr{H}$ is $\mu$-integrable. -/
theorem integrable_eval_of_integrable_scalarFeatureMap {μ : Measure E}
    (hφ : Integrable (scalarFeatureMap ℋ) μ) (f : ℋ) : Integrable f μ := by
  rw [← memLp_one_iff_integrable] at hφ ⊢
  exact memLp_eval_of_memLp_scalarFeatureMap hφ f

/-- **Expectation reproducing property** (right form): when $\varphi$ is Bochner $\mu$-integrable,
$\langle f, \mu_\mu \rangle_{\mathscr{H}} = \int_E f(x)\,\mathrm{d}\mu(x)$ for all
$f \in \mathscr{H}$. -/
theorem inner_kernelMeanEmbedding {μ : Measure E} (hφ : Integrable (scalarFeatureMap ℋ) μ) (f : ℋ) :
    ⟪f, kernelMeanEmbedding ℋ μ⟫_ℝ = ∫ x, f x ∂μ := by
  rw [kernelMeanEmbedding_def, ← integral_inner hφ f]
  simp_rw [inner_scalarFeatureMap_right]

/-- **Expectation reproducing property** (left form): when $\varphi$ is Bochner $\mu$-integrable,
$\langle \mu_\mu, f \rangle_{\mathscr{H}} = \int_E f(x)\,\mathrm{d}\mu(x)$ for all
$f \in \mathscr{H}$. -/
theorem inner_kernelMeanEmbedding_left {μ : Measure E} (hφ : Integrable (scalarFeatureMap ℋ) μ)
    (f : ℋ) :
    ⟪kernelMeanEmbedding ℋ μ, f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [real_inner_comm, inner_kernelMeanEmbedding hφ f]

variable (ℋ) in
/-- The **maximum mean discrepancy (MMD)**
$d_k(\mu, \nu) \coloneqq \|\mu_\mu - \mu_\nu\|_{\mathscr{H}}$ between measures $\mu, \nu$ on $E$. -/
noncomputable def kernelMmd (μ ν : Measure E) : ℝ :=
  ‖kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν‖

variable (ℋ) in
/-- Definitional formula for `PaperLib.RKHS.kernelMmd`. -/
theorem kernelMmd_def (μ ν : Measure E) :
    kernelMmd ℋ μ ν = ‖kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν‖ := by
  rfl

/-- Maximum mean discrepancy is nonnegative. -/
theorem kernelMmd_nonneg (μ ν : Measure E) : 0 ≤ kernelMmd ℋ μ ν :=
  norm_nonneg _

@[simp]
theorem kernelMmd_self (μ : Measure E) : kernelMmd ℋ μ μ = 0 := by
  simp [kernelMmd]

/-- Symmetry of maximum mean discrepancy: $d_k(\mu, \nu) = d_k(\nu, \mu)$. -/
theorem kernelMmd_comm (μ ν : Measure E) : kernelMmd ℋ μ ν = kernelMmd ℋ ν μ :=
  norm_sub_rev _ _

/-- Triangle inequality for maximum mean discrepancy:
$d_k(\mu, \rho) \le d_k(\mu, \nu) + d_k(\nu, \rho)$. -/
theorem kernelMmd_triangle (μ ν ρ : Measure E) :
    kernelMmd ℋ μ ρ ≤ kernelMmd ℋ μ ν + kernelMmd ℋ ν ρ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

omit [CompleteSpace ℋ] in
/-- The unit-ball integral discrepancy set in `PaperLib.RKHS.kernelMmd_eq_sSup` is nonempty. -/
theorem nonempty_unitBallDiscrepancy (μ ν : Measure E) :
    { r : ℝ | ∃ f : ℋ, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- When $\varphi$ is integrable under $\mu$ and $\nu$, the unit-ball integral discrepancy set is
bounded above by `PaperLib.RKHS.kernelMmd ℋ μ ν`. -/
theorem bddAbove_unitBallDiscrepancy {μ ν : Measure E}
    (hμ : Integrable (scalarFeatureMap ℋ) μ) (hν : Integrable (scalarFeatureMap ℋ) ν) :
    BddAbove { r : ℝ | ∃ f : ℋ, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| } := by
  refine ⟨kernelMmd ℋ μ ν, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [← inner_kernelMeanEmbedding hμ f, ← inner_kernelMeanEmbedding hν f,
    ← inner_sub_right, kernelMmd_def]
  calc |⟪f, kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν⟫_ℝ|
      ≤ ‖f‖ * ‖kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν‖ :=
        mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = ‖kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν‖ := one_mul _

/-- **Dual unit-ball supremum representation of MMD.** When $\varphi$ is Bochner integrable with
respect to both $\mu$ and $\nu$,
$d_k(\mu, \nu) = \sup_{\|f\|_{\mathscr{H}} \le 1}
\bigl|\int_E f\,\mathrm{d}\mu - \int_E f\,\mathrm{d}\nu\bigr|$. -/
theorem kernelMmd_eq_sSup {μ ν : Measure E} (hμ : Integrable (scalarFeatureMap ℋ) μ)
    (hν : Integrable (scalarFeatureMap ℋ) ν) :
    kernelMmd ℋ μ ν = sSup { r : ℝ | ∃ f : ℋ, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| } := by
  set S : Set ℝ := { r : ℝ | ∃ f : ℋ, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }
  have hne : S.Nonempty := nonempty_unitBallDiscrepancy μ ν
  have hbdd : BddAbove S := bddAbove_unitBallDiscrepancy hμ hν
  refine le_antisymm ?_ (csSup_le hne fun r hr ↦ ?_)
  · set w : ℋ := kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν
    change ‖w‖ ≤ sSup S
    by_cases hw : w = 0
    · rw [hw, norm_zero]
      exact le_csSup hbdd ⟨0, by simp, by simp⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine le_csSup hbdd ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne']
      · rw [← inner_kernelMeanEmbedding hμ, ← inner_kernelMeanEmbedding hν, ← inner_sub_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hw_pos.ne', one_mul, abs_of_pos hw_pos]
  · rcases hr with ⟨f, hf, rfl⟩
    rw [← inner_kernelMeanEmbedding hμ f, ← inner_kernelMeanEmbedding hν f,
      ← inner_sub_right, kernelMmd_def]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (one_mul _))

variable (ℋ) in
/-- A real scalar RKHS $\mathscr{H}$ over $(E, \Sigma_E)$ is **characteristic** if its kernel mean
embedding map $\pi \mapsto \mu_\pi$ is injective on the space of probability measures $\pi$ on $E$
for which $\varphi$ is Bochner $\pi$-integrable. -/
def IsCharacteristic : Prop :=
  ∀ ⦃μ ν : Measure E⦄, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (scalarFeatureMap ℋ) μ → Integrable (scalarFeatureMap ℋ) ν →
    kernelMeanEmbedding ℋ μ = kernelMeanEmbedding ℋ ν → μ = ν

variable (ℋ) in
/-- Definitional formula for `PaperLib.RKHS.IsCharacteristic`. -/
theorem isCharacteristic_def :
    IsCharacteristic ℋ =
      (∀ ⦃μ ν : Measure E⦄, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (scalarFeatureMap ℋ) μ → Integrable (scalarFeatureMap ℋ) ν →
        kernelMeanEmbedding ℋ μ = kernelMeanEmbedding ℋ ν → μ = ν) := by
  rfl

@[grind =]
theorem isCharacteristic_iff :
    IsCharacteristic ℋ ↔
      ∀ ⦃μ ν : Measure E⦄, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        Integrable (scalarFeatureMap ℋ) μ → Integrable (scalarFeatureMap ℋ) ν →
        kernelMeanEmbedding ℋ μ = kernelMeanEmbedding ℋ ν → μ = ν := by
  rfl

/-- For a characteristic RKHS $\mathscr{H}$, the maximum mean discrepancy between two probability
measures $\mu$ and $\nu$ for which $\varphi$ is Bochner integrable vanishes if and only if
$\mu = \nu$. -/
theorem IsCharacteristic.kernelMmd_eq_zero_iff (h : IsCharacteristic ℋ) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (scalarFeatureMap ℋ) μ) (hν : Integrable (scalarFeatureMap ℋ) ν) :
    kernelMmd ℋ μ ν = 0 ↔ μ = ν := by
  rw [kernelMmd_def, norm_sub_eq_zero_iff]
  exact ⟨fun heq ↦ h ‹_› ‹_› hμ hν heq, fun hμν ↦ hμν ▸ rfl⟩

end MeanEmbeddingAndMMD

/-! ### 5. Two-point (`Bool`) characteristic and non-characteristic RKHS benchmarks -/

section BoolBenchmarks

/-- The real scalar RKHS on `Bool` generated by the constant positive semidefinite kernel
$k_{\mathrm{const}}(x, y) = 1$. -/
noncomputable abbrev BoolConstRKHS : Type :=
  _root_.RKHS.OfKernel (_root_.RKHS.outerKernel ℝ (fun _ : Bool ↦ (1 : ℝ)))

private lemma scalarKernel_boolConstRKHS (x y : Bool) :
    scalarKernel BoolConstRKHS x y = 1 := by
  simp [_root_.RKHS.scalarKernel_def]

/-- **Negative benchmark on `Bool`:** the constant-kernel RKHS `PaperLib.RKHS.BoolConstRKHS` is
*not* characteristic because $\mu_{\delta_{\mathrm{true}}} = \mu_{\delta_{\mathrm{false}}}$ while
$\delta_{\mathrm{true}} \neq \delta_{\mathrm{false}}$. -/
theorem not_isCharacteristic_boolConstRKHS : ¬ IsCharacteristic BoolConstRKHS := by
  intro hchar
  have hfeat : scalarFeatureMap BoolConstRKHS true = scalarFeatureMap BoolConstRKHS false := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_scalarFeatureMap_sub_sq,
      scalarKernel_boolConstRKHS, scalarKernel_boolConstRKHS, scalarKernel_boolConstRKHS]
    ring
  have hme :
      kernelMeanEmbedding BoolConstRKHS (Measure.dirac true) =
        kernelMeanEmbedding BoolConstRKHS (Measure.dirac false) := by
    rw [kernelMeanEmbedding_dirac, kernelMeanEmbedding_dirac, hfeat]
  have heq := hchar inferInstance inferInstance Integrable.of_finite Integrable.of_finite hme
  have hval := congrArg (fun m : Measure Bool ↦ m {true}) heq
  simp at hval

/-- Operator-valued Kronecker identity kernel on `Bool` with entries `Id` on the diagonal and `0`
off the diagonal. -/
noncomputable def boolIdKernel : Matrix Bool Bool (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ if x = y then ContinuousLinearMap.id ℝ ℝ else 0

/-- Definitional formula for `PaperLib.RKHS.boolIdKernel`. -/
theorem boolIdKernel_def (x y : Bool) :
    boolIdKernel x y = if x = y then ContinuousLinearMap.id ℝ ℝ else 0 := by
  rfl

/-- `PaperLib.RKHS.boolIdKernel` is positive semidefinite. -/
theorem posSemidef_boolIdKernel : boolIdKernel.PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, star_eq_adjoint]
    by_cases hxy : x = y
    · subst hxy
      simp [boolIdKernel_def, ContinuousLinearMap.adjoint_id]
    · have hyx : y ≠ x := Ne.symm hxy
      simp [boolIdKernel_def, hxy, hyx]
  · change 0 ≤ vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪boolIdKernel x' x w, w'⟫_ℝ
    refine Finsupp.sum_nonneg fun x _ ↦ Finsupp.sum_nonneg fun y _ ↦ ?_
    by_cases hxy : y = x
    · subst hxy
      simp only [boolIdKernel_def, ↓reduceIte, ContinuousLinearMap.id_apply, RCLike.inner_apply,
        conj_trivial]
      exact mul_self_nonneg _
    · simp [boolIdKernel_def, hxy]

/-- The real scalar RKHS on `Bool` generated by the Kronecker identity kernel
$k_{\mathrm{id}}(x, y) = \delta_{xy}$. -/
@[expose] noncomputable def BoolIdRKHS : Type :=
  @_root_.RKHS.OfKernel ℝ _ Bool ℝ _ _ _ boolIdKernel ⟨posSemidef_boolIdKernel⟩

noncomputable instance instNormedAddCommGroupBoolIdRKHS : NormedAddCommGroup BoolIdRKHS := by
  let _ : Fact boolIdKernel.PosSemidef := ⟨posSemidef_boolIdKernel⟩
  exact inferInstanceAs (NormedAddCommGroup (_root_.RKHS.OfKernel boolIdKernel))

noncomputable instance instInnerProductSpaceBoolIdRKHS : InnerProductSpace ℝ BoolIdRKHS := by
  let _ : Fact boolIdKernel.PosSemidef := ⟨posSemidef_boolIdKernel⟩
  exact inferInstanceAs (InnerProductSpace ℝ (_root_.RKHS.OfKernel boolIdKernel))

noncomputable instance instCompleteSpaceBoolIdRKHS : CompleteSpace BoolIdRKHS := by
  let _ : Fact boolIdKernel.PosSemidef := ⟨posSemidef_boolIdKernel⟩
  exact inferInstanceAs (CompleteSpace (_root_.RKHS.OfKernel boolIdKernel))

noncomputable instance instRKHSBoolIdRKHS : _root_.RKHS ℝ BoolIdRKHS Bool ℝ := by
  let _ : Fact boolIdKernel.PosSemidef := ⟨posSemidef_boolIdKernel⟩
  exact inferInstanceAs (_root_.RKHS ℝ (_root_.RKHS.OfKernel boolIdKernel) Bool ℝ)

/-- **Positive benchmark on `Bool`:** the Kronecker identity-kernel RKHS `PaperLib.RKHS.BoolIdRKHS`
*is* characteristic on `Bool`. -/
theorem isCharacteristic_boolIdRKHS : IsCharacteristic BoolIdRKHS := by
  intro μ ν _ _ hint_μ hint_ν hme
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  have h1 := inner_kernelMeanEmbedding hint_μ (scalarFeatureMap BoolIdRKHS b)
  have h2 := inner_kernelMeanEmbedding hint_ν (scalarFeatureMap BoolIdRKHS b)
  rw [hme, h2] at h1
  have hfn (x : Bool) : scalarFeatureMap BoolIdRKHS b x = if x = b then (1 : ℝ) else 0 := by
    let _ : Fact boolIdKernel.PosSemidef := ⟨posSemidef_boolIdKernel⟩
    rw [scalarFeatureMap_apply]
    have hk : scalarKernel BoolIdRKHS x b = boolIdKernel x b 1 := scalarKernel_ofKernel x b
    rw [hk, boolIdKernel_def]
    split_ifs <;> rfl
  simp_rw [hfn] at h1
  rw [integral_fintype (Integrable.of_finite (f := fun x : Bool ↦ if x = b then (1 : ℝ) else 0)),
    integral_fintype (Integrable.of_finite (f := fun x : Bool ↦ if x = b then (1 : ℝ) else 0))]
    at h1
  have hreal : μ.real {b} = ν.real {b} := by
    cases b <;> simpa using h1.symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {b}) (measure_ne_top ν {b})).mp hreal

end BoolBenchmarks

end PaperLib.RKHS
