module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Statistics.Asymptotic.VStatistic.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Non-Degenerate $V$-Statistic CLT, Feature Covariance Operator, and RKHS Separability

This module establishes:

1. **Non-degenerate $\sqrt{n}$-CLT** (`tendstoInDistribution_empiricalVStat`): for a symmetric
   kernel $h \in L^2(\mu \otimes \mu)$ with integrable diagonal,
   $\sqrt{n}(V_n(h; x) - \mathbb{E}[h]) \xrightarrow{d} \mathcal{N}(0, 4\,\mathrm{Var}(g_1))$.
2. **RKHS separability** (`RKHS.separableSpace_of_continuous_kernel`,
   `RKHS.separableSpace_of_continuous_scalar_kernel`): an RKHS over a separable topological domain
   with continuous kernel is separable.
3. **Trace-class feature covariance operator and spectral matching**: `covOp μ Φ` on a Hilbert
   space $H$, symmetry/positivity/trace-class/compactness, nonzero eigenvalue correspondence with
   `hilbertSchmidtIntegralCLM` on $L^2(\mu)$, `ℕ`-indexed spectral enumeration
   (`covEigenvalues`, `covEigenvector`) on separable $H$, Parseval expansion, and the trace
   identity $\sum_j \lambda_j = \int \|\Phi\|^2\,d\mu$.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_empiricalVStat`.
- `RKHS.separableSpace_of_continuous_kernel`, `RKHS.separableSpace_of_continuous_scalar_kernel`.
- `ProbabilityTheory.covOp`, `ProbabilityTheory.covOp_apply`,
  `ProbabilityTheory.inner_covOp`, `ProbabilityTheory.isPositive_covOp`,
  `ProbabilityTheory.nuclearENorm_covOp_le`, `ProbabilityTheory.covOp_mem_traceClass`,
  `ProbabilityTheory.isCompactOperator_covOp`.
- `ProbabilityTheory.hasEigenvector_hilbertSchmidtIntegralCLM_of_covOp`,
  `ProbabilityTheory.hasEigenvector_covOp_of_hilbertSchmidtIntegralCLM`.
- `ProbabilityTheory.covEigenvalues`, `ProbabilityTheory.covEigenvector`,
  `ProbabilityTheory.covEigenvalues_nonneg`, `ProbabilityTheory.covOp_covEigenvector`,
  `ProbabilityTheory.hasEigenvalue_hilbertSchmidtIntegralCLM_covEigenvalues`,
  `ProbabilityTheory.summable_and_tsum_covEigenvalues`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory
/-! ### 4. Non-Degenerate $V$-Statistic Central Limit Theorem -/

section NondegenerateCLT

/-- **Non-degenerate $V$-statistic central limit theorem**: for a symmetric kernel $h$ with
$h \in L^2(\mu \otimes \mu)$ and $x \mapsto h(x, x) \in L^1(\mu)$,
$\sqrt{n}(V_n(h; x) - \mathbb{E}[h]) \xrightarrow{d} \mathcal{N}(0, 4\,\mathrm{Var}(g_1))$. -/
theorem tendstoInDistribution_empiricalVStat {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_sym : ∀ x y, h x y = h y x) (hh2 : MemLp (fun p : α × α ↦ h p.1 p.2) 2 (μ.prod μ))
    (hh_diag : Integrable (fun x ↦ h x x) μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦
        √(n : ℝ) * (empiricalVStat h x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk
        (4 * Var[uStatProj1 μ (fun y : Fin 2 → α ↦ h (y 0) (y 1)); μ])
        (mul_nonneg (by norm_num) (variance_nonneg _ _)))) := by
  let k : (Fin 2 → α) → ℝ := fun y ↦ h (y 0) (y 1)
  let hmp := measurePreserving_finTwoArrow μ
  have hh2' : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin 2 ↦ μ).map
      MeasurableEquiv.finTwoArrow) := hmp.map_eq.symm ▸ hh2
  have hk2 : MemLp k 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (memLp_map_measure_iff hh2'.aestronglyMeasurable hmp.measurable.aemeasurable).mp hh2'
  have hθ : uStatMean μ k = ∫ p, h p.1 p.2 ∂(μ.prod μ) :=
    hmp.integral_comp' (g := Function.uncurry h)
  have hU_clt := tendstoInDistribution_orderedUStatistic μ (isSymmetricKernel_finTwo hh_sym) hk2
  rw [hθ] at hU_clt
  have h4 : (((1 : ℕ) + 1 : ℝ) ^ 2) = 4 := by norm_num
  have hU_clt' :
      TendstoInDistribution
        (fun (n : ℕ) (x : Fin n → α) ↦
          √(n : ℝ) * (orderedUStatistic k x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (gaussianReal 0 (NNReal.mk (4 * Var[uStatProj1 μ k; μ])
          (mul_nonneg (by norm_num) (variance_nonneg _ _)))) := by
    simpa only [h4] using hU_clt
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hU_clt' (fun n ↦
    ((aemeasurable_empiricalVStat_pi hh2.aestronglyMeasurable.aemeasurable
      hh_diag.aemeasurable).sub_const _).const_mul _) fun ε hε ↦ ?_
  have hk_abs_int : Integrable (fun y ↦ |k y|) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (hk2.integrable one_le_two).abs
  let C : ℝ := ∫ y, |k y| ∂(Measure.pi fun _ : Fin 2 ↦ μ) + ∫ a, |h a a| ∂μ
  have hrate : Tendsto (fun n : ℕ ↦ ((√(n : ℝ))⁻¹ * C) / ε) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C).div_const ε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrate
  filter_upwards [eventually_ge_atTop 2] with n hn2
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiff_pt (x : Fin n → α) :
      dist (√(n : ℝ) * (empiricalVStat h x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))
          (√(n : ℝ) * (orderedUStatistic k x - ∫ p, h p.1 p.2 ∂(μ.prod μ))) ≤
        (√(n : ℝ))⁻¹ * (|orderedUStatistic k x| + (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i) (x i)|) := by
    rw [Real.dist_eq, empiricalVStat_eq_orderedUStatistic_add_diag h x]
    have heq : √(n : ℝ) * ((((n : ℝ) - 1) / (n : ℝ) * orderedUStatistic k x +
          ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, h (x i) (x i)) - ∫ p, h p.1 p.2 ∂(μ.prod μ)) -
        √(n : ℝ) * (orderedUStatistic k x - ∫ p, h p.1 p.2 ∂(μ.prod μ)) =
        (√(n : ℝ))⁻¹ * (-orderedUStatistic k x + (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) (x i)) := by
      have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']; exact Real.sq_sqrt hn_pos.le
      calc _ = √(n : ℝ) * (-(n : ℝ)⁻¹ * orderedUStatistic k x +
            ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, h (x i) (x i)) := by
            field_simp [hn_pos.ne']; ring
        _ = (√(n : ℝ) * (n : ℝ)⁻¹) * (-orderedUStatistic k x +
            (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) (x i)) := by ring
        _ = _ := by rw [hsq]
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (by rw [abs_neg]) ?_))
      (inv_nonneg.mpr hsqrt_pos.le)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
  have hint_U : Integrable (fun x : Fin n → α ↦ |orderedUStatistic k x|) Pn := by
    have hcomp (e : Fin 2 ↪ Fin n) : Integrable (fun x : Fin n → α ↦ k (x ∘ e)) Pn := by
      have hmp_e := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e
      exact (hmp_e.map_eq.symm ▸ (hk2.integrable one_le_two)).comp_measurable hmp_e.measurable
    have heq_f : (fun x : Fin n → α ↦ |orderedUStatistic k x|) = fun x ↦
        |(Fintype.card (Fin 2 ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin 2 ↪ Fin n, k (x ∘ e)| := by
      ext x; rw [orderedUStatistic_def, smul_eq_mul]
    rw [heq_f]
    exact ((integrable_finsetSum Finset.univ fun e _ ↦ hcomp e).const_mul _).abs
  have hint_D : Integrable (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i) (x i)|) Pn :=
    (integrable_finsetSum Finset.univ fun i _ ↦ by
      have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      exact (hmp_i.map_eq.symm ▸ hh_diag.abs).comp_measurable hmp_i.measurable).const_mul _
  have hint_rhs : Integrable (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ *
      (|orderedUStatistic k x| + (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i) (x i)|)) Pn :=
    (hint_U.add hint_D).const_mul _
  have h_le_int :
      ∫ x, |orderedUStatistic k x| ∂Pn ≤ ∫ y, |k y| ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
    have hcard : 0 < (Fintype.card (Fin 2 ↪ Fin n) : ℝ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn2)
    have hpt (x : Fin n → α) : |orderedUStatistic k x| ≤
        (Fintype.card (Fin 2 ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin 2 ↪ Fin n, |k (x ∘ e)| := by
      rw [orderedUStatistic_def, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hcard.le)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
    have hcomp_abs (e : Fin 2 ↪ Fin n) :
        Integrable (fun x : Fin n → α ↦ |k (x ∘ e)|) Pn := by
      have hmp_e := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e
      exact (hmp_e.map_eq.symm ▸ hk_abs_int).comp_measurable hmp_e.measurable
    refine (integral_mono hint_U ((integrable_finsetSum Finset.univ fun e _ ↦ hcomp_abs e).const_mul
      _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hcomp_abs e]
    have h_eq (e : Fin 2 ↪ Fin n) :
        ∫ x : Fin n → α, |k (x ∘ e)| ∂Pn = ∫ y, |k y| ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
      have hmp_e := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e
      have h_aem := hmp_e.map_eq.symm ▸ hk_abs_int.aestronglyMeasurable
      change ∫ x : Fin n → α, (fun y ↦ |k y|) (fun i ↦ x (e i)) ∂Pn = _
      rw [← integral_map hmp_e.measurable.aemeasurable h_aem, hmp_e.map_eq]
    simp_rw [h_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard.ne']
  have hD_int_eq :
      ∫ x : Fin n → α, (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i) (x i)| ∂Pn = ∫ a, |h a a| ∂μ := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ by
      have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      exact (hmp_i.map_eq.symm ▸ hh_diag.abs).comp_measurable hmp_i.measurable]
    have h_eq (i : Fin n) : ∫ x : Fin n → α, |h (x i) (x i)| ∂Pn = ∫ a, |h a a| ∂μ := by
      have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have h_aem := hmp_i.map_eq.symm ▸ hh_diag.abs.aestronglyMeasurable
      rw [← integral_map hmp_i.measurable.aemeasurable h_aem, hmp_i.map_eq]
    simp_rw [h_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmarkov :
      Pn.real {x | ε ≤ dist (√(n : ℝ) * (empiricalVStat h x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))
          (√(n : ℝ) * (orderedUStatistic k x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))} ≤
        (∫ x, (√(n : ℝ))⁻¹ *
          (|orderedUStatistic k x| + (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i) (x i)|) ∂Pn) / ε := by
    have hsub :
        {x : Fin n → α | ε ≤ dist (√(n : ℝ) * (empiricalVStat h x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))
            (√(n : ℝ) * (orderedUStatistic k x - ∫ p, h p.1 p.2 ∂(μ.prod μ)))} ⊆
          {x : Fin n → α | ε ≤ (√(n : ℝ))⁻¹ *
            (|orderedUStatistic k x| + (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i) (x i)|)} :=
      fun x hx ↦ hx.trans (hdiff_pt x)
    refine (measureReal_mono hsub).trans ?_
    rw [le_div_iff₀ hε, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ by positivity) hint_rhs ε
  refine hmarkov.trans (div_le_div_of_nonneg_right ?_ hε.le)
  rw [integral_const_mul, integral_add hint_U hint_D, hD_int_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add h_le_int le_rfl) (inv_nonneg.mpr hsqrt_pos.le)

end NondegenerateCLT

/-! ### 5. Degenerate Hilbert-Kernel CLT, Covariance Operator, and RKHS Separability -/

end ProbabilityTheory

namespace RKHS

private lemma separableSpace_rclike (𝕜 : Type*) [RCLike 𝕜] : TopologicalSpace.SeparableSpace 𝕜 := by
  have hsurj : Set.range (fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ ⟨(RCLike.re z, RCLike.im z), by simp [RCLike.re_add_im]⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I) :=
    (RCLike.continuous_ofReal.comp continuous_fst).add
      ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact TopologicalSpace.isSeparable_univ_iff.mp (hsurj ▸ TopologicalSpace.isSeparable_range hcont)

/-- Separability of a reproducing kernel Hilbert space `H` over a separable topological domain `X`
and separable Hilbert value space `V` whenever the kernel `(x, y) ↦ kernel H x y` is continuous. -/
theorem separableSpace_of_continuous_kernel {𝕜 X V H : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X V]
    (hk : Continuous (Function.uncurry (RKHS.kernel H))) :
    TopologicalSpace.SeparableSpace H := by
  have hker : Continuous (RKHS.kerFun H) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hk
  have hmap : Continuous (fun p : X × V ↦ RKHS.kerFun H p.1 p.2) :=
    (hker.comp continuous_fst).clm_apply continuous_snd
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rclike 𝕜
  have hrange : {RKHS.kerFun H x v | (x : X) (v : V)} =
      Set.range (fun p : X × V ↦ RKHS.kerFun H p.1 p.2) := by
    ext y; simp [Prod.exists]
  have hspan : TopologicalSpace.IsSeparable
      ((Submodule.span 𝕜 {RKHS.kerFun H x v | (x : X) (v : V)} : Submodule 𝕜 H) : Set H) := by
    rw [hrange]; exact (TopologicalSpace.isSeparable_range hmap).span
  have hsep_univ : TopologicalSpace.IsSeparable (Set.univ : Set H) := by
    have hcl := hspan.closure
    have htop := (Submodule.topologicalClosure_coe
      (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : X) (v : V)})).symm
    rw [RKHS.kerFun_dense H, Submodule.top_coe] at htop
    rwa [htop] at hcl
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep_univ

/-- Scalar-valued specialization of `RKHS.separableSpace_of_continuous_kernel` with `V = 𝕜`. -/
theorem separableSpace_of_continuous_scalar_kernel {𝕜 X H : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    (hk : Continuous (Function.uncurry (RKHS.kernel H))) :
    TopologicalSpace.SeparableSpace H := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rclike 𝕜
  exact separableSpace_of_continuous_kernel hk

end RKHS

namespace ProbabilityTheory

section DegenerateCLT

section CovOperator

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma integrable_inner_smul_self {μ : Measure α} {Φ : α → H}
    (hΦ : MemLp Φ 2 μ) (u : H) : Integrable (fun x ↦ ⟪Φ x, u⟫_ℝ • Φ x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪Φ x, u⟫_ℝ • Φ x) μ :=
    ((continuous_id.inner continuous_const).smul continuous_id).comp_aestronglyMeasurable
      hΦ.aestronglyMeasurable
  refine ((hΦ.integrable_norm_pow two_ne_zero).const_mul ‖u‖).mono hmeas (.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  calc |⟪Φ x, u⟫_ℝ| * ‖Φ x‖ ≤ (‖Φ x‖ * ‖u‖) * ‖Φ x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (Φ x) u) (norm_nonneg _)
    _ = ‖u‖ * ‖Φ x‖ ^ 2 := by ring

/-- Uncentered feature covariance operator `covOp μ Φ : H →L[ℝ] H` sending
`u ↦ ∫ x, ⟪Φ x, u⟫_ℝ • Φ x ∂μ` when `MemLp Φ 2 μ` and `0` otherwise. -/
noncomputable def covOp (μ : Measure α) (Φ : α → H) : H →L[ℝ] H := by
  classical
  exact if hΦ : MemLp Φ 2 μ then
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∫ x, ⟪Φ x, u⟫_ℝ • Φ x ∂μ
        map_add' := fun u v ↦ by
          simp_rw [inner_add_right, add_smul]
          exact integral_add (integrable_inner_smul_self hΦ u)
            (integrable_inner_smul_self hΦ v)
        map_smul' := fun c u ↦ by
          simp only [RingHom.id_apply]
          rw [← integral_smul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [inner_smul_right, smul_smul, mul_comm c] }
      (∫ x, ‖Φ x‖ ^ 2 ∂μ)
      (fun u ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae (integrable_inner_smul_self hΦ u).norm
          ((hΦ.integrable_norm_pow two_ne_zero).const_mul ‖u‖)
          (.of_forall fun x ↦ ?_)).trans_eq ?_
        · dsimp only; rw [norm_smul, Real.norm_eq_abs]
          calc |⟪Φ x, u⟫_ℝ| * ‖Φ x‖ ≤ (‖Φ x‖ * ‖u‖) * ‖Φ x‖ :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (Φ x) u) (norm_nonneg _)
            _ = ‖u‖ * ‖Φ x‖ ^ 2 := by ring
        · rw [integral_const_mul, mul_comm])
  else 0

omit [CompleteSpace H] in
/-- Evaluation of `covOp μ Φ u` when `MemLp Φ 2 μ`. -/
theorem covOp_apply {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ) (u : H) :
    covOp μ Φ u = ∫ x, ⟪Φ x, u⟫_ℝ • Φ x ∂μ := by
  rw [covOp]; rw [dite_eq_left hΦ]; rfl

omit [CompleteSpace H] in
/-- Totalization identity: `covOp μ Φ = 0` when `¬ MemLp Φ 2 μ`. -/
@[simp]
theorem covOp_of_not_memLp {μ : Measure α} {Φ : α → H} (hΦ : ¬ MemLp Φ 2 μ) :
    covOp μ Φ = 0 := by
  rw [covOp]; exact dite_eq_right hΦ

/-- Inner-product pairing of `covOp μ Φ` when `MemLp Φ 2 μ`:
`⟪covOp μ Φ u, v⟫_ℝ = ∫ x, ⟪Φ x, u⟫_ℝ * ⟪Φ x, v⟫_ℝ ∂μ`. -/
theorem inner_covOp {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ) (u v : H) :
    ⟪covOp μ Φ u, v⟫_ℝ = ∫ x, ⟪Φ x, u⟫_ℝ * ⟪Φ x, v⟫_ℝ ∂μ := by
  rw [covOp_apply hΦ, real_inner_comm]
  change (innerSL ℝ v) (∫ x, ⟪Φ x, u⟫_ℝ • Φ x ∂μ) = _
  rw [← (innerSL ℝ v).integral_comp_comm (integrable_inner_smul_self hΦ u)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [real_inner_comm v]

/-- `covOp μ Φ` is symmetric unconditionally. -/
theorem isSymmetric_covOp (μ : Measure α) (Φ : α → H) :
    LinearMap.IsSymmetric (covOp μ Φ : H →ₗ[ℝ] H) := by
  by_cases hΦ : MemLp Φ 2 μ
  · intro u v
    change ⟪covOp μ Φ u, v⟫_ℝ = ⟪u, covOp μ Φ v⟫_ℝ
    rw [inner_covOp hΦ u v, real_inner_comm _ u, inner_covOp hΦ v u]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · rw [covOp_of_not_memLp hΦ]; exact LinearMap.IsSymmetric.zero

/-- `covOp μ Φ` is self-adjoint unconditionally. -/
theorem isSelfAdjoint_covOp (μ : Measure α) (Φ : α → H) : IsSelfAdjoint (covOp μ Φ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_covOp μ Φ)

/-- `covOp μ Φ` is positive unconditionally. -/
theorem isPositive_covOp (μ : Measure α) (Φ : α → H) : (covOp μ Φ).IsPositive := by
  refine ⟨isSymmetric_covOp μ Φ, fun u ↦ ?_⟩
  by_cases hΦ : MemLp Φ 2 μ
  · change 0 ≤ ⟪covOp μ Φ u, u⟫_ℝ
    rw [inner_covOp hΦ]
    exact integral_nonneg fun x ↦ mul_self_nonneg _
  · change 0 ≤ ⟪covOp μ Φ u, u⟫_ℝ
    rw [covOp_of_not_memLp hΦ]; simp

/-- Trace-norm bound on `covOp μ Φ`:
`(covOp μ Φ).nuclearENorm ≤ ENNReal.ofReal (∫ x, ‖Φ x‖ ^ 2 ∂μ)`. -/
theorem nuclearENorm_covOp_le {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ) :
    (covOp μ Φ).nuclearENorm ≤ ENNReal.ofReal (∫ x, ‖Φ x‖ ^ 2 ∂μ) := by
  rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]
  refine iSup_le fun k ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (((isPositive_covOp μ Φ).kyFanGauge_le_iff).2 fun m _ v hv ↦ ?_)
  have heq (i : Fin m) : RCLike.re ⟪v i, covOp μ Φ (v i)⟫_ℝ = ∫ x, ‖⟪v i, Φ x⟫_ℝ‖ ^ 2 ∂μ := by
    rw [RCLike.re_to_real, real_inner_comm, inner_covOp hΦ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs, real_inner_comm (v i), sq]
  have hint (i : Fin m) : Integrable (fun x ↦ ‖⟪v i, Φ x⟫_ℝ‖ ^ 2) μ := by
    simpa [Function.comp_def] using
      ((innerSL ℝ (v i)).comp_memLp' hΦ).integrable_norm_pow two_ne_zero
  simp_rw [heq, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
    (hΦ.integrable_norm_pow two_ne_zero) fun x ↦ hv.sum_inner_products_le (Φ x)

/-- `covOp μ Φ` has finite nuclear gauge unconditionally. -/
theorem nuclearENorm_covOp_lt_top (μ : Measure α) (Φ : α → H) :
    (covOp μ Φ).nuclearENorm < ⊤ := by
  by_cases hΦ : MemLp Φ 2 μ
  · exact (nuclearENorm_covOp_le hΦ).trans_lt ENNReal.ofReal_lt_top
  · rw [covOp_of_not_memLp hΦ, ContinuousLinearMap.nuclearENorm_zero]; exact ENNReal.zero_lt_top

/-- `covOp μ Φ` belongs to the trace-class ideal unconditionally. -/
theorem covOp_mem_traceClass (μ : Measure α) (Φ : α → H) :
    covOp μ Φ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact nuclearENorm_covOp_lt_top μ Φ

/-- `covOp μ Φ` is a compact operator unconditionally. -/
theorem isCompactOperator_covOp (μ : Measure α) (Φ : α → H) :
    IsCompactOperator (covOp μ Φ) :=
  ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top (nuclearENorm_covOp_lt_top μ Φ).ne

end CovOperator

section EigenvalueMatching

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def featureAnalysisCLM (μ : Measure α) {Φ : α → H} (hΦ : MemLp Φ 2 μ) :
    H →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((innerSL ℝ u).comp_memLp' hΦ).toLp _
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [((innerSL ℝ (u + v)).comp_memLp' hΦ).coeFn_toLp,
          ((innerSL ℝ u).comp_memLp' hΦ).coeFn_toLp,
          ((innerSL ℝ v).comp_memLp' hΦ).coeFn_toLp,
          Lp.coeFn_add (((innerSL ℝ u).comp_memLp' hΦ).toLp _)
            (((innerSL ℝ v).comp_memLp' hΦ).toLp _)] with x huv hu hv hadd
        simp only [Pi.add_apply, Function.comp_apply, innerSL_apply_apply] at huv hu hv hadd
        rw [huv, hadd, hu, hv, inner_add_left])
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [((innerSL ℝ (c • u)).comp_memLp' hΦ).coeFn_toLp,
          ((innerSL ℝ u).comp_memLp' hΦ).coeFn_toLp,
          Lp.coeFn_smul c (((innerSL ℝ u).comp_memLp' hΦ).toLp _)] with x hcu hu hsmul
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
          innerSL_apply_apply] at hcu hu hsmul ⊢
        rw [hcu, hsmul, hu, inner_smul_left, RCLike.conj_to_real]) }
    √(∫ x, ‖Φ x‖ ^ 2 ∂μ)
    (fun u ↦ by
      have hsq : ‖((innerSL ℝ u).comp_memLp' hΦ).toLp _‖ ^ 2 ≤
          (√(∫ x, ‖Φ x‖ ^ 2 ∂μ) * ‖u‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hint_eq : ∫ x, ⟪(((innerSL ℝ u).comp_memLp' hΦ).toLp _ : Lp ℝ 2 μ) x,
              (((innerSL ℝ u).comp_memLp' hΦ).toLp _ : Lp ℝ 2 μ) x⟫_ℝ ∂μ =
            ∫ x, ⟪u, Φ x⟫_ℝ ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [((innerSL ℝ u).comp_memLp' hΦ).coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hx]; simp [sq]
        rw [hint_eq, mul_comm _ (‖u‖ ^ 2), ← integral_const_mul]
        refine integral_mono
          (by simpa [Function.comp_def] using
            ((innerSL ℝ u).comp_memLp' hΦ).integrable_norm_pow two_ne_zero)
          ((hΦ.integrable_norm_pow two_ne_zero).const_mul (‖u‖ ^ 2)) fun x ↦ ?_
        have hle : |⟪u, Φ x⟫_ℝ| ≤ ‖u‖ * ‖Φ x‖ := abs_real_inner_le_norm u (Φ x)
        calc ⟪u, Φ x⟫_ℝ ^ 2 = |⟪u, Φ x⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖u‖ * ‖Φ x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = ‖u‖ ^ 2 * ‖Φ x‖ ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq)

omit [CompleteSpace H] in
private lemma coeFn_featureAnalysisCLM {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ) (u : H) :
    (featureAnalysisCLM μ hΦ u : α → ℝ) =ᵐ[μ] fun x ↦ ⟪Φ x, u⟫_ℝ := by
  filter_upwards [((innerSL ℝ u).comp_memLp' hΦ).coeFn_toLp] with x hx
  simp only [Function.comp_apply, innerSL_apply_apply] at hx
  exact hx.trans (real_inner_comm (Φ x) u)

omit [CompleteSpace H] in
private lemma integrable_lp_smul {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ)
    (f : Lp ℝ 2 μ) : Integrable (fun x ↦ (f : α → ℝ) x • Φ x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (f : α → ℝ) x • Φ x) μ :=
    (Lp.aestronglyMeasurable f).smul hΦ.aestronglyMeasurable
  have hbd : Integrable (fun x ↦ (‖(f : α → ℝ) x‖ ^ 2 + ‖Φ x‖ ^ 2) / 2) μ :=
    (((Lp.memLp f).integrable_norm_pow two_ne_zero).add
      (hΦ.integrable_norm_pow two_ne_zero)).div_const 2
  refine hbd.mono hmeas (.of_forall fun x ↦ ?_)
  rw [norm_smul,
    Real.norm_of_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) two_pos.le)]
  nlinarith [sq_nonneg (‖(f : α → ℝ) x‖ - ‖Φ x‖)]

omit [CompleteSpace H] in
private lemma norm_integral_lp_smul_le {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ)
    (f : Lp ℝ 2 μ) : ‖∫ x, (f : α → ℝ) x • Φ x ∂μ‖ ≤ √(∫ x, ‖Φ x‖ ^ 2 ∂μ) * ‖f‖ := by
  let af : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖(f : α → ℝ) x‖)
  let g : Lp ℝ 2 μ := hΦ.norm.toLp (fun x ↦ ‖Φ x‖)
  have haf : ‖af‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]; exact (Lp.memLp f).aestronglyMeasurable
  have hg_sq : ‖g‖ ^ 2 = ∫ x, ‖Φ x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ.norm.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, g]; rw [hx, sq]
  have hg : ‖g‖ = √(∫ x, ‖Φ x‖ ^ 2 ∂μ) := by rw [← hg_sq, Real.sqrt_sq (norm_nonneg g)]
  have hinner : ⟪af, g⟫_ℝ = ∫ x, ‖(f : α → ℝ) x‖ * ‖Φ x‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, hΦ.norm.coeFn_toLp] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, af, g]; rw [h1, h2, mul_comm]
  calc ‖∫ x, (f : α → ℝ) x • Φ x ∂μ‖
      ≤ ∫ x, ‖(f : α → ℝ) x • Φ x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖(f : α → ℝ) x‖ * ‖Φ x‖ ∂μ := by simp_rw [norm_smul]
    _ = ⟪af, g⟫_ℝ := hinner.symm
    _ ≤ ‖af‖ * ‖g‖ := real_inner_le_norm af g
    _ = √(∫ x, ‖Φ x‖ ^ 2 ∂μ) * ‖f‖ := by rw [haf, hg, mul_comm]

private noncomputable def featureSynthesisCLM (μ : Measure α) {Φ : α → H} (hΦ : MemLp Φ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, (f : α → ℝ) x • Φ x ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have hcongr : (fun x ↦ ((f₁ + f₂ : Lp ℝ 2 μ) : α → ℝ) x • Φ x) =ᵐ[μ]
            fun x ↦ ((f₁ : α → ℝ) x • Φ x) + ((f₂ : α → ℝ) x • Φ x) :=
          (Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by
            simp only [Pi.add_apply] at hx; dsimp only; rw [hx, add_smul]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_lp_smul hΦ f₁) (integrable_lp_smul hΦ f₂)]
      map_smul' := fun c f ↦ by
        have hcongr : (fun x ↦ ((c • f : Lp ℝ 2 μ) : α → ℝ) x • Φ x) =ᵐ[μ]
            fun x ↦ c • ((f : α → ℝ) x • Φ x) :=
          (Lp.coeFn_smul c f).mono fun x hx ↦ by
            simp only [Pi.smul_apply, smul_eq_mul] at hx; dsimp only; rw [hx, smul_smul]
        rw [integral_congr_ae hcongr, integral_smul, RingHom.id_apply] }
    √(∫ x, ‖Φ x‖ ^ 2 ∂μ)
    (norm_integral_lp_smul_le hΦ)

omit [CompleteSpace H] in
private lemma featureSynthesisCLM_comp_featureAnalysisCLM {μ : Measure α} {Φ : α → H}
    (hΦ : MemLp Φ 2 μ) (u : H) :
    featureSynthesisCLM μ hΦ (featureAnalysisCLM μ hΦ u) = covOp μ Φ u := by
  rw [covOp_apply hΦ]
  change ∫ x, (featureAnalysisCLM μ hΦ u : α → ℝ) x • Φ x ∂μ = _
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureAnalysisCLM hΦ u] with x hx
  rw [hx]

omit [CompleteSpace H] in
/-- Square-integrability of the Hilbert inner-product kernel `(x, y) ↦ ⟪Φ x, Φ y⟫_ℝ` when
`MemLp Φ 2 μ`. -/
theorem memLp_inner_prod {μ : Measure α} {Φ : α → H} (hΦ : MemLp Φ 2 μ) :
    MemLp (fun p : α × α ↦ ⟪Φ p.1, Φ p.2⟫_ℝ) 2 (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable (fun p : α × α ↦ ⟪Φ p.1, Φ p.2⟫_ℝ) (μ.prod μ) :=
    continuous_inner.comp_aestronglyMeasurable
      ((hΦ.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk
        (hΦ.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hsq_int : Integrable (fun p : α × α ↦ ‖Φ p.1‖ ^ 2 * ‖Φ p.2‖ ^ 2) (μ.prod μ) :=
    (hΦ.integrable_norm_pow two_ne_zero).mul_prod (hΦ.integrable_norm_pow two_ne_zero)
  refine hsq_int.mono (hmeas.norm.pow 2) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc ‖⟪Φ p.1, Φ p.2⟫_ℝ‖ ^ 2 = |⟪Φ p.1, Φ p.2⟫_ℝ| ^ 2 := by rw [Real.norm_eq_abs]
    _ ≤ (‖Φ p.1‖ * ‖Φ p.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm _ _) 2
    _ = ‖Φ p.1‖ ^ 2 * ‖Φ p.2‖ ^ 2 := by ring

private lemma featureAnalysisCLM_comp_featureSynthesisCLM {μ : Measure α} [IsProbabilityMeasure μ]
    {Φ : α → H} (hΦ : MemLp Φ 2 μ) (u : Lp ℝ 2 μ) :
    featureAnalysisCLM μ hΦ (featureSynthesisCLM μ hΦ u) =
      hilbertSchmidtIntegralCLM ((memLp_inner_prod hΦ).toLp _) u := by
  refine Lp.ext ?_
  have hprod : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ((memLp_inner_prod hΦ).toLp _ : α × α → ℝ) (x, y) =
      ⟪Φ x, Φ y⟫_ℝ :=
    Measure.ae_ae_of_ae_prod (memLp_inner_prod hΦ).coeFn_toLp
  filter_upwards [coeFn_featureAnalysisCLM hΦ (featureSynthesisCLM μ hΦ u),
    coeFn_hilbertSchmidtIntegralCLM ((memLp_inner_prod hΦ).toLp _) u, hprod] with x hx1 hx2 hx3
  rw [hx1, hx2]
  change ⟪Φ x, ∫ y, (u : α → ℝ) y • Φ y ∂μ⟫_ℝ = _
  have hcomm : ⟪Φ x, ∫ y, (u : α → ℝ) y • Φ y ∂μ⟫_ℝ =
      (innerSL ℝ (Φ x)) (∫ y, (u : α → ℝ) y • Φ y ∂μ) := rfl
  rw [hcomm, ← (innerSL ℝ (Φ x)).integral_comp_comm (integrable_lp_smul hΦ u)]
  refine integral_congr_ae (hx3.mono fun y hy ↦ ?_)
  simp only [innerSL_apply_apply, inner_smul_right, hy]; ring

/-- Every nonzero eigenvector `(ν, v)` of `covOp μ Φ` yields a nonzero eigenvector `(ν, u)` of
the integral operator `hilbertSchmidtIntegralCLM` on `L²(μ)` with kernel `(x, y) ↦ ⟪Φ x, Φ y⟫_ℝ`. -/
theorem hasEigenvector_hilbertSchmidtIntegralCLM_of_covOp {μ : Measure α} [IsProbabilityMeasure μ]
    {Φ : α → H} (hΦ : MemLp Φ 2 μ) {v : H} {ν : ℝ} (hν : ν ≠ 0) (hv_ne : v ≠ 0)
    (heig : covOp μ Φ v = ν • v) :
    ∃ u : Lp ℝ 2 μ, u ≠ 0 ∧
      hilbertSchmidtIntegralCLM ((memLp_inner_prod hΦ).toLp _) u = ν • u := by
  refine ⟨featureAnalysisCLM μ hΦ v, fun h0 ↦ hv_ne ?_, ?_⟩
  · have hsyn := congrArg (featureSynthesisCLM μ hΦ) h0
    rw [featureSynthesisCLM_comp_featureAnalysisCLM, heig, map_zero] at hsyn
    exact (smul_eq_zero.mp hsyn).resolve_left hν
  · rw [← featureAnalysisCLM_comp_featureSynthesisCLM, featureSynthesisCLM_comp_featureAnalysisCLM,
      heig, map_smul]

/-- Conversely, every nonzero eigenvector `(ν, u)` of `hilbertSchmidtIntegralCLM` with kernel
`(x, y) ↦ ⟪Φ x, Φ y⟫_ℝ` yields a nonzero eigenvector `(ν, v)` of `covOp μ Φ`. -/
theorem hasEigenvector_covOp_of_hilbertSchmidtIntegralCLM {μ : Measure α} [IsProbabilityMeasure μ]
    {Φ : α → H} (hΦ : MemLp Φ 2 μ) {u : Lp ℝ 2 μ} {ν : ℝ} (hν : ν ≠ 0) (hu_ne : u ≠ 0)
    (heig : hilbertSchmidtIntegralCLM ((memLp_inner_prod hΦ).toLp _) u = ν • u) :
    ∃ v : H, v ≠ 0 ∧ covOp μ Φ v = ν • v := by
  refine ⟨featureSynthesisCLM μ hΦ u, fun h0 ↦ hu_ne ?_, ?_⟩
  · have hana := congrArg (featureAnalysisCLM μ hΦ) h0
    rw [featureAnalysisCLM_comp_featureSynthesisCLM, heig, map_zero] at hana
    exact (smul_eq_zero.mp hana).resolve_left hν
  · rw [← featureSynthesisCLM_comp_featureAnalysisCLM, featureAnalysisCLM_comp_featureSynthesisCLM,
      heig, map_smul]

end EigenvalueMatching

section SpectralAndDegenerateCLT

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Any orthonormal family in a separable real inner-product space has countable index type. -/
theorem countable_of_orthonormal_separable [TopologicalSpace.SeparableSpace H] {ι : Type*}
    {v : ι → H} (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, hv.1 i, hv.1 j, hv.2 hij, map_zero]; ring
  nlinarith [dist_nonneg (x := v i) (y := v j)]

/-- Spectral diagonalization existence for `covOp μ Φ` as a compact positive operator on `H`. -/
theorem covSpec (μ : Measure α) (Φ : α → H) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (nu : s → ℝ),
      (b : s → H) = Subtype.val ∧
      ∀ x : s, Module.End.HasEigenvector (covOp μ Φ : Module.End ℝ H) (nu x) (x : H) :=
  ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_covOp μ Φ) (isPositive_covOp μ Φ).isSymmetric

noncomputable instance instEncodableCovSpec [TopologicalSpace.SeparableSpace H]
    (μ : Measure α) (Φ : α → H) : Encodable (covSpec μ Φ).choose := by
  have : Countable (covSpec μ Φ).choose :=
    countable_of_orthonormal_separable (covSpec μ Φ).choose_spec.choose.orthonormal
  exact Encodable.ofCountable (covSpec μ Φ).choose

/-- Nonnegative `ℕ`-indexed eigenvalues of `covOp μ Φ` on a separable Hilbert space `H`. -/
noncomputable def covEigenvalues [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) : ℝ :=
  match Encodable.decode₂ (covSpec μ Φ).choose j with
  | some x => (covSpec μ Φ).choose_spec.choose_spec.choose x
  | none => 0

/-- Corresponding `ℕ`-indexed eigenvectors (unit or `0`) of `covOp μ Φ` on `H`. -/
noncomputable def covEigenvector [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) : H :=
  match Encodable.decode₂ (covSpec μ Φ).choose j with
  | some x => (covSpec μ Φ).choose_spec.choose x
  | none => 0

private lemma covSpec_apply (μ : Measure α) (Φ : α → H) (x : (covSpec μ Φ).choose) :
    covOp μ Φ ((covSpec μ Φ).choose_spec.choose x) =
      (covSpec μ Φ).choose_spec.choose_spec.choose x •
        (covSpec μ Φ).choose_spec.choose x := by
  have h := (covSpec μ Φ).choose_spec.choose_spec.choose_spec
  have hcoe : ((covSpec μ Φ).choose_spec.choose x : H) = (x : H) :=
    congrArg (fun f ↦ f x) h.1
  rw [hcoe]; exact (h.2 x).apply_eq_smul

private lemma covSpecVals_nonneg (μ : Measure α) (Φ : α → H) (x : (covSpec μ Φ).choose) :
    0 ≤ (covSpec μ Φ).choose_spec.choose_spec.choose x := by
  have hpos := (isPositive_covOp μ Φ).re_inner_nonneg_right ((covSpec μ Φ).choose_spec.choose x)
  rw [RCLike.re_to_real, covSpec_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    (covSpec μ Φ).choose_spec.choose.orthonormal.1 x] at hpos
  linarith

private lemma covEigenvalues_eq_match [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) :
    covEigenvalues μ Φ j =
      match Encodable.decode₂ (covSpec μ Φ).choose j with
      | some x => (covSpec μ Φ).choose_spec.choose_spec.choose x
      | none => 0 := rfl

private lemma covEigenvector_eq_match [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) :
    covEigenvector μ Φ j =
      match Encodable.decode₂ (covSpec μ Φ).choose j with
      | some x => (covSpec μ Φ).choose_spec.choose x
      | none => 0 := rfl

/-- Nonnegativity of `covEigenvalues μ Φ j`. -/
theorem covEigenvalues_nonneg [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) : 0 ≤ covEigenvalues μ Φ j := by
  rw [covEigenvalues_eq_match]
  cases Encodable.decode₂ (covSpec μ Φ).choose j with
  | none => exact le_rfl
  | some x => exact covSpecVals_nonneg μ Φ x

/-- Eigenvalue equation `covOp μ Φ (covEigenvector μ Φ j) = covEigenvalues μ Φ j • ...`. -/
theorem covOp_covEigenvector [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) :
    covOp μ Φ (covEigenvector μ Φ j) = covEigenvalues μ Φ j • covEigenvector μ Φ j := by
  rw [covEigenvector_eq_match, covEigenvalues_eq_match]
  cases Encodable.decode₂ (covSpec μ Φ).choose j with
  | none => simp
  | some x => exact covSpec_apply μ Φ x

/-- Orthonormality/zero inner-product formula for `covEigenvector μ Φ`. -/
theorem inner_covEigenvector_eq [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (i j : ℕ) :
    ⟪covEigenvector μ Φ i, covEigenvector μ Φ j⟫_ℝ =
      if i = j then (if (Encodable.decode₂ (covSpec μ Φ).choose i).isSome then 1 else 0)
      else 0 := by
  rw [covEigenvector_eq_match μ Φ i, covEigenvector_eq_match μ Φ j]
  cases hi : Encodable.decode₂ (covSpec μ Φ).choose i <;>
    cases hj : Encodable.decode₂ (covSpec μ Φ).choose j
  · simp
  · by_cases hij : i = j
    · subst hij; rw [hi] at hj; cases hj
    · simp [hij]
  · by_cases hij : i = j
    · subst hij; rw [hi] at hj; cases hj
    · simp [hij]
  · rename_i xi xj
    by_cases hij : i = j
    · subst hij; rw [hi] at hj; cases hj
      simp only [↓reduceIte, Option.isSome_some, real_inner_self_eq_norm_sq,
        (covSpec μ Φ).choose_spec.choose.orthonormal.1 xi, one_pow]
    · have hne : xi ≠ xj := fun h ↦ by
        subst h
        exact hij ((Encodable.decode₂_eq_some.mp hi).symm.trans (Encodable.decode₂_eq_some.mp hj))
      simp only [hij, ↓reduceIte]
      exact (covSpec μ Φ).choose_spec.choose.orthonormal.2 hne

/-- Every `covEigenvector μ Φ j` has norm at most `1`. -/
theorem norm_covEigenvector_le_one [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (j : ℕ) : ‖covEigenvector μ Φ j‖ ≤ 1 := by
  have hsq : ‖covEigenvector μ Φ j‖ ^ 2 =
      if (Encodable.decode₂ (covSpec μ Φ).choose j).isSome then 1 else 0 := by
    simpa [real_inner_self_eq_norm_sq] using inner_covEigenvector_eq μ Φ j j
  split_ifs at hsq
  · nlinarith [norm_nonneg (covEigenvector μ Φ j)]
  · rw [sq_eq_zero_iff.mp hsq]; exact zero_le_one

/-- `covEigenvalues μ Φ j = 0` outside the image of `Encodable.encode`. -/
theorem covEigenvalues_eq_zero_of_decode_none
    [TopologicalSpace.SeparableSpace H] (μ : Measure α) (Φ : α → H) {j : ℕ}
    (hnone : (Encodable.decode₂ (covSpec μ Φ).choose j).isSome = false) :
    covEigenvalues μ Φ j = 0 := by
  rw [covEigenvalues_eq_match]
  cases hd : Encodable.decode₂ (covSpec μ Φ).choose j with
  | none => rfl
  | some x => simp [hd] at hnone

private lemma covEigenvalues_eq_zero_of_covEigenvector_eq_zero
    [TopologicalSpace.SeparableSpace H] (μ : Measure α) (Φ : α → H) {j : ℕ}
    (h0 : covEigenvector μ Φ j = 0) : covEigenvalues μ Φ j = 0 := by
  rw [covEigenvalues_eq_match]
  rw [covEigenvector_eq_match] at h0
  cases hd : Encodable.decode₂ (covSpec μ Φ).choose j with
  | none => rfl
  | some x =>
      rw [hd] at h0; dsimp only at h0
      have := (covSpec μ Φ).choose_spec.choose.orthonormal.1 x
      rw [h0, norm_zero] at this; exact absurd this zero_ne_one

/-- Parseval expansion of `‖v‖ ^ 2` along `covEigenvector μ Φ`. -/
theorem hasSum_sq_inner_covEigenvector [TopologicalSpace.SeparableSpace H] (μ : Measure α)
    (Φ : α → H) (v : H) :
    HasSum (fun j : ℕ ↦ ⟪covEigenvector μ Φ j, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have hbasis := (covSpec μ Φ).choose_spec.choose.hasSum_norm_sq_inner v
  simp_rw [Real.norm_eq_abs, sq_abs] at hbasis
  have hcomp : (fun j : ℕ ↦ ⟪covEigenvector μ Φ j, v⟫_ℝ ^ 2) ∘
        (Encodable.encode : (covSpec μ Φ).choose → ℕ) =
      fun x : (covSpec μ Φ).choose ↦ ⟪(covSpec μ Φ).choose_spec.choose x, v⟫_ℝ ^ 2 := by
    ext x
    simp only [Function.comp_apply, covEigenvector_eq_match, Encodable.encodek₂]
  have hsupp : ∀ j ∉ Set.range (Encodable.encode : (covSpec μ Φ).choose → ℕ),
      ⟪covEigenvector μ Φ j, v⟫_ℝ ^ 2 = 0 := by
    intro j hj
    rw [covEigenvector_eq_match]
    cases hd : Encodable.decode₂ (covSpec μ Φ).choose j with
    | none => simp
    | some x => exact (hj ⟨x, Encodable.decode₂_eq_some.mp hd⟩).elim
  exact (Function.Injective.hasSum_iff Encodable.encode_injective hsupp).mp (hcomp ▸ hbasis)

/-- Every nonzero entry of `covEigenvalues μ Φ` is an eigenvalue of `hilbertSchmidtIntegralCLM`
on `L²(μ)` with kernel `(x, y) ↦ ⟪Φ x, Φ y⟫_ℝ`. -/
theorem hasEigenvalue_hilbertSchmidtIntegralCLM_covEigenvalues
    [TopologicalSpace.SeparableSpace H] {μ : Measure α} [IsProbabilityMeasure μ] {Φ : α → H}
    (hΦ : MemLp Φ 2 μ) {j : ℕ} (hj : covEigenvalues μ Φ j ≠ 0) :
    ∃ u : Lp ℝ 2 μ, u ≠ 0 ∧
      hilbertSchmidtIntegralCLM ((memLp_inner_prod hΦ).toLp _) u = covEigenvalues μ Φ j • u :=
  hasEigenvector_hilbertSchmidtIntegralCLM_of_covOp hΦ hj
    (fun h0 ↦ hj (covEigenvalues_eq_zero_of_covEigenvector_eq_zero μ Φ h0))
    (covOp_covEigenvector μ Φ j)

/-- Summability and exact trace identity `∑' j, covEigenvalues μ Φ j = ∫ x, ‖Φ x‖ ^ 2 ∂μ` when
`MemLp Φ 2 μ`. -/
theorem summable_and_tsum_covEigenvalues [TopologicalSpace.SeparableSpace H] {μ : Measure α}
    {Φ : α → H} (hΦ : MemLp Φ 2 μ) :
    Summable (covEigenvalues μ Φ) ∧ ∑' j : ℕ, covEigenvalues μ Φ j = ∫ x, ‖Φ x‖ ^ 2 ∂μ := by
  have : Countable (covSpec μ Φ).choose :=
    countable_of_orthonormal_separable (covSpec μ Φ).choose_spec.choose.orthonormal
  let b := (covSpec μ Φ).choose_spec.choose
  let nu := (covSpec μ Φ).choose_spec.choose_spec.choose
  have henn_x (x : (covSpec μ Φ).choose) :
      ENNReal.ofReal (nu x) = ∫⁻ a, ‖⟪b x, Φ a⟫_ℝ‖ₑ ^ 2 ∂μ := by
    have hlam : nu x = ∫ a, ⟪b x, Φ a⟫_ℝ ^ 2 ∂μ := by
      have h1 : ⟪covOp μ Φ (b x), b x⟫_ℝ = nu x := by
        rw [covSpec_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          b.orthonormal.1 x, one_pow, mul_one]
      rw [← h1, inner_covOp hΦ]
      refine integral_congr_ae (.of_forall fun a ↦ ?_)
      dsimp only; rw [real_inner_comm, sq]
    have hint : Integrable (fun a ↦ ⟪b x, Φ a⟫_ℝ ^ 2) μ := by
      simpa [Function.comp_def] using
        ((innerSL ℝ (b x)).comp_memLp' hΦ).integrable_norm_pow two_ne_zero
    rw [hlam, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [← sq_abs ⟪b x, Φ a⟫_ℝ, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  have htsum_enn : ∑' x : (covSpec μ Φ).choose, ENNReal.ofReal (nu x) =
      ENNReal.ofReal (∫ a, ‖Φ a‖ ^ 2 ∂μ) := by
    simp_rw [henn_x]
    rw [← lintegral_tsum (f := fun x a ↦ ‖⟪b x, Φ a⟫_ℝ‖ₑ ^ 2) fun x ↦
      (((innerSL ℝ (b x)).continuous.comp_aestronglyMeasurable
        hΦ.aestronglyMeasurable).aemeasurable.eNorm.pow_const 2)]
    simp_rw [fun a ↦ b.tsum_enorm_sq_inner (Φ a)]
    rw [ofReal_integral_eq_lintegral_ofReal (hΦ.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum_s : Summable nu :=
    (ENNReal.summable_toReal (htsum_enn ▸ ENNReal.ofReal_ne_top)).congr fun x ↦
      ENNReal.toReal_ofReal (covSpecVals_nonneg μ Φ x)
  have htsum_s : ∑' x : (covSpec μ Φ).choose, nu x = ∫ a, ‖Φ a‖ ^ 2 ∂μ := by
    have h1 := congrArg ENNReal.toReal htsum_enn
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.ofReal_ne_top)] at h1
    exact (tsum_congr fun x ↦ ENNReal.toReal_ofReal (covSpecVals_nonneg μ Φ x)).symm.trans h1
  have hcomp : covEigenvalues μ Φ ∘ (Encodable.encode : (covSpec μ Φ).choose → ℕ) = nu := by
    ext x
    rw [Function.comp_apply, covEigenvalues_eq_match, Encodable.encodek₂]
  have hsupp : ∀ j ∉ Set.range (Encodable.encode : (covSpec μ Φ).choose → ℕ),
      covEigenvalues μ Φ j = 0 := by
    intro j hj; rw [covEigenvalues_eq_match]
    cases hd : Encodable.decode₂ (covSpec μ Φ).choose j with
    | none => rfl
    | some x => exact (hj ⟨x, Encodable.decode₂_eq_some.mp hd⟩).elim
  have hhas : HasSum (covEigenvalues μ Φ) (∫ a, ‖Φ a‖ ^ 2 ∂μ) :=
    (Function.Injective.hasSum_iff Encodable.encode_injective hsupp).mp
      (hcomp ▸ htsum_s ▸ hsum_s.hasSum)
  exact ⟨hhas.summable, hhas.tsum_eq⟩


end SpectralAndDegenerateCLT

end DegenerateCLT

end ProbabilityTheory
