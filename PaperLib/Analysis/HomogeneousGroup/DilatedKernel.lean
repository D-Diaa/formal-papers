module

public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Right Haar Convolution, Dilated Kernel Regularity, and Schwartz Density

Right-kernel Haar convolution $f \mapsto f * K$ on $L^p(G)$ ($1 \le p \le \infty$) with
associativity, dilated kernel regularity and rational-reduction Borel measurability of finite- and
global-scale maximal operators, and $L^p$-density and Schwartz embedding into $\mathcal{S}(G)$.

## Main declarations

- `HomogeneousGroup.measurePreserving_left_mul_inv`,
  `HomogeneousGroup.haarConv_eq_integral_mul_inv`,
  `HomogeneousGroup.haarConv_eq_haarConv_inv`, `HomogeneousGroup.haarConv_right_congr_ae`,
  `HomogeneousGroup.eLpNorm_haarConv_right_le`, `HomogeneousGroup.memLp_haarConv_right`,
  `HomogeneousGroup.haarConvCLMRight`, `HomogeneousGroup.haarConvCLMRight_def`,
  `HomogeneousGroup.haarConvCLMRight_coeFn`, `HomogeneousGroup.opNorm_haarConvCLMRight_le`,
  `HomogeneousGroup.integrable_haarConv`, `HomogeneousGroup.haarConvCLM_comp_haarConvCLM`,
  `HomogeneousGroup.haarConvCLMRight_comp_haarConvCLMRight`,
  `HomogeneousGroup.haarConv_assoc_of_bounded`, `HomogeneousGroup.haarConvCLMRight_comp`,
  `HomogeneousGroup.haarConv_assoc_ae`: right Haar convolution, Minkowski–Young bounds, and
  operator/almost-everywhere associativity.
- `HomogeneousGroup.dilatedKernel_haarConv`, `HomogeneousGroup.haarConv_dilatedKernel_eq`,
  `HomogeneousGroup.integral_norm_dilatedKernel`, `HomogeneousGroup.continuousOn_dilation_pair`,
  `HomogeneousGroup.continuousOn_haarConv_dilatedKernel`,
  `HomogeneousGroup.iSup_enorm_haarConv_dilatedKernel_eq_rat`,
  `HomogeneousGroup.iSup_enorm_haarConv_dilatedKernel_Icc_eq_rat`,
  `HomogeneousGroup.measurable_iSup_enorm_haarConv_dilatedKernel`,
  `HomogeneousGroup.measurable_iSup_enorm_haarConv_dilatedKernel_Icc`: dilation equivariance,
  joint continuity, rational reduction, and Borel measurability of maximal suprema.
- `HomogeneousGroup.IsSmoothRapidDecay.mul`,
  `HomogeneousGroup.exists_isSmoothRapidDecay_eLpNorm_sub_le`,
  `HomogeneousGroup.exists_seq_isSmoothRapidDecay_tendsto_Lp`,
  `HomogeneousGroup.isSmoothRapidDecay_of_schwartzMap`: multiplicative closure, $L^p$ density of
  $\mathcal{S}(G)$ ($1 \le p < \infty$), and Euclidean Schwartz inclusion.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open ContinuousLinearMap (opNorm_comp_le)
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

section RightHaarConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

private noncomputable def leftMulInvEquiv (x : G) : G ≃ᵐ G where
  toFun z := x * z⁻¹
  invFun y := y⁻¹ * x
  left_inv z := by simp
  right_inv y := by simp
  measurable_toFun := have := secondCountableTopology G
    (continuous_const.mul continuous_inv).measurable
  measurable_invFun := have := secondCountableTopology G
    (continuous_inv.mul continuous_const).measurable

/-- Left-multiplication of inversion `z ↦ x * z⁻¹` preserves `haarMeasure G`. -/
theorem measurePreserving_left_mul_inv (x : G) :
    MeasurePreserving (fun z : G ↦ x * z⁻¹) (haarMeasure G) (haarMeasure G) :=
  (measurePreserving_mul_left (haarMeasure G) x).comp
    (Measure.measurePreserving_inv (haarMeasure G))

/-- Right-kernel Haar convolution identity:
`haarConv f K x = ∫ z, K z * f (x * z⁻¹) ∂haarMeasure G`. -/
theorem haarConv_eq_integral_mul_inv (f K : G → ℂ) (x : G) :
    haarConv f K x = ∫ z : G, K z * f (x * z⁻¹) ∂haarMeasure G := by
  have he : Measure.map (leftMulInvEquiv x) (haarMeasure G) = haarMeasure G :=
    (measurePreserving_left_mul_inv x).map_eq
  conv_lhs => rw [haarConv_def, ← he]
  refine (integral_map_equiv (leftMulInvEquiv x) (fun y : G ↦ f y • K (y⁻¹ * x))).trans
    (integral_congr_ae (.of_forall fun z ↦ ?_))
  simp [leftMulInvEquiv, mul_inv_rev, smul_eq_mul, mul_comm]

/-- Pointwise inversion symmetry relating right convolution to left convolution on a unimodular
inversion-invariant homogeneous group:
`(f * K)(x) = (K^*_0 * f^*_0)(x⁻¹)` where `u^*_0(y) = u(y⁻¹)`. -/
theorem haarConv_eq_haarConv_inv (f K : G → ℂ) (x : G) :
    haarConv f K x = haarConv (fun u ↦ K u⁻¹) (fun u ↦ f u⁻¹) x⁻¹ := by
  rw [haarConv_def, haarConv_def,
    ← integral_mul_left_eq_self (fun y : G ↦ K y⁻¹ • f (y⁻¹ * x⁻¹)⁻¹) x⁻¹]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_right, inv_inv, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Almost-everywhere congruence of `fun x ↦ haarConv f K x` in the left argument `f`. -/
theorem haarConv_right_congr_ae {f₁ f₂ : G → ℂ} (K : G → ℂ) (hf : f₁ =ᵐ[haarMeasure G] f₂) :
    (fun x ↦ haarConv f₁ K x) =ᵐ[haarMeasure G] fun x ↦ haarConv f₂ K x := by
  simp_rw [fun x ↦ haarConv_eq_haarConv_inv f₁ K x, fun x ↦ haarConv_eq_haarConv_inv f₂ K x]
  have hinv_ae : (fun u : G ↦ f₁ u⁻¹) =ᵐ[haarMeasure G] fun u : G ↦ f₂ u⁻¹ :=
    (Measure.measurePreserving_inv (haarMeasure G)).quasiMeasurePreserving.ae hf
  exact (Measure.measurePreserving_inv (haarMeasure G)).quasiMeasurePreserving.ae
    (haarConv_congr_ae (fun u ↦ K u⁻¹) hinv_ae)

/-- **Right Minkowski–Young $L^p$ inequality**: for $K \in L^1(G)$ and measurable $f$
($1 \le p \le \infty$), $\|f * K\|_{L^p} \le \|K\|_{L^1} \|f\|_{L^p}$. -/
theorem eLpNorm_haarConv_right_le {K : G → ℂ} (hK : Integrable K (haarMeasure G))
    {f : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (haarMeasure G)) :
    eLpNorm (fun x ↦ haarConv f K x) p (haarMeasure G) ≤
      (∫⁻ y, ‖K y‖ₑ ∂haarMeasure G) * eLpNorm f p (haarMeasure G) := by
  have hmp : MeasurePreserving Inv.inv (haarMeasure G) (haarMeasure G) :=
    Measure.measurePreserving_inv (haarMeasure G)
  have hrew : (fun x ↦ haarConv f K x) =
      haarConv (fun u ↦ K u⁻¹) (fun u ↦ f u⁻¹) ∘ Inv.inv := funext fun x ↦
    haarConv_eq_haarConv_inv f K x
  have hf_inv : AEStronglyMeasurable (fun u ↦ f u⁻¹) (haarMeasure G) :=
    hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hK_inv : Integrable (fun u ↦ K u⁻¹) (haarMeasure G) := hK.comp_inv
  have hconv_meas : AEStronglyMeasurable (haarConv (fun u ↦ K u⁻¹) (fun u ↦ f u⁻¹))
      (haarMeasure G) := by
    have : SecondCountableTopology G := secondCountableTopology G
    exact (hK_inv.1.comp_snd.smul (hf_inv.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prod_of_left (f := fun p : G × G ↦ p.2⁻¹ * p.1)
        (continuous_snd.inv.mul continuous_fst).measurable.aemeasurable
        (.of_forall fun y ↦ (measurePreserving_mul_left (haarMeasure G)
          y⁻¹).quasiMeasurePreserving)))).integral_prod_right'
  rw [hrew, eLpNorm_comp_measurePreserving hconv_meas hmp]
  refine (eLpNorm_haarConv_le hK_inv hp hf_inv).trans_eq ?_
  rw [lintegral_inv_eq_self (μ := haarMeasure G) (fun y ↦ ‖K y‖ₑ),
    show (fun u ↦ f u⁻¹) = f ∘ Inv.inv from rfl, eLpNorm_comp_measurePreserving hf hmp]

/-- `MemLp` stability for right Haar convolution $f * K$ with $K \in L^1(G)$
($1 \le p \le \infty$). -/
theorem memLp_haarConv_right {K : G → ℂ} (hK : Integrable K (haarMeasure G))
    {f : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p (haarMeasure G)) :
    MemLp (fun x ↦ haarConv f K x) p (haarMeasure G) :=
  (eLpNorm_haarConv_right_le hK hp hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hK.2 hf.eLpNorm_lt_top)

private theorem invLpCLM_comp_invLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p (haarMeasure G)) :
    let J : Lp ℂ p (haarMeasure G) →L[ℂ] Lp ℂ p (haarMeasure G) :=
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ Inv.inv
        (Measure.measurePreserving_inv (haarMeasure G))).toContinuousLinearMap
    J (J f) = f := by
  have hmp : MeasurePreserving Inv.inv (haarMeasure G) (haarMeasure G) :=
    Measure.measurePreserving_inv (haarMeasure G)
  change Lp.compMeasurePreserving Inv.inv hmp (Lp.compMeasurePreserving Inv.inv hmp f) = f
  rw [← Lp.compMeasurePreserving_comp_apply f hmp hmp]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp.comp hmp)] with x hx
  rw [Function.comp_apply, Function.comp_apply, inv_inv] at hx; exact hx

/-- Right Haar convolution $f \mapsto f * K$ by an $L^1$ kernel $K$ as a bounded $\mathbb{C}$-linear
operator on $L^p(G; \mathbb{C})$ ($1 \le p \le \infty$). -/
noncomputable def haarConvCLMRight (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Lp ℂ p (haarMeasure G) →L[ℂ] Lp ℂ p (haarMeasure G) :=
  let J := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ Inv.inv
    (Measure.measurePreserving_inv (haarMeasure G))).toContinuousLinearMap
  J.comp ((haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p).comp J)

/-- Definitional unfolding of `HomogeneousGroup.haarConvCLMRight`. -/
theorem haarConvCLMRight_def (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    haarConvCLMRight K hK p =
      let J := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ Inv.inv
        (Measure.measurePreserving_inv (haarMeasure G))).toContinuousLinearMap
      J.comp ((haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p).comp J) := rfl

/-- Almost-everywhere evaluation formula for `HomogeneousGroup.haarConvCLMRight`. -/
theorem haarConvCLMRight_coeFn (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p (haarMeasure G)) :
    (haarConvCLMRight K hK p f : G → ℂ) =ᵐ[haarMeasure G]
      fun x ↦ haarConv (f : G → ℂ) K x := by
  have hmp : MeasurePreserving Inv.inv (haarMeasure G) (haarMeasure G) :=
    Measure.measurePreserving_inv (haarMeasure G)
  let J := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ Inv.inv hmp).toContinuousLinearMap
  have h1 : ((haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p (J f) :
      Lp ℂ p (haarMeasure G)) : G → ℂ) =ᵐ[haarMeasure G]
      haarConv (fun u ↦ K u⁻¹) (fun u ↦ (f : G → ℂ) u⁻¹) := by
    filter_upwards [haarConvCLM_coeFn (fun u ↦ K u⁻¹) hK.comp_inv p (J f),
      haarConv_congr_ae (fun u ↦ K u⁻¹) (Lp.coeFn_compMeasurePreserving f hmp)] with x hx1 hx2
    exact hx1.trans hx2
  have hJ := Lp.coeFn_compMeasurePreserving
    (haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p (J f)) hmp
  change ((J (haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p (J f)) :
      Lp ℂ p (haarMeasure G)) : G → ℂ) =ᵐ[haarMeasure G] _ at hJ
  rw [haarConvCLMRight_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [hJ, hmp.quasiMeasurePreserving.ae h1] with x hx1 hx2
  rw [hx1, Function.comp_apply, hx2, ← haarConv_eq_haarConv_inv]

/-- Operator-norm bound for `HomogeneousGroup.haarConvCLMRight`:
`‖haarConvCLMRight K hK p‖ ≤ ∫ x, ‖K x‖ ∂haarMeasure G`. -/
theorem opNorm_haarConvCLMRight_le (K : G → ℂ) (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ‖haarConvCLMRight K hK p‖ ≤ ∫ x, ‖K x‖ ∂haarMeasure G := by
  rw [haarConvCLMRight_def]
  let J := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ Inv.inv
    (Measure.measurePreserving_inv (haarMeasure G))).toContinuousLinearMap
  have hinv_le : ‖J‖ ≤ 1 :=
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ Inv.inv
      (Measure.measurePreserving_inv (haarMeasure G))).norm_toContinuousLinearMap_le
  have hconv_le : ‖haarConvCLM (E := ℂ) (fun u ↦ K u⁻¹) hK.comp_inv p‖ ≤
      ∫ x, ‖K x‖ ∂haarMeasure G :=
    (opNorm_haarConvCLM_le (fun u ↦ K u⁻¹) hK.comp_inv p).trans_eq
      (integral_inv_eq_self (fun x ↦ ‖K x‖) (haarMeasure G))
  calc ‖J.comp ((haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p).comp J)‖
    _ ≤ ‖J‖ * ‖(haarConvCLM (fun u ↦ K u⁻¹) hK.comp_inv p).comp J‖ := opNorm_comp_le _ _
    _ ≤ 1 * (‖haarConvCLM (E := ℂ) (fun u ↦ K u⁻¹) hK.comp_inv p‖ * ‖J‖) :=
        mul_le_mul hinv_le (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((∫ x, ‖K x‖ ∂haarMeasure G) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hconv_le hinv_le (norm_nonneg _)
          (integral_nonneg fun _ ↦ norm_nonneg _)) zero_le_one
    _ = ∫ x, ‖K x‖ ∂haarMeasure G := by ring

/-- Integrability of the Haar convolution of two $L^1$ functions on $G$. -/
theorem integrable_haarConv {K f : G → ℂ} (hK : Integrable K (haarMeasure G))
    (hf : Integrable f (haarMeasure G)) : Integrable (haarConv K f) (haarMeasure G) :=
  memLp_one_iff_integrable.mp (memLp_haarConv hK le_rfl (memLp_one_iff_integrable.mpr hf))

private theorem haarConvCLM_congr_kernel {K₁ K₂ : G → ℂ} (h : K₁ = K₂)
    (h₁ : Integrable K₁ (haarMeasure G)) (h₂ : Integrable K₂ (haarMeasure G)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : haarConvCLM (E := ℂ) K₁ h₁ p = haarConvCLM (E := ℂ) K₂ h₂ p := by
  subst h; rfl

/-- Operator-level associativity of left Haar convolutions on $L^p(G; \mathbb{C})$
($1 \le p \le \infty$). -/
theorem haarConvCLM_comp_haarConvCLM {K₁ K₂ : G → ℂ} (hK₁ : Integrable K₁ (haarMeasure G))
    (hK₂ : Integrable K₂ (haarMeasure G)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (haarMeasure G)) :
    haarConvCLM K₁ hK₁ p (haarConvCLM K₂ hK₂ p f) =
      haarConvCLM (haarConv K₁ K₂) (integrable_haarConv hK₁ hK₂) p f := by
  have h1 : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hae : smoothedKernel (ofIntegrable K₁ hK₁) K₂ =ᵐ[haarMeasure G] haarConv K₁ K₂ := by
    have hK₂_mem := memLp_one_iff_integrable.mpr hK₂
    let K₂Lp := hK₂_mem.toLp K₂
    have hclm := leftComplexMeasureConvCLM_coeFn (ofIntegrable K₁ hK₁) 1 K₂Lp
    rw [DFunLike.congr_fun (leftComplexMeasureConvCLM_ofIntegrable (E := ℂ) K₁ hK₁ 1) K₂Lp]
      at hclm
    filter_upwards [hclm, haarConvCLM_coeFn K₁ hK₁ 1 K₂Lp,
      leftComplexMeasureConv_congr_ae (ofIntegrable K₁ hK₁) hK₂_mem.coeFn_toLp,
      haarConv_congr_ae K₁ hK₂_mem.coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [smoothedKernel_def, ← hx3, ← hx1, hx2, hx4]
  have hclm_eq := leftComplexMeasureConvCLM_comp_haarConvCLM (ofIntegrable K₁ hK₁) hK₂ p f
  rw [DFunLike.congr_fun (leftComplexMeasureConvCLM_ofIntegrable (E := ℂ) K₁ hK₁ p) _]
    at hclm_eq
  refine hclm_eq.trans (Lp.ext ?_)
  filter_upwards [haarConvCLM_coeFn (smoothedKernel (ofIntegrable K₁ hK₁) K₂)
      (integrable_smoothedKernel (ofIntegrable K₁ hK₁) hK₂) p f,
    haarConvCLM_coeFn (haarConv K₁ K₂) (integrable_haarConv hK₁ hK₂) p f] with x h1 h2
  rw [h1, h2, haarConv_def, haarConv_def]
  exact integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Operator-level associativity of right Haar convolutions on $L^p(G; \mathbb{C})$
($1 \le p \le \infty$). -/
theorem haarConvCLMRight_comp_haarConvCLMRight {K₁ K₂ : G → ℂ}
    (hK₁ : Integrable K₁ (haarMeasure G)) (hK₂ : Integrable K₂ (haarMeasure G)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p (haarMeasure G)) :
    haarConvCLMRight K₂ hK₂ p (haarConvCLMRight K₁ hK₁ p f) =
      haarConvCLMRight (haarConv K₁ K₂) (integrable_haarConv hK₁ hK₂) p f := by
  have hKeq : haarConv (fun u ↦ K₂ u⁻¹) (fun u ↦ K₁ u⁻¹) = fun u ↦ haarConv K₁ K₂ u⁻¹ := by
    ext x
    have h := (haarConv_eq_haarConv_inv K₁ K₂ x⁻¹).symm
    rwa [inv_inv] at h
  rw [haarConvCLMRight_def, haarConvCLMRight_def, haarConvCLMRight_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [invLpCLM_comp_invLpCLM p _,
    haarConvCLM_comp_haarConvCLM hK₂.comp_inv hK₁.comp_inv p _,
    haarConvCLM_congr_kernel hKeq _ (integrable_haarConv hK₁ hK₂).comp_inv p]

/-- Composition identity for right Haar convolution operators:
`haarConvCLMRight (haarConv φ K) _ p = (haarConvCLMRight K hK p).comp (haarConvCLMRight φ hφ p)`. -/
theorem haarConvCLMRight_comp {φ K : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hK : Integrable K (haarMeasure G)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    haarConvCLMRight (haarConv φ K) (integrable_haarConv hφ hK) p =
      (haarConvCLMRight K hK p).comp (haarConvCLMRight φ hφ p) := by
  ext1 f; exact (haarConvCLMRight_comp_haarConvCLMRight hφ hK p f).symm

private noncomputable def rightShearEquiv : G × G ≃ᵐ G × G where
  toFun q := (q.1, q.1 * q.2)
  invFun q := (q.1, q.1⁻¹ * q.2)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := have := secondCountableTopology G
    measurable_fst.prodMk (continuous_fst.mul continuous_snd).measurable
  measurable_invFun := have := secondCountableTopology G
    measurable_fst.prodMk (continuous_fst.inv.mul continuous_snd).measurable

private theorem measurePreserving_rightShear :
    MeasurePreserving (rightShearEquiv (G := G))
      ((haarMeasure G).prod (haarMeasure G)) ((haarMeasure G).prod (haarMeasure G)) := by
  refine ⟨rightShearEquiv.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply rightShearEquiv.measurable (hs.prod ht),
    Measure.prod_apply (rightShearEquiv.measurable (hs.prod ht))]
  simp_rw [show ∀ y : G, haarMeasure G ((fun u ↦ (y, u)) ⁻¹' (rightShearEquiv ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ haarMeasure G t) y from fun y ↦ by
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, show (fun u ↦ (y, u)) ⁻¹' (rightShearEquiv ⁻¹' (s ×ˢ t)) =
          (fun u ↦ y * u) ⁻¹' t by ext; simp [rightShearEquiv, hy], measure_preimage_mul]
    · rw [Set.indicator_of_notMem hy, show (fun u ↦ (y, u)) ⁻¹' (rightShearEquiv ⁻¹' (s ×ˢ t)) =
          ∅ by ext; simp [rightShearEquiv, hy], measure_empty]]
  rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, mul_comm]

/-- Pointwise Fubini associativity of Haar convolution for any bounded measurable function `f` and
$L^1$ kernels `φ, K`. -/
theorem haarConv_assoc_of_bounded {f φ K : G → ℂ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f (haarMeasure G)) (hf_bd : ∀ y : G, ‖f y‖ ≤ B)
    (hφ : Integrable φ (haarMeasure G)) (hK : Integrable K (haarMeasure G)) (x : G) :
    haarConv f (haarConv φ K) x = haarConv (haarConv f φ) K x := by
  have := secondCountableTopology G
  have hB_nn : 0 ≤ B := (norm_nonneg (f 1)).trans (hf_bd 1)
  have hmp_yux : ∀ u : G,
      MeasurePreserving (fun y : G ↦ (y * u)⁻¹ * x) (haarMeasure G) (haarMeasure G) := fun u ↦
    ((measurePreserving_mul_right (haarMeasure G) x).comp
      (Measure.measurePreserving_inv (haarMeasure G))).comp
      (measurePreserving_mul_right (haarMeasure G) u)
  have hqmp : QuasiMeasurePreserving (fun q : G × G ↦ (q.1 * q.2)⁻¹ * x)
      ((haarMeasure G).prod (haarMeasure G)) (haarMeasure G) :=
    QuasiMeasurePreserving.prod_of_left
      ((continuous_fst.mul continuous_snd).inv.mul continuous_const).measurable.aemeasurable
      (.of_forall fun u ↦ (hmp_yux u).quasiMeasurePreserving)
  have hm : AEStronglyMeasurable (fun q : G × G ↦ f q.1 * φ q.2 * K ((q.1 * q.2)⁻¹ * x))
      ((haarMeasure G).prod (haarMeasure G)) :=
    (hf_meas.comp_fst.mul hφ.1.comp_snd).mul (hK.1.comp_quasiMeasurePreserving hqmp)
  have hint_prod : Integrable (fun q : G × G ↦ f q.1 * φ q.2 * K ((q.1 * q.2)⁻¹ * x))
      ((haarMeasure G).prod (haarMeasure G)) := by
    refine ⟨hm, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
    have hinner : ∀ u : G, ∫⁻ y : G, ‖f y * φ u * K ((y * u)⁻¹ * x)‖ₑ ∂haarMeasure G ≤
        ENNReal.ofReal B * ‖φ u‖ₑ * ∫⁻ y : G, ‖K y‖ₑ ∂haarMeasure G := fun u ↦ by
      calc ∫⁻ y : G, ‖f y * φ u * K ((y * u)⁻¹ * x)‖ₑ ∂haarMeasure G
        _ = ∫⁻ y : G, ‖f y‖ₑ * ‖φ u‖ₑ * ‖K ((y * u)⁻¹ * x)‖ₑ ∂haarMeasure G :=
            lintegral_congr fun y ↦ by rw [eNorm_mul, eNorm_mul]
        _ ≤ ∫⁻ y : G, ENNReal.ofReal B * ‖φ u‖ₑ * ‖K ((y * u)⁻¹ * x)‖ₑ ∂haarMeasure G :=
            lintegral_mono fun y ↦ by
              gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf_bd y)
        _ = ENNReal.ofReal B * ‖φ u‖ₑ * ∫⁻ y : G, ‖K ((y * u)⁻¹ * x)‖ₑ ∂haarMeasure G :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
        _ = ENNReal.ofReal B * ‖φ u‖ₑ * ∫⁻ y : G, ‖K y‖ₑ ∂haarMeasure G := by
            congr 1
            rw [lintegral_mul_right_eq_self (fun z : G ↦ ‖K (z⁻¹ * x)‖ₑ) u,
              lintegral_inv_eq_self (μ := haarMeasure G) (fun z : G ↦ ‖K (z * x)‖ₑ)]
            exact lintegral_mul_right_eq_self (fun z : G ↦ ‖K z‖ₑ) x
    calc ∫⁻ u : G, ∫⁻ y : G, ‖f y * φ u * K ((y * u)⁻¹ * x)‖ₑ ∂haarMeasure G ∂haarMeasure G
      _ ≤ ∫⁻ u : G, ENNReal.ofReal B * ‖φ u‖ₑ * ∫⁻ y : G, ‖K y‖ₑ ∂haarMeasure G ∂haarMeasure G :=
          lintegral_mono hinner
      _ = ENNReal.ofReal B * (∫⁻ y : G, ‖K y‖ₑ ∂haarMeasure G) *
            ∫⁻ u : G, ‖φ u‖ₑ ∂haarMeasure G := by
          simp_rw [mul_right_comm (ENNReal.ofReal B) (‖φ _‖ₑ) (∫⁻ y : G, ‖K y‖ₑ ∂haarMeasure G)]
          exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.2.ne)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.2) hφ.2
  have hint_shear : Integrable (fun q : G × G ↦ f q.1 * φ (q.1⁻¹ * q.2) * K (q.2⁻¹ * x))
      ((haarMeasure G).prod (haarMeasure G)) := by
    have hcomp : (fun q : G × G ↦ f q.1 * φ (q.1⁻¹ * q.2) * K (q.2⁻¹ * x)) ∘ rightShearEquiv =
        fun q : G × G ↦ f q.1 * φ q.2 * K ((q.1 * q.2)⁻¹ * x) := by
      ext ⟨y, u⟩; simp [rightShearEquiv]
    exact (measurePreserving_rightShear.integrable_comp_emb
      rightShearEquiv.measurableEmbedding).mp (hcomp ▸ hint_prod)
  have h1 : haarConv f (haarConv φ K) x =
      ∫ y : G, ∫ u : G, f y * φ u * K ((y * u)⁻¹ * x) ∂haarMeasure G ∂haarMeasure G := by
    rw [haarConv_def]; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [haarConv_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_inv_rev, mul_assoc, mul_assoc]
  have h2 : ∫ y : G, ∫ u : G, f y * φ u * K ((y * u)⁻¹ * x) ∂haarMeasure G ∂haarMeasure G =
      ∫ y : G, ∫ z : G, f y * φ (y⁻¹ * z) * K (z⁻¹ * x) ∂haarMeasure G ∂haarMeasure G := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [← integral_mul_left_eq_self (fun z ↦ f y * φ (y⁻¹ * z) * K (z⁻¹ * x)) y]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [mul_inv_rev])
  rw [h1, h2, integral_integral_swap hint_shear, haarConv_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  rw [haarConv_def, smul_eq_mul, ← integral_mul_const]; simp_rw [smul_eq_mul]

/-- Almost-everywhere associativity of Haar convolution
`haarConv f (haarConv φ K) =ᵐ haarConv (haarConv f φ) K` for any `f ∈ L^p(G)`
($1 \le p \le \infty$) and `φ, K ∈ L^1(G)`. -/
theorem haarConv_assoc_ae {f φ K : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (haarMeasure G)) (hφ : Integrable φ (haarMeasure G))
    (hK : Integrable K (haarMeasure G)) :
    haarConv f (haarConv φ K) =ᵐ[haarMeasure G] haarConv (haarConv f φ) K := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hφK := integrable_haarConv hφ hK
  have hop := DFunLike.congr_fun (haarConvCLMRight_comp hφ hK p) (hf.toLp f)
  filter_upwards [haarConv_right_congr_ae (haarConv φ K) hf.coeFn_toLp.symm,
    haarConvCLMRight_coeFn (haarConv φ K) hφK p (hf.toLp f),
    haarConvCLMRight_coeFn K hK p (haarConvCLMRight φ hφ p (hf.toLp f)),
    haarConv_right_congr_ae K (haarConvCLMRight_coeFn φ hφ p (hf.toLp f)),
    haarConv_right_congr_ae K (haarConv_right_congr_ae φ hf.coeFn_toLp.symm)]
    with x h1 h2 h3 h4 h5
  rw [h1, ← h2, hop, ContinuousLinearMap.comp_apply, h3, h4, h5]

end RightHaarConvolution

section DilatedKernelConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Dilation equivariance of Haar convolution:
`dilatedKernel r (haarConv φ K) = haarConv (dilatedKernel r φ) (dilatedKernel r K)`. -/
theorem dilatedKernel_haarConv {r : ℝ} (hr : 0 < r) (φ K : G → ℂ) :
    dilatedKernel r (haarConv φ K) = haarConv (dilatedKernel r φ) (dilatedKernel r K) := by
  ext x
  have heq := integral_comp_dilation (G := G) hr
    (fun z : G ↦ dilatedKernel r φ z • dilatedKernel r K (z⁻¹ * x))
  have hmul := congrArg (r ^ homDim G • ·) heq
  rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul] at hmul
  rw [dilatedKernel_apply, haarConv_def, haarConv_def, ← hmul, ← integral_const_mul,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hpt : dilation r⁻¹ ((dilation r y)⁻¹ * x) = y⁻¹ * dilation r⁻¹ x := by
    rw [dilation_mul (inv_pos.mpr hr), dilation_inv (inv_pos.mpr hr), dilation_inv_dilation hr]
  simp only [dilatedKernel_apply, smul_eq_mul, dilation_inv_dilation hr, ← Complex.coe_smul, hpt]
  have hrpow : ((r ^ homDim G : ℝ) : ℂ) *
      (((r ^ (-homDim G) : ℝ) : ℂ) * ((r ^ (-homDim G) : ℝ) : ℂ)) =
      ((r ^ (-homDim G) : ℝ) : ℂ) := by
    norm_cast; rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  calc ((r ^ (-homDim G) : ℝ) : ℂ) * (φ y * K (y⁻¹ * dilation r⁻¹ x))
    _ = (((r ^ homDim G : ℝ) : ℂ) *
          (((r ^ (-homDim G) : ℝ) : ℂ) * ((r ^ (-homDim G) : ℝ) : ℂ))) *
          (φ y * K (y⁻¹ * dilation r⁻¹ x)) := by rw [hrpow]
    _ = ((r ^ homDim G : ℝ) : ℂ) * ((((r ^ (-homDim G) : ℝ) : ℂ) * φ y) *
          (((r ^ (-homDim G) : ℝ) : ℂ) * K (y⁻¹ * dilation r⁻¹ x))) := by ring

/-- Scaled change-of-variables formula for right convolution against a dilated kernel:
`haarConv f (dilatedKernel t K) x = ∫ z, K z * f (x * (dilation t z)⁻¹) ∂haarMeasure G`. -/
theorem haarConv_dilatedKernel_eq {t : ℝ} (ht : 0 < t) (f K : G → ℂ) (x : G) :
    haarConv f (dilatedKernel t K) x = ∫ z : G, K z * f (x * (dilation t z)⁻¹) ∂haarMeasure G := by
  rw [haarConv_eq_integral_mul_inv]
  have heq := integral_comp_dilation (G := G) ht (fun y : G ↦ dilatedKernel t K y * f (x * y⁻¹))
  have hmul := congrArg (t ^ homDim G • ·) heq
  rw [smul_smul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul] at hmul
  rw [← hmul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [dilatedKernel_apply, dilation_inv_dilation ht, ← Complex.coe_smul, smul_eq_mul]
  have hrpow : ((t ^ homDim G : ℝ) : ℂ) * ((t ^ (-homDim G) : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, ← mul_assoc, hrpow, one_mul]

/-- The $L^1$ norm of `dilatedKernel r K` is independent of the dilation scale `r > 0`. -/
theorem integral_norm_dilatedKernel {r : ℝ} (hr : 0 < r) (K : G → ℂ) :
    ∫ x : G, ‖dilatedKernel r K x‖ ∂haarMeasure G = ∫ x : G, ‖K x‖ ∂haarMeasure G := by
  have heq := integral_comp_dilation (G := G) hr (fun x : G ↦ ‖dilatedKernel r K x‖)
  have hmul := congrArg (r ^ homDim G • ·) heq
  rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul,
    ← integral_smul] at hmul
  rw [← hmul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [dilatedKernel_apply, dilation_inv_dilation hr, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), smul_eq_mul]
  rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Joint continuity of `(r, x) ↦ dilation r x` on `(0, ∞) × G`. -/
theorem continuousOn_dilation_pair :
    ContinuousOn (fun p : ℝ × G ↦ dilation p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hcoords : ContinuousAt (fun q : ℝ × G ↦ fun i : Fin (dim G) ↦
      q.1 ^ weights (G := G) i * coords q.2 i) p :=
    continuousAt_pi.mpr fun i ↦
      (continuousAt_fst.rpow continuousAt_const (Or.inl hp.1.ne')).mul
        (((continuous_apply i).comp coords.continuous).continuousAt.comp continuousAt_snd)
  exact (coords.symm.continuous.continuousAt.comp hcoords).congr
    (.of_forall fun q ↦ by simp [dilation_def])

/-- Joint `(t, x)`-continuity of `haarConv f (dilatedKernel t K) x` on `(0, ∞) × G` when `f` is
continuous and bounded and `K ∈ L^1(G)`. -/
theorem continuousOn_haarConv_dilatedKernel {f K : G → ℂ} {B : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ y : G, ‖f y‖ ≤ B)
    (hK : Integrable K (haarMeasure G)) :
    ContinuousOn (fun p : ℝ × G ↦ haarConv f (dilatedKernel p.1 K) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have := secondCountableTopology G
  have hs_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set G)) := isOpen_Ioi.prod isOpen_univ
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  let F : ℝ × G → G → ℂ := fun p z ↦ K z * f (p.2 * (dilation p.1 z)⁻¹)
  have hF_at : ContinuousAt (fun p : ℝ × G ↦ ∫ z : G, F p z ∂haarMeasure G) p₀ := by
    refine continuousAt_of_dominated (bound := fun z ↦ ‖K z‖ * B)
      (.of_forall fun p ↦ hK.1.mul
        (hf_cont.comp (continuous_const.mul (continuous_dilation p.1).inv)).aestronglyMeasurable)
      (.of_forall fun p ↦ .of_forall fun z ↦ by
        dsimp only [F]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hf_bd _) (norm_nonneg _))
      (hK.norm.mul_const B) (.of_forall fun z ↦ ?_)
    have hpt : ContinuousAt (fun q : ℝ × G ↦ dilation q.1 q.2) (p₀.1, z) :=
      continuousOn_dilation_pair.continuousAt (hs_open.mem_nhds ⟨hp₀.1, mem_univ z⟩)
    have hpair_at : ContinuousAt (fun p : ℝ × G ↦ (p.1, z)) p₀ :=
      continuousAt_fst.prodMk (continuousAt_const (x := p₀) (y := z))
    have hdil : ContinuousAt (fun p : ℝ × G ↦ dilation p.1 z) p₀ :=
      ContinuousAt.comp (f := fun p : ℝ × G ↦ (p.1, z)) hpt hpair_at
    exact continuousAt_const.mul (hf_cont.continuousAt.comp (continuousAt_snd.mul hdil.inv))
  refine hF_at.congr_of_eventuallyEq ?_
  filter_upwards [hs_open.mem_nhds hp₀] with p hp
  exact haarConv_dilatedKernel_eq hp.1 f K p.2

private theorem continuousAt_enorm_haarConv_dilatedKernel {f K : G → ℂ} {B : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ y : G, ‖f y‖ ≤ B) (hK : Integrable K (haarMeasure G))
    (x : G) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ ↦ ‖haarConv f (dilatedKernel s K) x‖ₑ) t := by
  have hpair : ContinuousAt (fun p : ℝ × G ↦ haarConv f (dilatedKernel p.1 K) p.2) (t, x) :=
    (continuousOn_haarConv_dilatedKernel hf_cont hf_bd hK).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Set.mem_Ioi.mpr ht, Set.mem_univ x⟩)
  have hsx : ContinuousAt (fun s : ℝ ↦ (s, x)) t :=
    continuousAt_id.prodMk (continuousAt_const (x := t) (y := x))
  have hfun : ContinuousAt (fun s : ℝ ↦ haarConv f (dilatedKernel s K) x) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (s, x)) hpair hsx
  exact continuous_eNorm.continuousAt.comp hfun

private theorem tendsto_rat_btwn_left {a t : ℝ} (hat : a < t) :
    ∃ q : ℕ → ℚ, (∀ n, a < q n ∧ (q n : ℝ) ≤ t) ∧ Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) := by
  choose q hq using fun n : ℕ ↦
    exists_rat_btwn (show max a (t - 1 / ((n : ℝ) + 1)) < t from
      max_lt hat (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  have hsub : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmax : Tendsto (fun n : ℕ ↦ max a (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
    simpa [max_eq_right hat.le] using (tendsto_const_nhds (x := a)).max hsub
  exact ⟨q, fun n ↦ ⟨(le_max_left _ _).trans_lt (hq n).1, (hq n).2.le⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmax tendsto_const_nhds
      (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)⟩

/-- Rational reduction of the global maximal operator over `t > 0`. -/
theorem iSup_enorm_haarConv_dilatedKernel_eq_rat {f K : G → ℂ} {B : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ y : G, ‖f y‖ ≤ B)
    (hK : Integrable K (haarMeasure G)) (x : G) :
    (⨆ t : {t : ℝ // 0 < t}, ‖haarConv f (dilatedKernel (t : ℝ) K) x‖ₑ) =
      ⨆ q : {q : ℚ // (0 : ℝ) < q}, ‖haarConv f (dilatedKernel (q : ℝ) K) x‖ₑ := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun q ↦
    le_iSup (fun t : {t : ℝ // 0 < t} ↦ ‖haarConv f (dilatedKernel (t : ℝ) K) x‖ₑ) ⟨q, q.2⟩)
  obtain ⟨q, hq, hq_lim⟩ := tendsto_rat_btwn_left (half_lt_self t.2)
  exact le_of_tendsto
    ((continuousAt_enorm_haarConv_dilatedKernel hf_cont hf_bd hK x t.2).tendsto.comp hq_lim)
    (.of_forall fun n ↦ le_iSup (fun r : {q : ℚ // (0 : ℝ) < q} ↦
      ‖haarConv f (dilatedKernel (r : ℝ) K) x‖ₑ) ⟨q n, (half_pos t.2).trans (hq n).1⟩)

/-- Rational reduction of the dyadic/compact-scale maximal operator over `t ∈ [a, b]`. -/
theorem iSup_enorm_haarConv_dilatedKernel_Icc_eq_rat {f K : G → ℂ} {B a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hf_cont : Continuous f) (hf_bd : ∀ y : G, ‖f y‖ ≤ B)
    (hK : Integrable K (haarMeasure G)) (x : G) :
    (⨆ t : {t : ℝ // t ∈ Set.Icc a b}, ‖haarConv f (dilatedKernel (t : ℝ) K) x‖ₑ) =
      ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc a b}, ‖haarConv f (dilatedKernel (q : ℝ) K) x‖ₑ := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun q ↦
    le_iSup (fun t : {t : ℝ // t ∈ Set.Icc a b} ↦
      ‖haarConv f (dilatedKernel (t : ℝ) K) x‖ₑ) ⟨q, q.2⟩)
  have hcont := continuousAt_enorm_haarConv_dilatedKernel hf_cont hf_bd hK x (ha.trans_le t.2.1)
  have hseq : ∃ q : ℕ → ℚ,
      (∀ n, (q n : ℝ) ∈ Set.Icc a b) ∧ Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    rcases lt_or_eq_of_le t.2.2 with htb | htb
    · choose q hq using fun n : ℕ ↦
        exists_rat_btwn (show (t : ℝ) < min b ((t : ℝ) + 1 / ((n : ℝ) + 1)) from
          lt_min htb (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
      have hadd : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (t : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hmin : Tendsto (fun n : ℕ ↦ min b ((t : ℝ) + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (t : ℝ)) := by
        simpa [min_eq_right htb.le] using (tendsto_const_nhds (x := b)).min hadd
      exact ⟨q, fun n ↦ ⟨t.2.1.trans (hq n).1.le, (hq n).2.le.trans (min_le_left _ _)⟩,
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmin
          (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)⟩
    · obtain ⟨q, hq, hq_lim⟩ := tendsto_rat_btwn_left hab
      exact ⟨q, fun n ↦ ⟨(hq n).1.le, (hq n).2⟩, by rw [htb]; exact hq_lim⟩
  obtain ⟨q, hq_mem, hq_lim⟩ := hseq
  exact le_of_tendsto (hcont.tendsto.comp hq_lim) (.of_forall fun n ↦ le_iSup
    (fun r : {q : ℚ // (q : ℝ) ∈ Set.Icc a b} ↦ ‖haarConv f (dilatedKernel (r : ℝ) K) x‖ₑ)
    ⟨q n, hq_mem n⟩)

/-- Borel measurability of the global dilated maximal function
`x ↦ ⨆ t > 0, ‖haarConv f (dilatedKernel t K) x‖ₑ`. -/
theorem measurable_iSup_enorm_haarConv_dilatedKernel {f K : G → ℂ} {B : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ y : G, ‖f y‖ ≤ B)
    (hK : Integrable K (haarMeasure G)) :
    Measurable (fun x : G ↦
      ⨆ t : {t : ℝ // 0 < t}, ‖haarConv f (dilatedKernel (t : ℝ) K) x‖ₑ) := by
  simp_rw [iSup_enorm_haarConv_dilatedKernel_eq_rat hf_cont hf_bd hK]
  refine Measurable.iSup fun q ↦ (continuous_eNorm.comp ?_).measurable
  exact (continuousOn_haarConv_dilatedKernel hf_cont hf_bd hK).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨q.2, mem_univ x⟩

/-- Borel measurability of the finite-scale dilated maximal function
`x ↦ ⨆ t ∈ [a, b], ‖haarConv f (dilatedKernel t K) x‖ₑ` ($0 < a < b$). -/
theorem measurable_iSup_enorm_haarConv_dilatedKernel_Icc {f K : G → ℂ} {B a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hf_cont : Continuous f) (hf_bd : ∀ y : G, ‖f y‖ ≤ B)
    (hK : Integrable K (haarMeasure G)) :
    Measurable (fun x : G ↦
      ⨆ t : {t : ℝ // t ∈ Set.Icc a b}, ‖haarConv f (dilatedKernel (t : ℝ) K) x‖ₑ) := by
  simp_rw [iSup_enorm_haarConv_dilatedKernel_Icc_eq_rat ha hab hf_cont hf_bd hK]
  refine Measurable.iSup fun q ↦ (continuous_eNorm.comp ?_).measurable
  exact (continuousOn_haarConv_dilatedKernel hf_cont hf_bd hK).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨ha.trans_le q.2.1, mem_univ x⟩

end DilatedKernelConvolution

section SmoothRapidDecayDensity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]

/-- Pointwise product stability of $\mathcal{S}(G)$. -/
theorem IsSmoothRapidDecay.mul {f g : G → ℂ} (hf : IsSmoothRapidDecay f)
    (hg : IsSmoothRapidDecay g) : IsSmoothRapidDecay (fun x : G ↦ f x * g x) := by
  let F := f ∘ (coords (G := G)).symm
  let H := g ∘ (coords (G := G)).symm
  have hcomp : (fun x : G ↦ f x * g x) ∘ (coords (G := G)).symm = fun u ↦ F u * H u := rfl
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) F := (isSmoothRapidDecay_iff.mp hf).1
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) H := (isSmoothRapidDecay_iff.mp hg).1
  refine isSmoothRapidDecay_iff.mpr ⟨hcomp ▸ hf_cd.mul hg_cd, fun k L ↦ ?_⟩
  choose Cf hCf using fun i : ℕ ↦ (isSmoothRapidDecay_iff.mp hf).2 i (max 0 L)
  choose Cg hCg using fun i : ℕ ↦ (isSmoothRapidDecay_iff.mp hg).2 (k - i) 0
  let C : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg i
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ by have := (hCf i).1; have := (hCg i).1; positivity,
    fun x ↦ ?_⟩
  have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
  have hmul := norm_iteratedFDeriv_mul_le hf_cd hg_cd (coords x) (n := k) (by simp)
  refine hmul.trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpow : (1 + homNorm x) ^ (-max 0 L) * (1 + homNorm x) ^ (-(0 : ℝ)) ≤
      (1 + homNorm x) ^ (-L) := by
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [homNorm_nonneg x])
      (neg_le_neg (le_max_right 0 L))
  have h1 := (hCf i).2 x
  have h2 := (hCg i).2 x
  have hCf_nn := (hCf i).1
  have hCg_nn := (hCg i).1
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i F (coords x)‖ *
        ‖iteratedFDeriv ℝ (k - i) H (coords x)‖
    _ ≤ (k.choose i : ℝ) * (Cf i * (1 + homNorm x) ^ (-max 0 L)) *
          (Cg i * (1 + homNorm x) ^ (-(0 : ℝ))) := by gcongr
    _ = ((k.choose i : ℝ) * Cf i * Cg i) *
          ((1 + homNorm x) ^ (-max 0 L) * (1 + homNorm x) ^ (-(0 : ℝ))) := by ring
    _ ≤ ((k.choose i : ℝ) * Cf i * Cg i) * (1 + homNorm x) ^ (-L) := by gcongr

/-- Density of smooth rapid-decay functions $\mathcal{S}(G)$ in $L^p(G)$ ($1 \le p < \infty$):
every $f \in L^p(G)$ can be approximated arbitrarily closely in `eLpNorm` by a function
$\varphi \in \mathcal{S}(G)$. -/
theorem exists_isSmoothRapidDecay_eLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : G → ℂ} (hf : MemLp f p (haarMeasure G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : G → ℂ, IsSmoothRapidDecay φ ∧
      eLpNorm (f - φ) p (haarMeasure G) ≤ ENNReal.ofReal ε := by
  let e : (Fin (dim G) → ℝ) ≃ᵐ G := (coords (G := G)).symm.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume (haarMeasure G) :=
    ⟨coords.symm.continuous.measurable, haarMeasure_def.symm⟩
  obtain ⟨ψ, hψ_supp, hψ_cd, hψ_le⟩ :=
    (hf.comp_measurePreserving he_mp).exist_eLpNorm_sub_le hp_top hp hε
  let φ : G → ℂ := ψ ∘ coords
  have hφ_comp : φ ∘ (coords (G := G)).symm = ψ := by ext u; simp [φ]
  have hφ_srd : IsSmoothRapidDecay φ :=
    isSmoothRapidDecay_of_contDiff_hasCompactSupport (hφ_comp ▸ hψ_cd) (hφ_comp ▸ hψ_supp)
  refine ⟨φ, hφ_srd, ?_⟩
  have hdiff : (f - φ) ∘ e = f ∘ (coords (G := G)).symm - ψ := by ext u; simp [φ, e]
  rw [← eLpNorm_comp_measurePreserving
    (hf.aestronglyMeasurable.sub hφ_srd.continuous.aestronglyMeasurable) he_mp, hdiff]
  exact hψ_le

/-- Sequential $L^p(G)$-approximation ($1 \le p < \infty$) by smooth rapid-decay functions
$\varphi_n \in \mathcal{S}(G)$. -/
theorem exists_seq_isSmoothRapidDecay_tendsto_Lp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (f : Lp ℂ p (haarMeasure G)) :
    ∃ φ : ℕ → G → ℂ, (∀ n : ℕ, IsSmoothRapidDecay (φ n)) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm ((f : G → ℂ) - φ n) p (haarMeasure G)) atTop (𝓝 0) := by
  choose φ hφ_srd hφ_le using fun n : ℕ ↦
    exists_isSmoothRapidDecay_eLpNorm_sub_le hp hp_top (Lp.memLp f)
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hlim0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim0
  exact ⟨φ, hφ_srd, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) hφ_le⟩

/-- Public Schwartz-space bridge on Euclidean homogeneous groups `Multiplicative (Fin d → ℝ)`:
every Euclidean Schwartz function belongs to `IsSmoothRapidDecay`. -/
theorem isSmoothRapidDecay_of_schwartzMap (d : ℕ)
    (φS : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    IsSmoothRapidDecay (G := Multiplicative (Fin d → ℝ))
      (fun x ↦ φS (WithLp.toLp 2 (coords x))) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have hcomp : (fun x : Multiplicative (Fin d → ℝ) ↦ φS (WithLp.toLp 2 (coords x))) ∘
      (coords (G := Multiplicative (Fin d → ℝ))).symm =
      (φS : EuclideanSpace ℝ (Fin d) → ℂ) ∘ L.toContinuousLinearMap := rfl
  refine isSmoothRapidDecay_iff.mpr
    ⟨hcomp ▸ (φS.smooth ⊤).comp L.toContinuousLinearMap.contDiff, fun k Lexp ↦ ?_⟩
  let n := ⌈max 0 Lexp⌉₊; obtain ⟨C₀, hC₀⟩ := φS.decay' 0 k; obtain ⟨Cn, hCn⟩ := φS.decay' n k
  let K := max 0 C₀ + max 0 Cn; let B := 1 + (d : ℝ) * ‖L.symm.toContinuousLinearMap‖
  refine ⟨(2 * B) ^ n * K * ‖L.toContinuousLinearMap‖ ^ k, by positivity, fun x ↦ ?_⟩
  have hderiv_le : ‖iteratedFDeriv ℝ k
      ((fun y : Multiplicative (Fin d → ℝ) ↦ φS (WithLp.toLp 2 (coords y))) ∘
        (coords (G := Multiplicative (Fin d → ℝ))).symm) (coords x)‖ ≤
      ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ *
        ‖L.toContinuousLinearMap‖ ^ k := by
    rw [hcomp, L.toContinuousLinearMap.iteratedFDeriv_comp_right (φS.smooth ⊤) (coords x) (by simp)]
    simpa [Finset.prod_const, Finset.card_univ] using
      (iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ)
        (L (coords x))).norm_compContinuousLinearMap_le (fun _ ↦ L.toContinuousLinearMap)
  have hhn : homNorm x ≤ (d : ℝ) * ‖L.symm.toContinuousLinearMap‖ * ‖L (coords x)‖ := by
    have hraw : rawHomNorm x = ∑ i : Fin d, |coords x i| := by
      rw [rawHomNorm_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        change |coords x i| ^ ((1 : ℝ)⁻¹) = |coords x i|; simp
    have hinv : rawHomNorm x⁻¹ = rawHomNorm x := by
      rw [rawHomNorm_def, rawHomNorm_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        change |-coords x i| ^ ((1 : ℝ)⁻¹) = |coords x i| ^ ((1 : ℝ)⁻¹); simp
    rw [homNorm_def, hinv, show (rawHomNorm x + rawHomNorm x) / 2 = rawHomNorm x by ring, hraw]
    refine (Finset.sum_le_sum fun i _ ↦ (show |coords x i| ≤ ‖coords x‖ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (coords x) i).trans
        ((show ‖coords x‖ = ‖L.symm (L (coords x))‖ by simp) ▸
          L.symm.toContinuousLinearMap.le_opNorm _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]; rfl
  have h1x_le : 1 + homNorm x ≤ B * (1 + ‖L (coords x)‖) := by
    have : 0 ≤ (d : ℝ) * ‖L.symm.toContinuousLinearMap‖ := by positivity
    dsimp [B]; nlinarith [norm_nonneg (L (coords x))]
  have hpow_le : (1 + homNorm x) ^ (n : ℝ) ≤ (2 * B) ^ n * (1 + ‖L (coords x)‖ ^ n) := by
    rw [Real.rpow_natCast]
    have h2 : (1 + ‖L (coords x)‖) ^ n ≤ 2 ^ n * (1 + ‖L (coords x)‖ ^ n) := by
      refine (pow_le_pow_left₀ (by positivity)
        (show 1 + ‖L (coords x)‖ ≤ 2 * max 1 ‖L (coords x)‖ by
          linarith [le_max_left 1 ‖L (coords x)‖, le_max_right 1 ‖L (coords x)‖]) n).trans ?_
      rw [mul_pow]; gcongr; rcases le_total 1 ‖L (coords x)‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg (L (coords x))) n]
    have h1 := pow_le_pow_left₀ (by linarith [homNorm_nonneg x]) h1x_le n
    rw [mul_pow] at h1 ⊢; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ B) n]
  have hdecay : (1 + ‖L (coords x)‖ ^ n) *
      ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ ≤ K := by
    have h0' : ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ ≤ C₀ := by
      have h := hC₀ (L (coords x)); rw [pow_zero, one_mul] at h; exact h
    have hn' : ‖L (coords x)‖ ^ n *
        ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ ≤ Cn :=
      hCn (L (coords x))
    dsimp [K]; linarith [le_max_right 0 C₀, le_max_right 0 Cn]
  have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
  have hmul : (1 + homNorm x) ^ (n : ℝ) * ‖iteratedFDeriv ℝ k
      ((fun y : Multiplicative (Fin d → ℝ) ↦ φS (WithLp.toLp 2 (coords y))) ∘
        (coords (G := Multiplicative (Fin d → ℝ))).symm) (coords x)‖ ≤
      (2 * B) ^ n * K * ‖L.toContinuousLinearMap‖ ^ k :=
    (mul_le_mul hpow_le hderiv_le (norm_nonneg _) (by positivity)).trans
      (by calc _ = (2 * B) ^ n * ((1 + ‖L (coords x)‖ ^ n) *
            ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖) *
            ‖L.toContinuousLinearMap‖ ^ k := by ring
          _ ≤ _ := by gcongr)
  have hexp : (1 + homNorm x) ^ (-((n : ℝ))) ≤ (1 + homNorm x) ^ (-Lexp) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [homNorm_nonneg x])
      (neg_le_neg ((le_max_right 0 Lexp).trans (Nat.le_ceil _)))
  calc ‖iteratedFDeriv ℝ k _ (coords x)‖
    _ = (1 + homNorm x) ^ (-((n : ℝ))) * ((1 + homNorm x) ^ (n : ℝ) *
          ‖iteratedFDeriv ℝ k _ (coords x)‖) := by
        rw [← mul_assoc, ← Real.rpow_add h1x_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ ((2 * B) ^ n * K * ‖L.toContinuousLinearMap‖ ^ k) * (1 + homNorm x) ^ (-Lexp) :=
        ((mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg h1x_pos.le _)).trans
          (mul_le_mul_of_nonneg_right hexp (by positivity))).trans_eq (mul_comm _ _)

end SmoothRapidDecayDensity

end HomogeneousGroup
