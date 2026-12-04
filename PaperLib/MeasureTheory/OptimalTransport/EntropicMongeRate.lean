module

public import PaperLib.MeasureTheory.OptimalTransport.CostRegularizedTransport
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
import TauCeti.MeasureTheory.OptimalTransport.Entropic.ZeroTemperature

/-!
# Entropic Monge Map Zero-Temperature Convergence

Paper-independent zero-temperature convergence results for inner-product entropic optimal
transport on finite-dimensional real inner-product spaces:

- Inner-product Sinkhorn potential pairs `MeasureTheory.IsInnerProductSinkhornPair` and the
  barycentric representation `-gradient f u = ∫ exp((f u + g v + ⟨u, v⟩)/ε') • v dν`.
- Finite-KL block approximations of couplings on compactly supported measures
  (`MeasureTheory.exists_isCoupling_klDiv_ne_top_integral_le`).
- Unconditional $L^2(\mu)$ zero-temperature convergence of the inner-product entropic Monge map
  $-\nabla f_{\varepsilon'}$ to the Brenier map $S_0$ as $\varepsilon' \to 0^+$
  (`MeasureTheory.tendsto_entropic_monge_map_inner_prod`).

## Main declarations

- `MeasureTheory.IsInnerProductSinkhornPair`, `MeasureTheory.isInnerProductSinkhornPair_iff`,
  `MeasureTheory.exists_isInnerProductSinkhornPair_dirac_zero`,
  `MeasureTheory.exists_isInnerProductSinkhornPair_fin_one_witness`
- `MeasureTheory.exists_isCoupling_klDiv_ne_top_integral_le`
- `MeasureTheory.tendsto_entropic_monge_map_inner_prod`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Gradient NNReal RealInnerProductSpace

namespace MeasureTheory

section SinkhornPair

/-- A pair `(f, g)` of inner-product Sinkhorn potentials between `μ` and `ν` at entropic
regularization `ε' > 0`, solving `f(u) = -ε' log ∫ exp((g(v) + ⟨u, v⟩)/ε') dν(v)` and
generating a Gibbs coupling `γ = (μ ⊗ ν) · exp((f(u) + g(v) + ⟨u, v⟩)/ε')` in `Π(μ, ν)`. -/
structure IsInnerProductSinkhornPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ε' : ℝ) (μ ν : Measure E) (f g : E → ℝ) : Prop where
  eps_pos : 0 < ε'
  f_diff : Differentiable ℝ f
  g_meas : Measurable g
  f_int : Integrable f μ
  g_int : Integrable g ν
  exp_g_int : Integrable (fun v ↦ Real.exp (g v / ε')) ν
  schroedinger_relation :
    ∀ u : E, f u = -ε' * Real.log (∫ v, Real.exp ((g v + ⟪u, v⟫) / ε') ∂ν)
  isCoupling_gibbs :
    TauCeti.IsCoupling
      ((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((f z.1 + g z.2 + ⟪z.1, z.2⟫) / ε')))
      μ ν

/-- Unfolding equivalence for `MeasureTheory.IsInnerProductSinkhornPair`. -/
theorem isInnerProductSinkhornPair_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ε' : ℝ) (μ ν : Measure E) (f g : E → ℝ) :
    IsInnerProductSinkhornPair ε' μ ν f g ↔
      0 < ε' ∧ Differentiable ℝ f ∧ Measurable g ∧ Integrable f μ ∧ Integrable g ν ∧
        Integrable (fun v ↦ Real.exp (g v / ε')) ν ∧
        (∀ u : E, f u = -ε' * Real.log (∫ v, Real.exp ((g v + ⟪u, v⟫) / ε') ∂ν)) ∧
        TauCeti.IsCoupling
          ((μ.prod ν).withDensity fun z ↦
            ENNReal.ofReal (Real.exp ((f z.1 + g z.2 + ⟪z.1, z.2⟫) / ε')))
          μ ν :=
  ⟨fun h ↦ ⟨h.eps_pos, h.f_diff, h.g_meas, h.f_int, h.g_int, h.exp_g_int,
      h.schroedinger_relation, h.isCoupling_gibbs⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Existence of an inner-product Sinkhorn potential pair `(0, 0)` between Dirac measures at `0`. -/
theorem exists_isInnerProductSinkhornPair_dirac_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [OpensMeasurableSpace (E × E)]
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ f g : E → ℝ, IsInnerProductSinkhornPair ε' (Measure.dirac 0) (Measure.dirac 0) f g := by
  refine ⟨0, 0, hε', differentiable_const 0, measurable_const, integrable_dirac (by norm_num),
    integrable_dirac (by norm_num), integrable_dirac (by norm_num), ?_, ?_⟩
  · intro u
    simp
  · have hdens : ((Measure.dirac (0 : E)).prod (Measure.dirac (0 : E))).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp ((0 + 0 + ⟪z.1, z.2⟫) / ε'))) =
        Measure.dirac (0, 0) := by
      rw [Measure.dirac_prod_dirac]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      have hmeas_ind : Measurable
          (s.indicator fun z : E × E ↦ ENNReal.ofReal (Real.exp (⟪z.1, z.2⟫ / ε'))) :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            ((continuous_fst.inner continuous_snd).measurable.div_const ε'))).indicator hs
      have heq : (fun z : E × E ↦ ENNReal.ofReal (Real.exp ((0 + 0 + ⟪z.1, z.2⟫) / ε'))) =
          fun z : E × E ↦ ENNReal.ofReal (Real.exp (⟪z.1, z.2⟫ / ε')) := by
        ext z; simp
      rw [heq, lintegral_dirac' _ hmeas_ind]
      by_cases h0 : ((0 : E), (0 : E)) ∈ s
      · simp [h0, ENNReal.ofReal_one]
      · simp [h0]
    rw [show (fun z : E × E ↦
        ENNReal.ofReal (Real.exp (((0 : E → ℝ) z.1 + (0 : E → ℝ) z.2 + ⟪z.1, z.2⟫) / ε'))) =
        fun z : E × E ↦ ENNReal.ofReal (Real.exp ((0 + 0 + ⟪z.1, z.2⟫) / ε')) from rfl, hdens]
    exact TauCeti.isCoupling_dirac_dirac (0 : E) (0 : E)

/-- Non-trivial witness for `MeasureTheory.IsInnerProductSinkhornPair` on
`EuclideanSpace ℝ (Fin 1)` with distinct nonzero Dirac marginals and affine potential
`f(u) = -⟪u, v₀⟫`. -/
theorem exists_isInnerProductSinkhornPair_fin_one_witness {ε' : ℝ} (hε' : 0 < ε') :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 1))) (f g : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsInnerProductSinkhornPair ε' μ ν f g ∧ f ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin 1)
  let u₀ : E := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let v₀ : E := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  let f : E → ℝ := fun u ↦ -⟪u, v₀⟫
  have hf_eq_clm : f = fun u ↦ -innerSL ℝ v₀ u := by
    ext u; simp [f, real_inner_comm]
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq_clm]
    exact (innerSL ℝ v₀).differentiable.neg
  have hf_ne : f ≠ 0 := by
    intro h0
    have hu : f u₀ = 0 := congrFun h0 u₀
    simp only [f, u₀, v₀] at hu
    rw [PiLp.inner_apply] at hu
    simp at hu
  refine ⟨Measure.dirac u₀, Measure.dirac v₀, f, 0,
    ⟨hε', hf_diff, measurable_const, integrable_dirac (by norm_num),
      integrable_dirac (by norm_num), integrable_dirac (by norm_num), ?_, ?_⟩, hf_ne⟩
  · intro u
    simp only [Pi.zero_apply, zero_add]
    have hlog : Real.log (∫ v, Real.exp (⟪u, v⟫ / ε') ∂Measure.dirac v₀) = ⟪u, v₀⟫ / ε' := by
      rw [integral_dirac, Real.log_exp]
    rw [hlog]
    dsimp [f]
    field_simp [hε'.ne']
  · have hdens : ((Measure.dirac u₀).prod (Measure.dirac v₀)).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp ((f z.1 + (0 : E → ℝ) z.2 + ⟪z.1, z.2⟫) / ε'))) =
        Measure.dirac (u₀, v₀) := by
      rw [Measure.dirac_prod_dirac]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      have hmeas_ind : Measurable
          (s.indicator fun z : E × E ↦
            ENNReal.ofReal (Real.exp ((f z.1 + 0 + ⟪z.1, z.2⟫) / ε'))) :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (((hf_diff.continuous.comp continuous_fst).add continuous_const |>.add
              (continuous_fst.inner continuous_snd)).measurable.div_const ε'))).indicator hs
      rw [show (fun z : E × E ↦
          ENNReal.ofReal (Real.exp ((f z.1 + (0 : E → ℝ) z.2 + ⟪z.1, z.2⟫) / ε'))) =
          fun z : E × E ↦ ENNReal.ofReal (Real.exp ((f z.1 + 0 + ⟪z.1, z.2⟫) / ε')) from rfl,
        lintegral_dirac' _ hmeas_ind]
      by_cases h0 : (u₀, v₀) ∈ s
      · simp [h0, f, ENNReal.ofReal_one]
      · simp [h0]
    rw [hdens]
    exact TauCeti.isCoupling_dirac_dirac u₀ v₀

private theorem integrable_exp_inner_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ε' : ℝ} (hε' : 0 < ε') {ν : Measure E}
    {K₂ : Set E} (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ᶜ = 0)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (fun v ↦ Real.exp (g v / ε')) ν)
    (u : E) :
    Integrable (fun v ↦ Real.exp ((g v + ⟪u, v⟫) / ε')) ν := by
  obtain ⟨R, _, hR⟩ := hK₂.isBounded.exists_pos_norm_le
  let C_u : ℝ := Real.exp ((‖u‖ * R) / ε')
  let bound : E → ℝ := K₂.indicator fun v ↦ C_u * Real.exp (g v / ε')
  have hmeas : AEStronglyMeasurable (fun v : E ↦ Real.exp ((g v + ⟪u, v⟫) / ε')) ν :=
    (Real.continuous_exp.measurable.comp
      ((hg_meas.add ((continuous_const.inner continuous_id).measurable)).div_const
        ε')).aestronglyMeasurable
  have hbound_int : Integrable bound ν :=
    (hg_int.const_mul C_u).indicator hK₂.measurableSet
  refine hbound_int.mono' hmeas ?_
  filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
  change v ∈ K₂ at hv
  simp only [bound, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Set.indicator_of_mem hv, C_u]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hip : ⟪u, v⟫ ≤ ‖u‖ * R :=
    (real_inner_le_norm u v).trans (mul_le_mul_of_nonneg_left (hR v hv) (norm_nonneg u))
  rw [← add_div, add_comm]
  exact div_le_div_of_nonneg_right (add_le_add_left hip (g v)) hε'.le

private theorem hasFDerivAt_int_exp_inner_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ε' : ℝ} (hε' : 0 < ε') {ν : Measure E}
    {K₂ : Set E} (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ᶜ = 0)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (fun v ↦ Real.exp (g v / ε')) ν)
    (u₀ : E) :
    HasFDerivAt (fun u ↦ ∫ v, Real.exp ((g v + ⟪u, v⟫) / ε') ∂ν)
      ((ε'⁻¹) • innerSL ℝ (∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν)) u₀ := by
  let F : E → E → ℝ := fun u v ↦ Real.exp ((g v + ⟪u, v⟫) / ε')
  let F' : E → E → E →L[ℝ] ℝ := fun u v ↦
    (Real.exp ((g v + ⟪u, v⟫) / ε') * ε'⁻¹) • innerSL ℝ v
  obtain ⟨R, _, hR⟩ := hK₂.isBounded.exists_pos_norm_le
  let C_ball : ℝ := Real.exp (((‖u₀‖ + 1) * R) / ε') * ε'⁻¹ * R
  let bound : E → ℝ := K₂.indicator fun v ↦ C_ball * Real.exp (g v / ε')
  have hF_meas : ∀ u : E, AEStronglyMeasurable (F u) ν := fun u ↦
    (Real.continuous_exp.measurable.comp
      ((hg_meas.add ((continuous_const.inner continuous_id).measurable)).div_const
        ε')).aestronglyMeasurable
  have hbound_int : Integrable bound ν :=
    (hg_int.const_mul C_ball).indicator hK₂.measurableSet
  have hF_int : Integrable (F u₀) ν :=
    integrable_exp_inner_of_isCompact hε' hK₂ hνK₂ hg_meas hg_int u₀
  have hF'_meas : AEStronglyMeasurable (F' u₀) ν :=
    ((hF_meas u₀).mul_const ε'⁻¹).smul (innerSL ℝ).continuous.aestronglyMeasurable
  have h_bound : ∀ᵐ v ∂ν, ∀ u ∈ Metric.ball u₀ 1, ‖F' u v‖ ≤ bound v := by
    filter_upwards [mem_ae_iff.mpr hνK₂] with v hv u hu
    change v ∈ K₂ at hv
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have hd : dist u u₀ < 1 := Metric.mem_ball.mp hu
      rw [dist_eq_norm] at hd
      linarith [norm_sub_norm_le u u₀]
    have hip : ⟪u, v⟫ ≤ (‖u₀‖ + 1) * R :=
      (real_inner_le_norm u v).trans
        (mul_le_mul hu_norm (hR v hv) (norm_nonneg v) (by positivity))
    have hexp_le : Real.exp ((g v + ⟪u, v⟫) / ε') ≤
        Real.exp (((‖u₀‖ + 1) * R) / ε') * Real.exp (g v / ε') := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← add_div, add_comm]
      exact div_le_div_of_nonneg_right (add_le_add_left hip (g v)) hε'.le
    have hinner_norm : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦
        abs_real_inner_le_norm v w
    simp only [F', bound, norm_smul, Real.norm_eq_abs, Set.indicator_of_mem hv, C_ball]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hε')]
    calc
      Real.exp ((g v + ⟪u, v⟫) / ε') * ε'⁻¹ * ‖innerSL ℝ v‖
          ≤ Real.exp (((‖u₀‖ + 1) * R) / ε') * Real.exp (g v / ε') * ε'⁻¹ * R := by
        gcongr
        exact hinner_norm.trans (hR v hv)
      _ = Real.exp (((‖u₀‖ + 1) * R) / ε') * ε'⁻¹ * R * Real.exp (g v / ε') := by ring
  have h_diff : ∀ᵐ v ∂ν, ∀ u ∈ Metric.ball u₀ 1, HasFDerivAt (F · v) (F' u v) u := by
    refine Eventually.of_forall fun v u _ ↦ ?_
    have hlin : HasFDerivAt (fun w : E ↦ (g v + ⟪w, v⟫) / ε') ((ε'⁻¹) • innerSL ℝ v) u := by
      have h1 : HasFDerivAt (fun w : E ↦ ⟪w, v⟫) (innerSL ℝ v) u := by
        simpa [real_inner_comm] using (innerSL ℝ v).hasFDerivAt (x := u)
      simpa [div_eq_inv_mul, mul_comm] using (h1.const_add (g v)).const_mul ε'⁻¹
    have hexp := (Real.hasDerivAt_exp ((g v + ⟪u, v⟫) / ε')).comp_hasFDerivAt u hlin
    have hmul_eq : Real.exp ((g v + ⟪u, v⟫) / ε') • ((ε'⁻¹) • innerSL ℝ v) = F' u v := by
      rw [smul_smul]
    rwa [hmul_eq] at hexp
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds u₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  have hF'_int : Integrable (F' u₀) ν :=
    hbound_int.mono' hF'_meas (h_bound.mono fun _ hv ↦ hv u₀ (Metric.mem_ball_self zero_lt_one))
  have hy_int : Integrable (fun v : E ↦ Real.exp ((g v + ⟪u₀, v⟫) / ε') • v) ν := by
    refine (hF_int.mul_const R).mono' ((hF_meas u₀).smul aestronglyMeasurable_id) ?_
    filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
    change v ∈ K₂ at hv
    simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hR v hv) (Real.exp_nonneg _)
  have hL_eq : (∫ v, F' u₀ v ∂ν) =
      (ε'⁻¹) • innerSL ℝ (∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν) := by
    ext w
    rw [ContinuousLinearMap.integral_apply hF'_int]
    simp only [F', smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hrew : (fun v : E ↦ Real.exp ((g v + ⟪u₀, v⟫) / ε') * ε'⁻¹ * ⟪v, w⟫) =
        fun v : E ↦ ε'⁻¹ * ⟪w, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v⟫ := by
      ext v
      rw [real_inner_smul_right, real_inner_comm w v]
      ring
    have heq_int :
        (∫ v, ε'⁻¹ * ⟪w, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v⟫ ∂ν) =
          ε'⁻¹ * ∫ v, ⟪w, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v⟫ ∂ν :=
      integral_const_mul ε'⁻¹ _
    rw [hrew, heq_int]
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ w) hy_int
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm, real_inner_comm]
  rwa [hL_eq] at hint_deriv

private theorem neg_gradient_sinkhorn_eq_barycentric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ε' : ℝ} {μ ν : Measure E} [IsProbabilityMeasure ν]
    {K₂ : Set E} (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ᶜ = 0)
    {f g : E → ℝ} (hpair : IsInnerProductSinkhornPair ε' μ ν f g) (u₀ : E) :
    (∫ v, Real.exp ((f u₀ + g v + ⟪u₀, v⟫) / ε') ∂ν) = 1 ∧
      -gradient f u₀ = ∫ v, Real.exp ((f u₀ + g v + ⟪u₀, v⟫) / ε') • v ∂ν := by
  have hI_der := hasFDerivAt_int_exp_inner_of_isCompact hpair.eps_pos hK₂ hνK₂ hpair.g_meas
    hpair.exp_g_int u₀
  have hI_int := integrable_exp_inner_of_isCompact hpair.eps_pos hK₂ hνK₂ hpair.g_meas
    hpair.exp_g_int u₀
  let I : E → ℝ := fun u ↦ ∫ v, Real.exp ((g v + ⟪u, v⟫) / ε') ∂ν
  have hI_pos : 0 < I u₀ := by
    have hpos : ∀ v, 0 < Real.exp ((g v + ⟪u₀, v⟫) / ε') := fun _ ↦ Real.exp_pos _
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ (hpos v).le) hI_int]
    have hsupp : Function.support (fun v ↦ Real.exp ((g v + ⟪u₀, v⟫) / ε')) = univ := by
      ext v; simp [(hpos v).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hexp_f : Real.exp (f u₀ / ε') = (I u₀)⁻¹ := by
    rw [hpair.schroedinger_relation u₀]
    have harg : -ε' * Real.log (I u₀) / ε' = -Real.log (I u₀) := by
      field_simp [hpair.eps_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log hI_pos]
  have hsplit : ∀ v : E, Real.exp ((f u₀ + g v + ⟪u₀, v⟫) / ε') =
      (I u₀)⁻¹ * Real.exp ((g v + ⟪u₀, v⟫) / ε') := by
    intro v
    rw [← hexp_f, ← Real.exp_add]
    congr 1
    ring
  have hmass : (∫ v, Real.exp ((f u₀ + g v + ⟪u₀, v⟫) / ε') ∂ν) = 1 := by
    simp_rw [hsplit]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hI_pos.ne'
  have hlog := (Real.hasDerivAt_log hI_pos.ne').comp_hasFDerivAt u₀ hI_der
  have hf_eq : f = fun u ↦ -ε' * Real.log (I u) := funext hpair.schroedinger_relation
  have hcoeff : -ε' * (I u₀)⁻¹ * ε'⁻¹ = -(I u₀)⁻¹ := by
    field_simp [hpair.eps_pos.ne']
  have hf_der : HasFDerivAt f
      ((-(I u₀)⁻¹) • innerSL ℝ (∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν)) u₀ := by
    rw [hf_eq]
    have hmul := hlog.const_mul (-ε')
    have hsmul_eq : (-ε') • ((I u₀)⁻¹ • (ε'⁻¹) •
        innerSL ℝ (∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν)) =
        (-(I u₀)⁻¹) • innerSL ℝ (∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν) := by
      rw [smul_smul, smul_smul, hcoeff]
    rwa [hsmul_eq] at hmul
  have hgrad : gradient f u₀ =
      -((I u₀)⁻¹ • ∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν) := by
    have hlin : innerSL ℝ (-((I u₀)⁻¹ • ∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν)) =
        (-(I u₀)⁻¹) • innerSL ℝ (∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν) := by
      rw [map_neg, map_smul, neg_smul]
    have hgrad_at : HasGradientAt f
        (-((I u₀)⁻¹ • ∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν)) u₀ := by
      change HasFDerivAt f
        (innerSL ℝ (-((I u₀)⁻¹ • ∫ v, Real.exp ((g v + ⟪u₀, v⟫) / ε') • v ∂ν))) u₀
      rw [hlin]
      exact hf_der
    exact hgrad_at.gradient
  refine ⟨hmass, ?_⟩
  rw [hgrad, neg_neg]
  simp_rw [hsplit, mul_smul]
  exact (integral_smul (I u₀)⁻¹ (fun v ↦ Real.exp ((g v + ⟪u₀, v⟫) / ε') • v)).symm

end SinkhornPair

section FiniteKLApproximation

private theorem exists_fin_partition_of_isCompact {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (p : E → Fin (n + 1)),
      Measurable p ∧
        (∀ x x', p x = p x' → (x ∈ K ↔ x' ∈ K)) ∧
        (∀ x x', p x = p x' → x ∈ K → dist x x' < 2 * r) := by
  classical
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun c ↦ Metric.ball c r)
    (fun _ ↦ Metric.isOpen_ball) (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self hr⟩)
  let s : Finset E := t
  let n : ℕ := s.card
  let c : Fin n → E := fun i ↦ ((Finset.equivFin s).symm i).1
  let U : Fin n → Set E := fun i ↦ K ∩ Metric.ball (c i) r
  have hU_meas : ∀ i : Fin n, MeasurableSet (U i) := fun i ↦
    hK.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hcov : K ⊆ ⋃ i : Fin n, U i := by
    intro x hx
    have hmem : x ∈ ⋃ y ∈ s, Metric.ball y r := ht_cov hx
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨y, hy_s, hy_ball⟩ := hmem
    refine Set.mem_iUnion.mpr ⟨Finset.equivFin s ⟨y, hy_s⟩, hx, ?_⟩
    simpa [c] using hy_ball
  let S : E → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i : Fin n ↦ x ∈ U i
  let p : E → Fin (n + 1) := fun x ↦
    if hx : (S x).Nonempty then ((S x).min' hx).castSucc else Fin.last n
  have hp_meas : Measurable p := by
    intro B _
    have hpre : p ⁻¹' B = ⋃ j ∈ B, p ⁻¹' {j} := by
      ext x; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ ?_
    induction j using Fin.lastCases with
    | last =>
      have heq : p ⁻¹' {Fin.last n} = (⋃ i : Fin n, U i)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          not_exists, p]
        split_ifs with hx
        · refine ⟨fun h ↦ absurd h (Fin.castSucc_ne_last _), fun hno ↦ ?_⟩
          obtain ⟨i, hi⟩ := hx
          exact absurd (Finset.mem_filter.mp hi).2 (hno i)
        · refine ⟨fun _ i hiU ↦ ?_, fun _ ↦ rfl⟩
          exact hx ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiU⟩⟩
      rw [heq]
      exact (MeasurableSet.iUnion hU_meas).compl
    | cast i =>
      have heq : p ⁻¹' {i.castSucc} = U i ∩ ⋂ (k : Fin n) (_ : k < i), (U k)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, p]
        split_ifs with hx
        · rw [Fin.castSucc_inj]
          constructor
          · intro hmin
            have hi : i ∈ S x := by rw [← hmin]; exact Finset.min'_mem (S x) hx
            refine ⟨(Finset.mem_filter.mp hi).2, fun k hk hku ↦ ?_⟩
            have hk_mem : k ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hku⟩
            have hle : i ≤ k := by rw [← hmin]; exact Finset.min'_le (S x) k hk_mem
            exact not_lt_of_ge hle hk
          · rintro ⟨hiU, hlt⟩
            have hi : i ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiU⟩
            exact le_antisymm (Finset.min'_le (S x) i hi)
              (Finset.le_min' (s := S x) hx i fun k hk ↦ not_lt.mp fun hlt' ↦
                hlt k hlt' (Finset.mem_filter.mp hk).2)
        · refine ⟨fun h ↦ absurd h (Fin.castSucc_ne_last i).symm, fun ⟨hiU, _⟩ ↦ ?_⟩
          exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiU⟩⟩ hx
      rw [heq]
      exact (hU_meas i).inter (MeasurableSet.iInter fun k ↦
        MeasurableSet.iInter fun _ ↦ (hU_meas k).compl)
  refine ⟨n, p, hp_meas, ?_, ?_⟩
  · intro x x' hpx
    have hiff : ∀ z : E, z ∈ K ↔ p z ≠ Fin.last n := by
      intro z
      dsimp only [p]
      split_ifs with hz
      · refine ⟨fun _ ↦ Fin.castSucc_ne_last _, fun _ ↦ ?_⟩
        obtain ⟨i, hi⟩ := hz
        exact (Finset.mem_filter.mp hi).2.1
      · refine ⟨fun hzK ↦ ?_, fun hne ↦ absurd rfl hne⟩
        obtain ⟨i, hiU⟩ := Set.mem_iUnion.mp (hcov hzK)
        exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiU⟩⟩ hz
    rw [hiff x, hiff x', hpx]
  · intro x x' hpx hxK
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hxK)
    have hx_ne : (S x).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let i : Fin n := (S x).min' hx_ne
    have hi_mem : x ∈ U i := (Finset.mem_filter.mp (Finset.min'_mem (S x) hx_ne)).2
    have hpx_val : p x = i.castSucc := by dsimp only [p]; split_ifs; rfl
    have hpx' : p x' = i.castSucc := hpx.symm.trans hpx_val
    dsimp only [p] at hpx'
    split_ifs at hpx' with hx'_ne
    · have hii' : (S x').min' hx'_ne = i := Fin.castSucc_inj.mp hpx'
      have hi'_mem : x' ∈ U i := by
        rw [← hii']
        exact (Finset.mem_filter.mp (Finset.min'_mem (S x') hx'_ne)).2
      calc
        dist x x' ≤ dist x (c i) + dist (c i) x' := dist_triangle _ _ _
        _ = dist x (c i) + dist x' (c i) := by rw [dist_comm (c i) x']
        _ < r + r := add_lt_add hi_mem.2 hi'_mem.2
        _ = 2 * r := by ring
    · exact absurd hpx' (Fin.castSucc_ne_last i).symm

/-- Any coupling `π` of compactly supported probability measures `μ, ν` on metric Borel spaces can
be approximated arbitrarily closely in the expectation of any continuous function `φ` by a coupling
`σ` with finite Kullback–Leibler divergence `klDiv σ (μ ⊗ ν) ≠ ∞`. -/
theorem exists_isCoupling_klDiv_ne_top_integral_le
    {E₁ E₂ : Type*} [MetricSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [MetricSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂] [OpensMeasurableSpace (E₁ × E₂)]
    {μ : Measure E₁} [IsProbabilityMeasure μ] {K₁ : Set E₁} (hK₁ : IsCompact K₁) (hμK₁ : μ K₁ᶜ = 0)
    {ν : Measure E₂} {K₂ : Set E₂} (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ᶜ = 0)
    {π : Measure (E₁ × E₂)} (hπ : TauCeti.IsCoupling π μ ν)
    {φ : E₁ × E₂ → ℝ} (hφ : Continuous φ) {η : ℝ} (hη : 0 < η) :
    ∃ σ : Measure (E₁ × E₂),
      TauCeti.IsCoupling σ μ ν ∧
      InformationTheory.klDiv σ (μ.prod ν) ≠ ∞ ∧
      ∫ z, φ z ∂σ ≤ ∫ z, φ z ∂π + η := by
  classical
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hK_prod : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  obtain ⟨M, _, hM⟩ := (hK_prod.image hφ).isBounded.exists_pos_norm_le
  have huc : UniformContinuousOn φ (K₁ ×ˢ K₂) :=
    hK_prod.uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  have hr_pos : 0 < δ / 2 := half_pos hδ_pos
  obtain ⟨n, p, hp_meas, hp_mem, hp_dist⟩ := exists_fin_partition_of_isCompact hK₁ hr_pos
  obtain ⟨m, q, hq_meas, hq_mem, hq_dist⟩ := exists_fin_partition_of_isCompact hK₂ hr_pos
  let c : E₁ × E₂ → ℝ≥0∞ := fun z ↦
    if z ∈ K₁ ×ˢ K₂ then ENNReal.ofReal (φ z + M) else 0
  have hc_osc : ∀ x x' y y', p x = p x' → q y = q y' →
      c (x, y) ≤ c (x', y') + ENNReal.ofReal η := by
    intro x x' y y' hpx hqy
    by_cases hxy : (x, y) ∈ K₁ ×ˢ K₂
    · have hx'K : x' ∈ K₁ := (hp_mem x x' hpx).mp hxy.1
      have hy'K : y' ∈ K₂ := (hq_mem y y' hqy).mp hxy.2
      have hxy' : (x', y') ∈ K₁ ×ˢ K₂ := ⟨hx'K, hy'K⟩
      have hdx : dist x x' < 2 * (δ / 2) := hp_dist x x' hpx hxy.1
      have hdy : dist y y' < 2 * (δ / 2) := hq_dist y y' hqy hxy.2
      have hdist : dist (x, y) (x', y') < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by linarith, by linarith⟩
      have hφ_diff : dist (φ (x, y)) (φ (x', y')) < η := hδ (x, y) hxy (x', y') hxy' hdist
      have hle : φ (x, y) + M ≤ φ (x', y') + M + η := by
        rw [Real.dist_eq, abs_lt] at hφ_diff
        linarith
      simp only [c, hxy, hxy', ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le)
    · simp only [c, hxy, ↓reduceIte]
      positivity
  obtain ⟨σ, hσ_coup, hσ_kl, hσ_le⟩ :=
    hπ.exists_isCoupling_klDiv_ne_top_lintegral_le hp_meas hq_meas hc_osc
  have : IsProbabilityMeasure σ := hσ_coup.isProbabilityMeasure
  refine ⟨σ, hσ_coup, hσ_kl, ?_⟩
  have hsup_eq : ∀ (γ : Measure (E₁ × E₂)), TauCeti.IsCoupling γ μ ν →
      ∀ᵐ z ∂γ, z ∈ K₁ ×ˢ K₂ := by
    intro γ hγ
    have h1 : ∀ᵐ z ∂γ, z.1 ∈ K₁ :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [← Measure.fst, hγ.fst_eq]; exact mem_ae_iff.mpr hμK₁)
    have h2 : ∀ᵐ z ∂γ, z.2 ∈ K₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [← Measure.snd, hγ.snd_eq]; exact mem_ae_iff.mpr hνK₂)
    exact h1.and h2
  have hc_eq : ∀ (γ : Measure (E₁ × E₂)), TauCeti.IsCoupling γ μ ν →
      (∫⁻ z, c z ∂γ) = ENNReal.ofReal (∫ z, φ z ∂γ + M) := by
    intro γ hγ
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hφ_int : Integrable φ γ := by
      refine (integrable_const M).mono' hφ.aestronglyMeasurable ?_
      filter_upwards [hsup_eq γ hγ] with z hz
      exact hM (φ z) (mem_image_of_mem φ hz)
    have hnonneg : ∀ᵐ z ∂γ, 0 ≤ φ z + M := by
      filter_upwards [hsup_eq γ hγ] with z hz
      have hab : |φ z| ≤ M := hM (φ z) (mem_image_of_mem φ hz)
      linarith [(abs_le.mp hab).1]
    have hae_c : c =ᵐ[γ] fun z ↦ ENNReal.ofReal (φ z + M) := by
      filter_upwards [hsup_eq γ hγ] with z hz
      dsimp only [c]
      split_ifs
      rfl
    have hφM_int : Integrable (fun z ↦ φ z + M) γ := hφ_int.add (integrable_const M)
    rw [lintegral_congr_ae hae_c,
      ← ofReal_integral_eq_lintegral_ofReal hφM_int hnonneg,
      integral_add hφ_int (integrable_const M), integral_const]
    simp
  rw [measure_univ, mul_one, hc_eq σ hσ_coup, hc_eq π hπ, ← ENNReal.ofReal_add _ hη.le] at hσ_le
  · have hnonneg_rhs : 0 ≤ ∫ z, φ z ∂π + M + η := by
      have h1 : -M ≤ ∫ z, φ z ∂π := by
        have hφ_int : Integrable φ π := by
          refine (integrable_const M).mono' hφ.aestronglyMeasurable ?_
          filter_upwards [hsup_eq π hπ] with z hz
          exact hM (φ z) (mem_image_of_mem φ hz)
        calc
          -M = ∫ _, (-M) ∂π := by simp
          _ ≤ ∫ z, φ z ∂π := integral_mono_ae (integrable_const _) hφ_int (by
            filter_upwards [hsup_eq π hπ] with z hz
            exact (abs_le.mp (hM (φ z) (mem_image_of_mem φ hz))).1)
      linarith
    have hreal := (ENNReal.ofReal_le_ofReal_iff hnonneg_rhs).mp hσ_le
    linarith
  · have hφ_int : Integrable φ π := by
      refine (integrable_const M).mono' hφ.aestronglyMeasurable ?_
      filter_upwards [hsup_eq π hπ] with z hz
      exact hM (φ z) (mem_image_of_mem φ hz)
    calc
      0 ≤ ∫ _, (0 : ℝ) ∂π := by simp
      _ ≤ ∫ z, (φ z + M) ∂π := integral_mono_ae (integrable_const _)
        (hφ_int.add (integrable_const M)) (by
          filter_upwards [hsup_eq π hπ] with z hz
          linarith [(abs_le.mp (hM (φ z) (mem_image_of_mem φ hz))).1])
      _ = ∫ z, φ z ∂π + M := by rw [integral_add hφ_int (integrable_const M)]; simp

end FiniteKLApproximation

section EntropicMongeConvergence

private theorem integral_norm_sub_le_gibbs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ε' : ℝ} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K₁ K₂ : Set E} (_hK₁ : IsCompact K₁) (_hμK₁ : μ K₁ᶜ = 0)
    (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ᶜ = 0)
    {f g : E → ℝ} (hpair : IsInnerProductSinkhornPair ε' μ ν f g)
    {S₀ : E → E} (hS₀_meas : Measurable S₀) (hS₀_law : HasLaw S₀ ν μ) :
    (∫ u, ‖-gradient f u - S₀ u‖ ^ 2 ∂μ) ≤
      ∫ z, ‖z.2 - S₀ z.1‖ ^ 2
        ∂((μ.prod ν).withDensity fun z ↦
          ENNReal.ofReal (Real.exp ((f z.1 + g z.2 + ⟪z.1, z.2⟫) / ε'))) := by
  let γ : Measure (E × E) := (μ.prod ν).withDensity fun z ↦
    ENNReal.ofReal (Real.exp ((f z.1 + g z.2 + ⟪z.1, z.2⟫) / ε'))
  have hγ_coup : TauCeti.IsCoupling γ μ ν := hpair.isCoupling_gibbs
  have : IsProbabilityMeasure γ := hγ_coup.isProbabilityMeasure
  obtain ⟨R₂, _, hR₂⟩ := hK₂.isBounded.exists_pos_norm_le
  let p : E → E → ℝ := fun u v ↦ Real.exp ((f u + g v + ⟪u, v⟫) / ε')
  have hp_int : ∀ u : E, Integrable (p u) ν := by
    intro u
    have hrew : p u = fun v ↦ Real.exp (f u / ε') * Real.exp ((g v + ⟪u, v⟫) / ε') := by
      ext v; simp only [p]; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (integrable_exp_inner_of_isCompact hpair.eps_pos hK₂ hνK₂ hpair.g_meas
      hpair.exp_g_int u).const_mul _
  have hpt : ∀ u : E, ‖-gradient f u - S₀ u‖ ^ 2 ≤ ∫ v, ‖v - S₀ u‖ ^ 2 * p u v ∂ν := by
    intro u
    obtain ⟨hmass, hbar⟩ := neg_gradient_sinkhorn_eq_barycentric hK₂ hνK₂ hpair u
    let m : E := -gradient f u
    let w : E := S₀ u
    have hpv_int : Integrable (fun v ↦ p u v • v) ν := by
      refine ((hp_int u).mul_const R₂).mono'
        ((hp_int u).aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
      filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hR₂ v hv) (Real.exp_nonneg _)
    have hpm_int : Integrable (fun v ↦ p u v • m) ν := (hp_int u).smul_const m
    have hdiff_int : Integrable (fun v ↦ ‖v - m‖ ^ 2 * p u v) ν := by
      refine ((hp_int u).const_mul ((R₂ + ‖m‖) ^ 2)).mono' ?_ ?_
      · exact (((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
          (hp_int u).aestronglyMeasurable)
      · filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        have hnm : ‖v - m‖ ≤ R₂ + ‖m‖ :=
          (norm_sub_le v m).trans (add_le_add (hR₂ v hv) le_rfl)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnm 2)
          (Real.exp_nonneg _)
    have hcross_int : Integrable (fun v ↦ 2 * ⟪p u v • v - p u v • m, m - w⟫) ν := by
      have hlin : Integrable (fun v ↦ innerSL ℝ (m - w) (p u v • v - p u v • m)) ν :=
        (innerSL ℝ (m - w)).integrable_comp (hpv_int.sub hpm_int)
      have heq : (fun v ↦ 2 * ⟪p u v • v - p u v • m, m - w⟫) =
          fun v ↦ 2 * innerSL ℝ (m - w) (p u v • v - p u v • m) := by
        ext v; rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact hlin.const_mul 2
    have hconst_int : Integrable (fun v ↦ ‖m - w‖ ^ 2 * p u v) ν :=
      (hp_int u).const_mul _
    have hexpand : (fun v ↦ ‖v - w‖ ^ 2 * p u v) =
        fun v ↦ ‖v - m‖ ^ 2 * p u v + 2 * ⟪p u v • v - p u v • m, m - w⟫ +
          ‖m - w‖ ^ 2 * p u v := by
      ext v
      have hv_split : v - w = (v - m) + (m - w) := by abel
      have hsq : ‖v - w‖ ^ 2 = ‖v - m‖ ^ 2 + 2 * ⟪v - m, m - w⟫ + ‖m - w‖ ^ 2 := by
        rw [hv_split, norm_add_sq_real]
      rw [hsq, ← smul_sub, real_inner_smul_left]
      ring
    have hsum_int : Integrable
        (fun v ↦ ‖v - m‖ ^ 2 * p u v + 2 * ⟪p u v • v - p u v • m, m - w⟫) ν :=
      hdiff_int.add hcross_int
    rw [hexpand, integral_add hsum_int hconst_int, integral_add hdiff_int hcross_int]
    have h1_nn : 0 ≤ ∫ v, ‖v - m‖ ^ 2 * p u v ∂ν :=
      integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    have h2_zero : (∫ v, 2 * ⟪p u v • v - p u v • m, m - w⟫ ∂ν) = 0 := by
      have hrew : (fun v ↦ 2 * ⟪p u v • v - p u v • m, m - w⟫) =
          fun v ↦ 2 * innerSL ℝ (m - w) (p u v • v - p u v • m) := by
        ext v; rw [innerSL_apply_apply, real_inner_comm]
      have hsub_comm :=
        ContinuousLinearMap.integral_comp_comm (innerSL ℝ (m - w)) (hpv_int.sub hpm_int)
      dsimp only [Pi.sub_apply] at hsub_comm
      rw [hrew, integral_const_mul, hsub_comm, integral_sub hpv_int hpm_int,
        integral_smul_const, hmass, ← hbar, one_smul, sub_self, map_zero, mul_zero]
    have h3_eq : (∫ v, ‖m - w‖ ^ 2 * p u v ∂ν) = ‖m - w‖ ^ 2 := by
      rw [integral_const_mul, hmass, mul_one]
    linarith
  have hm_bound : ∀ u : E, ‖-gradient f u‖ ≤ R₂ := by
    intro u
    obtain ⟨hmass, hbar⟩ := neg_gradient_sinkhorn_eq_barycentric hK₂ hνK₂ hpair u
    rw [hbar]
    have hnorm_int : Integrable (fun v ↦ ‖p u v • v‖) ν := by
      refine ((hp_int u).mul_const R₂).mono'
        (((hp_int u).aestronglyMeasurable.smul aestronglyMeasurable_id).norm) ?_
      filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hR₂ v hv) (Real.exp_nonneg _)
    calc
      ‖∫ v, p u v • v ∂ν‖ ≤ ∫ v, ‖p u v • v‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ v, R₂ * p u v ∂ν := by
        refine integral_mono_ae hnorm_int ((hp_int u).const_mul R₂) ?_
        filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hR₂ v hv) (Real.exp_nonneg _)
      _ = R₂ := by rw [integral_const_mul, hmass, mul_one]
  have hS₀_ae_K₂ : ∀ᵐ u ∂μ, S₀ u ∈ K₂ := by
    have hmap : μ (S₀ ⁻¹' K₂ᶜ) = 0 := by
      rw [← Measure.map_apply hS₀_meas hK₂.measurableSet.compl, hS₀_law.map_eq, hνK₂]
    exact mem_ae_iff.mpr hmap
  have hL_meas : Measurable (fun u : E ↦ ‖-gradient f u - S₀ u‖ ^ 2) :=
    ((TauCeti.measurable_gradient f).neg.sub hS₀_meas).norm.pow_const 2
  have hL_int : Integrable (fun u : E ↦ ‖-gradient f u - S₀ u‖ ^ 2) μ := by
    refine (integrable_const ((2 * R₂) ^ 2)).mono' hL_meas.aestronglyMeasurable ?_
    filter_upwards [hS₀_ae_K₂] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖-gradient f u - S₀ u‖ ≤ 2 * R₂ := by
      calc
        ‖-gradient f u - S₀ u‖ ≤ ‖-gradient f u‖ + ‖S₀ u‖ := norm_sub_le _ _
        _ ≤ R₂ + R₂ := add_le_add (hm_bound u) (hR₂ (S₀ u) hu)
        _ = 2 * R₂ := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hR_meas : Measurable (fun z : E × E ↦ ‖z.2 - S₀ z.1‖ ^ 2) :=
    (measurable_snd.sub (hS₀_meas.comp measurable_fst)).norm.pow_const 2
  have hγ_ae : ∀ᵐ z ∂γ, z.2 ∈ K₂ ∧ S₀ z.1 ∈ K₂ := by
    have h1 : ∀ᵐ z ∂γ, z.2 ∈ K₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [← Measure.snd, hγ_coup.snd_eq]; exact mem_ae_iff.mpr hνK₂)
    have h2 : ∀ᵐ z ∂γ, S₀ z.1 ∈ K₂ := by
      refine ae_of_ae_map (p := fun u ↦ S₀ u ∈ K₂) measurable_fst.aemeasurable ?_
      change ∀ᵐ u ∂γ.fst, S₀ u ∈ K₂
      rw [hγ_coup.fst_eq]
      exact hS₀_ae_K₂
    exact h1.and h2
  have hR_int : Integrable (fun z : E × E ↦ ‖z.2 - S₀ z.1‖ ^ 2) γ := by
    refine (integrable_const ((2 * R₂) ^ 2)).mono' hR_meas.aestronglyMeasurable ?_
    filter_upwards [hγ_ae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖z.2 - S₀ z.1‖ ≤ 2 * R₂ := by
      calc
        ‖z.2 - S₀ z.1‖ ≤ ‖z.2‖ + ‖S₀ z.1‖ := norm_sub_le _ _
        _ ≤ R₂ + R₂ := add_le_add (hR₂ z.2 hz.1) (hR₂ (S₀ z.1) hz.2)
        _ = 2 * R₂ := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hp_meas : Measurable (fun z : E × E ↦ ENNReal.ofReal (p z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((((hpair.f_diff.continuous.measurable.comp measurable_fst).add
          (hpair.g_meas.comp measurable_snd)).add
          (continuous_fst.inner continuous_snd).measurable).div_const ε'))
  have hlint_le : (∫⁻ u, ENNReal.ofReal (‖-gradient f u - S₀ u‖ ^ 2) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (‖z.2 - S₀ z.1‖ ^ 2) ∂γ := by
    calc
      (∫⁻ u, ENNReal.ofReal (‖-gradient f u - S₀ u‖ ^ 2) ∂μ)
          ≤ ∫⁻ u, ENNReal.ofReal (∫ v, ‖v - S₀ u‖ ^ 2 * p u v ∂ν) ∂μ :=
        lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hpt u)
      _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (‖v - S₀ u‖ ^ 2 * p u v) ∂ν ∂μ := by
        refine lintegral_congr fun u ↦ ?_
        have hvw_int : Integrable (fun v ↦ ‖v - S₀ u‖ ^ 2 * p u v) ν := by
          refine ((hp_int u).const_mul ((R₂ + ‖S₀ u‖) ^ 2)).mono' ?_ ?_
          · exact (((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
              (hp_int u).aestronglyMeasurable)
          · filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
            have hnm : ‖v - S₀ u‖ ≤ R₂ + ‖S₀ u‖ :=
              (norm_sub_le v (S₀ u)).trans (add_le_add (hR₂ v hv) le_rfl)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnm 2)
              (Real.exp_nonneg _)
        exact ofReal_integral_eq_lintegral_ofReal hvw_int
          (Eventually.of_forall fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (‖v - S₀ u‖ ^ 2) * ENNReal.ofReal (p u v) ∂ν ∂μ := by
        refine lintegral_congr fun u ↦ lintegral_congr fun v ↦
          ENNReal.ofReal_mul (sq_nonneg _)
      _ = ∫⁻ z, ENNReal.ofReal (‖z.2 - S₀ z.1‖ ^ 2) * ENNReal.ofReal (p z.1 z.2) ∂(μ.prod ν) := by
        have hm : Measurable (fun z : E × E ↦
            ENNReal.ofReal (‖z.2 - S₀ z.1‖ ^ 2) * ENNReal.ofReal (p z.1 z.2)) :=
          (ENNReal.measurable_ofReal.comp hR_meas).mul hp_meas
        exact (lintegral_prod _ hm.aemeasurable).symm
      _ = ∫⁻ z, ENNReal.ofReal (‖z.2 - S₀ z.1‖ ^ 2) ∂γ := by
        have hrew : (∫⁻ z, ENNReal.ofReal (‖z.2 - S₀ z.1‖ ^ 2) * ENNReal.ofReal (p z.1 z.2)
              ∂(μ.prod ν)) =
            ∫⁻ z, ENNReal.ofReal (p z.1 z.2) * ENNReal.ofReal (‖z.2 - S₀ z.1‖ ^ 2)
              ∂(μ.prod ν) :=
          lintegral_congr fun z ↦ mul_comm _ _
        rw [hrew]
        exact (lintegral_withDensity_eq_lintegral_mul (μ.prod ν) hp_meas
          (ENNReal.measurable_ofReal.comp hR_meas)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hL_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hR_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlint_le

/-- Unconditional $L^2(\mu)$ convergence of the inner-product entropic Monge map
$-\nabla f_{\varepsilon'}$ to the Brenier optimal transport map $S_0$ as $\varepsilon' \to 0^+$
for compactly supported probability measures $\mu \ll \rho$ and $\nu$ on a finite-dimensional real
inner-product space. -/
theorem tendsto_entropic_monge_map_inner_prod
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ μ ν : Measure E} [ρ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ac : μ ≪ ρ)
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hμK₁ : μ K₁ᶜ = 0)
    (hK₂ : IsCompact K₂) (hνK₂ : ν K₂ᶜ = 0)
    (f_eps g_eps : ℝ → E → ℝ)
    (hpair : ∀ ε' > 0, IsInnerProductSinkhornPair ε' μ ν (f_eps ε') (g_eps ε'))
    {S₀ : E → E} (hS₀_meas : Measurable S₀) (hS₀_law : HasLaw S₀ ν μ)
    (hS₀_opt : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan S₀ μ) μ ν) :
    Tendsto (fun ε' ↦ ∫ u, ‖-gradient (f_eps ε') u - S₀ u‖ ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  let c_real : E × E → ℝ := fun z ↦ ‖z.1 - z.2‖ ^ 2 / 2
  have hc_real_cont : Continuous c_real :=
    (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)
  let γ_meas : ℝ → Measure (E × E) := fun ε' ↦
    (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((f_eps ε' z.1 + g_eps ε' z.2 + ⟪z.1, z.2⟫) / ε'))
  have hγ_coup : ∀ ε' > 0, TauCeti.IsCoupling (γ_meas ε') μ ν :=
    fun ε' hε' ↦ (hpair ε' hε').isCoupling_gibbs
  let γ_prob : ℝ → ProbabilityMeasure (E × E) := fun ε' ↦
    if hε' : 0 < ε' then
      ⟨γ_meas ε', (hγ_coup ε' hε').isProbabilityMeasure⟩
    else
      ⟨TauCeti.graphPlan S₀ μ, inferInstance⟩
  let π₀ : ProbabilityMeasure (E × E) := ⟨TauCeti.graphPlan S₀ μ, inferInstance⟩
  let μ_p : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let ν_p : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  obtain ⟨R₁, _, hR₁⟩ := hK₁.isBounded.exists_pos_norm_le
  obtain ⟨R₂, _, hR₂⟩ := hK₂.isBounded.exists_pos_norm_le
  have hμ_int_sq : Integrable (fun u : E ↦ ‖u‖ ^ 2) μ := by
    refine (integrable_const (R₁ ^ 2)).mono'
      (continuous_norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr hμK₁] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR₁ u hu) 2
  have hν_int_sq : Integrable (fun v : E ↦ ‖v‖ ^ 2) ν := by
    refine (integrable_const (R₂ ^ 2)).mono'
      (continuous_norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr hνK₂] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR₂ v hv) 2
  let B : ℝ := (R₁ + R₂) ^ 2 / 2
  have hB_nn : 0 ≤ B := by positivity
  have hsup_eq : ∀ (γ : Measure (E × E)), TauCeti.IsCoupling γ μ ν →
      ∀ᵐ z ∂γ, z ∈ K₁ ×ˢ K₂ := by
    intro γ hγ
    have h1 : ∀ᵐ z ∂γ, z.1 ∈ K₁ :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [← Measure.fst, hγ.fst_eq]; exact mem_ae_iff.mpr hμK₁)
    have h2 : ∀ᵐ z ∂γ, z.2 ∈ K₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [← Measure.snd, hγ.snd_eq]; exact mem_ae_iff.mpr hνK₂)
    exact h1.and h2
  have hprod_ae : ∀ᵐ z ∂(μ.prod ν), c z ≠ ∞ :=
    (hsup_eq (μ.prod ν) (TauCeti.isCoupling_prod μ ν)).mono fun _ _ ↦ ENNReal.ofReal_ne_top
  have hfin : TauCeti.transportCost c μ ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    refine (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) c).trans ?_
    have hle : ∀ᵐ z ∂(μ.prod ν), c z ≤ ENNReal.ofReal B := by
      filter_upwards [hsup_eq (μ.prod ν) (TauCeti.isCoupling_prod μ ν)] with z ⟨hz1, hz2⟩
      apply ENNReal.ofReal_le_ofReal
      have hn : ‖z.1 - z.2‖ ≤ R₁ + R₂ :=
        (norm_sub_le z.1 z.2).trans (add_le_add (hR₁ z.1 hz1) (hR₂ z.2 hz2))
      dsimp [B]
      nlinarith [norm_nonneg (z.1 - z.2)]
    exact (lintegral_mono_ae hle).trans_eq (by simp)
  have hc_to_real : ∀ (γ : Measure (E × E)), TauCeti.IsCoupling γ μ ν →
      (∫⁻ z, c z ∂γ) = ENNReal.ofReal (∫ z, min (c_real z) B ∂γ) := by
    intro γ hγ
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hmin_cont : Continuous (fun z : E × E ↦ min (c_real z) B) :=
      hc_real_cont.min continuous_const
    have hmin_int : Integrable (fun z : E × E ↦ min (c_real z) B) γ := by
      refine (integrable_const B).mono' hmin_cont.aestronglyMeasurable ?_
      filter_upwards with z
      have h0 : 0 ≤ min (c_real z) B := le_min (div_nonneg (sq_nonneg _) (by norm_num)) hB_nn
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_right _ _
    have hae_eq : c =ᵐ[γ] fun z ↦ ENNReal.ofReal (min (c_real z) B) := by
      filter_upwards [hsup_eq γ hγ] with z ⟨hz1, hz2⟩
      have hn : ‖z.1 - z.2‖ ≤ R₁ + R₂ :=
        (norm_sub_le z.1 z.2).trans (add_le_add (hR₁ z.1 hz1) (hR₂ z.2 hz2))
      have hle : c_real z ≤ B := by
        dsimp [c_real, B]
        nlinarith [norm_nonneg (z.1 - z.2)]
      simp [c, c_real, min_eq_left hle]
    rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal hmin_int (Eventually.of_forall fun z ↦
        le_min (div_nonneg (sq_nonneg _) (by norm_num)) hB_nn)]
  have hc_real_ae_eq : ∀ (γ : Measure (E × E)), TauCeti.IsCoupling γ μ ν →
      (∫ z, min (c_real z) B ∂γ) = ∫ z, c_real z ∂γ := by
    intro γ hγ
    refine integral_congr_ae ?_
    filter_upwards [hsup_eq γ hγ] with z ⟨hz1, hz2⟩
    have hn : ‖z.1 - z.2‖ ≤ R₁ + R₂ :=
      (norm_sub_le z.1 z.2).trans (add_le_add (hR₁ z.1 hz1) (hR₂ z.2 hz2))
    have hle : c_real z ≤ B := by
      dsimp [c_real, B]
      nlinarith [norm_nonneg (z.1 - z.2)]
    exact min_eq_left hle
  have hγ_weak : Tendsto γ_prob (𝓝[>] 0) (𝓝 π₀) := by
    refine Filter.tendsto_of_subseq_tendsto fun ε_seq hε_seq ↦ ?_
    have hε_pos : ∀ᶠ k in atTop, 0 < ε_seq k := hε_seq self_mem_nhdsWithin
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) := hε_seq.mono_right nhdsWithin_le_nhds
    have hK_coup : IsCompact
        {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν} :=
      TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace μ_p ν_p
    have hmem : ∀ k, γ_prob (ε_seq k) ∈
        {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν} := by
      intro k
      change TauCeti.IsCoupling (γ_prob (ε_seq k)).toMeasure μ ν
      by_cases h : 0 < ε_seq k
      · have heq : (γ_prob (ε_seq k)).toMeasure = γ_meas (ε_seq k) := by simp [γ_prob, h]
        rw [heq]
        exact hγ_coup (ε_seq k) h
      · have heq : (γ_prob (ε_seq k)).toMeasure = TauCeti.graphPlan S₀ μ := by simp [γ_prob, h]
        rw [heq]
        exact TauCeti.isCoupling_graphPlan hS₀_law
    obtain ⟨π_lim, hπ_lim_coup, φ, hφ_mono, hφ_tendsto⟩ := hK_coup.tendsto_subseq hmem
    have hopt_lim : TauCeti.IsOptimalCoupling c π_lim.toMeasure μ ν := by
      rw [TauCeti.isOptimalCoupling_iff]
      refine ⟨hπ_lim_coup, fun σ₀ hσ₀ ↦ ?_⟩
      let cb : E × E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun z ↦ min (c_real z) B, hc_real_cont.min continuous_const⟩ (2 * B)
        fun z y ↦ by
          have hz0 : 0 ≤ min (c_real z) B := le_min (div_nonneg (sq_nonneg _) (by norm_num)) hB_nn
          have hy0 : 0 ≤ min (c_real y) B := le_min (div_nonneg (sq_nonneg _) (by norm_num)) hB_nn
          have hzB : min (c_real z) B ≤ B := min_le_right _ _
          have hyB : min (c_real y) B ≤ B := min_le_right _ _
          change dist (min (c_real z) B) (min (c_real y) B) ≤ 2 * B
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith
      have hcb_tendsto : Tendsto (fun k ↦ ∫ z, cb z ∂(γ_prob (ε_seq (φ k))).toMeasure)
          atTop (𝓝 (∫ z, cb z ∂π_lim.toMeasure)) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) cb
      have hsub_le : ∀ η : ℝ, 0 < η → ∫ z, c_real z ∂π_lim.toMeasure ≤ ∫ z, c_real z ∂σ₀ + η := by
        intro η hη
        obtain ⟨σ, hσ_coup, hσ_kl, hσ_int_le⟩ :=
          exists_isCoupling_klDiv_ne_top_integral_le hK₁ hμK₁ hK₂ hνK₂ hσ₀ hc_real_cont hη
        let K_kl : ℝ := (InformationTheory.klDiv σ (μ.prod ν)).toReal
        have hkl_coe : InformationTheory.klDiv σ (μ.prod ν) = ENNReal.ofReal K_kl := by
          rw [ENNReal.ofReal_toReal hσ_kl]
        have hev_le : ∀ᶠ k in atTop,
            ∫ z, cb z ∂(γ_prob (ε_seq (φ k))).toMeasure ≤
              ∫ z, c_real z ∂σ + ε_seq (φ k) * K_kl := by
          filter_upwards [hφ_mono.tendsto_atTop.eventually hε_pos] with k hk
          have hγ_eq : (γ_prob (ε_seq (φ k))).toMeasure = γ_meas (ε_seq (φ k)) := by
            simp [γ_prob, hk]
          rw [hγ_eq]
          let eps : ℝ≥0 := ⟨ε_seq (φ k), hk.le⟩
          have heps_coe : (eps : ℝ) = ε_seq (φ k) := rfl
          have heps_ne : eps ≠ 0 := by
            intro h0
            have := congrArg NNReal.toReal h0
            exact hk.ne' this
          let f_til : E → ℝ := fun u ↦ f_eps (ε_seq (φ k)) u + ‖u‖ ^ 2 / 2
          let g_til : E → ℝ := fun v ↦ g_eps (ε_seq (φ k)) v + ‖v‖ ^ 2 / 2
          have hf_til_int : Integrable f_til μ :=
            (hpair (ε_seq (φ k)) hk).f_int.add (hμ_int_sq.div_const 2)
          have hg_til_int : Integrable g_til ν :=
            (hpair (ε_seq (φ k)) hk).g_int.add (hν_int_sq.div_const 2)
          have hdens_eq : γ_meas (ε_seq (φ k)) = (μ.prod ν).withDensity fun z ↦
              ENNReal.ofReal (Real.exp ((f_til z.1 + g_til z.2 - (c z).toReal) / ↑eps)) := by
            refine withDensity_congr_ae ?_
            filter_upwards with z
            have hc_to : (c z).toReal = ‖z.1 - z.2‖ ^ 2 / 2 :=
              ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (by norm_num))
            have hexp_eq : (f_til z.1 + g_til z.2 - (c z).toReal) / ↑eps =
                (f_eps (ε_seq (φ k)) z.1 + g_eps (ε_seq (φ k)) z.2 + ⟪z.1, z.2⟫) /
                  ε_seq (φ k) := by
              have hsq : ‖z.1 - z.2‖ ^ 2 / 2 =
                  ‖z.1‖ ^ 2 / 2 - ⟪z.1, z.2⟫ + ‖z.2‖ ^ 2 / 2 := by
                rw [norm_sub_sq_real]
                ring
              rw [hc_to, hsq, heps_coe]
              dsimp [f_til, g_til]
              ring
            rw [hexp_eq]
          have hopt_k := (hγ_coup (ε_seq (φ k)) hk)
            |>.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
              TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable hprod_ae
              heps_ne hdens_eq hf_til_int hg_til_int
          have hle_ent : ∫⁻ z, c z ∂γ_meas (ε_seq (φ k)) ≤
              ∫⁻ z, c z ∂σ + ↑eps * InformationTheory.klDiv σ (μ.prod ν) := by
            calc
              ∫⁻ z, c z ∂γ_meas (ε_seq (φ k))
                  ≤ ∫⁻ z, c z ∂γ_meas (ε_seq (φ k)) +
                    ↑eps * InformationTheory.klDiv (γ_meas (ε_seq (φ k))) (μ.prod ν) := le_self_add
              _ = TauCeti.entropicTransportCost c eps μ ν := hopt_k
              _ ≤ ∫⁻ z, c z ∂σ + ↑eps * InformationTheory.klDiv σ (μ.prod ν) :=
                TauCeti.entropicTransportCost_le hσ_coup c eps
          have hcb_lhs : ∫⁻ z, c z ∂γ_meas (ε_seq (φ k)) =
              ENNReal.ofReal (∫ z, cb z ∂γ_meas (ε_seq (φ k))) :=
            hc_to_real _ (hγ_coup (ε_seq (φ k)) hk)
          have hcb_rhs : ∫⁻ z, c z ∂σ = ENNReal.ofReal (∫ z, c_real z ∂σ) := by
            rw [hc_to_real _ hσ_coup, hc_real_ae_eq _ hσ_coup]
          have heps_kl : (↑eps : ℝ≥0∞) * InformationTheory.klDiv σ (μ.prod ν) =
              ENNReal.ofReal (ε_seq (φ k) * K_kl) := by
            rw [hkl_coe, ← ENNReal.ofReal_coe_nnreal, heps_coe, ← ENNReal.ofReal_mul hk.le]
          rw [hcb_lhs, hcb_rhs, heps_kl, ← ENNReal.ofReal_add (integral_nonneg fun z ↦
            div_nonneg (sq_nonneg _) (by norm_num))
            (mul_nonneg hk.le ENNReal.toReal_nonneg)] at hle_ent
          exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg fun z ↦
            div_nonneg (sq_nonneg _) (by norm_num))
            (mul_nonneg hk.le ENNReal.toReal_nonneg))).mp hle_ent
        have hrhs_tendsto : Tendsto (fun k ↦ ∫ z, c_real z ∂σ + ε_seq (φ k) * K_kl)
            atTop (𝓝 (∫ z, c_real z ∂σ + 0 * K_kl)) :=
          tendsto_const_nhds.add ((hε_lim.comp hφ_mono.tendsto_atTop).mul_const K_kl)
        rw [zero_mul, add_zero] at hrhs_tendsto
        have hlim_le : ∫ z, cb z ∂π_lim.toMeasure ≤ ∫ z, c_real z ∂σ :=
          le_of_tendsto_of_tendsto hcb_tendsto hrhs_tendsto hev_le
        have hcb_lim_eq : ∫ z, cb z ∂π_lim.toMeasure = ∫ z, c_real z ∂π_lim.toMeasure :=
          hc_real_ae_eq _ hπ_lim_coup
        linarith
      have hreal_le : ∫ z, c_real z ∂π_lim.toMeasure ≤ ∫ z, c_real z ∂σ₀ :=
        le_of_forall_pos_le_add fun η hη ↦ hsub_le η hη
      rw [hc_to_real _ hπ_lim_coup, hc_to_real _ hσ₀,
        hc_real_ae_eq _ hπ_lim_coup, hc_real_ae_eq _ hσ₀]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have huniq_eq : π_lim.toMeasure = TauCeti.graphPlan S₀ μ :=
      hopt_lim.unique hμ_ac hS₀_opt hfin
    have hprob_eq : π_lim = π₀ := Subtype.ext huniq_eq
    exact ⟨φ, hprob_eq ▸ hφ_tendsto⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hS₀_ae_K₂ : ∀ᵐ u ∂μ, S₀ u ∈ K₂ := by
    have hmap : μ (S₀ ⁻¹' K₂ᶜ) = 0 := by
      rw [← Measure.map_apply hS₀_meas hK₂.measurableSet.compl, hS₀_law.map_eq, hνK₂]
    exact mem_ae_iff.mpr hmap
  have hS₀_memLp : MemLp S₀ (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound hS₀_meas.aestronglyMeasurable R₂ ?_
    filter_upwards [hS₀_ae_K₂] with u hu
    exact hR₂ (S₀ u) hu
  have h8 : 0 < δ / 8 := by linarith
  obtain ⟨h, hh_le, _⟩ := hS₀_memLp.exists_boundedContinuous_integral_rpow_sub_le
    (p := 2) zero_lt_two h8
  let B_h : ℝ := (R₂ + ‖h‖) ^ 2
  let ψ : E × E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ min (‖z.2 - h z.1‖ ^ 2) B_h,
      (((continuous_snd.sub (h.continuous.comp continuous_fst)).norm.pow 2).min
        continuous_const)⟩
    (2 * B_h) fun z y ↦ by
      have hz0 : 0 ≤ min (‖z.2 - h z.1‖ ^ 2) B_h := le_min (sq_nonneg _) (sq_nonneg _)
      have hy0 : 0 ≤ min (‖y.2 - h y.1‖ ^ 2) B_h := le_min (sq_nonneg _) (sq_nonneg _)
      have hzB : min (‖z.2 - h z.1‖ ^ 2) B_h ≤ B_h := min_le_right _ _
      have hyB : min (‖y.2 - h y.1‖ ^ 2) B_h ≤ B_h := min_le_right _ _
      change dist (min (‖z.2 - h z.1‖ ^ 2) B_h) (min (‖y.2 - h y.1‖ ^ 2) B_h) ≤ 2 * B_h
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  have hψ_tendsto : Tendsto (fun ε' ↦ ∫ z, ψ z ∂(γ_prob ε').toMeasure) (𝓝[>] 0)
      (𝓝 (∫ z, ψ z ∂π₀.toMeasure)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hγ_weak) ψ
  have hψ_eq_γ : ∀ ε' > 0,
      ∀ᵐ z ∂(γ_meas ε'), ψ z = ‖z.2 - h z.1‖ ^ 2 := by
    intro ε' hε'
    have h1 : ∀ᵐ z ∂(γ_meas ε'), z.2 ∈ K₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [← Measure.snd, (hγ_coup ε' hε').snd_eq]; exact mem_ae_iff.mpr hνK₂)
    filter_upwards [h1] with z hz
    have hle : ‖z.2 - h z.1‖ ≤ R₂ + ‖h‖ :=
      (norm_sub_le z.2 (h z.1)).trans (add_le_add (hR₂ z.2 hz) (h.norm_coe_le_norm z.1))
    have hsq : ‖z.2 - h z.1‖ ^ 2 ≤ B_h := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact min_eq_left hsq
  have hψ_eq_π₀ : ∀ᵐ z ∂π₀.toMeasure, ψ z = ‖z.2 - h z.1‖ ^ 2 := by
    have h1 : ∀ᵐ z ∂π₀.toMeasure, z.2 ∈ K₂ := by
      refine ae_of_ae_map measurable_snd.aemeasurable ?_
      have h_snd : (π₀ : Measure (E × E)).snd = ν :=
        (TauCeti.isCoupling_graphPlan hS₀_law).snd_eq
      rw [← Measure.snd, h_snd]
      exact mem_ae_iff.mpr hνK₂
    filter_upwards [h1] with z hz
    have hle : ‖z.2 - h z.1‖ ≤ R₂ + ‖h‖ :=
      (norm_sub_le z.2 (h z.1)).trans (add_le_add (hR₂ z.2 hz) (h.norm_coe_le_norm z.1))
    have hsq : ‖z.2 - h z.1‖ ^ 2 ≤ B_h := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact min_eq_left hsq
  have hπ₀_val : ∫ z, ψ z ∂π₀.toMeasure ≤ δ / 8 := by
    rw [integral_congr_ae hψ_eq_π₀]
    change ∫ z, ‖z.2 - h z.1‖ ^ 2 ∂(TauCeti.graphPlan S₀ μ) ≤ δ / 8
    have hsm : StronglyMeasurable (fun z : E × E ↦ ‖z.2 - h z.1‖ ^ 2) :=
      ((continuous_snd.sub (h.continuous.comp continuous_fst)).norm.pow 2).stronglyMeasurable
    rw [TauCeti.integral_graphPlan hS₀_meas.aemeasurable hsm.aestronglyMeasurable]
    have hsym : (fun x ↦ ‖S₀ x - h x‖ ^ 2) = fun x ↦ ‖S₀ x - h x‖ ^ (2 : ℝ) := by
      ext x; simp
    simpa [hsym] using hh_le
  have hnear : ∀ᶠ ε' in 𝓝[>] 0,
      ∫ z, ψ z ∂(γ_prob ε').toMeasure < ∫ z, ψ z ∂π₀.toMeasure + δ / 8 :=
    (Metric.tendsto_nhds.mp hψ_tendsto (δ / 8) h8).mono fun ε' hdist ↦ by
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
  filter_upwards [self_mem_nhdsWithin, hnear] with ε' hε' hψ_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h1 := integral_norm_sub_le_gibbs hK₁ hμK₁ hK₂ hνK₂ (hpair ε' hε') hS₀_meas hS₀_law
  have hγ_eq : (γ_prob ε').toMeasure = γ_meas ε' := by simp [γ_prob, show 0 < ε' from hε']
  have : IsProbabilityMeasure (γ_meas ε') := (hγ_coup ε' hε').isProbabilityMeasure
  have hγ_int_h : Integrable (fun z : E × E ↦ ‖z.2 - h z.1‖ ^ 2) (γ_meas ε') :=
    (ψ.integrable (γ_meas ε')).congr (hψ_eq_γ ε' hε')
  have hγ_int_S : Integrable (fun z : E × E ↦ ‖h z.1 - S₀ z.1‖ ^ 2) (γ_meas ε') := by
    have hsm : AEStronglyMeasurable (fun u : E ↦ ‖h u - S₀ u‖ ^ 2) μ :=
      (((h.continuous.measurable.sub hS₀_meas).norm.pow_const 2)).aestronglyMeasurable
    have hbound : Integrable (fun u : E ↦ ‖h u - S₀ u‖ ^ 2) μ := by
      refine (integrable_const ((‖h‖ + R₂) ^ 2)).mono' hsm ?_
      filter_upwards [hS₀_ae_K₂] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (h.norm_coe_le_norm u) (hR₂ _ hu))) 2
    exact (hγ_coup ε' hε').integrable_comp_fst hbound
  have htri_int : ∫ z, ‖z.2 - S₀ z.1‖ ^ 2 ∂(γ_meas ε') ≤
      2 * ∫ z, ‖z.2 - h z.1‖ ^ 2 ∂(γ_meas ε') +
        2 * ∫ z, ‖h z.1 - S₀ z.1‖ ^ 2 ∂(γ_meas ε') := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hγ_int_h.const_mul 2) (hγ_int_S.const_mul 2)]
    have hγ_int_goal : Integrable (fun z : E × E ↦ ‖z.2 - S₀ z.1‖ ^ 2) (γ_meas ε') := by
      refine ((hγ_int_h.const_mul 2).add (hγ_int_S.const_mul 2)).mono'
        (((measurable_snd.sub (hS₀_meas.comp measurable_fst)).norm.pow_const
          2).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hns : ‖z.2 - S₀ z.1‖ ≤ ‖z.2 - h z.1‖ + ‖h z.1 - S₀ z.1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z.2 - h z.1) (h z.1 - S₀ z.1)
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖z.2 - h z.1‖ - ‖h z.1 - S₀ z.1‖), norm_nonneg (z.2 - S₀ z.1)]
    refine integral_mono hγ_int_goal ((hγ_int_h.const_mul 2).add (hγ_int_S.const_mul 2)) fun z ↦ ?_
    have hns : ‖z.2 - S₀ z.1‖ ≤ ‖z.2 - h z.1‖ + ‖h z.1 - S₀ z.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z.2 - h z.1) (h z.1 - S₀ z.1)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖z.2 - h z.1‖ - ‖h z.1 - S₀ z.1‖), norm_nonneg (z.2 - S₀ z.1)]
  have hS_fst : ∫ z, ‖h z.1 - S₀ z.1‖ ^ 2 ∂(γ_meas ε') ≤ δ / 8 := by
    have hsm : AEStronglyMeasurable (fun u : E ↦ ‖h u - S₀ u‖ ^ 2) μ :=
      (((h.continuous.measurable.sub hS₀_meas).norm.pow_const 2)).aestronglyMeasurable
    rw [(hγ_coup ε' hε').integral_comp_fst hsm]
    have hsym : (fun u ↦ ‖h u - S₀ u‖ ^ 2) = fun u ↦ ‖S₀ u - h u‖ ^ (2 : ℝ) := by
      ext u; rw [norm_sub_rev]; simp
    simpa [hsym] using hh_le
  have hψ_γ_val : ∫ z, ‖z.2 - h z.1‖ ^ 2 ∂(γ_meas ε') < δ / 4 := by
    rw [← integral_congr_ae (hψ_eq_γ ε' hε'), ← hγ_eq]
    linarith
  linarith

end EntropicMongeConvergence

end MeasureTheory
