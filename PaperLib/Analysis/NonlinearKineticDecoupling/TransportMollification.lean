module

public import PaperLib.Analysis.NonlinearKineticDecoupling.FriedrichsCommutator
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spatial Mollification and Primitive Representation for Weak Transport Solutions

Spatial mollification of bounded weak transport solutions and spacetime test functions over a
finite-dimensional real inner product space $E$ with additive Haar measure $\mu$, culminating in
the a.e. absolutely continuous time-primitive representation driven by
$-\langle b, \nabla_x u_\varepsilon \rangle + R_\varepsilon$.

## Main declarations

- `MeasureTheory.locallyIntegrableOn_ae_eq_zero_of_integral_deriv_eq_zero`: du Bois–Reymond
  uniqueness for $L^1_{\mathrm{loc}}((0, T) \times E)$ functions orthogonal to $\partial_t \varphi$.
- `MeasureTheory.continuous_deriv_fst_testFunction`,
  `MeasureTheory.continuous_gradient_snd_testFunction`,
  `MeasureTheory.testFunction_derivs_zero_of_notMem_tsupport`,
  `MeasureTheory.integrableOn_transport_integrand`,
  `MeasureTheory.integrable_init_mul_testFunction`: test-function regularity and transport pairing
  integrability.
- `MeasureTheory.mollifySpace`, `MeasureTheory.mollifySpace_eq_convolution`,
  `MeasureTheory.norm_mollifySpace_le`, `MeasureTheory.mollifySpace_contDiff`,
  `MeasureTheory.gradient_mollifySpace_eq`, `MeasureTheory.norm_gradient_mollifySpace_le`,
  `MeasureTheory.aestronglyMeasurable_mollifySpace_spacetime`,
  `MeasureTheory.aestronglyMeasurable_gradient_mollifySpace_spacetime`: spatial mollification API.
- `MeasureTheory.integral_comp_primitive_mul_deriv_eq`,
  `MeasureTheory.integrableOn_mollified_rhs`, `MeasureTheory.mollified_ae_eq_primitive`: 1D
  primitive integration by parts and the a.e. time-primitive identity for $u_\varepsilon$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology Gradient InnerProductSpace RealInnerProductSpace
open scoped Distributions Convolution Pointwise

namespace MeasureTheory
section ZeroVelocityUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Locally integrable zero-velocity uniqueness**: if $w \in L^1_{\mathrm{loc}}((0, T) \times E)$
satisfies $\int_{(0, T) \times E} w(t, x)\,\partial_t \varphi(t, x)\, d(\lambda \otimes \mu) = 0$
for every $\varphi \in \mathcal{D}((-\infty, T) \times E)$, then $w = 0$ a.e. on
$(0, T) \times E$. -/
theorem locallyIntegrableOn_ae_eq_zero_of_integral_deriv_eq_zero {μ : Measure E}
    [μ.IsAddHaarMeasure] {T : ℝ} (hT : 0 < T) {w : ℝ × E → ℝ}
    (hw_loc : LocallyIntegrableOn w (Ioo 0 T ×ˢ univ) (volume.prod μ))
    (horth : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      ∫ p in Ioo 0 T ×ˢ univ, w p * deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1
        ∂(volume.prod μ) = 0) :
    w =ᵐ[(volume.restrict (Ioo 0 T)).prod μ] 0 := by
  have hprod : (volume.prod μ).restrict (Ioo 0 T ×ˢ univ) =
      (volume.restrict (Ioo 0 T)).prod μ := (Measure.restrict_prod_eq_prod_univ _).symm
  have htest : ∀ Φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ioo 0 T ×ˢ univ → ∫ p, Φ p • w p ∂(volume.prod μ) = 0 := by
    intro Φ hΦ hΦc hΦs
    rcases (tsupport Φ).eq_empty_or_nonempty with hemp | hne
    · simp [show Φ = 0 from funext fun p ↦ by
        by_contra h; exact (hemp ▸ subset_tsupport Φ h : p ∈ (∅ : Set (ℝ × E)))]
    · obtain ⟨b, hb_mem, hb_max⟩ :=
        (hΦc.image continuous_fst).exists_isMaxOn (hne.image Prod.fst) continuousOn_id
      have hb_lt : b < T := by rcases hb_mem with ⟨p, hp, rfl⟩; exact (hΦs hp).1.2
      have hKx : IsCompact (Prod.snd '' tsupport Φ) := hΦc.image continuous_snd
      set Ψ : ℝ × E → ℝ :=
        fun p ↦ -∫ u in Icc (0 : ℝ) 1, (T - p.1) * Φ (p.1 + u * (T - p.1), p.2)
      have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
        (ContDiff.parametric_integral (μ := volume) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
          ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).mul
            (hΦ.comp (((contDiff_fst.comp contDiff_fst).add
              (contDiff_snd.mul (contDiff_const.sub (contDiff_fst.comp contDiff_fst)))).prodMk
              (contDiff_snd.comp contDiff_fst))))).neg
      have hΨ_eq : ∀ (t : ℝ) (x : E), Ψ (t, x) = ∫ s in T..t, Φ (s, x) := fun t x ↦ by
        simp only [Ψ]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul]
        have h1 : (T - t) * ∫ u in (0 : ℝ)..1, Φ (t + u * (T - t), x) = ∫ s in t..T, Φ (s, x) := by
          simpa [mul_comm, smul_eq_mul] using
            intervalIntegral.smul_integral_comp_add_mul (f := fun s ↦ Φ (s, x)) (a := (0 : ℝ))
              (b := 1) (T - t) t
        rw [h1, intervalIntegral.integral_symm, neg_neg]
      have hΨ_deriv : ∀ (t : ℝ) (x : E), HasDerivAt (fun s ↦ Ψ (s, x)) (Φ (t, x)) t := fun t x ↦ by
        simp_rw [hΨ_eq]
        have hcont : Continuous (fun s : ℝ ↦ Φ (s, x)) :=
          hΦ.continuous.comp (continuous_id.prodMk continuous_const)
        exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable T t)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      let χ : ContDiffBump (T / 2) := ⟨T, 2 * T, hT, by linarith⟩
      set φfun : ℝ × E → ℝ := fun p ↦ χ p.1 * Ψ p
      have hΨ0 : ∀ p : ℝ × E,
          (∀ u ∈ Icc (0 : ℝ) 1, (p.1 + u * (T - p.1), p.2) ∉ tsupport Φ) → Ψ p = 0 :=
        fun p h ↦ by
          simp only [Ψ, neg_eq_zero]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            rw [image_eq_zero_of_notMem_tsupport (h u hu), mul_zero]
      have hφ_sub : tsupport φfun ⊆ (tsupport χ ∩ Iic b) ×ˢ (Prod.snd '' tsupport Φ) := by
        refine closure_minimal (fun p hp ↦ ?_)
          (((isClosed_tsupport _).inter isClosed_Iic).prod hKx.isClosed)
        rw [Function.mem_support] at hp
        refine ⟨⟨subset_tsupport _ (left_ne_zero_of_mul hp), ?_⟩, ?_⟩
        · by_contra hgt; have hlt : b < p.1 := not_le.mp hgt
          refine right_ne_zero_of_mul hp (hΨ0 p fun u hu hmem ↦ ?_)
          have hle : p.1 + u * (T - p.1) ≤ b :=
            hb_max ⟨(p.1 + u * (T - p.1), p.2), hmem, rfl⟩
          have hlin : p.1 + u * (T - p.1) - b = (1 - u) * (p.1 - b) + u * (T - b) := by ring
          by_cases hu0 : u = 0
          · subst hu0; linarith
          · linarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr hlt).le,
              mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hu0)) (sub_pos.mpr hb_lt)]
        · by_contra hnotx
          exact right_ne_zero_of_mul hp (hΨ0 p fun u _ hmem ↦
            hnotx ⟨(p.1 + u * (T - p.1), p.2), hmem, rfl⟩)
      let φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ) :=
        ⟨φfun, (χ.contDiff.comp contDiff_fst).mul (by simpa using hΨ_smooth),
          HasCompactSupport.of_support_subset_isCompact
            ((χ.hasCompactSupport.inter_right isClosed_Iic).prod hKx)
            ((subset_tsupport _).trans hφ_sub),
          hφ_sub.trans fun p hp ↦ ⟨lt_of_le_of_lt hp.1.2 hb_lt, trivial⟩⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T ×ˢ univ)
          (fun p hp ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hp (hΦs h), zero_smul]),
        setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) (fun p hp ↦ ?_), horth φ]
      have hball : p.1 ∈ Metric.ball (T / 2) χ.rIn := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        change -T < p.1 - T / 2 ∧ p.1 - T / 2 < T; constructor <;> linarith [hp.1.1, hp.1.2]
      have hev : (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] fun s ↦ Ψ (s, p.2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with s hs
        simp [φ, φfun, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
      rw [hev.deriv_eq, (hΨ_deriv p.1 p.2).deriv, smul_eq_mul, mul_comm]
  have hae := (isOpen_Ioo.prod isOpen_univ).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hw_loc (fun Φ hΦ hΦc hΦs ↦ htest Φ (by simpa using hΦ) hΦc hΦs)
  rwa [← ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ), hprod] at hae

end ZeroVelocityUniqueness

section SpatialMollification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_top_ae_norm_le' {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : MemLp f ∞ ν) : ∀ᵐ x ∂ν, ‖f x‖ ≤ (eLpNorm f ∞ ν).toReal := by
  have hlt : eLpNorm f ∞ ν ≠ ∞ := hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_essSup (f := fun x ↦ ‖f x‖ₑ) (μ := ν)] with x hx
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal hlt,
    eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma deriv_fst_testFunction_eq {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) (p : ℝ × E) :
    deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 =
      fderiv ℝ (ψ : ℝ × E → ℝ) p ((1 : ℝ), (0 : E)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : E)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (((ψ.contDiff.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1 h1).deriv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The time partial derivative of a spacetime test function is continuous. -/
theorem continuous_deriv_fst_testFunction {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    Continuous (fun p : ℝ × E ↦ deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1) := by
  simp_rw [deriv_fst_testFunction_eq]
  exact ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_snd_testFunction_eq {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) (p : ℝ × E) :
    ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2 =
      (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (ψ : ℝ × E → ℝ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have h1 : HasFDerivAt (fun y : E ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hfd : fderiv ℝ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2 =
      (fderiv ℝ (ψ : ℝ × E → ℝ) p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    ((ψ.contDiff.differentiable (by simp) p).hasFDerivAt.comp p.2 h1).fderiv
  simp [gradient, hfd]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The spatial gradient of a spacetime test function is continuous. -/
theorem continuous_gradient_snd_testFunction {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    Continuous (fun p : ℝ × E ↦ ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2) := by
  simp_rw [gradient_snd_testFunction_eq]
  have hcomp : Continuous (fun L : (ℝ × E) →L[ℝ] ℝ ↦ L.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E) |>.continuous
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hcomp.comp (ψ.contDiff.continuous_fderiv (by simp)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- A spacetime test function and its first derivatives vanish outside its topological support. -/
theorem testFunction_derivs_zero_of_notMem_tsupport {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) {p : ℝ × E}
    (hp : p ∉ tsupport (ψ : ℝ × E → ℝ)) :
    (ψ : ℝ × E → ℝ) p = 0 ∧
      deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 = 0 ∧
      ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2 = 0 := by
  have hopen : IsOpen (tsupport (ψ : ℝ × E → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
  refine ⟨image_eq_zero_of_notMem_tsupport hp, ?_, ?_⟩
  · have hev : (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] 0 := by
      have hpre : (fun s : ℝ ↦ (s, p.2)) ⁻¹' (tsupport (ψ : ℝ × E → ℝ))ᶜ ∈ 𝓝 p.1 :=
        (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
      filter_upwards [hpre] with s hs; exact image_eq_zero_of_notMem_tsupport hs
    simpa using hev.deriv_eq
  · have hev : (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) =ᶠ[𝓝 p.2] 0 := by
      have hpre : (fun y : E ↦ (p.1, y)) ⁻¹' (tsupport (ψ : ℝ × E → ℝ))ᶜ ∈ 𝓝 p.2 :=
        (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
      filter_upwards [hpre] with y hy; exact image_eq_zero_of_notMem_tsupport hy
    simp [gradient, hev.fderiv_eq]

/-- The weak transport pairing integrand is integrable on `(0, T) × univ`. -/
theorem integrableOn_transport_integrand {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {v : ℝ × E → ℝ} (hv : MemLp v ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    IntegrableOn (fun p : ℝ × E ↦ v p * (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
        ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
        LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p))
      (Ioo 0 T ×ˢ univ) (volume.prod μ) := by
  set F : ℝ × E → ℝ := fun p ↦ v p * (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
    ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
    LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p)
  set K : Set E := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_snd
  set V := (eLpNorm v ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  obtain ⟨C₀, hC₀⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  obtain ⟨C₁, hC₁⟩ := (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
    fun p hp ↦ by by_contra h; exact hp (testFunction_derivs_zero_of_notMem_tsupport ψ h).2.1
    ).exists_bound_of_continuous (continuous_deriv_fst_testFunction ψ)
  obtain ⟨C₂, hC₂⟩ := (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
    fun p hp ↦ by by_contra h; exact hp (testFunction_derivs_zero_of_notMem_tsupport ψ h).2.2
    ).exists_bound_of_continuous (continuous_gradient_snd_testFunction ψ)
  have hvan : ∀ p ∈ Ioo 0 T ×ˢ univ, p ∉ Ioo 0 T ×ˢ K → F p = 0 := fun p hp hpK ↦ by
    obtain ⟨h1, h2, h3⟩ := testFunction_derivs_zero_of_notMem_tsupport ψ
      fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
    dsimp only [F]; simp [h1, h2, h3]
  have hsub : IntegrableOn F (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    have hbK := hb_int K hK
    have hDbK : IntegrableOn (fun p ↦ LinearMap.trace ℝ E (Db p))
        (Ioo 0 T ×ˢ K) (volume.prod μ) := by
      simp_rw [← TauCeti.traceCLM_apply]
      exact (TauCeti.traceCLM ℝ E).integrable_comp (hDb_int K hK)
    have h1 : IntegrableOn (fun p : ℝ × E ↦
        V * (max C₁ 0 + max C₂ 0 * ‖b p‖ + max C₀ 0 * ‖LinearMap.trace ℝ E (Db p)‖))
        (Ioo 0 T ×ˢ K) (volume.prod μ) := by
      have hfin : (volume.prod μ) (Ioo 0 T ×ˢ K) < ∞ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top hK.measure_lt_top
      have hconst : IntegrableOn (fun _ : ℝ × E ↦ max C₁ 0) (Ioo 0 T ×ˢ K) (volume.prod μ) :=
        integrableOn_const hfin.ne
      exact ((hconst.add (hbK.norm.const_mul _)).add (hDbK.norm.const_mul _)).const_mul V
    have hmeas_v : AEStronglyMeasurable v ((volume.prod μ).restrict (Ioo 0 T ×ˢ K)) := by
      rw [← Measure.prod_restrict]
      exact hv.aestronglyMeasurable.mono_measure
        (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
    have hmeas : AEStronglyMeasurable F ((volume.prod μ).restrict (Ioo 0 T ×ˢ K)) :=
      hmeas_v.mul ((((continuous_deriv_fst_testFunction ψ).aestronglyMeasurable).add
        (continuous_inner.comp_aestronglyMeasurable
          (hbK.aestronglyMeasurable.prodMk
            (continuous_gradient_snd_testFunction ψ).aestronglyMeasurable))).add
        (hDbK.aestronglyMeasurable.mul ψ.contDiff.continuous.aestronglyMeasurable))
    refine h1.mono' hmeas ?_
    have hv_le : ∀ᵐ p ∂(volume.prod μ).restrict (Ioo 0 T ×ˢ K), ‖v p‖ ≤ V := by
      rw [← Measure.prod_restrict]
      exact ae_mono (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
        (memLp_top_ae_norm_le' hv)
    filter_upwards [hv_le] with p hp
    rw [norm_mul]
    refine mul_le_mul hp ?_ (norm_nonneg _) ENNReal.toReal_nonneg
    calc ‖deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p‖
        ≤ ‖deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1‖ +
            ‖⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ‖ +
            ‖LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ max C₁ 0 + max C₂ 0 * ‖b p‖ + max C₀ 0 * ‖LinearMap.trace ℝ E (Db p)‖ := by
          refine add_le_add (add_le_add ((hC₁ p).trans (le_max_left _ _)) ?_) ?_
          · calc ‖⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ‖
                ≤ ‖b p‖ * ‖∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2‖ := norm_inner_le_norm _ _
              _ ≤ ‖b p‖ * max C₂ 0 :=
                mul_le_mul_of_nonneg_left ((hC₂ p).trans (le_max_left _ _)) (norm_nonneg _)
              _ = max C₂ 0 * ‖b p‖ := mul_comm _ _
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hC₀ p).trans (le_max_left _ _)) (norm_nonneg _)
  rw [IntegrableOn]
  have heq : (Ioo 0 T ×ˢ K).indicator F =ᵐ[(volume.prod μ).restrict (Ioo 0 T ×ˢ univ)] F := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
    by_cases hpK : p ∈ Ioo 0 T ×ˢ K
    · rw [indicator_of_mem hpK]
    · rw [indicator_of_notMem hpK, hvan p hp hpK]
  refine Integrable.congr ?_ heq
  have hsub' : IntegrableOn F (Ioo 0 T ×ˢ K) ((volume.prod μ).restrict (Ioo 0 T ×ˢ univ)) := by
    rw [IntegrableOn, Measure.restrict_restrict (measurableSet_Ioo.prod hK.measurableSet),
      inter_eq_left.mpr (prod_mono le_rfl (subset_univ K))]
    exact hsub
  exact (integrable_indicator_iff (measurableSet_Ioo.prod hK.measurableSet)).mpr hsub'

omit [FiniteDimensional ℝ E] in
/-- The initial-datum pairing `v₀ · ψ(0, ·)` is integrable on `E`. -/
theorem integrable_init_mul_testFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {v₀ : E → ℝ} (hv₀ : MemLp v₀ ∞ μ)
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    Integrable (fun x : E ↦ v₀ x * (ψ : ℝ × E → ℝ) (0, x)) μ := by
  set K : Set E := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_snd
  obtain ⟨C₀, hC₀⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx ↦ ?_).mp ?_
  · by_contra hxK
    have h0 : (ψ : ℝ × E → ℝ) (0, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(0, x), h, rfl⟩
    exact hx (by simp [h0])
  · refine (integrableOn_const hK.measure_lt_top.ne :
        IntegrableOn (fun _ : E ↦ (eLpNorm v₀ ∞ μ).toReal * max C₀ 0) K μ).mono'
      (hv₀.aestronglyMeasurable.restrict.mul
        (ψ.contDiff.continuous.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae (memLp_top_ae_norm_le' hv₀)] with x hx
    rw [norm_mul]
    exact mul_le_mul hx ((hC₀ (0, x)).trans (le_max_left _ _)) (norm_nonneg _) ENNReal.toReal_nonneg

/-- Spatial mollification of `f` against the normalized bump kernel of radius `ε`. -/
def mollifySpace (μ : Measure E) (ε : ℝ) (hε : 0 < ε) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y * (mollifierBump ε hε).normed μ (x - y) ∂μ

/-- Expresses `mollifySpace` as convolution with the normalized bump kernel. -/
theorem mollifySpace_eq_convolution (μ : Measure E) [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) (f : E → ℝ) :
    mollifySpace μ ε hε f = (mollifierBump ε hε).normed μ ⋆[lsmul ℝ ℝ, μ] f := by
  ext x; rw [← convolution_flip]
  simp only [mollifySpace, convolution_def, ContinuousLinearMap.flip_apply, lsmul_apply,
    smul_eq_mul, mul_comm]

/-- Spatial mollification preserves uniform a.e. `L^∞` bounds. -/
theorem norm_mollifySpace_le {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} {U : ℝ} (hU : 0 ≤ U) (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ U) (x : E) :
    ‖mollifySpace μ ε hε f x‖ ≤ U := by
  by_cases hi : Integrable (fun y ↦ f y * (mollifierBump ε hε).normed μ (x - y)) μ
  · have hint : Integrable (fun y ↦ U * (mollifierBump ε hε).normed μ (x - y)) μ :=
      ((mollifierBump ε hε).integrable_normed.comp_sub_left x).const_mul U
    calc ‖mollifySpace μ ε hε f x‖
        ≤ ∫ y, ‖f y * (mollifierBump ε hε).normed μ (x - y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, U * (mollifierBump ε hε).normed μ (x - y) ∂μ := by
          refine integral_mono_ae hi.norm hint ?_
          filter_upwards [hf] with y hy
          rw [norm_mul, Real.norm_of_nonneg ((mollifierBump ε hε).nonneg_normed _)]
          exact mul_le_mul_of_nonneg_right hy ((mollifierBump ε hε).nonneg_normed _)
      _ = U := by
          rw [integral_const_mul,
            integral_sub_left_eq_self (fun z ↦ (mollifierBump ε hε).normed μ z) μ x,
            (mollifierBump ε hε).integral_normed, mul_one]
  · rw [mollifySpace, integral_undef hi, norm_zero]; exact hU

/-- Spatial mollification of a locally integrable function is `C^∞`. -/
theorem mollifySpace_contDiff {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (hf : LocallyIntegrable f μ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifySpace μ ε hε f) := by
  rw [mollifySpace_eq_convolution]
  exact ((mollifierBump ε hε).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left
    (lsmul ℝ ℝ) ((mollifierBump ε hε).contDiff_normed (μ := μ)) hf

/-- Expresses `∇ (mollifySpace μ ε hε f)` as convolution with the kernel gradient `∇ ρ_ε`. -/
theorem gradient_mollifySpace_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (hf : LocallyIntegrable f μ) (x : E) :
    ∇ (mollifySpace μ ε hε f) x =
      ∫ y, f y • ∇ ((mollifierBump ε hε).normed μ) (x - y) ∂μ := by
  have heq : mollifySpace μ ε hε f = f ⋆[(lsmul ℝ ℝ).flip, μ] (mollifierBump ε hε).normed μ := by
    ext z; simp only [mollifySpace, convolution_def, ContinuousLinearMap.flip_apply, lsmul_apply,
      smul_eq_mul, mul_comm]
  rw [heq]
  have hfd := ((mollifierBump ε hε).hasCompactSupport_normed (μ := μ)).hasFDerivAt_convolution_right
    (lsmul ℝ ℝ).flip hf ((mollifierBump ε hε).contDiff_normed (n := 1)) x
  have hL : ∀ (c : ℝ) (L : E →L[ℝ] ℝ),
      ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip.precompR E) c L = c • L := fun c L ↦ by
    ext v; simp [mul_comm]
  have hgrad_int : Integrable
      (fun y ↦ f y • fderiv ℝ ((mollifierBump ε hε).normed μ) (x - y)) μ := by
    have hcont : Continuous (fderiv ℝ ((mollifierBump ε hε).normed μ)) :=
      ((mollifierBump ε hε).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
    have hsupp : HasCompactSupport (fderiv ℝ ((mollifierBump ε hε).normed μ)) :=
      ((mollifierBump ε hε).hasCompactSupport_normed (μ := μ)).fderiv ℝ
    have hK : IsCompact (Metric.closedBall x ε) := isCompact_closedBall x ε
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall x ε)
      fun y hy ↦ ?_).mp ?_
    · by_contra hnot
      have h0 : fderiv ℝ ((mollifierBump ε hε).normed μ) (x - y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ hnot ?_
        have hmem := (tsupport_fderiv_subset ℝ h)
        have hsub : tsupport ((mollifierBump ε hε).normed μ) ⊆ Metric.closedBall 0 ε := by
          rw [tsupport, (mollifierBump ε hε).support_normed_eq, mollifierBump_rOut]
          exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        have hxy := hsub hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hxy
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hxy
      exact hy (by simp [h0])
    · obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
      refine ((hf.integrableOn_isCompact hK).norm.const_mul (max C 0)).mono'
        (hf.aestronglyMeasurable.restrict.smul
          (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC (x - y)).trans (le_max_left _ _)) (norm_nonneg _)
  have h1 : fderiv ℝ (f ⋆[(lsmul ℝ ℝ).flip, μ] (mollifierBump ε hε).normed μ) x =
      ∫ y, f y • fderiv ℝ ((mollifierBump ε hε).normed μ) (x - y) ∂μ := by
    rw [hfd.fderiv]; simp only [convolution_def, hL]
  rw [gradient, h1]
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.integral_comp_comm
    hgrad_int).symm.trans (by simp [gradient])

/-- Pointwise bound on `‖∇ (mollifySpace μ ε hε f) x‖` from an a.e. `L^∞` bound on `f`. -/
theorem norm_gradient_mollifySpace_le {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} {U : ℝ}
    (hf_loc : LocallyIntegrable f μ) (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ U) (x : E) :
    ‖∇ (mollifySpace μ ε hε f) x‖ ≤
      U * ∫ z, ‖∇ ((mollifierBump ε hε).normed μ) z‖ ∂μ := by
  rw [gradient_mollifySpace_eq ε hε hf_loc x]
  have hint_g : Integrable (fun y ↦ U * ‖∇ ((mollifierBump ε hε).normed μ) (x - y)‖) μ :=
    (((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).integrable_of_hasCompactSupport
      (hasCompactSupport_gradient_mollifierBump_normed (μ := μ) ε hε)).norm.comp_sub_left
        x).const_mul U
  have hint_f : Integrable (fun y ↦ f y • ∇ ((mollifierBump ε hε).normed μ) (x - y)) μ := by
    refine hint_g.mono'
      (hf_loc.aestronglyMeasurable.smul
        ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [hf] with y hy
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  calc ‖∫ y, f y • ∇ ((mollifierBump ε hε).normed μ) (x - y) ∂μ‖
      ≤ ∫ y, ‖f y • ∇ ((mollifierBump ε hε).normed μ) (x - y)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, U * ‖∇ ((mollifierBump ε hε).normed μ) (x - y)‖ ∂μ := by
        refine integral_mono_ae hint_f.norm hint_g ?_
        filter_upwards [hf] with y hy
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = U * ∫ z, ‖∇ ((mollifierBump ε hε).normed μ) z‖ ∂μ := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z ↦ ‖∇ ((mollifierBump ε hε).normed μ) z‖) μ x]

private def mollifyTestFnFun (μ : Measure E) (ε : ℝ) (hε : 0 < ε) {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ)) (p : ℝ × E) : ℝ :=
  ∫ x, (mollifierBump ε hε).normed μ (x - p.2) * (ψ : ℝ × E → ℝ) (p.1, x) ∂μ

omit [BorelSpace E] in
private lemma mollifyTestFnFun_eq_setIntegral {μ : Measure E}
    (ε : ℝ) (hε : 0 < ε) {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ)) (p : ℝ × E) :
    mollifyTestFnFun μ ε hε ψ p =
      ∫ x in Prod.snd '' tsupport (ψ : ℝ × E → ℝ),
        (mollifierBump ε hε).normed μ (x - p.2) * (ψ : ℝ × E → ℝ) (p.1, x) ∂μ := by
  symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(p.1, x), h, rfl⟩)]

private lemma tsupport_mollifyTestFnFun_subset {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    tsupport (mollifyTestFnFun μ ε hε ψ) ⊆
      (Prod.fst '' tsupport (ψ : ℝ × E → ℝ)) ×ˢ
        (Metric.closedBall (0 : E) ε + Prod.snd '' tsupport (ψ : ℝ × E → ℝ)) := by
  set Kt := Prod.fst '' tsupport (ψ : ℝ × E → ℝ)
  set Kx := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hKt : IsCompact Kt := ψ.hasCompactSupport.image continuous_fst
  have hKx : IsCompact Kx := ψ.hasCompactSupport.image continuous_snd
  have hKε : IsCompact (Metric.closedBall (0 : E) ε + Kx) :=
    (isCompact_closedBall (0 : E) ε).add hKx
  refine closure_minimal (fun p hp ↦ ?_) (hKt.isClosed.prod hKε.isClosed)
  rw [Function.mem_support] at hp
  constructor
  · by_contra hnt
    refine hp (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
    simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hnt ⟨(p.1, x), h, rfl⟩)]
  · by_contra hny
    refine hp (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ Kx
    · have hnot : x - p.2 ∉ tsupport ((mollifierBump ε hε).normed μ) := fun hmem ↦ by
        have hsub : tsupport ((mollifierBump ε hε).normed μ) ⊆ Metric.closedBall 0 ε := by
          rw [tsupport, (mollifierBump ε hε).support_normed_eq, mollifierBump_rOut]
          exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        have hneg : p.2 - x ∈ Metric.closedBall (0 : E) ε := by
          simpa [Metric.mem_closedBall, dist_zero_right, norm_sub_rev] using hsub hmem
        exact hny ⟨p.2 - x, hneg, x, hx, by abel_nf⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(p.1, x), h, rfl⟩)]

private def mollifyTestFn (μ : Measure E) [μ.IsAddHaarMeasure] (ε : ℝ) (hε : 0 < ε) {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ) where
  toFun := mollifyTestFnFun μ ε hε ψ
  contDiff' := by
    have heq : mollifyTestFnFun μ ε hε ψ =
        fun p : ℝ × E ↦ ∫ x in Prod.snd '' tsupport (ψ : ℝ × E → ℝ),
          (mollifierBump ε hε).normed μ (x - p.2) * (ψ : ℝ × E → ℝ) (p.1, x) ∂μ :=
      funext (mollifyTestFnFun_eq_setIntegral ε hε ψ)
    rw [heq]
    set Kx := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
    have hKx : IsCompact Kx := ψ.hasCompactSupport.image continuous_snd
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × E) × E ↦
        (mollifierBump ε hε).normed μ (q.2 - q.1.2) * (ψ : ℝ × E → ℝ) (q.1.1, q.2)) :=
      ((mollifierBump ε hε).contDiff_normed.comp
        (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))).mul
        (ψ.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
    exact ContDiff.parametric_integral (μ := μ) hKx Subset.rfl hKx.measure_lt_top.ne hcd
  hasCompactSupport' := by
    have hK : IsCompact ((Prod.fst '' tsupport (ψ : ℝ × E → ℝ)) ×ˢ
        (Metric.closedBall (0 : E) ε + Prod.snd '' tsupport (ψ : ℝ × E → ℝ))) :=
      (ψ.hasCompactSupport.image continuous_fst).prod
        ((isCompact_closedBall (0 : E) ε).add (ψ.hasCompactSupport.image continuous_snd))
    exact HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport _).trans (tsupport_mollifyTestFnFun_subset ε hε ψ))
  tsupport_subset' := (tsupport_mollifyTestFnFun_subset ε hε ψ).trans fun p hp ↦ by
    rcases hp.1 with ⟨q, hq, hqp⟩
    exact ⟨hqp ▸ (ψ.tsupport_subset hq).1, trivial⟩

private lemma mollifyTestFn_deriv_fst {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ)) (t : ℝ) (y : E) :
    deriv (fun s ↦ (mollifyTestFn μ ε hε ψ : ℝ × E → ℝ) (s, y)) t =
      ∫ x, (mollifierBump ε hε).normed μ (x - y) *
        deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, x)) t ∂μ := by
  set Kx := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hKx : IsCompact Kx := ψ.hasCompactSupport.image continuous_snd
  have heq : (fun s ↦ (mollifyTestFn μ ε hε ψ : ℝ × E → ℝ) (s, y)) =
      fun s ↦ ∫ x in Kx, (mollifierBump ε hε).normed μ (x - y) * (ψ : ℝ × E → ℝ) (s, x) ∂μ :=
    funext fun s ↦ mollifyTestFnFun_eq_setIntegral ε hε ψ (s, y)
  rw [heq]
  set F : ℝ → E → ℝ := fun s x ↦ (mollifierBump ε hε).normed μ (x - y) * (ψ : ℝ × E → ℝ) (s, x)
  have hdiff : ∀ x : E, ∀ s : ℝ,
      HasDerivAt (fun r ↦ F r x)
        ((mollifierBump ε hε).normed μ (x - y) * deriv (fun r ↦ (ψ : ℝ × E → ℝ) (r, x)) s) s :=
    fun x s ↦
      (((ψ.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) s).hasDerivAt).const_mul _
  have hF_fd : ∀ p : ℝ × E,
      fderiv ℝ (fun r ↦ F r p.2) p.1 =
        ((mollifierBump ε hε).normed μ (p.2 - y) *
          deriv (fun r ↦ (ψ : ℝ × E → ℝ) (r, p.2)) p.1) • ContinuousLinearMap.id ℝ ℝ := fun p ↦ by
    ext; rw [(hdiff p.2 p.1).hasFDerivAt.fderiv]; simp [mul_comm]
  have hF₁ : ContinuousOn F.uncurry (univ ×ˢ Kx) :=
    (((mollifierBump ε hε).continuous_normed (μ := μ)).comp
      (continuous_snd.sub continuous_const)).mul ψ.contDiff.continuous |>.continuousOn
  have hF₂ : ∀ x ∈ Kx, DifferentiableOn ℝ (fun s ↦ F s x) univ := fun x _ s _ ↦
    (hdiff x s).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun r ↦ F r p.2) p.1) (univ ×ˢ Kx) := by
    simp_rw [hF_fd]
    exact ((((mollifierBump ε hε).continuous_normed (μ := μ)).comp
      (continuous_snd.sub continuous_const)).mul
      (continuous_deriv_fst_testFunction ψ)).smul continuous_const |>.continuousOn
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (x₀ := t) Filter.univ_mem hKx
    hKx.measurableSet hKx.measure_lt_top.ne Subset.rfl hF₁ hF₂ hF₃
  have hint_fd : IntegrableOn (fun x ↦ fderiv ℝ (fun r ↦ F r x) t) Kx μ :=
    (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨trivial, hx⟩)).integrableOn_compact hKx
  rw [hfd.hasDerivAt.deriv, ContinuousLinearMap.integral_apply hint_fd (1 : ℝ)]
  have hpt : ∀ x, (fderiv ℝ (fun r ↦ F r x) t) (1 : ℝ) =
      (mollifierBump ε hε).normed μ (x - y) * deriv (fun r ↦ (ψ : ℝ × E → ℝ) (r, x)) t := fun x ↦ by
    rw [hF_fd (t, x)]; simp
  simp_rw [hpt]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [(testFunction_derivs_zero_of_notMem_tsupport ψ (fun h ↦ hx ⟨(t, x), h, rfl⟩)).2.1, mul_zero]

private lemma mollifyTestFn_gradient_snd {μ : Measure E} [μ.IsAddHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) {T : ℝ}
    (ψ : 𝓓(⟨Iio T ×ˢ (univ : Set E), isOpen_Iio.prod isOpen_univ⟩, ℝ)) (t : ℝ) (y : E) :
    ∇ (fun z ↦ (mollifyTestFn μ ε hε ψ : ℝ × E → ℝ) (t, z)) y =
      -∫ x, (ψ : ℝ × E → ℝ) (t, x) • ∇ ((mollifierBump ε hε).normed μ) (x - y) ∂μ := by
  set Kx := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hKx : IsCompact Kx := ψ.hasCompactSupport.image continuous_snd
  have heq : (fun z ↦ (mollifyTestFn μ ε hε ψ : ℝ × E → ℝ) (t, z)) =
      fun z ↦ ∫ x in Kx, (mollifierBump ε hε).normed μ (x - z) * (ψ : ℝ × E → ℝ) (t, x) ∂μ :=
    funext fun z ↦ mollifyTestFnFun_eq_setIntegral ε hε ψ (t, z)
  rw [heq]
  set F : E → E → ℝ := fun z x ↦ (mollifierBump ε hε).normed μ (x - z) * (ψ : ℝ × E → ℝ) (t, x)
  have hdiff : ∀ x z : E,
      HasFDerivAt (fun w ↦ F w x)
        (-((ψ : ℝ × E → ℝ) (t, x) • fderiv ℝ ((mollifierBump ε hε).normed μ) (x - z))) z := by
    intro x z
    have hsub : HasFDerivAt (fun w : E ↦ x - w) (-ContinuousLinearMap.id ℝ E) z := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
      simpa [Pi.sub_def] using h
    have hρ : HasFDerivAt (fun w : E ↦ (mollifierBump ε hε).normed μ (x - w))
        ((fderiv ℝ ((mollifierBump ε hε).normed μ) (x - z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
      (((mollifierBump ε hε).contDiff_normed (n := 1)).differentiable
        one_ne_zero _).hasFDerivAt.comp z hsub
    convert hρ.mul_const ((ψ : ℝ × E → ℝ) (t, x)) using 1; ext v; simp [mul_comm]
  have hF_fd : ∀ p : E × E,
      fderiv ℝ (fun w ↦ F w p.2) p.1 =
        -((ψ : ℝ × E → ℝ) (t, p.2) • fderiv ℝ ((mollifierBump ε hε).normed μ) (p.2 - p.1)) :=
    fun p ↦ (hdiff p.2 p.1).fderiv
  have hF₁ : ContinuousOn F.uncurry (univ ×ˢ Kx) :=
    ((((mollifierBump ε hε).continuous_normed (μ := μ)).comp
      (continuous_snd.sub continuous_fst)).mul
      (ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_snd))).continuousOn
  have hF₂ : ∀ x ∈ Kx, DifferentiableOn ℝ (fun w ↦ F w x) univ := fun x _ z _ ↦
    (hdiff x z).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun p : E × E ↦ fderiv ℝ (fun w ↦ F w p.2) p.1) (univ ×ˢ Kx) := by
    simp_rw [hF_fd]
    exact (((ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_snd)).smul
      ((((mollifierBump ε hε).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).comp
        (continuous_snd.sub continuous_fst))).neg).continuousOn
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (x₀ := y) Filter.univ_mem hKx
    hKx.measurableSet hKx.measure_lt_top.ne Subset.rfl hF₁ hF₂ hF₃
  have hint_fd : IntegrableOn (fun x ↦ fderiv ℝ (fun w ↦ F w x) y) Kx μ :=
    (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨trivial, hx⟩)).integrableOn_compact hKx
  rw [gradient, hfd.fderiv]
  change (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap _ = _
  rw [← (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.integral_comp_comm hint_fd]
  have hpt : ∀ x,
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap (fderiv ℝ (fun w ↦ F w x) y) =
        -((ψ : ℝ × E → ℝ) (t, x) • ∇ ((mollifierBump ε hε).normed μ) (x - y)) := fun x ↦ by
    rw [hF_fd (y, x)]; simp [gradient]
  simp_rw [hpt, integral_neg]; congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(t, x), h, rfl⟩)]

/-- 1D integration by parts for `C^1` compositions of absolutely continuous primitives. -/
theorem integral_comp_primitive_mul_deriv_eq {T : ℝ} (hT : 0 < T)
    {c : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfT : f T = 0) :
    (∫ t in Ioo 0 T, γ (c + ∫ s in (0 : ℝ)..t, g s) * deriv f t) +
      (∫ t in Ioo 0 T, deriv γ (c + ∫ s in (0 : ℝ)..t, g s) * g t * f t) +
      γ c * f 0 = 0 := by
  have hg_int : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  set v : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, g s
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T :=
    ((contDiff_const (c := c)).contDiffOn.absolutelyContinuousOnInterval).add
      (hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hγv_ac : AbsolutelyContinuousOnInterval (γ ∘ v) 0 T :=
    hv_ac.comp_of_contDiffAt (fun _ _ ↦ hγ.contDiffAt)
  have hf_ac : AbsolutelyContinuousOnInterval f 0 T :=
    (hf.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hv_deriv : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt v (g t) t := by
    filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add c
  have hγv_deriv : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt (γ ∘ v) (deriv γ (v t) * g t) t := by
    filter_upwards [hv_deriv] with t ht hmem
    exact (hγ.differentiable one_ne_zero (v t)).hasDerivAt.comp t (ht hmem)
  have hf_deriv : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt f (deriv f t) t :=
    ae_of_all _ fun t _ ↦ (hf.differentiable (by simp) t).hasDerivAt
  have hibp := hγv_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hf_ac hγv_deriv hf_deriv
  simp only [Function.comp_def, hfT, mul_zero, zero_sub, v, intervalIntegral.integral_same,
    add_zero] at hibp
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  linarith

/-- Joint spacetime strong measurability of spatial mollification `u_ε`. -/
theorem aestronglyMeasurable_mollifySpace_spacetime {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {u : ℝ × E → ℝ} (hu : AEStronglyMeasurable u ((volume.restrict (Ioo 0 T)).prod μ))
    (ε : ℝ) (hε : 0 < ε) :
    AEStronglyMeasurable (fun p : ℝ × E ↦ mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2)
      ((volume.restrict (Ioo 0 T)).prod μ) := by
  set u' := hu.mk u
  have hae : (fun p : ℝ × E ↦ mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2)
      =ᵐ[(volume.restrict (Ioo 0 T)).prod μ]
      fun p : ℝ × E ↦ mollifySpace μ ε hε (fun y ↦ u' (p.1, y)) p.2 := by
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T)) (ν := μ)).ae
      (Measure.ae_ae_of_ae_prod hu.ae_eq_mk)
    filter_upwards [hlift] with ⟨t, x⟩ hu_y
    exact integral_congr_ae (hu_y.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  refine AEStronglyMeasurable.congr ?_ hae.symm
  have hsm : StronglyMeasurable (fun q : (ℝ × E) × E ↦
      u' (q.1.1, q.2) * (mollifierBump ε hε).normed μ (q.1.2 - q.2)) := by
    have hm_t2 : Measurable (fun q : (ℝ × E) × E ↦ (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hc_sub : Continuous (fun q : (ℝ × E) × E ↦ q.1.2 - q.2) :=
      (continuous_snd.comp continuous_fst).sub continuous_snd
    exact (hu.stronglyMeasurable_mk.comp_measurable hm_t2).mul
      (((mollifierBump (E := E) ε hε).continuous_normed (μ := μ)).comp hc_sub).stronglyMeasurable
  exact hsm.integral_prod_right'.aestronglyMeasurable

/-- Joint spacetime strong measurability of the spatial gradient `∇_x u_ε`. -/
theorem aestronglyMeasurable_gradient_mollifySpace_spacetime {μ : Measure E}
    [μ.IsAddHaarMeasure] {T : ℝ} {u : ℝ × E → ℝ}
    (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ)) (ε : ℝ) (hε : 0 < ε) :
    AEStronglyMeasurable
      (fun p : ℝ × E ↦ ∇ (mollifySpace μ ε hε (fun y ↦ u (p.1, y))) p.2)
      ((volume.restrict (Ioo 0 T)).prod μ) := by
  set u' := hu.aestronglyMeasurable.mk u
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hae : (fun p : ℝ × E ↦ ∇ (mollifySpace μ ε hε (fun y ↦ u (p.1, y))) p.2)
      =ᵐ[(volume.restrict (Ioo 0 T)).prod μ]
      fun p : ℝ × E ↦ ∫ y, u' (p.1, y) • ∇ ((mollifierBump ε hε).normed μ) (p.2 - y) ∂μ := by
    have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∀ᵐ y ∂μ, u (t, y) = u' (t, y)) ∧ (∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ U) :=
      (Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk).and
        (Measure.ae_ae_of_ae_prod (memLp_top_ae_norm_le' hu))
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T)) (ν := μ)).ae
      hslice
    filter_upwards [hlift] with ⟨t, x⟩ ⟨hu_y, hu_le⟩
    have hu_loc : LocallyIntegrable (fun y ↦ u (t, y)) μ := by
      have hm : AEStronglyMeasurable (fun y ↦ u (t, y)) μ :=
        ⟨fun y ↦ u' (t, y),
          hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left,
          hu_y⟩
      exact (memLp_top_of_bound hm U hu_le).locallyIntegrable le_top
    rw [gradient_mollifySpace_eq ε hε hu_loc x]
    exact integral_congr_ae (hu_y.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  refine AEStronglyMeasurable.congr ?_ hae.symm
  have hsm : StronglyMeasurable (fun q : (ℝ × E) × E ↦
      u' (q.1.1, q.2) • ∇ ((mollifierBump ε hε).normed μ) (q.1.2 - q.2)) := by
    have hm_t2 : Measurable (fun q : (ℝ × E) × E ↦ (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hc_sub : Continuous (fun q : (ℝ × E) × E ↦ q.1.2 - q.2) :=
      (continuous_snd.comp continuous_fst).sub continuous_snd
    exact (hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable hm_t2).smul
      ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp hc_sub).stronglyMeasurable
  exact hsm.integral_prod_right'.aestronglyMeasurable

/-- Local integrability on `(0, T) × K` of the mollified right-hand side
`-⟪b, ∇_x u_ε⟫ + R_ε`. -/
theorem integrableOn_mollified_rhs {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {u : ℝ × E → ℝ} (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun p : ℝ × E ↦
        -⟪b p, ∇ (mollifySpace μ ε hε (fun y ↦ u (p.1, y))) p.2⟫_ℝ +
          friedrichsCommutator μ ε hε (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y))
            (fun y ↦ u (p.1, y)) p.2)
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hu_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun y ↦ u (t, y)) μ ∧ (∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ U) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk,
      Measure.ae_ae_of_ae_prod (memLp_top_ae_norm_le' hu)] with t ht1 ht2
    exact ⟨⟨fun y ↦ hu.aestronglyMeasurable.mk u (t, y),
      hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht1⟩,
      ht2⟩
  have hR := integrableOn_friedrichsCommutator_spacetime hb_meas hDb_meas hDb_weak hDb_int hu
    hK hε hε1
  have hgrad_m := (aestronglyMeasurable_gradient_mollifySpace_spacetime hu ε hε).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
  set Cg := U * ∫ z, ‖∇ ((mollifierBump ε hε).normed μ) z‖ ∂μ
  have h1 : IntegrableOn
      (fun p : ℝ × E ↦ -⟪b p, ∇ (mollifySpace μ ε hε (fun y ↦ u (p.1, y))) p.2⟫_ℝ)
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hbK : Integrable b ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      simpa [IntegrableOn, ← Measure.prod_restrict] using hb_int K hK
    refine (hbK.norm.const_mul Cg).mono'
      ((continuous_inner.comp_aestronglyMeasurable
        (hbK.aestronglyMeasurable.prodMk hgrad_m)).neg) ?_
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T))
      (ν := μ.restrict K)).ae hu_slice
    filter_upwards [hlift] with ⟨t, x⟩ ⟨hm, hle⟩
    rw [norm_neg]
    have hloc := (memLp_top_of_bound hm U hle).locallyIntegrable le_top
    exact (norm_inner_le_norm _ _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_gradient_mollifySpace_le ε hε hloc hle x)
        (norm_nonneg _))
  exact h1.add hR

/-- **Mollified transport primitive identity**: for a bounded weak transport solution `u` with
initial datum `u₀`, the spatial mollification `u_ε` agrees a.e. with the absolutely continuous
time primitive starting from `u_{0, ε}` with time derivative `-⟪b, ∇_x u_ε⟫ + R_ε`. -/
theorem mollified_ae_eq_primitive {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T) {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {u₀ : E → ℝ} {u : ℝ × E → ℝ}
    (hu₀ : MemLp u₀ ∞ μ) (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (fun p : ℝ × E ↦ mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2)
      =ᵐ[(volume.restrict (Ioo 0 T)).prod μ]
      fun p : ℝ × E ↦ mollifySpace μ ε hε u₀ p.2 +
        ∫ s in (0 : ℝ)..p.1,
          (-⟪b (s, p.2), ∇ (mollifySpace μ ε hε (fun y ↦ u (s, y))) p.2⟫_ℝ +
            friedrichsCommutator μ ε hε (fun y ↦ b (s, y)) (fun y ↦ Db (s, y))
              (fun y ↦ u (s, y)) p.2) := by
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  set U₀ := (eLpNorm u₀ ∞ μ).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hU₀ : 0 ≤ U₀ := ENNReal.toReal_nonneg
  set uε : ℝ × E → ℝ := fun p ↦ mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2
  set u₀ε : E → ℝ := mollifySpace μ ε hε u₀
  set Rε : ℝ × E → ℝ := fun p ↦ friedrichsCommutator μ ε hε (fun y ↦ b (p.1, y))
    (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2
  set gε : ℝ × E → ℝ := fun p ↦ -⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ + Rε p
  set vε : ℝ × E → ℝ := fun p ↦ u₀ε p.2 + ∫ s in (0 : ℝ)..p.1, gε (s, p.2)
  have hu_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun y ↦ u (t, y)) μ ∧ (∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ U) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk,
      Measure.ae_ae_of_ae_prod (memLp_top_ae_norm_le' hu)] with t ht1 ht2
    exact ⟨⟨fun y ↦ hu.aestronglyMeasurable.mk u (t, y),
      hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht1⟩,
      ht2⟩
  have huε_le : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖uε p‖ ≤ U := by
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T)) (ν := μ)).ae
      hu_slice
    filter_upwards [hlift] with ⟨t, x⟩ ⟨_, hle⟩
    exact norm_mollifySpace_le ε hε hU hle x
  have hu₀ε_le : ∀ x : E, ‖u₀ε x‖ ≤ U₀ := fun x ↦
    norm_mollifySpace_le ε hε hU₀ (memLp_top_ae_norm_le' hu₀) x
  have huε_meas : AEStronglyMeasurable uε ((volume.restrict (Ioo 0 T)).prod μ) :=
    aestronglyMeasurable_mollifySpace_spacetime hu.aestronglyMeasurable ε hε
  have huε_memLp : MemLp uε ∞ ((volume.restrict (Ioo 0 T)).prod μ) :=
    memLp_top_of_bound huε_meas U huε_le
  have hu₀ε_cd : ContDiff ℝ (⊤ : ℕ∞) u₀ε :=
    mollifySpace_contDiff ε hε (hu₀.locallyIntegrable le_top)
  have hu₀ε_memLp : MemLp u₀ε ∞ μ :=
    memLp_top_of_bound hu₀ε_cd.continuous.aestronglyMeasurable U₀ (ae_of_all _ hu₀ε_le)
  have hgε_int : ∀ K : Set E, IsCompact K → IntegrableOn gε (Ioo 0 T ×ˢ K) (volume.prod μ) :=
    fun K hK ↦ integrableOn_mollified_rhs hb_meas hDb_meas hDb_weak hb_int hDb_int hu hK hε hε1
  -- Step A: Mollified weak PDE for uε against any test function χ
  have huε_pde : ∀ χ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
        ∂(volume.prod μ)) +
      (∫ p in Ioo 0 T ×ˢ univ, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ)) +
      ∫ x, u₀ε x * (χ : ℝ × E → ℝ) (0, x) ∂μ = 0 := by
    intro χ
    set K := Prod.snd '' tsupport (χ : ℝ × E → ℝ)
    have hK : IsCompact K := χ.hasCompactSupport.image continuous_snd
    set K₁ := Metric.closedBall (0 : E) 1 + K
    have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : E) 1).add hK
    have hρ_zero : ∀ x ∈ K, ∀ y ∉ K₁,
        (mollifierBump ε hε).normed μ (x - y) = 0 ∧
        ∇ ((mollifierBump ε hε).normed μ) (x - y) = 0 := by
      intro x hx y hy
      have hnt : x - y ∉ Metric.closedBall (0 : E) ε := fun hmem ↦ by
        have h1 : y - x ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          exact hmem.trans hε1
        exact hy ⟨y - x, h1, x, hx, by abel_nf⟩
      have hsub : tsupport ((mollifierBump ε hε).normed μ) ⊆ Metric.closedBall (0 : E) ε := by
        rw [tsupport, (mollifierBump ε hε).support_normed_eq, mollifierBump_rOut]
        exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      exact ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hnt (hsub h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hnt
          (tsupport_gradient_mollifierBump_normed_subset ε hε h)⟩
    let φ := mollifyTestFn μ ε hε χ
    have hφ_tsupp : tsupport (φ : ℝ × E → ℝ) ⊆ Iio T ×ˢ K₁ :=
      (tsupport_mollifyTestFnFun_subset ε hε χ).trans fun p hp ↦
        ⟨by rcases hp.1 with ⟨q, hq, hqp⟩; exact hqp ▸ (χ.tsupport_subset hq).1,
          (Set.add_subset_add_right (Metric.closedBall_subset_closedBall hε1)) hp.2⟩
    have hwφ := hweak φ
    -- Rewrite initial term via Fubini on K₁ × K
    have hinit : ∫ y, u₀ y * (φ : ℝ × E → ℝ) (0, y) ∂μ =
        ∫ x, u₀ε x * (χ : ℝ × E → ℝ) (0, x) ∂μ := by
      have hLHS_K1 : ∫ y, u₀ y * (φ : ℝ × E → ℝ) (0, y) ∂μ =
          ∫ y in K₁, u₀ y * (∫ x in K, (mollifierBump ε hε).normed μ (x - y) *
            (χ : ℝ × E → ℝ) (0, x) ∂μ) ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₁) fun y hy ↦ by
          have h0 : (φ : ℝ × E → ℝ) (0, y) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφ_tsupp h).2
          simp [h0]]
        refine setIntegral_congr_fun hK₁.measurableSet fun y _ ↦ ?_
        rw [show (φ : ℝ × E → ℝ) (0, y) = mollifyTestFnFun μ ε hε χ (0, y) from rfl,
          mollifyTestFnFun_eq_setIntegral ε hε χ (0, y)]
      have hRHS_K : ∫ x, u₀ε x * (χ : ℝ × E → ℝ) (0, x) ∂μ =
          ∫ x in K, (∫ y in K₁, u₀ y * ((mollifierBump ε hε).normed μ (x - y) *
            (χ : ℝ × E → ℝ) (0, x)) ∂μ) ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(0, x), h, rfl⟩)]]
        refine setIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
        simp_rw [← mul_assoc, integral_mul_const]
        congr 1; symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [(hρ_zero x hx y hy).1, mul_zero]
      rw [hLHS_K1, hRHS_K]
      simp_rw [← integral_const_mul]
      obtain ⟨Cρ, hCρ⟩ :=
        ((mollifierBump ε hε).hasCompactSupport_normed (μ := μ)).exists_bound_of_continuous
          ((mollifierBump ε hε).continuous_normed (μ := μ))
      obtain ⟨Cχ, hCχ⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
      have hint_swap : Integrable
          (fun q : E × E ↦ u₀ q.1 * ((mollifierBump ε hε).normed μ (q.2 - q.1) *
            (χ : ℝ × E → ℝ) (0, q.2))) ((μ.restrict K₁).prod (μ.restrict K)) := by
        have hfin : ((μ.restrict K₁).prod (μ.restrict K)) univ < ∞ := by
          rw [← univ_prod_univ, Measure.prod_prod]
          simp [hK₁.measure_lt_top, hK.measure_lt_top, ENNReal.mul_lt_top]
        refine (integrable_const_iff.mpr (Or.inr ⟨hfin⟩) :
            Integrable (fun _ : E × E ↦ U₀ * (max Cρ 0 * max Cχ 0)) _).mono' ?_ ?_
        · have h1 : AEStronglyMeasurable (fun q : E × E ↦ u₀ q.1)
              ((μ.restrict K₁).prod (μ.restrict K)) :=
            hu₀.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst
          have h2 : Continuous (fun q : E × E ↦ (mollifierBump ε hε).normed μ (q.2 - q.1) *
              (χ : ℝ × E → ℝ) (0, q.2)) :=
            (((mollifierBump ε hε).continuous_normed (μ := μ)).comp
              (continuous_snd.sub continuous_fst)).mul
              (χ.contDiff.continuous.comp (continuous_const.prodMk continuous_snd))
          exact h1.mul h2.aestronglyMeasurable
        · have hle := (Measure.quasiMeasurePreserving_fst (μ := μ.restrict K₁)
              (ν := μ.restrict K)).ae (ae_restrict_of_ae (memLp_top_ae_norm_le' hu₀))
          filter_upwards [hle] with ⟨y, x⟩ hy
          rw [norm_mul, norm_mul]
          refine mul_le_mul hy (mul_le_mul ((hCρ (x - y)).trans (le_max_left _ _))
            ((hCχ (0, x)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
            (by positivity) hU₀
      exact integral_integral_swap hint_swap
    -- Rewrite spacetime term via Fubini on each time slice t ∈ (0, T)
    have hsp : ∫ p in Ioo 0 T ×ˢ univ,
          u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
        (∫ p in Ioo 0 T ×ˢ univ, uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
          ∂(volume.prod μ)) +
        ∫ p in Ioo 0 T ×ˢ univ, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ) := by
      have hLHS_int := integrableOn_transport_integrand hb_int hDb_int hu φ
      have hLHS_K1 : ∫ p in Ioo 0 T ×ˢ univ,
            u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
              LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
          ∫ t in Ioo 0 T, (∫ y in K₁,
            u (t, y) * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, y)) t +
              ⟪b (t, y), ∇ (fun z ↦ (φ : ℝ × E → ℝ) (t, z)) y⟫_ℝ +
              LinearMap.trace ℝ E (Db (t, y)) * (φ : ℝ × E → ℝ) (t, y)) ∂μ) ∂volume := by
        have hres : ∫ p in Ioo 0 T ×ˢ univ,
              u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
                ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
                LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
            ∫ p in Ioo 0 T ×ˢ K₁,
              u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
                ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
                LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (measurableSet_Ioo.prod MeasurableSet.univ)
            (prod_mono le_rfl (subset_univ K₁)) fun p ⟨hp, hp1⟩ ↦ ?_
          have hnt : p ∉ tsupport (φ : ℝ × E → ℝ) := fun h ↦ hp1 ⟨hp.1, (hφ_tsupp h).2⟩
          obtain ⟨h1, h2, h3⟩ := testFunction_derivs_zero_of_notMem_tsupport φ hnt
          simp [h1, h2, h3]
        rw [hres, ← Measure.prod_restrict]
        have hintK1 : Integrable (fun p : ℝ × E ↦
            u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
              LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p))
            ((volume.restrict (Ioo 0 T)).prod (μ.restrict K₁)) := by
          rw [Measure.prod_restrict]
          exact hLHS_int.mono_set (prod_mono le_rfl (subset_univ K₁))
        exact integral_prod _ hintK1
      -- Integrability of the two RHS integrands on Ioo 0 T ×ˢ K
      obtain ⟨Cχ, hCχ⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
      obtain ⟨Cdt, hCdt⟩ := (HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
        fun p hp ↦ by by_contra h; exact hp (testFunction_derivs_zero_of_notMem_tsupport χ h).2.1
        ).exists_bound_of_continuous (continuous_deriv_fst_testFunction χ)
      have huε_dt_intK : IntegrableOn
          (fun p : ℝ × E ↦ uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1)
          (Ioo 0 T ×ˢ K) (volume.prod μ) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        have hfin : ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) univ < ∞ := by
          rw [← univ_prod_univ, Measure.prod_prod]
          simp [hK.measure_lt_top, ENNReal.mul_lt_top]
        have hle_m : (volume.restrict (Ioo 0 T)).prod (μ.restrict K) ≤
            (volume.restrict (Ioo 0 T)).prod μ :=
          Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K))
        refine (integrable_const_iff.mpr (Or.inr ⟨hfin⟩) :
            Integrable (fun _ : ℝ × E ↦ U * max Cdt 0) _).mono'
          ((huε_meas.mono_measure hle_m).mul
            (continuous_deriv_fst_testFunction χ).aestronglyMeasurable) ?_
        filter_upwards [ae_mono hle_m huε_le] with p hp
        rw [norm_mul]
        exact mul_le_mul hp ((hCdt p).trans (le_max_left _ _)) (norm_nonneg _) hU
      have hgε_χ_intK : IntegrableOn (fun p : ℝ × E ↦ gε p * (χ : ℝ × E → ℝ) p)
          (Ioo 0 T ×ˢ K) (volume.prod μ) := by
        refine ((hgε_int K hK).norm.const_mul (max Cχ 0)).mono'
          ((hgε_int K hK).aestronglyMeasurable.mul χ.contDiff.continuous.aestronglyMeasurable) ?_
        refine ae_of_all _ fun p ↦ ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hCχ p).trans (le_max_left _ _)) (norm_nonneg _)
      have hRHS_K : (∫ p in Ioo 0 T ×ˢ univ, uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
            ∂(volume.prod μ)) +
          (∫ p in Ioo 0 T ×ˢ univ, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ)) =
          ∫ t in Ioo 0 T, (∫ x in K,
            (uε (t, x) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t +
              gε (t, x) * (χ : ℝ × E → ℝ) (t, x)) ∂μ) ∂volume := by
        have h1 : ∫ p in Ioo 0 T ×ˢ univ, uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
              ∂(volume.prod μ) =
            ∫ p in Ioo 0 T ×ˢ K, uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
              ∂(volume.prod μ) := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (measurableSet_Ioo.prod MeasurableSet.univ)
            (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ ?_
          have hnt : p ∉ tsupport (χ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
          rw [(testFunction_derivs_zero_of_notMem_tsupport χ hnt).2.1, mul_zero]
        have h2 : ∫ p in Ioo 0 T ×ˢ univ, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ) =
            ∫ p in Ioo 0 T ×ˢ K, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ) := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (measurableSet_Ioo.prod MeasurableSet.univ)
            (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ ?_
          have hnt : p ∉ tsupport (χ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
          rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
        rw [h1, h2, ← integral_add huε_dt_intK hgε_χ_intK, ← Measure.prod_restrict]
        have hsum : Integrable (fun p : ℝ × E ↦
            uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1 + gε p * (χ : ℝ × E → ℝ) p)
            ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
          rw [Measure.prod_restrict]; exact huε_dt_intK.add hgε_χ_intK
        exact integral_prod _ hsum
      rw [hLHS_K1, hRHS_K]
      -- Slice-by-slice Fubini on K₁ × K for a.e. t ∈ (0, T)
      have hb_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntegrableOn (fun y ↦ b (t, y)) K₁ μ := by
        have h := hb_int K₁ hK₁; rw [IntegrableOn, ← Measure.prod_restrict] at h
        exact h.prod_right_ae
      have hDb_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntegrableOn (fun y ↦ Db (t, y)) K₁ μ := by
        have h := hDb_int K₁ hK₁; rw [IntegrableOn, ← Measure.prod_restrict] at h
        exact h.prod_right_ae
      obtain ⟨Cρ, hCρ⟩ :=
        ((mollifierBump ε hε).hasCompactSupport_normed (μ := μ)).exists_bound_of_continuous
          ((mollifierBump ε hε).continuous_normed (μ := μ))
      obtain ⟨Cgρ, hCgρ⟩ :=
        (hasCompactSupport_gradient_mollifierBump_normed (μ := μ) ε hε).exists_bound_of_continuous
          (continuous_gradient_mollifierBump_normed (μ := μ) ε hε)
      refine integral_congr_ae ?_
      filter_upwards [hu_slice, hDb_weak, hb_slice, hDb_slice] with t ⟨hu_tm, hu_tle⟩ htw hb_t hDb_t
      have hu_tloc : LocallyIntegrable (fun y ↦ u (t, y)) μ :=
        (memLp_top_of_bound hu_tm U hu_tle).locallyIntegrable le_top
      have htr_t : IntegrableOn (fun y ↦ LinearMap.trace ℝ E (Db (t, y))) K₁ μ := by
        simp_rw [← TauCeti.traceCLM_apply]
        exact (TauCeti.traceCLM ℝ E).integrable_comp hDb_t
      set Ft : E → E → ℝ := fun y x ↦
        u (t, y) * ((mollifierBump ε hε).normed μ (x - y) *
            deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t +
          (-⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
            LinearMap.trace ℝ E (Db (t, y)) * (mollifierBump ε hε).normed μ (x - y)) *
            (χ : ℝ × E → ℝ) (t, x))
      have hFt_int : Integrable (Function.uncurry Ft) ((μ.restrict K₁).prod (μ.restrict K)) := by
        have hdom_y : Integrable (fun y ↦
            U * (max Cρ 0 * max Cdt 0 + (max Cgρ 0 * ‖b (t, y)‖ +
              max Cρ 0 * ‖LinearMap.trace ℝ E (Db (t, y))‖) * max Cχ 0)) (μ.restrict K₁) :=
          (((integrableOn_const hK₁.measure_lt_top.ne :
              Integrable (fun _ : E ↦ max Cρ 0 * max Cdt 0) (μ.restrict K₁)).add
            (((hb_t.norm.const_mul _).add (htr_t.norm.const_mul _)).mul_const _)).const_mul U)
        have hdom : Integrable (fun q : E × E ↦
            U * (max Cρ 0 * max Cdt 0 + (max Cgρ 0 * ‖b (t, q.1)‖ +
              max Cρ 0 * ‖LinearMap.trace ℝ E (Db (t, q.1))‖) * max Cχ 0))
            ((μ.restrict K₁).prod (μ.restrict K)) := by
          have h1K : Integrable (fun _ : E ↦ (1 : ℝ)) (μ.restrict K) :=
            integrableOn_const hK.measure_lt_top.ne
          simpa [smul_eq_mul, mul_one] using hdom_y.smul_prod h1K
        have hmeas : AEStronglyMeasurable (Function.uncurry Ft)
            ((μ.restrict K₁).prod (μ.restrict K)) := by
          have hm_u : AEStronglyMeasurable (fun q : E × E ↦ u (t, q.1))
              ((μ.restrict K₁).prod (μ.restrict K)) :=
            hu_tm.restrict.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have hm_b : AEStronglyMeasurable (fun q : E × E ↦ b (t, q.1))
              ((μ.restrict K₁).prod (μ.restrict K)) :=
            hb_t.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have hm_tr : AEStronglyMeasurable (fun q : E × E ↦ LinearMap.trace ℝ E (Db (t, q.1)))
              ((μ.restrict K₁).prod (μ.restrict K)) :=
            htr_t.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst
          have hc_sub : Continuous (fun q : E × E ↦ q.2 - q.1) := continuous_snd.sub continuous_fst
          have hm_ρ := (((mollifierBump (E := E) ε hε).continuous_normed (μ := μ)).comp
            hc_sub).aestronglyMeasurable (μ := (μ.restrict K₁).prod (μ.restrict K))
          have hm_gρ := ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp
            hc_sub).aestronglyMeasurable (μ := (μ.restrict K₁).prod (μ.restrict K))
          have hm_dt := ((continuous_deriv_fst_testFunction χ).comp
            ((continuous_const (y := t)).prodMk continuous_snd)).aestronglyMeasurable
              (μ := (μ.restrict K₁).prod (μ.restrict K))
          have hm_χ := (χ.contDiff.continuous.comp
            ((continuous_const (y := t)).prodMk continuous_snd)).aestronglyMeasurable
              (μ := (μ.restrict K₁).prod (μ.restrict K))
          exact hm_u.mul ((hm_ρ.mul hm_dt).add
            (((continuous_inner.comp_aestronglyMeasurable (hm_b.prodMk hm_gρ)).neg.add
              (hm_tr.mul hm_ρ)).mul hm_χ))
        refine hdom.mono' hmeas ?_
        have hle := (Measure.quasiMeasurePreserving_fst (μ := μ.restrict K₁) (ν := μ.restrict K)).ae
          (ae_restrict_of_ae hu_tle)
        filter_upwards [hle] with ⟨y, x⟩ hy
        dsimp only [Function.uncurry, Ft]; rw [norm_mul]
        refine mul_le_mul hy ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hU
        · rw [norm_mul]
          exact mul_le_mul ((hCρ (x - y)).trans (le_max_left _ _))
            ((hCdt (t, x)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
        · rw [norm_mul]
          refine mul_le_mul ?_ ((hCχ (t, x)).trans (le_max_left _ _)) (norm_nonneg _) (by
            positivity)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_neg]
            exact (norm_inner_le_norm _ _).trans (by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right ((hCgρ (x - y)).trans (le_max_left _ _))
                (norm_nonneg _))
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hCρ (x - y)).trans (le_max_left _ _))
              (norm_nonneg _)
      have hL_eq : ∀ y : E,
          u (t, y) * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, y)) t +
            ⟪b (t, y), ∇ (fun z ↦ (φ : ℝ × E → ℝ) (t, z)) y⟫_ℝ +
            LinearMap.trace ℝ E (Db (t, y)) * (φ : ℝ × E → ℝ) (t, y)) =
          ∫ x in K, Ft y x ∂μ := fun y ↦ by
        have h1 : deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, y)) t =
            ∫ x in K, (mollifierBump ε hε).normed μ (x - y) *
              deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t ∂μ := by
          rw [show (φ : ℝ × E → ℝ) = mollifyTestFn μ ε hε χ from rfl,
            mollifyTestFn_deriv_fst ε hε χ t y]
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          have hnt : (t, x) ∉ tsupport (χ : ℝ × E → ℝ) := fun h ↦ hx ⟨(t, x), h, rfl⟩
          rw [(testFunction_derivs_zero_of_notMem_tsupport χ hnt).2.1, mul_zero]
        have h2 : ⟪b (t, y), ∇ (fun z ↦ (φ : ℝ × E → ℝ) (t, z)) y⟫_ℝ =
            ∫ x in K, -⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ *
              (χ : ℝ × E → ℝ) (t, x) ∂μ := by
          rw [show (φ : ℝ × E → ℝ) = mollifyTestFn μ ε hε χ from rfl,
            mollifyTestFn_gradient_snd ε hε χ t y, inner_neg_right]
          have hint_x : IntegrableOn
              (fun x ↦ (χ : ℝ × E → ℝ) (t, x) • ∇ ((mollifierBump ε hε).normed μ) (x - y)) K μ :=
            ((χ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).smul
              ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp
                (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact hK
          have heq_int : ∫ x, (χ : ℝ × E → ℝ) (t, x) •
                ∇ ((mollifierBump ε hε).normed μ) (x - y) ∂μ =
              ∫ x in K, (χ : ℝ × E → ℝ) (t, x) •
                ∇ ((mollifierBump ε hε).normed μ) (x - y) ∂μ := by
            symm
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
            have h0 : (χ : ℝ × E → ℝ) (t, x) = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, x), h, rfl⟩
            simp [h0]
          rw [heq_int, ← innerSL_apply_apply ℝ (b (t, y)),
            ← (innerSL ℝ (b (t, y))).integral_comp_comm hint_x, ← integral_neg]
          refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
          simp only [innerSL_apply_apply, inner_smul_right]; ring
        have h3 : LinearMap.trace ℝ E (Db (t, y)) * (φ : ℝ × E → ℝ) (t, y) =
            ∫ x in K, LinearMap.trace ℝ E (Db (t, y)) *
              (mollifierBump ε hε).normed μ (x - y) * (χ : ℝ × E → ℝ) (t, x) ∂μ := by
          rw [show (φ : ℝ × E → ℝ) (t, y) = mollifyTestFnFun μ ε hε χ (t, y) from rfl,
            mollifyTestFnFun_eq_setIntegral ε hε χ (t, y), ← integral_const_mul]
          refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ by ring
        have hi1 : IntegrableOn (fun x ↦ (mollifierBump ε hε).normed μ (x - y) *
            deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t) K μ :=
          ((((mollifierBump ε hε).continuous_normed (μ := μ)).comp
            (continuous_id.sub continuous_const)).mul
            ((continuous_deriv_fst_testFunction χ).comp
              (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hK
        have hi2 : IntegrableOn (fun x ↦ -⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ *
            (χ : ℝ × E → ℝ) (t, x)) K μ :=
          (((continuous_inner.comp (continuous_const.prodMk
            ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp
              (continuous_id.sub continuous_const)))).neg).mul
            (χ.contDiff.continuous.comp
              (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hK
        have hi3 : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (Db (t, y)) *
            (mollifierBump ε hε).normed μ (x - y) * (χ : ℝ × E → ℝ) (t, x)) K μ :=
          ((continuous_const.mul (((mollifierBump ε hε).continuous_normed (μ := μ)).comp
            (continuous_id.sub continuous_const))).mul
            (χ.contDiff.continuous.comp
              (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hK
        have hi12 : IntegrableOn (fun x ↦ (mollifierBump ε hε).normed μ (x - y) *
            deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t +
            -⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ *
              (χ : ℝ × E → ℝ) (t, x)) K μ := hi1.add hi2
        rw [h1, h2, h3, ← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_const_mul]
        refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ by dsimp only [Ft]; ring
      have hR_eq : ∀ x ∈ K,
          ∫ y in K₁, Ft y x ∂μ =
            uε (t, x) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t +
              gε (t, x) * (χ : ℝ × E → ℝ) (t, x) := fun x hx ↦ by
        have hfull : ∫ y in K₁, Ft y x ∂μ = ∫ y, Ft y x ∂μ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            obtain ⟨h0, h0'⟩ := hρ_zero x hx y hy
            dsimp only [Ft]; rw [h0, h0']; simp
        rw [hfull]
        have h_uε_int :
            Integrable (fun y ↦ u (t, y) * (mollifierBump ε hε).normed μ (x - y)) μ := by
          refine (((mollifierBump ε hε).integrable_normed.comp_sub_left x).const_mul U).mono'
            (hu_tm.mul (((mollifierBump ε hε).continuous_normed (μ := μ)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
          filter_upwards [hu_tle] with y hy
          rw [norm_mul, Real.norm_of_nonneg ((mollifierBump ε hε).nonneg_normed (x := x - y))]
          exact mul_le_mul_of_nonneg_right hy ((mollifierBump ε hε).nonneg_normed (x := x - y))
        have h_grad_int : Integrable
            (fun y ↦ u (t, y) • ∇ ((mollifierBump ε hε).normed μ) (x - y)) μ := by
          have hgρ_int : Integrable (fun y ↦ ∇ ((mollifierBump ε hε).normed μ) y) μ :=
            (continuous_gradient_mollifierBump_normed (μ := μ) ε hε
              ).integrable_of_hasCompactSupport
              (hasCompactSupport_gradient_mollifierBump_normed (μ := μ) ε hε)
          refine ((hgρ_int.norm.comp_sub_left x).const_mul U).mono'
            (hu_tm.smul ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
          filter_upwards [hu_tle] with y hy
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
        have h_g_int : Integrable (fun y ↦
            u (t, y) * (-⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
              LinearMap.trace ℝ E (Db (t, y)) * (mollifierBump ε hε).normed μ (x - y))) μ := by
          refine (integrableOn_iff_integrable_of_support_subset (s := K₁) fun y hy ↦ by
            by_contra hy1
            obtain ⟨h0, h0'⟩ := hρ_zero x hx y hy1
            exact hy (by simp [h0, h0'])).mp ?_
          refine (((hb_t.norm.const_mul (max Cgρ 0)).add
            (htr_t.norm.const_mul (max Cρ 0))).const_mul U).mono'
            (hu_tm.restrict.mul
              ((continuous_inner.comp_aestronglyMeasurable
                (hb_t.aestronglyMeasurable.prodMk
                  ((continuous_gradient_mollifierBump_normed (μ := μ) ε hε).comp
                    (continuous_const.sub continuous_id)).aestronglyMeasurable)).neg.add
                (htr_t.aestronglyMeasurable.mul
                  (((mollifierBump ε hε).continuous_normed (μ := μ)).comp
                    (continuous_const.sub continuous_id)).aestronglyMeasurable))) ?_
          filter_upwards [ae_restrict_of_ae hu_tle] with y hy
          rw [norm_mul]
          refine mul_le_mul hy ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hU
          · rw [norm_neg]
            exact (norm_inner_le_norm _ _).trans (by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right ((hCgρ (x - y)).trans (le_max_left _ _))
                (norm_nonneg _))
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hCρ (x - y)).trans (le_max_left _ _))
              (norm_nonneg _)
        have h_b_grad : -⟪b (t, x), ∇ (fun y ↦ uε (t, y)) x⟫_ℝ =
            ∫ y, u (t, y) * (-⟪b (t, x), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ) ∂μ := by
          rw [show (fun y ↦ uε (t, y)) = mollifySpace μ ε hε (fun y ↦ u (t, y)) from rfl,
            gradient_mollifySpace_eq ε hε hu_tloc x, ← innerSL_apply_apply ℝ (b (t, x)),
            ← (innerSL ℝ (b (t, x))).integral_comp_comm h_grad_int, ← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp only [innerSL_apply_apply, inner_smul_right]; ring
        have h_g_eq : gε (t, x) =
            ∫ y, u (t, y) * (-⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
              LinearMap.trace ℝ E (Db (t, y)) * (mollifierBump ε hε).normed μ (x - y)) ∂μ := by
          have h_bx_int : Integrable (fun y ↦
              u (t, y) * (-⟪b (t, x), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ)) μ := by
            refine (((innerSL ℝ (b (t, x))).integrable_comp h_grad_int).neg).congr
              (ae_of_all _ fun y ↦ ?_)
            simp only [Pi.neg_apply, innerSL_apply_apply, inner_smul_right]; ring
          have h_R_int : Integrable (fun y ↦ u (t, y) *
              (⟪b (t, x) - b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
                LinearMap.trace ℝ E (Db (t, y)) * (mollifierBump ε hε).normed μ (x - y))) μ := by
            refine (h_g_int.sub h_bx_int).congr (ae_of_all _ fun y ↦ ?_)
            simp only [Pi.sub_apply, inner_sub_left]; ring
          change -⟪b (t, x), ∇ (fun y ↦ uε (t, y)) x⟫_ℝ +
            ∫ y, u (t, y) * (⟪b (t, x) - b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
              LinearMap.trace ℝ E (Db (t, y)) * (mollifierBump ε hε).normed μ (x - y)) ∂μ = _
          rw [h_b_grad, ← integral_add h_bx_int h_R_int]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [inner_sub_left]; ring)
        have hsplit : ∀ y : E, Ft y x =
            (u (t, y) * (mollifierBump ε hε).normed μ (x - y)) *
              deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t +
            (u (t, y) * (-⟪b (t, y), ∇ ((mollifierBump ε hε).normed μ) (x - y)⟫_ℝ +
              LinearMap.trace ℝ E (Db (t, y)) * (mollifierBump ε hε).normed μ (x - y))) *
              (χ : ℝ × E → ℝ) (t, x) := fun y ↦ by dsimp only [Ft]; ring
        simp_rw [hsplit]
        rw [integral_add (h_uε_int.mul_const _) (h_g_int.mul_const _),
          integral_mul_const, integral_mul_const, h_g_eq]
        rfl
      calc ∫ y in K₁, u (t, y) * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, y)) t +
              ⟪b (t, y), ∇ (fun z ↦ (φ : ℝ × E → ℝ) (t, z)) y⟫_ℝ +
              LinearMap.trace ℝ E (Db (t, y)) * (φ : ℝ × E → ℝ) (t, y)) ∂μ
          = ∫ y in K₁, (∫ x in K, Ft y x ∂μ) ∂μ :=
            setIntegral_congr_fun hK₁.measurableSet fun y _ ↦ hL_eq y
        _ = ∫ x in K, (∫ y in K₁, Ft y x ∂μ) ∂μ := integral_integral_swap hFt_int
        _ = ∫ x in K, (uε (t, x) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t +
              gε (t, x) * (χ : ℝ × E → ℝ) (t, x)) ∂μ :=
            setIntegral_congr_fun hK.measurableSet hR_eq
    linarith [hwφ, hinit, hsp]
  -- Step B: Deduplicate integrability of vε on (0, T) × K and identify uε =ᵐ vε
  have hvε_intK : ∀ K : Set E, IsCompact K → IntegrableOn vε (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    intro K hK
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hgK : Integrable gε ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      simpa [IntegrableOn, ← Measure.prod_restrict] using hgε_int K hK
    have hfin : ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) univ < ∞ := by
      rw [← univ_prod_univ, Measure.prod_prod]
      simp [hK.measure_lt_top, ENNReal.mul_lt_top]
    have h1 : Integrable (fun q : ℝ × E ↦ u₀ε q.2)
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) :=
      (integrable_const_iff.mpr (Or.inr ⟨hfin⟩) : Integrable (fun _ : ℝ × E ↦ U₀) _).mono'
        (hu₀ε_cd.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun q ↦ hu₀ε_le q.2)
    have h2 : Integrable (fun q : ℝ × E ↦ ∫ s in (0 : ℝ)..q.1, gε (s, q.2))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      set g' := hgK.aestronglyMeasurable.mk gε
      have hae_x : ∀ᵐ x ∂μ.restrict K,
          (fun s ↦ gε (s, x)) =ᵐ[volume.restrict (Ioo 0 T)] fun s ↦ g' (s, x) :=
        Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
            hgK.aestronglyMeasurable.ae_eq_mk)
      have hlift := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioo 0 T))
        (ν := μ.restrict K)).ae hae_x
      have ht_mem : ∀ᵐ q ∂(volume.restrict (Ioo 0 T)).prod (μ.restrict K), q.1 ∈ Ioo 0 T :=
        (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T))
          (ν := μ.restrict K)).ae (ae_restrict_mem measurableSet_Ioo)
      have hae_H : (fun q : ℝ × E ↦ ∫ s in (0 : ℝ)..q.1, gε (s, q.2))
          =ᵐ[(volume.restrict (Ioo 0 T)).prod (μ.restrict K)]
          fun q : ℝ × E ↦ ∫ s in Ioo 0 T, (if s ≤ q.1 then g' (s, q.2) else 0) ∂volume := by
        filter_upwards [hlift, ht_mem] with ⟨t, x⟩ hx ht
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        have hmeas_I : (Iic t ∩ Ioo 0 T) =ᵐ[volume] Ioo 0 t := by
          have : Iic t ∩ Ioo 0 T = Ioc 0 t := by
            ext s; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt ht.2⟩⟩
          rw [this]; exact Ioo_ae_eq_Ioc.symm
        have hstep1 : ∫ s in Ioo 0 t, gε (s, x) ∂volume =
            ∫ s in Ioo 0 T, (Iic t).indicator (fun s ↦ gε (s, x)) s ∂volume := by
          rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
            Measure.restrict_congr_set hmeas_I]
        rw [hstep1]
        refine integral_congr_ae ?_
        filter_upwards [hx] with s hs
        by_cases hst : s ≤ t
        · simp [hst, hs]
        · simp [hst]
      have hsm : StronglyMeasurable (fun r : (ℝ × E) × ℝ ↦
          if r.2 ≤ r.1.1 then g' (r.2, r.1.2) else 0) :=
        (hgK.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ite
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
          stronglyMeasurable_const
      have hmeas_H : AEStronglyMeasurable (fun q : ℝ × E ↦ ∫ s in (0 : ℝ)..q.1, gε (s, q.2))
          ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) :=
        hsm.integral_prod_right'.aestronglyMeasurable.congr hae_H.symm
      have hdom : Integrable (fun q : ℝ × E ↦ ∫ s in Ioo 0 T, ‖gε (s, q.2)‖ ∂volume)
          ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
        have h1T : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 T)) :=
          integrableOn_const measure_Ioo_lt_top.ne
        simpa [smul_eq_mul, one_mul] using h1T.smul_prod hgK.norm.integral_prod_right
      refine hdom.mono' hmeas_H ?_
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioo 0 T))
        (ν := μ.restrict K)).ae hgK.prod_left_ae, ht_mem] with ⟨t, x⟩ hgx ht
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hgx.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Ioo_subset_Ioo_right ht.2.le)))
    exact h1.add h2
  have hdiff_loc : LocallyIntegrableOn (fun p ↦ uε p - vε p) (Ioo 0 T ×ˢ univ) (volume.prod μ) := by
    intro p _
    obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds p.2
    refine ⟨Ioo 0 T ×ˢ K, ?_, ?_⟩
    · rw [show Ioo 0 T ×ˢ K = (univ ×ˢ K) ∩ (Ioo 0 T ×ˢ univ) by ext q; simp [and_comm]]
      exact inter_mem (nhdsWithin_le_nhds (prod_mem_nhds Filter.univ_mem hK_nhds))
        self_mem_nhdsWithin
    · have hu_K : IntegrableOn uε (Ioo 0 T ×ˢ K) (volume.prod μ) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        have hfin : ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) univ < ∞ := by
          rw [← univ_prod_univ, Measure.prod_prod]
          simp [hK.measure_lt_top, ENNReal.mul_lt_top]
        exact (integrable_const_iff.mpr (Or.inr ⟨hfin⟩) : Integrable (fun _ : ℝ × E ↦ U) _).mono'
          (huε_meas.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K))))
          (ae_mono (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K))) huε_le)
      exact hu_K.sub (hvε_intK K hK)
  have horth : ∀ χ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      ∫ p in Ioo 0 T ×ˢ univ, (uε p - vε p) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
        ∂(volume.prod μ) = 0 := by
    intro χ
    set K := Prod.snd '' tsupport (χ : ℝ × E → ℝ)
    have hK : IsCompact K := χ.hasCompactSupport.image continuous_snd
    have hgK : Integrable gε ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      simpa [IntegrableOn, ← Measure.prod_restrict] using hgε_int K hK
    obtain ⟨Cχ, hCχ⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
    obtain ⟨Cdt, hCdt⟩ := (HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
      fun p hp ↦ by by_contra h; exact hp (testFunction_derivs_zero_of_notMem_tsupport χ h).2.1
      ).exists_bound_of_continuous (continuous_deriv_fst_testFunction χ)
    have hv_K := hvε_intK K hK
    have hv_dt_K : IntegrableOn
        (fun p : ℝ × E ↦ vε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1)
        (Ioo 0 T ×ˢ K) (volume.prod μ) :=
      (hv_K.norm.const_mul (max Cdt 0)).mono'
        (hv_K.aestronglyMeasurable.mul
          (continuous_deriv_fst_testFunction χ).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hCdt p).trans (le_max_left _ _)) (norm_nonneg _))
    have hg_χ_K : IntegrableOn (fun p : ℝ × E ↦ gε p * (χ : ℝ × E → ℝ) p)
        (Ioo 0 T ×ˢ K) (volume.prod μ) :=
      ((hgε_int K hK).norm.const_mul (max Cχ 0)).mono'
        ((hgε_int K hK).aestronglyMeasurable.mul χ.contDiff.continuous.aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hCχ p).trans (le_max_left _ _)) (norm_nonneg _))
    have hv_pde : (∫ p in Ioo 0 T ×ˢ univ,
          vε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ)) +
        (∫ p in Ioo 0 T ×ˢ univ, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ)) +
        ∫ x, u₀ε x * (χ : ℝ × E → ℝ) (0, x) ∂μ = 0 := by
      have hv_dt_K' : Integrable
          (fun p : ℝ × E ↦ vε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1)
          ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
        rwa [IntegrableOn, ← Measure.prod_restrict] at hv_dt_K
      have hg_χ_K' : Integrable (fun p : ℝ × E ↦ gε p * (χ : ℝ × E → ℝ) p)
          ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
        rwa [IntegrableOn, ← Measure.prod_restrict] at hg_χ_K
      have h1 : ∫ p in Ioo 0 T ×ˢ univ, vε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1
            ∂(volume.prod μ) =
          ∫ x in K, (∫ t in Ioo 0 T,
            vε (t, x) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t ∂volume) ∂μ := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ)
          (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ by
            have hnt : p ∉ tsupport (χ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
            rw [(testFunction_derivs_zero_of_notMem_tsupport χ hnt).2.1, mul_zero],
          ← Measure.prod_restrict]
        exact integral_prod_symm _ hv_dt_K'
      have h2 : ∫ p in Ioo 0 T ×ˢ univ, gε p * (χ : ℝ × E → ℝ) p ∂(volume.prod μ) =
          ∫ x in K, (∫ t in Ioo 0 T, gε (t, x) * (χ : ℝ × E → ℝ) (t, x) ∂volume) ∂μ := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ)
          (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ by
            have hnt : p ∉ tsupport (χ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
            rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero],
          ← Measure.prod_restrict]
        exact integral_prod_symm _ hg_χ_K'
      have h3 : ∫ x, u₀ε x * (χ : ℝ × E → ℝ) (0, x) ∂μ =
          ∫ x in K, u₀ε x * (χ : ℝ × E → ℝ) (0, x) ∂μ := by
        symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(0, x), h, rfl⟩)]
      rw [h1, h2, h3]
      have hi1 := hv_dt_K'.integral_prod_right
      have hi2 := hg_χ_K'.integral_prod_right
      have hi12 : IntegrableOn (fun x ↦ (∫ t in Ioo 0 T,
            vε (t, x) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, x)) t ∂volume) +
          ∫ t in Ioo 0 T, gε (t, x) * (χ : ℝ × E → ℝ) (t, x) ∂volume) K μ := hi1.add hi2
      have hi3 : IntegrableOn (fun x ↦ u₀ε x * (χ : ℝ × E → ℝ) (0, x)) K μ :=
        (integrable_init_mul_testFunction hu₀ε_memLp χ).integrableOn
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hgK.prod_left_ae] with x hgx
      have hfT : (χ : ℝ × E → ℝ) (T, x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl T) (χ.tsupport_subset h).1
      simpa [vε, Function.comp_def] using integral_comp_primitive_mul_deriv_eq hT hgx contDiff_id
        (χ.contDiff.comp (contDiff_id.prodMk contDiff_const)) hfT
    have h_sub : ∫ p in Ioo 0 T ×ˢ univ,
          (uε p - vε p) * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ) =
        (∫ p in Ioo 0 T ×ˢ univ,
          uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ)) -
        ∫ p in Ioo 0 T ×ˢ univ,
          vε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ) := by
      have hu_int : IntegrableOn
          (fun p : ℝ × E ↦ uε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1)
          (Ioo 0 T ×ˢ univ) (volume.prod μ) := by
        simpa using integrableOn_transport_integrand (b := 0) (Db := 0)
          (fun _ _ ↦ integrableOn_zero) (fun _ _ ↦ integrableOn_zero) huε_memLp χ
      have hv_int : IntegrableOn
          (fun p : ℝ × E ↦ vε p * deriv (fun s ↦ (χ : ℝ × E → ℝ) (s, p.2)) p.1)
          (Ioo 0 T ×ˢ univ) (volume.prod μ) := by
        rw [IntegrableOn]
        refine Integrable.congr ((integrable_indicator_iff
          (measurableSet_Ioo.prod hK.measurableSet)).mpr (by
            rw [IntegrableOn, Measure.restrict_restrict (measurableSet_Ioo.prod hK.measurableSet),
              inter_eq_left.mpr (prod_mono le_rfl (subset_univ K))]; exact hv_dt_K)) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
        by_cases hpK : p ∈ Ioo 0 T ×ˢ K
        · rw [indicator_of_mem hpK]
        · rw [indicator_of_notMem hpK, (testFunction_derivs_zero_of_notMem_tsupport χ
            fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩).2.1, mul_zero]
      simp_rw [sub_mul]; exact integral_sub hu_int hv_int
    linarith [h_sub, huε_pde χ, hv_pde]
  exact (locallyIntegrableOn_ae_eq_zero_of_integral_deriv_eq_zero hT hdiff_loc horth).mono
    fun p hp ↦ sub_eq_zero.mp hp

end SpatialMollification

end MeasureTheory
