module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannWeakTools
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Distributional Positivity and Characteristic Transport Equivalence

Core distributional PDE, Galilean-shear, and characteristic-transport lemmas for the
DiPerna–Lions renormalized Boltzmann proof: fundamental positivity against nonnegative $C_c^\infty$
test functions, the characteristic chain rule, smooth step bump mollifications, the continuous
measure-preserving Galilean spacetime shear, local integrability and a.e. mollifier convergence
along almost every free-streaming characteristic, and the converse deduction of the distributional
transport equation from integral equality along characteristics.

## Main declarations

- **Positivity & characteristic chain rule**:
  `MeasureTheory.ae_nonneg_of_integral_contDiff_smul_nonneg`,
  `MeasureTheory.deriv_comp_characteristic`, `MeasureTheory.transport_test_chain_rule`.
- **Smooth step bumps & Galilean shear**: `MeasureTheory.smoothStepBump_props`,
  `MeasureTheory.galileanSpacetimeEquiv`, `MeasureTheory.galileanSpacetimeEquiv_apply`,
  `MeasureTheory.galileanSpacetimeEquiv_symm_apply`,
  `MeasureTheory.continuous_galileanSpacetimeEquiv`,
  `MeasureTheory.measurePreserving_galileanSpacetime`.
- **Characteristic local integrability, mollifiers & distributional converse**:
  `MeasureTheory.ae_locallyIntegrableOn_char_Ioi`,
  `MeasureTheory.ae_locallyIntegrableOn_char_Ici`,
  `MeasureTheory.exists_subseq_mollifier_ae_Ioi`, `MeasureTheory.bump_bound_normed`,
  `MeasureTheory.transport_dist_eq_zero_of_ae_characteristic_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section DistributionalTransport

/-- **Fundamental Lemma of Positivity**: a locally integrable function $f$ on a finite-dimensional
real normed space whose pairing with every nonnegative $C_c^\infty$ test function is nonnegative
satisfies $f \ge 0$ almost everywhere. -/
theorem ae_nonneg_of_integral_contDiff_smul_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : LocallyIntegrable f μ)
    (hpos : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, φ x * f x ∂μ) :
    0 ≤ᵐ[μ] f := by
  have hball : ∀ R : ℕ, 0 ≤ᵐ[μ.restrict (Metric.closedBall (0 : E) (R : ℝ))] f := fun R ↦ by
    let B : Set E := Metric.closedBall (0 : E) (R : ℝ)
    let B2 : Set E := Metric.closedBall (0 : E) ((R : ℝ) + 2)
    refine ae_nonneg_of_forall_setIntegral_nonneg
      (hf.integrableOn_isCompact (isCompact_closedBall _ _)) fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs]
    let t : Set E := s ∩ B
    have ht_meas : MeasurableSet t := hs.inter measurableSet_closedBall
    let a : E → ℝ := t.indicator (fun _ ↦ (1 : ℝ))
    have ha_nn : ∀ x, 0 ≤ a x := fun x ↦ by
      dsimp only [a]; by_cases hx : x ∈ t <;> simp [hx]
    have ha_le : ∀ x, a x ≤ 1 := fun x ↦ by
      dsimp only [a]; by_cases hx : x ∈ t <;> simp [hx]
    have ha_supp : HasCompactSupport a :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R : ℝ))
        fun x hx ↦ by
          by_contra hxB
          have hxt : x ∉ t := fun h ↦ hxB h.2
          exact hx (by simp [a, hxt])
    have ha_int : Integrable a μ :=
      (integrableOn_const (hs := (measure_mono Set.inter_subset_right |>.trans_lt
        measure_closedBall_lt_top).ne)).integrable_indicator ht_meas
    let fR : E → ℝ := B2.indicator f
    have hfR_int : Integrable fR μ :=
      (hf.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    let phi : ℕ → ContDiffBump (0 : E) := fun k ↦
      ⟨1 / (2 * ((k : ℝ) + 2)), 1 / ((k : ℝ) + 2), by positivity, by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hk]; linarith⟩
    have hphi_lim : Tendsto (fun k : ℕ ↦ (phi k).rOut) atTop (𝓝 0) := by
      simpa [phi, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hconv_L1 : Tendsto (fun k : ℕ ↦
        ∫ x, |((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x - fR x| ∂μ)
        atTop (𝓝 0) := by
      have hlint := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hphi_lim hfR_int
      have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlint
      simp only [ENNReal.toReal_zero] at htoReal
      refine htoReal.congr fun k ↦ ?_
      have hi : Integrable (fun x ↦
          ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x - fR x) μ :=
        ((phi k).integrable_normed.integrable_convolution
          (ContinuousLinearMap.lsmul ℝ ℝ) hfR_int).sub hfR_int
      dsimp only [Function.comp_apply]
      simp_rw [← ofReal_norm, Real.norm_eq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hpair_lim : Tendsto (fun k : ℕ ↦
        ∫ x, a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x ∂μ)
        atTop (𝓝 (∫ x, a x * fR x ∂μ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv_L1) ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hck_int : Integrable
          ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) μ :=
        (phi k).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfR_int
      have hi1 : Integrable (fun x ↦ a x *
          ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x) μ :=
        hck_int.norm.mono' (ha_int.aestronglyMeasurable.mul hck_int.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn x)]
            exact mul_le_of_le_one_left (abs_nonneg _) (ha_le x))
      have hi2 : Integrable (fun x ↦ a x * fR x) μ :=
        hfR_int.norm.mono' (ha_int.aestronglyMeasurable.mul hfR_int.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn x)]
            exact mul_le_of_le_one_left (abs_nonneg _) (ha_le x))
      rw [Real.dist_eq, ← integral_sub hi1 hi2]
      have hle : |∫ x, (a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x -
          a x * fR x) ∂μ| ≤
          ∫ x, |((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x - fR x| ∂μ := by
        calc |∫ x, (a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x -
                a x * fR x) ∂μ|
            = ‖∫ x, (a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x -
                a x * fR x) ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x -
                a x * fR x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, |((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x - fR x| ∂μ :=
              integral_mono (hi1.sub hi2).norm (hck_int.sub hfR_int).abs fun x ↦ by
                rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (ha_nn x)]
                exact mul_le_of_le_one_left (abs_nonneg _) (ha_le x)
      have hNk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hNk
      exact hle.trans_lt hNk
    have hpair_nn : ∀ k : ℕ,
        0 ≤ ∫ x, a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x ∂μ := fun k ↦ by
      let ψk : E → ℝ := (phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] a
      have hψk_cd : ContDiff ℝ ∞ ψk :=
        (phi k).hasCompactSupport_normed.contDiff_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (phi k).contDiff_normed ha_int.locallyIntegrable
      have hψk_cs : HasCompactSupport ψk :=
        (phi k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) ha_supp
      have hψk_nn : ∀ z, 0 ≤ ψk z := fun z ↦
        integral_nonneg fun y ↦ mul_nonneg ((phi k).nonneg_normed y) (ha_nn (z - y))
      have hψk_out : ∀ z, z ∉ B2 → ψk z = 0 := fun z hz ↦ by
        have hgt : (R : ℝ) + 2 < ‖z‖ := by
          simpa [B2, Metric.mem_closedBall, dist_zero_right] using hz
        have h0 : ∀ y : E, (phi k).normed μ y * a (z - y) = 0 := fun y ↦ by
          by_cases hy : ‖y‖ < 1 / ((k : ℝ) + 2)
          · have hy1 : ‖y‖ < 1 := hy.trans (by
              rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; linarith)
            have hzy : z - y ∉ B := by
              simp only [B, Metric.mem_closedBall, dist_zero_right, not_le]
              have := norm_sub_norm_le z y; linarith
            have hzyt : z - y ∉ t := fun h ↦ hzy h.2
            simp [a, hzyt]
          · push Not at hy
            have hny : (phi k).normed μ y = 0 := by
              rw [ContDiffBump.normed_def,
                (phi k).zero_of_le_dist (by simpa [phi, dist_zero_right] using hy), zero_div]
            rw [hny, zero_mul]
        simp only [ψk, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, h0,
          integral_zero]
      have hjoint : Integrable (fun p : E × E ↦ a p.1 * ((phi k).normed μ (p.1 - p.2) * fR p.2))
          (μ.prod μ) := by
        have hm : AEStronglyMeasurable
            (fun p : E × E ↦ a p.1 * ((phi k).normed μ (p.1 - p.2) * fR p.2)) (μ.prod μ) :=
          ha_int.aestronglyMeasurable.comp_fst.mul
            ((((phi k).contDiff_normed (n := 0)).continuous.comp
              (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
              hfR_int.aestronglyMeasurable.comp_snd)
        rw [integrable_prod_iff' hm]
        refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
        · have h1 : Integrable (fun x : E ↦ (phi k).normed μ (x - z)) μ :=
            (phi k).integrable_normed.comp_sub_right z
          exact (h1.const_mul |fR z|).mono'
            (ha_int.aestronglyMeasurable.mul
              ((((phi k).contDiff_normed (n := 0)).continuous.comp
                (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
                (aestronglyMeasurable_const (b := fR z))))
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_nn x),
                abs_of_nonneg ((phi k).nonneg_normed _), mul_comm ((phi k).normed μ _)]
              exact mul_le_of_le_one_left
                (mul_nonneg (abs_nonneg _) ((phi k).nonneg_normed _)) (ha_le x))
        · refine hfR_int.norm.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
          · exact ((ha_int.aestronglyMeasurable.comp_snd.mul
              ((((phi k).contDiff_normed (n := 0)).continuous.comp
                (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
                hfR_int.aestronglyMeasurable.comp_fst)).norm).integral_prod_right'
          · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Real.norm_eq_abs]
            have h1 : Integrable (fun x : E ↦ (phi k).normed μ (x - z)) μ :=
              (phi k).integrable_normed.comp_sub_right z
            have hle : ∫ x, ‖a x * ((phi k).normed μ (x - z) * fR z)‖ ∂μ ≤
                ∫ x, (phi k).normed μ (x - z) * |fR z| ∂μ :=
              integral_mono
                ((h1.mul_const |fR z|).mono'
                  (ha_int.aestronglyMeasurable.mul
                    ((((phi k).contDiff_normed (n := 0)).continuous.comp
                      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
                      (aestronglyMeasurable_const (b := fR z)))).norm
                  (Eventually.of_forall fun x ↦ by
                    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_nn x),
                      abs_of_nonneg ((phi k).nonneg_normed _)]
                    exact mul_le_of_le_one_left
                      (mul_nonneg ((phi k).nonneg_normed _) (abs_nonneg _)) (ha_le x)))
                (h1.mul_const |fR z|) fun x ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_nn x),
                    abs_of_nonneg ((phi k).nonneg_normed _)]
                  exact mul_le_of_le_one_left
                    (mul_nonneg ((phi k).nonneg_normed _) (abs_nonneg _)) (ha_le x)
            refine hle.trans_eq ?_
            rw [integral_mul_const, integral_sub_right_eq_self ((phi k).normed μ) z,
              (phi k).integral_normed, one_mul]
      have hfub :
          (∫ x, a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x ∂μ) =
            ∫ z, ψk z * f z ∂μ := by
        have hstep1 :
            (∫ x, a x * ((phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fR) x ∂μ) =
              ∫ x, ∫ z, a x * ((phi k).normed μ (x - z) * fR z) ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [convolution_def, ← integral_const_mul]
          have hsub := integral_sub_left_eq_self
            (fun y ↦ a x * ((phi k).normed μ (x - y) * fR y)) μ x
          simpa only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hsub
        rw [hstep1, integral_integral_swap hjoint]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        have hinner : (∫ x, a x * ((phi k).normed μ (x - z) * fR z) ∂μ) = ψk z * fR z := by
          have hrew : (fun x ↦ a x * ((phi k).normed μ (x - z) * fR z)) =
              fun x ↦ ((phi k).normed μ (z - x) * a x) * fR z := funext fun x ↦ by
            have hneg : (phi k).normed μ (x - z) = (phi k).normed μ (z - x) := by
              rw [← (phi k).normed_neg (z - x), neg_sub]
            rw [hneg]; ring
          rw [hrew, integral_mul_const]
          congr 1
          have hsub := integral_sub_left_eq_self
            (fun w ↦ (phi k).normed μ w * a (z - w)) μ z
          simpa only [sub_sub_cancel, ψk, convolution_def, ContinuousLinearMap.lsmul_apply,
            smul_eq_mul] using hsub
        rw [hinner]
        by_cases hz : z ∈ B2
        · simp [fR, hz]
        · rw [hψk_out z hz, zero_mul, zero_mul]
      rw [hfub]
      exact hpos ψk hψk_cd hψk_cs hψk_nn
    have hlim_nn : 0 ≤ ∫ x, a x * fR x ∂μ := ge_of_tendsto hpair_lim (Eventually.of_forall hpair_nn)
    have heq_t : (∫ x, a x * fR x ∂μ) = ∫ x in t, f x ∂μ := by
      rw [← integral_indicator ht_meas]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ t
      · have hxB2 : x ∈ B2 := by
          have hB : ‖x‖ ≤ (R : ℝ) := by
            simpa [B, Metric.mem_closedBall, dist_zero_right] using hx.2
          simp only [B2, Metric.mem_closedBall, dist_zero_right]; linarith
        simp [a, fR, hx, hxB2]
      · simp [a, hx]
    rwa [heq_t] at hlim_nn
  rw [EventuallyLE, ae_iff]
  have hsub : {x : E | ¬ ((0 : E → ℝ) x ≤ f x)} ⊆
      ⋃ R : ℕ, {x : E | x ∈ Metric.closedBall (0 : E) (R : ℝ) ∧ ¬ (0 ≤ f x)} := fun x hx ↦ by
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨R, by simpa [Metric.mem_closedBall, dist_zero_right] using hR, hx⟩
  refine measure_mono_null hsub (measure_iUnion_null fun R ↦ ?_)
  have hR := hball R
  rw [EventuallyLE, ae_restrict_iff' measurableSet_closedBall, ae_iff] at hR
  refine measure_mono_null ?_ hR
  intro x hx h
  exact hx.2 (h hx.1)

/-- Derivative of a $C^1$ function $\varphi(t, x, v)$ evaluated along the free-streaming
characteristic $s \mapsto (s, y + s v, v)$. -/
lemma deriv_comp_characteristic {d : ℕ}
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ φ (s, (y + s • v, v))) t =
      deriv (fun s ↦ φ (s, (y + t • v, v))) t +
        fderiv ℝ (fun z ↦ φ (t, (z, v))) (y + t • v) v := by
  let E := EuclideanSpace ℝ (Fin d)
  let x : E := y + t • v
  let γ : ℝ → ℝ × (E × E) := fun s ↦ (s, (y + s • v, v))
  have hγ_at : γ t = (t, (x, v)) := rfl
  have hγ_deriv : HasDerivAt γ ((1 : ℝ), (v, (0 : E))) t := by
    refine (hasDerivAt_id t).prodMk ?_
    refine (?_ : HasDerivAt (fun s : ℝ ↦ y + s • v) v t).prodMk (hasDerivAt_const t v)
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
  have hφ_diff : DifferentiableAt ℝ φ (t, (x, v)) :=
    (hφ.differentiable one_ne_zero).differentiableAt
  have hd : HasDerivAt (fun s ↦ φ (γ s)) (fderiv ℝ φ (t, (x, v)) (1, (v, 0))) t := by
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ (t, (x, v))) (γ t) := hφ_diff.hasFDerivAt
    simpa [Function.comp_def] using hφ_at.comp_hasDerivAt t hγ_deriv
  rw [show (fun s ↦ φ (s, (y + s • v, v))) = fun s ↦ φ (γ s) from rfl, hd.deriv]
  have hvec : ((1 : ℝ), (v, (0 : E))) =
      ((1 : ℝ), ((0 : E), (0 : E))) + ((0 : ℝ), (v, (0 : E))) := by
    ext <;> simp
  rw [hvec, map_add]
  congr 1
  · have ht_d : HasDerivAt (fun s : ℝ ↦ (s, (x, v))) (1, (0, 0)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, v))
    exact ((hφ_diff.hasFDerivAt.comp_hasDerivAt t ht_d).deriv).symm
  · have hx_d : HasFDerivAt (fun z : E ↦ (t, (z, v)))
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) x :=
      (hasFDerivAt_const (t : ℝ) x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
    have hcomp := hφ_diff.hasFDerivAt.comp x hx_d
    change _ = fderiv ℝ (φ ∘ fun z : E ↦ (t, (z, v))) x v
    rw [hcomp.fderiv]; simp

/-- **Characteristic Chain Rule**: for $\theta \in C_c^\infty(\mathbb{R})$ and
$\psi \in C_c^\infty(\mathbb{R}^d_y \times \mathbb{R}^d_v)$, the Galilean-sheared test function
$\varphi(t, x, v) = \theta(t)\psi(x - t v, v)$ is smooth, compactly supported, and satisfies
$(\partial_t + v \cdot \nabla_x)\varphi(t, x, v) = \theta'(t)\psi(x - t v, v)$. -/
lemma transport_test_chain_rule {d : ℕ} {θ : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    let φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q ↦ θ q.1 * ψ (q.2.1 - q.1 • q.2.2, q.2.2)
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (tsupport θ ⊆ Set.Ioi 0 → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      ∀ (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)),
        deriv (fun s ↦ φ (s, (x, v))) t + fderiv ℝ (fun z ↦ φ (t, (z, v))) x v =
          deriv θ t * ψ (x - t • v, v) := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : ℝ × (E × E) → ℝ := fun q ↦ θ q.1 * ψ (q.2.1 - q.1 • q.2.2, q.2.2)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    refine (hθ_cd.comp contDiff_fst).mul (hψ_cd.comp ?_)
    exact ((contDiff_fst.comp contDiff_snd).sub
      (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hφ_cs : HasCompactSupport φ := by
    by_cases hne : (tsupport θ).Nonempty
    · obtain ⟨T, hT⟩ := hθ_cs.isBounded.subset_closedBall (0 : ℝ)
      obtain ⟨R, hR⟩ := hψ_cs.isBounded.subset_closedBall (0 : E × E)
      obtain ⟨t0, ht0⟩ := hne
      have hTnn : 0 ≤ T :=
        (norm_nonneg t0).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht0)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (x := (0 : ℝ)) (r := T) |>.prod
          (isCompact_closedBall (x := (0 : E)) (r := R + T * R) |>.prod
            (isCompact_closedBall (x := (0 : E)) (r := R)))) fun q hq ↦ ?_
      have hθq : q.1 ∈ tsupport θ := subset_tsupport θ (left_ne_zero_of_mul hq)
      have hψq : (q.2.1 - q.1 • q.2.2, q.2.2) ∈ tsupport ψ :=
        subset_tsupport ψ (right_ne_zero_of_mul hq)
      have ht_le : |q.1| ≤ T := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hT hθq
      have hp_le : ‖(q.2.1 - q.1 • q.2.2, q.2.2)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hψq
      have hv_le : ‖q.2.2‖ ≤ R := (le_max_right _ _).trans hp_le
      have hxv_le : ‖q.2.1 - q.1 • q.2.2‖ ≤ R := (le_max_left _ _).trans hp_le
      have hx_le : ‖q.2.1‖ ≤ R + T * R := by
        calc ‖q.2.1‖ = ‖(q.2.1 - q.1 • q.2.2) + q.1 • q.2.2‖ := by abel_nf
          _ ≤ ‖q.2.1 - q.1 • q.2.2‖ + ‖q.1 • q.2.2‖ := norm_add_le _ _
          _ = ‖q.2.1 - q.1 • q.2.2‖ + |q.1| * ‖q.2.2‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ R + T * R := add_le_add hxv_le (mul_le_mul ht_le hv_le (norm_nonneg _) hTnn)
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht_le,
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx_le,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : φ = 0 := funext fun q ↦ by
        have : θ q.1 = 0 := by
          by_contra hne0; exact Set.notMem_empty q.1 (hne ▸ subset_tsupport θ hne0)
        simp [φ, this]
      rw [h0]; exact HasCompactSupport.zero
  have hφ_tsupp : tsupport θ ⊆ Set.Ioi 0 → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := fun hsub ↦
    (closure_minimal (t := tsupport θ ×ˢ Set.univ)
      (fun q hq ↦ ⟨subset_tsupport θ (left_ne_zero_of_mul hq), Set.mem_univ _⟩)
      ((isClosed_tsupport θ).prod isClosed_univ)).trans (Set.prod_mono_left hsub)
  refine ⟨hφ_cd, hφ_cs, hφ_tsupp, fun t x v ↦ ?_⟩
  have hcr := deriv_comp_characteristic (hφ_cd.of_le (by simp)) t (x - t • v) v
  have hxt : x - t • v + t • v = x := sub_add_cancel x (t • v)
  rw [hxt] at hcr
  rw [← hcr]
  have hfun : (fun s : ℝ ↦ φ (s, (x - t • v + s • v, v))) =
      fun s ↦ θ s * ψ (x - t • v, v) := funext fun s ↦ by
    dsimp only [φ]
    rw [add_sub_cancel_right]
  rw [hfun]
  exact (((hθ_cd.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const _).deriv

/-- Properties of the smooth step bump obtained by convolving the indicator of $(a, b]$ with the
normalized radial bump $\eta$ of outer radius $r > 0$: smoothness, compact support contained in
$[a - r, b + r]$, bounds $0 \le \theta \le 1$, interval-integral representation, exact derivative
$\theta'(t) = \eta(t - a) - \eta(t - b)$, and $\theta(t) = 1$ on $(a + r, b - r)$. -/
lemma smoothStepBump_props {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    let η : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let θ : ℝ → ℝ := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (tsupport θ ⊆ Set.Icc (a - r) (b + r)) ∧
      (∀ t, θ t = ∫ s in a..b, η.normed volume (t - s)) ∧
      (∀ t, deriv θ t = η.normed volume (t - a) - η.normed volume (t - b)) ∧
      (∀ t, a + r < t → t < b - r → θ t = 1) := by
  let η : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : ℝ → ℝ := (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))
  let θ : ℝ → ℝ := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] χ
  have hχ_int : Integrable χ volume :=
    (integrableOn_const (hs := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) fun x hx ↦ by
      by_contra hxI
      have hnot : x ∉ Set.Ioc a b := fun h ↦ hxI ⟨h.1.le, h.2⟩
      exact hx (by simp [χ, hnot])
  have hθ_cd : ContDiff ℝ ∞ θ :=
    η.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      η.contDiff_normed hχ_int.locallyIntegrable
  have hθ_cs : HasCompactSupport θ :=
    η.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hχ_cs
  have hθ_eq : ∀ t : ℝ, θ t = ∫ s in a..b, η.normed volume (t - s) := fun t ↦ by
    dsimp only [θ]; rw [convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsub := integral_sub_left_eq_self (fun s ↦ η.normed volume (t - s) * χ s) volume t
    simp only [sub_sub_cancel] at hsub
    rw [hsub, intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      by_cases hs : s ∈ Set.Ioc a b <;> simp [χ, hs])
  have hθ_bdd : ∀ t : ℝ, 0 ≤ θ t ∧ θ t ≤ 1 := fun t ↦ by
    rw [hθ_eq t, intervalIntegral.integral_of_le hab.le]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun s _ ↦ η.nonneg_normed _, ?_⟩
    calc (∫ s in Set.Ioc a b, η.normed volume (t - s))
        ≤ ∫ s : ℝ, η.normed volume (t - s) :=
          setIntegral_le_integral (η.integrable_normed.comp_sub_left t)
            (Eventually.of_forall fun _ ↦ η.nonneg_normed _)
      _ = 1 := by rw [integral_sub_left_eq_self (η.normed volume) volume t, η.integral_normed]
  have hθ_tsupp : tsupport θ ⊆ Set.Icc (a - r) (b + r) := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hout
    have h0 : ∀ s ∈ Set.Ioc a b, η.normed volume (t - s) = 0 := fun s hs ↦ by
      have hge : r ≤ |t - s| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hout
        rcases hout with hlt | hgt
        · rw [abs_of_neg (by linarith [hs.1])]; linarith [hs.1]
        · rw [abs_of_pos (by linarith [hs.2])]; linarith [hs.2]
      rw [ContDiffBump.normed_def, η.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs]
        using hge), zero_div]
    apply ht
    rw [hθ_eq t, intervalIntegral.integral_of_le hab.le,
      setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
  have hθ_deriv : ∀ t : ℝ, deriv θ t = η.normed volume (t - a) - η.normed volume (t - b) :=
    fun t ↦ by
    have hη_cont : Continuous (η.normed volume) := (η.contDiff_normed (n := 0)).continuous
    have hfun : θ = fun s ↦ (∫ w in (0 : ℝ)..(s - a), η.normed volume w) -
        ∫ w in (0 : ℝ)..(s - b), η.normed volume w := funext fun s ↦ by
      rw [hθ_eq s]
      have hsub := intervalIntegral.integral_comp_sub_left (η.normed volume) s (a := a) (b := b)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := s - b) (c := s - a)
        (hη_cont.intervalIntegrable (μ := volume) _ _)
        (hη_cont.intervalIntegrable (μ := volume) _ _)
      rw [hsub]; linarith
    rw [hfun]
    have hd_a : HasDerivAt (fun s : ℝ ↦ ∫ w in (0 : ℝ)..(s - a), η.normed volume w)
        (η.normed volume (t - a)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hη_cont.intervalIntegrable (μ := volume) 0 (t - a))
        (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
      simpa [Function.comp_def] using h1.comp t ((hasDerivAt_id t).sub_const a)
    have hd_b : HasDerivAt (fun s : ℝ ↦ ∫ w in (0 : ℝ)..(s - b), η.normed volume w)
        (η.normed volume (t - b)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hη_cont.intervalIntegrable (μ := volume) 0 (t - b))
        (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
      simpa [Function.comp_def] using h1.comp t ((hasDerivAt_id t).sub_const b)
    exact (hd_a.sub hd_b).deriv
  have hθ_one : ∀ t : ℝ, a + r < t → t < b - r → θ t = 1 := fun t hta htb ↦ by
    rw [hθ_eq t, intervalIntegral.integral_of_le hab.le]
    have hzero : ∀ s ∉ Set.Ioc a b, η.normed volume (t - s) = 0 := fun s hs ↦ by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
      have hge : r ≤ |t - s| := by
        rcases hs with hle | hgt
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      rw [ContDiffBump.normed_def, η.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs]
        using hge), zero_div]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      integral_sub_left_eq_self (η.normed volume) volume t, η.integral_normed]
  exact ⟨hθ_cd, hθ_cs, hθ_bdd, hθ_tsupp, hθ_eq, hθ_deriv, hθ_one⟩

/-- Galilean spacetime shear $(t, (y, v)) \mapsto (t, (y + t v, v))$. -/
def galileanSpacetimeEquiv (d : ℕ) :
    (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ≃ᵐ
      (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) where
  toFun q := (q.1, (q.2.1 + q.1 • q.2.2, q.2.2))
  invFun q := (q.1, (q.2.1 - q.1 • q.2.2, q.2.2))
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun :=
    measurable_fst.prodMk
      ((measurable_snd.fst.add (measurable_fst.smul measurable_snd.snd)).prodMk measurable_snd.snd)
  measurable_invFun :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub (measurable_fst.smul measurable_snd.snd)).prodMk measurable_snd.snd)

/-- Evaluation formula for the Galilean spacetime shear `galileanSpacetimeEquiv`. -/
@[simp] lemma galileanSpacetimeEquiv_apply (d : ℕ)
    (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    galileanSpacetimeEquiv d q = (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)) := rfl

/-- Evaluation formula for the inverse Galilean spacetime shear
`(galileanSpacetimeEquiv d).symm`. -/
@[simp] lemma galileanSpacetimeEquiv_symm_apply (d : ℕ)
    (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (galileanSpacetimeEquiv d).symm q = (q.1, (q.2.1 - q.1 • q.2.2, q.2.2)) := rfl

/-- The Galilean spacetime shear `galileanSpacetimeEquiv d` is continuous. -/
lemma continuous_galileanSpacetimeEquiv (d : ℕ) :
    Continuous (galileanSpacetimeEquiv d) :=
  continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd |>.add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- The Galilean spacetime shear `galileanSpacetimeEquiv d` preserves Lebesgue measure on
$\mathbb{R} \times (\mathbb{R}^d \times \mathbb{R}^d)$. -/
lemma measurePreserving_galileanSpacetime (d : ℕ) :
    MeasurePreserving (galileanSpacetimeEquiv d) volume volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : ∀ t : ℝ, MeasurePreserving (fun p : E × E ↦ (p.1 + t • p.2, p.2)) volume volume :=
    fun t ↦ by
      have hsk : MeasurePreserving (fun p : E × E ↦ (p.1, p.2 + t • p.1))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).skew_product (g := fun v y ↦ y + t • v)
          (measurable_snd.add (measurable_fst.const_smul t))
          (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (t • v)).map_eq)
      have hcomp : MeasurePreserving
          (Prod.swap ∘ (fun p : E × E ↦ (p.1, p.2 + t • p.1)) ∘ Prod.swap)
          (volume.prod volume) (volume.prod volume) :=
        (⟨measurable_swap, Measure.prod_swap⟩ :
          MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)).comp
          (hsk.comp ⟨measurable_swap, Measure.prod_swap⟩)
      have hfun : (fun p : E × E ↦ (p.1 + t • p.2, p.2)) =
          Prod.swap ∘ (fun p : E × E ↦ (p.1, p.2 + t • p.1)) ∘ Prod.swap :=
        funext fun ⟨_, _⟩ ↦ rfl
      rw [hfun, Measure.volume_eq_prod]
      exact hcomp
  have hfull := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun (t : ℝ) (p : E × E) ↦ (p.1 + t • p.2, p.2))
    ((measurable_snd.fst.add (measurable_fst.smul measurable_snd.snd)).prodMk measurable_snd.snd)
    (Eventually.of_forall fun t ↦ (h1 t).map_eq)
  have hfun : (⇑(galileanSpacetimeEquiv d) : ℝ × (E × E) → ℝ × (E × E)) =
      fun p ↦ (id p.1, (p.2.1 + p.1 • p.2.2, p.2.2)) := funext fun ⟨_, _, _⟩ ↦ rfl
  rw [hfun, Measure.volume_eq_prod]
  exact hfull

/-- If $F(t, x, v)$ is locally integrable on $(0, \infty) \times \mathbb{R}^{2d}$, then for
almost every $(y, v) \in \mathbb{R}^{2d}$ the pullback $t \mapsto F(t, y + t v, v)$ along the
free-streaming characteristic is locally integrable on $(0, \infty)$. -/
lemma ae_locallyIntegrableOn_char_Ioi {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ F q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ) volume) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      LocallyIntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2) (Set.Ioi 0) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have he_mp := measurePreserving_galileanSpacetime d
  have hcomp_Icc : ∀ k R : ℕ,
      IntegrableOn (fun q : ℝ × (E × E) ↦ F q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
        (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) ×ˢ Metric.closedBall (0 : E × E) (R : ℝ))
        volume := fun k R ↦ by
    let I : Set ℝ := Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)
    let B : Set (E × E) := Metric.closedBall (0 : E × E) (R : ℝ)
    have hK_comp : IsCompact (e '' (I ×ˢ B)) :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image (continuous_galileanSpacetimeEquiv d)
    have hK_sub : e '' (I ×ˢ B) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
      rintro _ ⟨q, ⟨hqI, _⟩, rfl⟩
      exact ⟨lt_of_lt_of_le (by positivity) hqI.1, trivial⟩
    have hK_int : IntegrableOn (fun q : ℝ × (E × E) ↦ F q.1 q.2.1 q.2.2) (e '' (I ×ˢ B)) volume :=
      hF_loc.integrableOn_compact_subset hK_sub hK_comp
    have hpre : e ⁻¹' (e '' (I ×ˢ B)) = I ×ˢ B := e.injective.preimage_image _
    have hmp_res : MeasurePreserving e (volume.restrict (I ×ˢ B))
        (volume.restrict (e '' (I ×ˢ B))) := by
      have h0 := he_mp.restrict_preimage_emb e.measurableEmbedding (e '' (I ×ˢ B))
      rwa [hpre] at h0
    exact (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr hK_int
  have hae_kR : ∀ k R : ℕ, ∀ᵐ p : E × E ∂volume.restrict (Metric.closedBall (0 : E × E) (R : ℝ)),
      IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
        (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)) volume := fun k R ↦ by
    have hint := hcomp_Icc k R
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    exact hint.prod_left_ae
  have hae_all : ∀ᵐ p : E × E ∂volume, ∀ k : ℕ,
      IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
        (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)) volume := by
    rw [ae_all_iff]; intro k
    rw [ae_iff]
    have hsub : {p : E × E | ¬ IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
          (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)) volume} ⊆
        ⋃ R : ℕ, {p : E × E | p ∈ Metric.closedBall (0 : E × E) (R : ℝ) ∧
          ¬ IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
            (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)) volume} := fun p hp ↦ by
      obtain ⟨R, hR⟩ := exists_nat_ge ‖p‖
      exact mem_iUnion.mpr ⟨R, by simpa [Metric.mem_closedBall, dist_zero_right] using hR, hp⟩
    refine measure_mono_null hsub (measure_iUnion_null fun R ↦ ?_)
    have hR := hae_kR k R
    rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at hR
    refine measure_mono_null ?_ hR
    intro p hp h
    exact hp.2 (h hp.1)
  refine hae_all.mono fun p hp t ht ↦ ?_
  obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / t)
  obtain ⟨k2, hk2⟩ := exists_nat_gt t
  let k : ℕ := max k1 k2
  have h1 : 1 / ((k : ℝ) + 2) < t := by
    have hk1' : (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k1 k2
    rw [div_lt_iff₀ (by positivity)]
    have hlt := (div_lt_iff₀ ht).mp hk1
    nlinarith [ht]
  have h2 : t < (k : ℝ) + 2 := by
    have hk2' : (k2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k1 k2
    linarith
  exact ⟨Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h1 h2), hp k⟩

/-- If $F(t, x, v)$ is locally integrable on $[0, \infty) \times \mathbb{R}^{2d}$, then for
almost every $(y, v) \in \mathbb{R}^{2d}$ the pullback $t \mapsto F(t, y + t v, v)$ along the
free-streaming characteristic is locally integrable on $[0, \infty)$. -/
lemma ae_locallyIntegrableOn_char_Ici {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ F q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) volume) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      LocallyIntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2) (Set.Ici 0) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have he_mp := measurePreserving_galileanSpacetime d
  have hcomp_Icc : ∀ k R : ℕ,
      IntegrableOn (fun q : ℝ × (E × E) ↦ F q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
        (Set.Icc 0 ((k : ℝ) + 2) ×ˢ Metric.closedBall (0 : E × E) (R : ℝ)) volume := fun k R ↦ by
    let I : Set ℝ := Set.Icc 0 ((k : ℝ) + 2)
    let B : Set (E × E) := Metric.closedBall (0 : E × E) (R : ℝ)
    have hK_comp : IsCompact (e '' (I ×ˢ B)) :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image (continuous_galileanSpacetimeEquiv d)
    have hK_sub : e '' (I ×ˢ B) ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
      rintro _ ⟨q, ⟨hqI, _⟩, rfl⟩
      exact ⟨hqI.1, trivial⟩
    have hK_int : IntegrableOn (fun q : ℝ × (E × E) ↦ F q.1 q.2.1 q.2.2) (e '' (I ×ˢ B)) volume :=
      hF_loc.integrableOn_compact_subset hK_sub hK_comp
    have hpre : e ⁻¹' (e '' (I ×ˢ B)) = I ×ˢ B := e.injective.preimage_image _
    have hmp_res : MeasurePreserving e (volume.restrict (I ×ˢ B))
        (volume.restrict (e '' (I ×ˢ B))) := by
      have h0 := he_mp.restrict_preimage_emb e.measurableEmbedding (e '' (I ×ˢ B))
      rwa [hpre] at h0
    exact (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr hK_int
  have hae_kR : ∀ k R : ℕ, ∀ᵐ p : E × E ∂volume.restrict (Metric.closedBall (0 : E × E) (R : ℝ)),
      IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
        (Set.Icc 0 ((k : ℝ) + 2)) volume := fun k R ↦ by
    have hint := hcomp_Icc k R
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    exact hint.prod_left_ae
  have hae_all : ∀ᵐ p : E × E ∂volume, ∀ k : ℕ,
      IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2) (Set.Icc 0 ((k : ℝ) + 2)) volume := by
    rw [ae_all_iff]; intro k
    rw [ae_iff]
    have hsub : {p : E × E | ¬ IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
          (Set.Icc 0 ((k : ℝ) + 2)) volume} ⊆
        ⋃ R : ℕ, {p : E × E | p ∈ Metric.closedBall (0 : E × E) (R : ℝ) ∧
          ¬ IntegrableOn (fun t ↦ F t (p.1 + t • p.2) p.2)
            (Set.Icc 0 ((k : ℝ) + 2)) volume} := fun p hp ↦ by
      obtain ⟨R, hR⟩ := exists_nat_ge ‖p‖
      exact mem_iUnion.mpr ⟨R, by simpa [Metric.mem_closedBall, dist_zero_right] using hR, hp⟩
    refine measure_mono_null hsub (measure_iUnion_null fun R ↦ ?_)
    have hR := hae_kR k R
    rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at hR
    refine measure_mono_null ?_ hR
    intro p hp h
    exact hp.2 (h hp.1)
  refine hae_all.mono fun p hp t ht ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt t
  refine ⟨Set.Icc 0 ((k : ℝ) + 2), ?_, hp k⟩
  have hmem : Set.Iio ((k : ℝ) + 2) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
  refine mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) hmem) fun s hs ↦ ⟨hs.1, hs.2.le⟩

/-- For any measurable function $f : \mathbb{R} \to \mathbb{R}$ that is locally integrable on
$(0, \infty)$, there exists a strictly increasing sequence of indices along which the
one-dimensional normalized bump mollifications at radius $r_m = (m + 2)^{-1}$ on $(0, \infty)$
converge to $f(t)$ for almost every $t > 0$. -/
lemma exists_subseq_mollifier_ae_Ioi {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf : LocallyIntegrableOn f (Set.Ioi 0) volume) :
    ∃ (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        Tendsto (fun j ↦
          let r : ℝ := 1 / ((ns j : ℝ) + 2)
          let η : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by
            have hr : (0 : ℝ) < r := by positivity
            linarith⟩
          ∫ s in Set.Ioi (0 : ℝ), η.normed volume (t - s) * f s) atTop (𝓝 (f t)) := by
  let r : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let η : ℕ → ContDiffBump (0 : ℝ) := fun m ↦
    ⟨r m / 2, r m, half_pos (by positivity), half_lt_self (by positivity)⟩
  have hη_lim : Tendsto (fun m : ℕ ↦ (η m).rOut) atTop (𝓝 0) := by
    simpa [η, r, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let fpos : ℝ → ℝ := (Set.Ioi 0).indicator f
  let F : ℕ → ℝ → ℝ := fun m t ↦ ∫ s in Set.Ioi (0 : ℝ), (η m).normed volume (t - s) * f s
  have hF_meas : ∀ m, Measurable (F m) := fun m ↦
    ((((η m).contDiff_normed (n := 0)).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).mul
      (hf_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
  have hF_eq : ∀ m t,
      F m t = ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fpos) t :=
    fun m t ↦ by
      dsimp only [F]; rw [convolution_def]
      simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hsub := integral_sub_left_eq_self (fun s ↦ (η m).normed volume (t - s) * fpos s) volume t
      simp only [sub_sub_cancel] at hsub
      rw [hsub, ← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Set.Ioi (0 : ℝ) <;> simp [fpos, hs])
  have hK_L1 : ∀ k : ℕ, Tendsto (fun m ↦
      ∫⁻ t in Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2), ‖F m t - f t‖ₑ) atTop (𝓝 0) := fun k ↦ by
    let a : ℝ := 1 / ((k : ℝ) + 2)
    let b : ℝ := (k : ℝ) + 2
    let sK : Set ℝ := Set.Icc (a / 2) (b + 1)
    have hsK_sub : sK ⊆ Set.Ioi 0 := fun x hx ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < a / 2) hx.1
    have hfK_int : Integrable (sK.indicator f) volume :=
      (hf.integrableOn_compact_subset hsK_sub isCompact_Icc).integrable_indicator measurableSet_Icc
    have hL1 := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hη_lim hfK_int
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hη_lim.eventually (gt_mem_nhds (by positivity : 0 < min (a / 2) 1))] with m hm
    have hmr1 : r m < a / 2 := lt_of_lt_of_le hm (min_le_left _ _)
    have hmr2 : r m < 1 := lt_of_lt_of_le hm (min_le_right _ _)
    have heq_K : ∀ t ∈ Set.Icc a b, F m t - f t =
        ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] sK.indicator f) t -
          sK.indicator f t := fun t ht ↦ by
      have ht_sK : t ∈ sK :=
        ⟨by linarith [ht.1, show (0 : ℝ) < a by positivity], by linarith [ht.2]⟩
      rw [indicator_of_mem ht_sK, hF_eq m t]
      congr 1
      rw [convolution_def, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : ‖y‖ < r m
      · have hyabs : |y| < r m := by simpa [Real.norm_eq_abs] using hy
        have ha_pos : (0 : ℝ) < a := by positivity
        have hty_pos : 0 < t - y := by linarith [ht.1, (abs_lt.mp hyabs).2, hmr1, ha_pos]
        have hty_sK : t - y ∈ sK := ⟨by linarith [ht.1, (abs_lt.mp hyabs).2, hmr1],
          by linarith [ht.2, (abs_lt.mp hyabs).1, hmr2]⟩
        simp [fpos, hty_pos, hty_sK]
      · push Not at hy
        have hny : (η m).normed volume y = 0 := by
          rw [ContDiffBump.normed_def,
            (η m).zero_of_le_dist (by simpa [dist_zero_right] using hy), zero_div]
        simp [hny]
    calc (∫⁻ t in Set.Icc a b, ‖F m t - f t‖ₑ)
        = ∫⁻ t in Set.Icc a b, ‖((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            sK.indicator f) t - sK.indicator f t‖ₑ :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [heq_K t ht]
      _ ≤ ∫⁻ t, ‖((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            sK.indicator f) t - sK.indicator f t‖ₑ := setLIntegral_le_lintegral _ _
  have hstep : ∀ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)),
        Tendsto (fun j ↦ F (φ (ψ j)) t) atTop (𝓝 (f t)) := fun k φ hφ ↦ by
    have hL1k := (hK_L1 k).comp hφ.tendsto_atTop
    have hm_sub : ∀ j, AEStronglyMeasurable (fun t ↦ F (φ j) t - f t)
        (volume.restrict (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2))) := fun j ↦
      ((hF_meas (φ j)).sub hf_meas).aestronglyMeasurable
    have hinm : TendstoInMeasure (volume.restrict (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)))
        (fun j ↦ F (φ j)) atTop f := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
      refine hL1k.congr fun j ↦ ?_
      exact (eLpNorm_one_eq_lintegral_eNorm (hm_sub j)).symm
    exact hinm.exists_seq_tendsto_ae
  obtain ⟨ns, hns_mono, hns_tail⟩ := exists_strictMono_diagonal (P := fun k ψ ↦
    ∀ᵐ t ∂volume.restrict (Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2)),
      Tendsto (fun j ↦ F (ψ j) t) atTop (𝓝 (f t))) hstep
    (fun k φ₁ φ₂ hP ⟨N, θ, hθ, heq⟩ ↦ hP.mono fun t ht ↦
      (ht.comp hθ).congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
        dsimp only [Function.comp_apply]; rw [heq n hn]⟩))
  refine ⟨ns, hns_mono, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  have hsub : {t : ℝ | ¬ (t ∈ Set.Ioi 0 → Tendsto (fun j ↦ F (ns j) t) atTop (𝓝 (f t)))} ⊆
      ⋃ k : ℕ, {t : ℝ | t ∈ Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) ∧
        ¬ Tendsto (fun j ↦ F (ns j) t) atTop (𝓝 (f t))} := fun t ht ↦ by
    push Not at ht
    obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / t)
    obtain ⟨k2, hk2⟩ := exists_nat_ge t
    let k : ℕ := max k1 k2
    refine mem_iUnion.mpr ⟨k, ⟨?_, ?_⟩, ht.2⟩
    · have hlt : 1 / t < (k : ℝ) + 2 := by
        have hk1_le : (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k1 k2
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ ht.1).mp hlt
      linarith
    · have hk2_le : (k2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k1 k2
      linarith
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  have hk_ae := hns_tail k
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hk_ae
  refine measure_mono_null ?_ hk_ae
  intro t ht h; exact ht.2 (h ht.1)

/-- Any normalized one-dimensional `ContDiffBump` at $0$ is uniformly bounded in norm by a
nonnegative constant. -/
lemma bump_bound_normed (η : ContDiffBump (0 : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖η.normed volume x‖ ≤ M := by
  have hcs : HasCompactSupport (η.normed volume) := η.hasCompactSupport_normed
  obtain ⟨C, hC⟩ := ((η.contDiff_normed (n := 0)).continuous).bounded_above_of_compact_support hcs
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- **Characteristic Equality Implies Distributional Transport Equation**: if $U, R$ are locally
integrable on $(0, \infty) \times \mathbb{R}^{2d}$ and satisfy
$U(t_2, y + t_2 v, v) - U(t_1, y + t_1 v, v) = \int_{t_1}^{t_2} R(s, y + s v, v)\,ds$
for a.e. $(y, v)$ and all $t_1, t_2 > 0$, then for every $\varphi \in C_c^\infty((0, \infty) \times
\mathbb{R}^{2d})$ the distributional transport integrand is integrable and has integral $0$. -/
theorem transport_dist_eq_zero_of_ae_characteristic_eq {d : ℕ}
    {U R : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      U q.1 q.2.1 q.2.2))
    (hR_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      R q.1 q.2.1 q.2.2))
    (hU_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ U q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ) volume)
    (hR_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ R q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ) volume)
    (hchar : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ t₁ ∈ Set.Ioi (0 : ℝ), ∀ t₂ ∈ Set.Ioi (0 : ℝ),
        U t₂ (p.1 + t₂ • p.2) p.2 - U t₁ (p.1 + t₁ • p.2) p.2 =
          ∫ s in t₁..t₂, R s (p.1 + s • p.2) p.2)
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    Integrable (fun q ↦ U q.1 q.2.1 q.2.2 * (deriv (fun s ↦ φ (s, q.2)) q.1 +
      fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
      R q.1 q.2.1 q.2.2 * φ q) volume ∧
    (∫ q, (U q.1 q.2.1 q.2.2 * (deriv (fun s ↦ φ (s, q.2)) q.1 +
      fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
      R q.1 q.2.1 q.2.2 * φ q)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Lφ : ℝ × (E × E) → ℝ := fun q ↦
    deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2
  have hLφ_eq : ∀ q : ℝ × (E × E), Lφ q = fderiv ℝ φ q (1, (q.2.2, 0)) := fun q ↦ by
    have hcr := deriv_comp_characteristic (hφ_cd.of_le (by simp)) q.1 (q.2.1 - q.1 • q.2.2) q.2.2
    rw [sub_add_cancel] at hcr
    let γ : ℝ → ℝ × (E × E) := fun s ↦ (s, (q.2.1 - q.1 • q.2.2 + s • q.2.2, q.2.2))
    have hγ_at : γ q.1 = q := by
      rcases q with ⟨t, x, v⟩; simp [γ, sub_add_cancel]
    have hγ_deriv : HasDerivAt γ ((1 : ℝ), (q.2.2, (0 : E))) q.1 := by
      refine (hasDerivAt_id q.1).prodMk ?_
      refine (?_ : HasDerivAt (fun s : ℝ ↦ q.2.1 - q.1 • q.2.2 + s • q.2.2) q.2.2 q.1).prodMk
        (hasDerivAt_const q.1 q.2.2)
      simpa [one_smul] using ((hasDerivAt_id q.1).smul_const q.2.2).const_add (q.2.1 - q.1 • q.2.2)
    have hφ_diff : DifferentiableAt ℝ φ q := (hφ_cd.differentiable (by simp)).differentiableAt
    have hd : HasDerivAt (fun s ↦ φ (γ s)) (fderiv ℝ φ q (1, (q.2.2, 0))) q.1 := by
      have hφ_at : HasFDerivAt φ (fderiv ℝ φ q) (γ q.1) := hγ_at.symm ▸ hφ_diff.hasFDerivAt
      simpa [Function.comp_def] using hφ_at.comp_hasDerivAt q.1 hγ_deriv
    rw [show Lφ q = deriv (fun s ↦ φ (γ s)) q.1 from hcr.symm, hd.deriv]
  have hLφ_cont : Continuous Lφ := by
    rw [show Lφ = fun q ↦ fderiv ℝ φ q (1, (q.2.2, 0)) from funext hLφ_eq]
    exact (hφ_cd.continuous_fderiv (by simp)).clm_apply
      (continuous_const.prodMk ((continuous_snd.comp continuous_snd).prodMk continuous_const))
  have hLφ_out : ∀ q ∉ tsupport φ, Lφ q = 0 := fun q hq ↦ by
    rw [hLφ_eq q]
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : φ =ᶠ[𝓝 q] 0 :=
      Filter.mem_of_superset (hopen.mem_nhds hq) fun r hr ↦ image_eq_zero_of_notMem_tsupport hr
    rw [hev.fderiv_eq]
    change (fderiv ℝ (Function.const _ (0 : ℝ)) q) (1, (q.2.2, 0)) = 0
    rw [fderiv_const]; simp
  have hLφ_cs : HasCompactSupport Lφ :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs fun q hq ↦ by
      by_contra hnot; exact hq (hLφ_out q hnot)
  obtain ⟨M1, hM1⟩ := hLφ_cont.bounded_above_of_compact_support hLφ_cs
  obtain ⟨M2, hM2⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  have hInt : Integrable (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2 * Lφ q +
      R q.1 q.2.1 q.2.2 * φ q) volume := by
    have hU_K : IntegrableOn (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2) (tsupport φ) volume :=
      hU_loc.integrableOn_compact_subset hφ_tsupp hφ_cs
    have hR_K : IntegrableOn (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2) (tsupport φ) volume :=
      hR_loc.integrableOn_compact_subset hφ_tsupp hφ_cs
    have hi1 : Integrable (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2 * Lφ q) volume := by
      refine ((IntegrableOn.integrable_indicator hU_K.norm
        (isClosed_tsupport φ).measurableSet).const_mul (max M1 0)).mono'
        (hU_meas.mul hLφ_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      by_cases hq : q ∈ tsupport φ
      · rw [indicator_of_mem hq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M1 0)]
        have h1 : |Lφ q| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 q
        exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (abs_nonneg _)
      · rw [hLφ_out q hq, mul_zero, norm_zero]
        exact mul_nonneg (le_max_right _ _) (indicator_nonneg (fun _ _ ↦ norm_nonneg _) q)
    have hi2 : Integrable (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2 * φ q) volume := by
      refine ((IntegrableOn.integrable_indicator hR_K.norm
        (isClosed_tsupport φ).measurableSet).const_mul (max M2 0)).mono'
        (hR_meas.mul hφ_cd.continuous.measurable).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      by_cases hq : q ∈ tsupport φ
      · rw [indicator_of_mem hq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M2 0)]
        have h2 : |φ q| ≤ M2 := by simpa [Real.norm_eq_abs] using hM2 q
        exact mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, norm_zero]
        exact mul_nonneg (le_max_right _ _) (indicator_nonneg (fun _ _ ↦ norm_nonneg _) q)
    exact hi1.add hi2
  refine ⟨hInt, ?_⟩
  by_cases hne : (tsupport φ).Nonempty
  · have himg_comp : IsCompact (Prod.fst '' tsupport φ) := hφ_cs.image continuous_fst
    have himg_ne : (Prod.fst '' tsupport φ).Nonempty := hne.image Prod.fst
    obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := himg_comp.exists_isMinOn himg_ne continuousOn_id
    obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := himg_comp.exists_isMaxOn himg_ne continuousOn_id
    have ht_min_pos : 0 < t_min := by
      rcases ht_min_mem with ⟨q, hq, rfl⟩; exact (hφ_tsupp hq).1
    have ht_le : t_min ≤ t_max := ht_min_le ht_max_mem
    let a : ℝ := t_min / 2
    let b : ℝ := t_max + 1
    have ha_pos : 0 < a := half_pos ht_min_pos
    have hab : a < b := by dsimp only [a, b]; linarith
    have hsupp_ab : ∀ q ∈ tsupport φ, a < q.1 ∧ q.1 < b := fun q hq ↦
      ⟨by have hle : t_min ≤ q.1 := ht_min_le ⟨q, hq, rfl⟩; dsimp only [a]; linarith,
       by have hle : q.1 ≤ t_max := ht_max_ge ⟨q, hq, rfl⟩; dsimp only [b]; linarith⟩
    let e := galileanSpacetimeEquiv d
    have he_mp := measurePreserving_galileanSpacetime d
    have hInt_e : Integrable (fun q : ℝ × (E × E) ↦
        U q.1 (q.2.1 + q.1 • q.2.2) q.2.2 * Lφ (e q) +
        R q.1 (q.2.1 + q.1 • q.2.2) q.2.2 * φ (e q)) volume :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hInt
    rw [← he_mp.integral_comp e.measurableEmbedding]
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_locallyIntegrableOn_char_Ioi hU_loc,
      ae_locallyIntegrableOn_char_Ioi hR_loc, hchar] with p hUp hRp hp_char
    let u : ℝ → ℝ := fun t ↦ U t (p.1 + t • p.2) p.2
    let r : ℝ → ℝ := fun t ↦ R t (p.1 + t • p.2) p.2
    let g : ℝ → ℝ := fun t ↦ φ (t, (p.1 + t • p.2, p.2))
    have hg_cd : ContDiff ℝ ∞ g :=
      hφ_cd.comp (contDiff_id.prodMk
        ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const))
    have hg_deriv : ∀ t : ℝ, deriv g t = Lφ (e (t, p)) := fun t ↦ by
      simpa [g, Lφ, e, galileanSpacetimeEquiv] using
        deriv_comp_characteristic (hφ_cd.of_le (by simp)) t p.1 p.2
    have hg_out : ∀ t ∉ Set.Ioc a b, g t = 0 ∧ deriv g t = 0 := fun t ht ↦ by
      have hout : (t, (p.1 + t • p.2, p.2)) ∉ tsupport φ := fun hmem ↦ by
        have hab' := hsupp_ab _ hmem
        exact ht ⟨hab'.1, hab'.2.le⟩
      exact ⟨show φ (t, (p.1 + t • p.2, p.2)) = 0 from image_eq_zero_of_notMem_tsupport hout, by
        rw [hg_deriv t]; exact hLφ_out _ hout⟩
    have hg_a : g a = 0 := (hg_out a (by simp)).1
    have hg_b : g b = 0 := by
      have hout : (b, (p.1 + b • p.2, p.2)) ∉ tsupport φ := fun hmem ↦
        lt_irrefl b (hsupp_ab _ hmem).2
      exact show φ (b, (p.1 + b • p.2, p.2)) = 0 from image_eq_zero_of_notMem_tsupport hout
    have hr_int : IntegrableOn r (Set.Ioc a b) volume :=
      (hRp.integrableOn_compact_subset (fun s (hs : s ∈ Set.Icc a b) ↦ lt_of_lt_of_le ha_pos hs.1)
        (isCompact_Icc (a := a) (b := b))).mono_set Set.Ioc_subset_Icc_self
    have hrew_Ioc : (∫ t : ℝ, (u t * Lφ (e (t, p)) + r t * φ (e (t, p)))) =
        ∫ t in Set.Ioc a b, (u t * deriv g t + r t * g t) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc a b) fun t ht ↦ by
        have ⟨h1, h2⟩ := hg_out t ht
        rw [← hg_deriv t, h2]; change u t * 0 + r t * g t = 0; rw [h1]; ring]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        rw [hg_deriv t]; rfl
    change (∫ t : ℝ, (u t * Lφ (e (t, p)) + r t * φ (e (t, p)))) = 0
    rw [hrew_Ioc]
    have hu_eq : ∀ t ∈ Set.Ioc a b, u t = u a + ∫ s in a..t, r s := fun t ht ↦ by
      have hch := hp_char a ha_pos t (lt_trans ha_pos ht.1)
      dsimp only [u, r] at hch ⊢; linarith
    have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc a b) hdg_cont.continuousOn
    have hterm1 : (∫ t in Set.Ioc a b, u a * deriv g t) = 0 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ (hg_cd.differentiable (by simp)).differentiableAt)
          (hdg_cont.intervalIntegrable a b),
        hg_b, hg_a, sub_self, mul_zero]
    have htri_int : Integrable
        (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then r q.2 * deriv g q.1 else 0)
        ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
      have hm_r : Measurable r := hR_meas.comp (measurable_id.prodMk
        ((measurable_const.add (measurable_id.smul measurable_const)).prodMk measurable_const))
      have hm : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then r q.2 * deriv g q.1 else 0)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) :=
        (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          ((hm_r.comp measurable_snd).mul (hdg_cont.measurable.comp measurable_fst))
          measurable_const).aestronglyMeasurable
      have hdom : Integrable (fun q : ℝ × ℝ ↦ max Mg 0 * |r q.2|)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) :=
        (integrableOn_const (C := max Mg 0) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mul_prod hr_int.abs
      refine hdom.mono' hm ?_
      have hmem : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Set.Ioc a b)).prod
          (volume.restrict (Set.Ioc a b))), q.1 ∈ Set.Ioc a b ∧ q.2 ∈ Set.Ioc a b := by
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      refine hmem.mono fun q ⟨hq1, _⟩ ↦ ?_
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, mul_comm (max Mg 0)]
        have hdg : |deriv g q.1| ≤ Mg := by
          simpa [Real.norm_eq_abs] using hMg q.1 (Set.Ioc_subset_Icc_self hq1)
        exact mul_le_mul_of_nonneg_left (hdg.trans (le_max_left _ _)) (abs_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hterm2 : (∫ t in Set.Ioc a b, (∫ s in a..t, r s) * deriv g t) =
        -(∫ s in Set.Ioc a b, r s * g s) := by
      have hstep1 : (∫ t in Set.Ioc a b, (∫ s in a..t, r s) * deriv g t) =
          ∫ t in Set.Ioc a b, ∫ s in Set.Ioc a b, if s ≤ t then r s * deriv g t else 0 := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [intervalIntegral.integral_of_le ht.1.le, ← integral_mul_const]
        have hIoc_eq : Set.Ioc a b ∩ Set.Iic t = Set.Ioc a t := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans ht.2⟩, h3⟩⟩
        rw [← hIoc_eq, ← setIntegral_indicator measurableSet_Iic]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          by_cases hst : s ≤ t <;> simp [hst]
      rw [hstep1, integral_integral_swap htri_int]
      have hstep2 : ∀ s ∈ Set.Ioc a b,
          (∫ t in Set.Ioc a b, if s ≤ t then r s * deriv g t else 0) = -(r s * g s) := fun s hs ↦ by
        have hIoc_eq : Set.Ioc a b ∩ Set.Ici s = Set.Icc s b := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_lt_of_le hs.1 h1, h2⟩, h1⟩⟩
        have heq_ind : (∫ t in Set.Ioc a b, if s ≤ t then r s * deriv g t else 0) =
            ∫ t in Set.Ioc a b, (Set.Ici s).indicator (fun t ↦ r s * deriv g t) t :=
          setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
            by_cases hst : s ≤ t <;> simp [hst]
        rw [heq_ind, setIntegral_indicator measurableSet_Ici, hIoc_eq,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
            (fun t _ ↦ (hg_cd.differentiable (by simp)).differentiableAt)
            (hdg_cont.intervalIntegrable s b), hg_b]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hstep2, integral_neg]
    have hcomb : (∫ t in Set.Ioc a b, (u t * deriv g t + r t * g t)) =
        (∫ t in Set.Ioc a b, u a * deriv g t) +
        (∫ t in Set.Ioc a b, (∫ s in a..t, r s) * deriv g t) +
        (∫ t in Set.Ioc a b, r t * g t) := by
      have hi_1 : IntegrableOn (fun t ↦ u a * deriv g t) (Set.Ioc a b) volume :=
        (hdg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (u a)
      have hi_2 : IntegrableOn (fun t ↦ (∫ s in a..t, r s) * deriv g t) (Set.Ioc a b) volume := by
        have hdom : IntegrableOn (fun _ : ℝ ↦ (∫ s in Set.Ioc a b, |r s|) * max Mg 0)
            (Set.Ioc a b) volume :=
          integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        have hm_int : Measurable (fun t : ℝ ↦ ∫ s in Set.Ioc a b,
            if s ≤ t then r s * deriv g t else 0) :=
          (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            (((hR_meas.comp (measurable_id.prodMk
              ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
                measurable_const))).comp measurable_snd).mul
              (hdg_cont.measurable.comp measurable_fst))
            measurable_const).stronglyMeasurable.integral_prod_right.measurable
        refine hdom.mono' (hm_int.aestronglyMeasurable.congr ?_) ?_
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
          dsimp only
          rw [intervalIntegral.integral_of_le ht.1.le, ← integral_mul_const]
          have hIoc_eq : Set.Ioc a b ∩ Set.Iic t = Set.Ioc a t := by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans ht.2⟩, h3⟩⟩
          rw [← hIoc_eq, ← setIntegral_indicator measurableSet_Iic]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            by_cases hst : s ≤ t <;> simp [hst]
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, intervalIntegral.integral_of_le ht.1.le]
          have hdg : |deriv g t| ≤ Mg := by
            simpa [Real.norm_eq_abs] using hMg t (Set.Ioc_subset_Icc_self ht)
          refine mul_le_mul ?_ (hdg.trans (le_max_left _ _))
            (abs_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
          calc |∫ s in Set.Ioc a t, r s|
              = ‖∫ s in Set.Ioc a t, r s‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ s in Set.Ioc a t, |r s| := by
                simpa only [Real.norm_eq_abs] using
                  (norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc a t)) r)
            _ ≤ ∫ s in Set.Ioc a b, |r s| :=
                setIntegral_mono_set hr_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
      have hi_3 : IntegrableOn (fun t ↦ r t * g t) (Set.Ioc a b) volume := by
        obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Set.Icc a b) hg_cd.continuous.continuousOn
        refine (hr_int.norm.const_mul (max Mg0 0)).mono'
          ((hR_meas.comp (measurable_id.prodMk
            ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
              measurable_const))).mul hg_cd.continuous.measurable).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mg0 0)]
        have hgt : |g t| ≤ Mg0 := by
          simpa [Real.norm_eq_abs] using hMg0 t (Set.Ioc_subset_Icc_self ht)
        exact mul_le_mul_of_nonneg_left (hgt.trans (le_max_left _ _)) (abs_nonneg _)
      have hcongr : (∫ t in Set.Ioc a b, (u t * deriv g t + r t * g t)) =
          ∫ t in Set.Ioc a b,
            ((u a * deriv g t + (∫ s in a..t, r s) * deriv g t) + r t * g t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hu_eq t ht]; ring
      have hi_12 : IntegrableOn
          (fun t ↦ u a * deriv g t + (∫ s in a..t, r s) * deriv g t) (Set.Ioc a b) volume :=
        hi_1.add hi_2
      rw [hcongr, integral_add hi_12 hi_3, integral_add hi_1 hi_2]
    rw [hcomb, hterm1, hterm2]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ q : ℝ × (E × E), U q.1 q.2.1 q.2.2 * Lφ q + R q.1 q.2.1 q.2.2 * φ q = 0 :=
      fun q ↦ by
        have hq : q ∉ tsupport φ := by rw [hne]; exact Set.notMem_empty q
        rw [hLφ_out q hq, image_eq_zero_of_notMem_tsupport hq]; ring
    simp [Lφ, h0]

end DistributionalTransport

end MeasureTheory
