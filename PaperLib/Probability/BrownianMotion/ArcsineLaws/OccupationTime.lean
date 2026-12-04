module

public import PaperLib.Probability.BrownianMotion.ArcsineLaws.Basic
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ArcsineLaws.KacResolvent
import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Arcsine.Cdf

/-!
# Lévy's First Arcsine Law for Brownian Occupation Time

Proves Lévy's first arcsine law for standard real Brownian motion
(`ProbabilityTheory.IsBrownianReal`) via Mark Kac's resolvent contraction method, building on the
1D Brownian resolvent kernel and deterministic Kac perturbation identity in
`PaperLib.Probability.BrownianMotion.ArcsineLaws.KacResolvent`:

1. **Kac resolvent integral equation**: combining the deterministic perturbation identity
   (`ProbabilityTheory.one_sub_kacPathIntegral`), the Markov shift independence of
   `gluedWienerProcess`, and the 1D Brownian resolvent kernel
   (`ProbabilityTheory.integral_exp_mul_gaussianPDFReal`), the Feynman--Kac resolvent
   `u(x) = E[∫_0^∞ exp(-t - α ∫_0^t 1_{[0,∞)}(x + W_s) ds) dt]` satisfies
   `u(x) + ∫ (√2)⁻¹ exp(-√2 |x - y|) V(y) u(y) dy = 1` for `α ∈ (0, 1)`.
2. **Closed-form solution and contraction uniqueness**: explicit verification of the piecewise
   exponential solution `u*` and `L^∞` contraction (`α < 1`) giving `u = u*`, hence
   `u(0) = (1 + α)^{-1/2}`.
3. **Brownian scaling, resolvent determinacy, and general transfer**: scaling in law identifies
   `u(0) = E[(1 + α Γ_1)^{-1}]`, matching the arcsine resolvent integral and yielding
   `HasLaw (brownianPosTime W 1) arcsineMeasure P` for every `IsBrownianReal W P` with
   measurable coordinates, together with the CDF formula, positive-horizon scaling, general
   resolvent identity, and a concrete Wiener-space witness.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianPosTime`
* `ProbabilityTheory.IsBrownianReal.measureReal_brownianPosTime_le`
* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianPosTime_of_pos`
* `ProbabilityTheory.IsBrownianReal.measureReal_brownianPosTime_le_of_pos`
* `ProbabilityTheory.IsBrownianReal.integral_inv_add_mul_brownianPosTime`
* `ProbabilityTheory.exists_gluedWiener_occupationTime_arcsine_witness`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Kac Resolvent on Wiener Space and Integral Equation -/

section KacResolvent

private def kacPotential (α y : ℝ) : ℝ := if 0 ≤ y then α else 0

private lemma measurable_kacPotential (α : ℝ) : Measurable (kacPotential α) :=
  measurable_const.ite measurableSet_Ici measurable_const

private lemma kacPotential_nonneg {α : ℝ} (hα : 0 ≤ α) (y : ℝ) : 0 ≤ kacPotential α y := by
  unfold kacPotential; split_ifs; exacts [hα, le_rfl]

private lemma kacPotential_le {α : ℝ} (hα : 0 ≤ α) (y : ℝ) : kacPotential α y ≤ α := by
  unfold kacPotential; split_ifs; exacts [le_rfl, hα]

private def ratShiftPosTime (t x : ℝ) (f : ℚ≥0 → ℝ) : ℝ :=
  limUnder atTop fun m : ℕ ↦ limUnder atTop fun k : ℕ ↦
    ∫ s : ℝ, if 0 < s ∧ s ≤ t then
      max (0 : ℝ) (min 1
        (1 + ((m : ℝ) + 1) * (x + f ((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k))))
    else 0

private lemma measurable_ratShiftPosTime :
    Measurable (fun q : ℝ × ℝ × (ℚ≥0 → ℝ) ↦ ratShiftPosTime q.1 q.2.1 q.2.2) := by
  refine (StronglyMeasurable.limUnder fun m ↦ StronglyMeasurable.limUnder fun k ↦ ?_).measurable
  have hidx : Measurable (fun p : (ℝ × ℝ × (ℚ≥0 → ℝ)) × ℝ ↦ ⌈p.2 * (2 : ℝ) ^ k⌉₊) :=
    Nat.measurable_ceil.comp (measurable_snd.mul_const _)
  have hpair : Measurable (fun q : (ℚ≥0 → ℝ) × ℕ ↦ q.1 ((q.2 : ℚ≥0) / (2 : ℚ≥0) ^ k)) :=
    measurable_from_prod_countable_left fun j : ℕ ↦
      measurable_pi_apply ((j : ℚ≥0) / (2 : ℚ≥0) ^ k)
  have heval : Measurable (fun p : (ℝ × ℝ × (ℚ≥0 → ℝ)) × ℝ ↦
      p.1.2.2 ((⌈p.2 * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k)) :=
    hpair.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk hidx)
  have hdom : MeasurableSet {p : (ℝ × ℝ × (ℚ≥0 → ℝ)) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hx : Measurable (fun p : (ℝ × ℝ × (ℚ≥0 → ℝ)) × ℝ ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  exact ((measurable_const.max (measurable_const.min
    (measurable_const.add ((hx.add heval).const_mul _)))).ite
    hdom measurable_const).stronglyMeasurable.integral_prod_right'

private lemma ratShiftPosTime_eq_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (t x : ℝ) :
    ratShiftPosTime t x (fun q : ℚ≥0 ↦ g q) =
      ∫ s in Ioc (0 : ℝ) t, if 0 ≤ x + g s.toNNReal then (1 : ℝ) else 0 := by
  have hg_real : Continuous (fun s : ℝ ↦ x + g s.toNNReal) :=
    continuous_const.add (hg.comp continuous_real_toNNReal)
  have hceil : ∀ s : ℝ, 0 ≤ s → Tendsto (fun k : ℕ ↦
      (((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)) atTop (𝓝 s.toNNReal) := by
    intro s hs
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal s hs]
    have hhi : Tendsto (fun k : ℕ ↦ s + ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).add
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hc : ((((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0) : ℝ) =
          (⌈s * (2 : ℝ) ^ k⌉₊ : ℝ) / (2 : ℝ) ^ k := by push_cast; rfl
      rw [hc, le_div_iff₀ h2k]; exact Nat.le_ceil _
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hc : ((((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0) : ℝ) =
          (⌈s * (2 : ℝ) ^ k⌉₊ : ℝ) / (2 : ℝ) ^ k := by push_cast; rfl
      rw [hc, div_le_iff₀ h2k, add_mul, inv_mul_cancel₀ h2k.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hs h2k.le)).le
  have hinner : ∀ m : ℕ, (limUnder atTop fun k : ℕ ↦
      ∫ s : ℝ, if 0 < s ∧ s ≤ t then
        max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) *
          (x + g (((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0))))
      else 0) =
      ∫ s in Ioc (0 : ℝ) t, max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) * (x + g s.toNNReal))) := by
    intro m
    have hrew : ∀ k : ℕ, (∫ s : ℝ, if 0 < s ∧ s ≤ t then
          max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) *
            (x + g (((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0))))
        else 0) = ∫ s in Ioc (0 : ℝ) t, max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) *
            (x + g (((⌈s * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)))) := fun k ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [Set.indicator, mem_Ioc])
    simp_rw [hrew]
    refine (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ ?_)
      (integrableOn_const (by simp)) (fun _ ↦ Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)) ?_).limUnder_eq
    · have hidx : Measurable (fun s : ℝ ↦ ⌈s * (2 : ℝ) ^ k⌉₊) :=
        Nat.measurable_ceil.comp (measurable_id.mul_const _)
      have hdisc : Measurable (fun j : ℕ ↦ g (((j : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)) :=
        measurable_from_top
      exact (measurable_const.max (measurable_const.min (measurable_const.add
        ((measurable_const.add (hdisc.comp hidx)).const_mul _)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hφ : Continuous (fun y : ℝ ↦ max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) * (x + y)))) :=
        continuous_const.max (continuous_const.min
          (continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))))
      exact (hφ.tendsto _).comp ((hg.tendsto _).comp (hceil s hs.1.le))
  unfold ratShiftPosTime; simp_rw [hinner]
  refine (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (continuous_const.max (continuous_const.min
      (continuous_const.add (continuous_const.mul hg_real)))).aestronglyMeasurable)
    (integrableOn_const (by simp)) (fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)) ?_).limUnder_eq
  filter_upwards with s
  by_cases hge : 0 ≤ x + g s.toNNReal
  · simp only [hge, ↓reduceIte]
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have h1 : (1 : ℝ) ≤ 1 + ((m : ℝ) + 1) * (x + g s.toNNReal) := by nlinarith
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · push Not at hge; simp only [not_le.mpr hge, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (-(x + g s.toNNReal))⁻¹
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hM' : (-(x + g s.toNNReal))⁻¹ < (m : ℝ) + 1 :=
      lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hm)
    rw [inv_lt_iff_one_lt_mul₀ (neg_pos.mpr hge)] at hM'
    have hle0 : 1 + ((m : ℝ) + 1) * (x + g s.toNNReal) ≤ 0 := by linarith
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

private def ratKac (α x : ℝ) (f : ℚ≥0 → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t - α * max 0 (ratShiftPosTime t x f))

private lemma measurable_ratKac (α : ℝ) :
    Measurable (fun q : ℝ × (ℚ≥0 → ℝ) ↦ ratKac α q.1 q.2) := by
  have hcomp : Measurable (fun p : (ℝ × (ℚ≥0 → ℝ)) × ℝ ↦
      Real.exp (-p.2 - α * max 0 (ratShiftPosTime p.2 p.1.1 p.1.2))) :=
    (measurable_snd.neg.sub
      ((measurable_const.max
        (measurable_ratShiftPosTime.comp (measurable_snd.prodMk measurable_fst))).const_mul
        α)).exp
  exact hcomp.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_ratKac_comp {β : Type*} [MeasurableSpace β] (α : ℝ)
    {u : β → ℝ} {v : β → ℚ≥0 → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun b ↦ ratKac α (u b) (v b)) :=
  @Measurable.comp β (ℝ × (ℚ≥0 → ℝ)) ℝ _ _ _ (fun q ↦ ratKac α q.1 q.2) (fun b ↦ (u b, v b))
    (measurable_ratKac α) (hu.prodMk hv)

private lemma ratKac_nonneg (α x : ℝ) (f : ℚ≥0 → ℝ) : 0 ≤ ratKac α x f :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le

private lemma ratKac_le_one {α : ℝ} (hα : 0 ≤ α) (x : ℝ) (f : ℚ≥0 → ℝ) : ratKac α x f ≤ 1 := by
  have h_int_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi 0 zero_lt_one
  have hmeas_t : Measurable (fun t : ℝ ↦ Real.exp (-t - α * max 0 (ratShiftPosTime t x f))) :=
    (measurable_id.neg.sub
      ((measurable_const.max
        (measurable_ratShiftPosTime.comp
          (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).const_mul α)).exp
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t - α * max 0 (ratShiftPosTime t x f)))
      (Ioi (0 : ℝ)) volume :=
    Integrable.mono' h_int_exp1 hmeas_t.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [le_max_left (0 : ℝ) (ratShiftPosTime t x f)]))
  calc ratKac α x f
      ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) :=
        setIntegral_mono_on hint h_int_exp1 measurableSet_Ioi fun t _ ↦
          Real.exp_le_exp.mpr (by nlinarith [le_max_left (0 : ℝ) (ratShiftPosTime t x f)])
    _ = 1 := by simpa using integral_Ioi_exp_neg_mul 0 zero_lt_one

private lemma ratKac_eq_of_continuous (α : ℝ) {g : ℝ≥0 → ℝ} (hg : Continuous g) (x : ℝ) :
    ratKac α x (fun q : ℚ≥0 ↦ g q) =
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-t - ∫ s in Ioc (0 : ℝ) t, kacPotential α (x + g s.toNNReal)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [ratShiftPosTime_eq_of_continuous hg t x]
  have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) t, if 0 ≤ x + g s.toNNReal then (1 : ℝ) else 0 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by split_ifs <;> norm_num
  rw [max_eq_right hnn, ← integral_const_mul]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  unfold kacPotential; split_ifs <;> ring

private def kacResolvent (α x : ℝ) : ℝ :=
  ∫ ω, ratKac α x (fun q : ℚ≥0 ↦ gluedWienerProcess q ω) ∂stdWienerInfinitePi

private lemma integrable_ratKac_glued {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    Integrable (fun ω ↦ ratKac α x (fun q : ℚ≥0 ↦ gluedWienerProcess q ω)) stdWienerInfinitePi := by
  have hpath : Measurable (fun ω (q : ℚ≥0) ↦ gluedWienerProcess q ω) :=
    Measurable.of_eval fun q ↦ measurable_gluedWienerProcess q
  exact Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _)
    (((measurable_ratKac α).comp (measurable_const.prodMk hpath)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ratKac_nonneg α x _)]
      exact ratKac_le_one hα x _)

private lemma measurable_kacResolvent (α : ℝ) : Measurable (kacResolvent α) := by
  have hpath : Measurable (fun ω (q : ℚ≥0) ↦ gluedWienerProcess q ω) :=
    Measurable.of_eval fun q ↦ measurable_gluedWienerProcess q
  have hjoint : StronglyMeasurable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ratKac α p.1 (fun q : ℚ≥0 ↦ gluedWienerProcess q p.2)) :=
    ((measurable_ratKac α).comp
      (measurable_fst.prodMk (hpath.comp measurable_snd))).stronglyMeasurable
  have hint := hjoint.integral_prod_right' (ν := stdWienerInfinitePi)
  exact hint.measurable

private lemma kacResolvent_nonneg (α x : ℝ) : 0 ≤ kacResolvent α x :=
  integral_nonneg fun _ ↦ ratKac_nonneg α x _

private lemma kacResolvent_le_one {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : kacResolvent α x ≤ 1 := by
  calc kacResolvent α x
      ≤ ∫ _ : ℕ → C(unitInterval, ℝ), (1 : ℝ) ∂stdWienerInfinitePi :=
        integral_mono (integrable_ratKac_glued hα x) (integrable_const _)
          fun ω ↦ ratKac_le_one hα x _
    _ = 1 := by simp

private lemma integrable_resolventKernel_mul {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ y, 0 ≤ u y) (hu_le : ∀ y, u y ≤ 1) :
    Integrable (fun y : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) *
      kacPotential α y * u y) volume := by
  have hk_meas : Measurable (fun y : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|)) :=
    measurable_const.mul
      ((measurable_const.mul
        (continuous_abs.measurable.comp (measurable_const.sub measurable_id))).exp)
  refine Integrable.mono'
    (g := fun y : ℝ ↦ α * (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|))
    ((integrable_exp_neg_mul_abs x (Real.sqrt_pos.mpr zero_lt_two)).const_mul _)
    (((hk_meas.mul (measurable_kacPotential α)).mul hu_meas).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (kacPotential_nonneg hα y)) (hu_nn y))]
  have h1 := mul_le_mul (kacPotential_le hα y) (hu_le y) (hu_nn y) hα
  rw [mul_one] at h1
  calc (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) * kacPotential α y * u y
      = ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|)) * (kacPotential α y * u y) := by ring
    _ ≤ ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|)) * α :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = α * (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) := by ring

private lemma indepFun_and_map_gluedWiener_shifted (x : ℝ) (s₀ : ℝ≥0) :
    IndepFun (fun ω ↦ x + gluedWienerProcess s₀ ω)
      (fun ω (q : ℚ≥0) ↦
        shiftedBrownian gluedWienerProcess (fun _ ↦ (s₀ : WithTop ℝ≥0)) q ω)
      stdWienerInfinitePi ∧
    stdWienerInfinitePi.map
      (fun ω (q : ℚ≥0) ↦
        shiftedBrownian gluedWienerProcess (fun _ ↦ (s₀ : WithTop ℝ≥0)) q ω) =
      stdWienerInfinitePi.map (fun ω (q : ℚ≥0) ↦ gluedWienerProcess q ω) := by
  have hW_sm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hW_sm
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_sm
  let τ : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 := fun _ ↦ (s₀ : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ s₀
  have hτ_fin : ∀ᵐ ω ∂stdWienerInfinitePi, τ ω ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ WithTop.coe_ne_top
  have hsh_meas : ∀ t, Measurable (shiftedBrownian gluedWienerProcess τ t) := fun t ↦ by
    have heq : shiftedBrownian gluedWienerProcess τ t =
        fun ω ↦ gluedWienerProcess (t + s₀) ω - gluedWienerProcess s₀ ω :=
      funext fun ω ↦ shiftedBrownian_const gluedWienerProcess s₀ t ω
    rw [heq]
    exact (measurable_gluedWienerProcess (t + s₀)).sub (measurable_gluedWienerProcess s₀)
  have hW_sh : IsBrownianReal (shiftedBrownian gluedWienerProcess τ) stdWienerInfinitePi :=
    hW.isBrownianReal_shiftedBrownian (Eventually.of_forall continuous_gluedWienerProcess) hτ hτ_fin
  have hindep_σ := hW.indep_shiftedBrownian_stoppedMeasurableSpace
    continuous_gluedWienerProcess hτ hτ_fin
  have hX_le : MeasurableSpace.comap (fun ω ↦ x + gluedWienerProcess s₀ ω) inferInstance ≤
      hτ.measurableSpace := by
    rw [IsStoppingTime.measurableSpace_const ℱ s₀]
    exact (measurable_const.add (hW.adapted s₀)).comap_le
  have hY_le : MeasurableSpace.comap (fun ω (q : ℚ≥0) ↦ shiftedBrownian gluedWienerProcess τ q ω)
      inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ shiftedBrownian gluedWienerProcess τ t ω) inferInstance := by
    have heq : (fun ω (q : ℚ≥0) ↦ shiftedBrownian gluedWienerProcess τ q ω) =
        (fun (g : ℝ≥0 → ℝ) (q : ℚ≥0) ↦ g q) ∘
          (fun ω t ↦ shiftedBrownian gluedWienerProcess τ t ω) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun q : ℚ≥0 ↦ measurable_pi_apply (q : ℝ≥0)).comap_le
  refine ⟨(indep_of_indep_of_le_right (indep_of_indep_of_le_left hindep_σ hY_le) hX_le).symm, ?_⟩
  exact (hW_sh.toIsPreBrownianReal.identDistrib_eval_rat isPreBrownianReal_gluedWienerProcess
    hsh_meas measurable_gluedWienerProcess).map_eq

private lemma integral_kacPotential_mul_ratKac_shifted {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    {s : ℝ} (hs : 0 < s) :
    ∫ ω, kacPotential α (x + gluedWienerProcess s.toNNReal ω) *
        ratKac α (x + gluedWienerProcess s.toNNReal ω)
          (fun q : ℚ≥0 ↦
            shiftedBrownian gluedWienerProcess (fun _ ↦ (s.toNNReal : WithTop ℝ≥0)) q ω)
      ∂stdWienerInfinitePi =
      ∫ y : ℝ, gaussianPDFReal 0 s.toNNReal (x - y) * (kacPotential α y * kacResolvent α y) := by
  set s₀ : ℝ≥0 := s.toNNReal
  have hs₀ : s₀ ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  obtain ⟨hindep, hY_law⟩ := indepFun_and_map_gluedWiener_shifted x s₀
  let X : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ x + gluedWienerProcess s₀ ω
  let Y : (ℕ → C(unitInterval, ℝ)) → (ℚ≥0 → ℝ) :=
    fun ω q ↦ shiftedBrownian gluedWienerProcess (fun _ ↦ (s₀ : WithTop ℝ≥0)) q ω
  have hX_meas : Measurable X := measurable_const.add (measurable_gluedWienerProcess s₀)
  have hY_meas : Measurable Y := Measurable.of_eval fun q ↦ by
    have heq : (fun ω ↦ Y ω q) =
        fun ω ↦ gluedWienerProcess ((q : ℝ≥0) + s₀) ω - gluedWienerProcess s₀ ω :=
      funext fun ω ↦ shiftedBrownian_const gluedWienerProcess s₀ q ω
    rw [heq]
    exact (measurable_gluedWienerProcess ((q : ℝ≥0) + s₀)).sub (measurable_gluedWienerProcess s₀)
  have hmap_prod :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hindep
  let Φ : ℝ × (ℚ≥0 → ℝ) → ℝ := fun p ↦ kacPotential α p.1 * ratKac α p.1 p.2
  have hΦ_meas : Measurable Φ :=
    ((measurable_kacPotential α).comp measurable_fst).mul (measurable_ratKac α)
  have hΦ_int : Integrable Φ ((stdWienerInfinitePi.map X).prod (stdWienerInfinitePi.map Y)) :=
    Integrable.mono' (g := fun _ ↦ α) (integrable_const _) hΦ_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kacPotential_nonneg hα p.1)
          (ratKac_nonneg α p.1 p.2))]
        simpa only [mul_one] using mul_le_mul (kacPotential_le hα p.1) (ratKac_le_one hα p.1 p.2)
          (ratKac_nonneg α p.1 p.2) hα)
  have hstep1 : ∫ ω, Φ (X ω, Y ω) ∂stdWienerInfinitePi =
      ∫ y, kacPotential α y * kacResolvent α y ∂(stdWienerInfinitePi.map X) := by
    rw [← integral_map (hX_meas.prodMk hY_meas).aemeasurable hΦ_meas.aestronglyMeasurable,
      hmap_prod, integral_prod _ hΦ_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Φ]
    rw [integral_const_mul, hY_law]
    have hpath : Measurable (fun ω (q : ℚ≥0) ↦ gluedWienerProcess q ω) :=
      Measurable.of_eval fun q ↦ measurable_gluedWienerProcess q
    have hmeas_y : Measurable (fun f : ℚ≥0 → ℝ ↦ ratKac α y f) :=
      measurable_ratKac_comp α (measurable_const (a := y)) measurable_id
    rw [integral_map hpath.aemeasurable hmeas_y.aestronglyMeasurable]
    rfl
  have hmeas_prod_y : Measurable (fun y : ℝ ↦ kacPotential α y * kacResolvent α y) :=
    (measurable_kacPotential α).mul (measurable_kacResolvent α)
  have hstep2 : ∫ y, kacPotential α y * kacResolvent α y ∂(stdWienerInfinitePi.map X) =
      ∫ z, kacPotential α (x + z) * kacResolvent α (x + z) ∂(gaussianReal 0 s₀) := by
    have hlaw_s₀ : HasLaw (gluedWienerProcess s₀) (gaussianReal 0 s₀) stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.hasLaw_eval s₀
    have hmeas_shift : Measurable (fun z : ℝ ↦ kacPotential α (x + z) * kacResolvent α (x + z)) :=
      hmeas_prod_y.comp (measurable_const_add x)
    rw [integral_map hX_meas.aemeasurable hmeas_prod_y.aestronglyMeasurable,
      ← hlaw_s₀.map_eq, integral_map hlaw_s₀.aemeasurable hmeas_shift.aestronglyMeasurable]
  have hstep3 : ∫ z, kacPotential α (x + z) * kacResolvent α (x + z) ∂(gaussianReal 0 s₀) =
      ∫ y : ℝ, gaussianPDFReal 0 s₀ (x - y) * (kacPotential α y * kacResolvent α y) := by
    rw [integral_gaussianReal_eq_integral_smul hs₀]
    simp only [smul_eq_mul]
    have htrans := integral_add_left_eq_self (μ := volume)
      (fun y : ℝ ↦ gaussianPDFReal 0 s₀ (y - x) * (kacPotential α y * kacResolvent α y)) x
    simp only [add_sub_cancel_left] at htrans
    rw [htrans]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← gaussianPDFReal_zero_neg s₀ (y - x), neg_sub]
  exact hstep1.trans (hstep2.trans hstep3)

private def kacShiftIntegrand (α x : ℝ) (ω : ℕ → C(unitInterval, ℝ)) (s : ℝ) : ℝ :=
  Real.exp (-s) * kacPotential α (x + gluedWienerProcess s.toNNReal ω) *
    ratKac α (x + gluedWienerProcess s.toNNReal ω)
      (fun q : ℚ≥0 ↦
        shiftedBrownian gluedWienerProcess (fun _ ↦ (s.toNNReal : WithTop ℝ≥0)) q ω)

private lemma measurable_kacShiftIntegrand (α x : ℝ) :
    Measurable (Function.uncurry (kacShiftIntegrand α x)) := by
  have hW_unc : Measurable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      gluedWienerProcess p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable continuous_gluedWienerProcess
      measurable_gluedWienerProcess
  have hW_joint : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      gluedWienerProcess p.2.toNNReal p.1) :=
    hW_unc.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hX_joint : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      x + gluedWienerProcess p.2.toNNReal p.1) :=
    (measurable_const (a := x)).add hW_joint
  have hW_shift_joint : Measurable (fun (p : (ℕ → C(unitInterval, ℝ)) × ℝ) (q : ℚ≥0) ↦
      shiftedBrownian gluedWienerProcess (fun _ ↦ (p.2.toNNReal : WithTop ℝ≥0)) q p.1) := by
    refine measurable_pi_iff.mpr fun q ↦ ?_
    have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        shiftedBrownian gluedWienerProcess (fun _ ↦ (p.2.toNNReal : WithTop ℝ≥0)) q p.1) =
        fun p ↦ gluedWienerProcess ((q : ℝ≥0) + p.2.toNNReal) p.1 -
          gluedWienerProcess p.2.toNNReal p.1 :=
      funext fun p ↦ shiftedBrownian_const gluedWienerProcess p.2.toNNReal q p.1
    rw [heq]
    have hidx : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        ((q : ℝ≥0) + p.2.toNNReal, p.1)) :=
      ((measurable_const (a := (q : ℝ≥0))).add
        (continuous_real_toNNReal.measurable.comp measurable_snd)).prodMk measurable_fst
    exact (hW_unc.comp hidx).sub hW_joint
  have hV : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      kacPotential α (x + gluedWienerProcess p.2.toNNReal p.1)) :=
    (measurable_kacPotential α).comp hX_joint
  have hR : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      ratKac α (x + gluedWienerProcess p.2.toNNReal p.1)
        (fun q : ℚ≥0 ↦
          shiftedBrownian gluedWienerProcess (fun _ ↦ (p.2.toNNReal : WithTop ℝ≥0)) q p.1)) :=
    measurable_ratKac_comp α hX_joint hW_shift_joint
  have hfun : Function.uncurry (kacShiftIntegrand α x) =
      fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        Real.exp (-p.2) * kacPotential α (x + gluedWienerProcess p.2.toNNReal p.1) *
          ratKac α (x + gluedWienerProcess p.2.toNNReal p.1)
            (fun q : ℚ≥0 ↦
              shiftedBrownian gluedWienerProcess (fun _ ↦ (p.2.toNNReal : WithTop ℝ≥0)) q p.1) :=
    rfl
  rw [hfun]
  exact (measurable_snd.neg.exp.mul hV).mul hR

private lemma kacShiftIntegrand_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    (ω : ℕ → C(unitInterval, ℝ)) (s : ℝ) : 0 ≤ kacShiftIntegrand α x ω s :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (kacPotential_nonneg hα _)) (ratKac_nonneg α _ _)

private lemma kacShiftIntegrand_le {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    (ω : ℕ → C(unitInterval, ℝ)) (s : ℝ) : kacShiftIntegrand α x ω s ≤ α * Real.exp (-s) := by
  let y : ℝ := x + gluedWienerProcess s.toNNReal ω
  let f : ℚ≥0 → ℝ := fun q ↦
    shiftedBrownian gluedWienerProcess (fun _ ↦ (s.toNNReal : WithTop ℝ≥0)) q ω
  have h1 := mul_le_mul (kacPotential_le hα y) (ratKac_le_one hα y f) (ratKac_nonneg α y f) hα
  rw [mul_one] at h1
  calc kacShiftIntegrand α x ω s
      = Real.exp (-s) * (kacPotential α y * ratKac α y f) := by
        dsimp only [kacShiftIntegrand, y, f]; ring
    _ ≤ Real.exp (-s) * α := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = α * Real.exp (-s) := by ring

private lemma one_sub_kacResolvent_eq_lintegral {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    ENNReal.ofReal (1 - kacResolvent α x) =
      ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ ω, ENNReal.ofReal (kacShiftIntegrand α x ω s) ∂stdWienerInfinitePi := by
  have h_int_exp1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi 0 zero_lt_one
  have hF_meas := measurable_kacShiftIntegrand α x
  have hF_slice_ω : ∀ ω, IntegrableOn (kacShiftIntegrand α x ω) (Ioi (0 : ℝ)) volume := fun ω ↦
    Integrable.mono' (h_int_exp1.const_mul α)
      ((hF_meas.comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (kacShiftIntegrand_nonneg hα x ω s)]
        exact kacShiftIntegrand_le hα x ω s)
  have h_one_sub : 1 - kacResolvent α x =
      ∫ ω, (∫ s in Ioi (0 : ℝ), kacShiftIntegrand α x ω s) ∂stdWienerInfinitePi := by
    have h1 : 1 - kacResolvent α x =
        ∫ ω, (1 - ratKac α x (fun q : ℚ≥0 ↦ gluedWienerProcess q ω)) ∂stdWienerInfinitePi := by
      rw [integral_sub (integrable_const _) (integrable_ratKac_glued hα x)]
      simp only [integral_const, probReal_univ, one_smul]; rfl
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hf_meas : Measurable (fun s : ℝ ↦ kacPotential α (x + gluedWienerProcess s.toNNReal ω)) :=
      (measurable_kacPotential α).comp
        (measurable_const.add
          ((continuous_gluedWienerProcess ω).comp continuous_real_toNNReal).measurable)
    rw [ratKac_eq_of_continuous α (continuous_gluedWienerProcess ω) x,
      one_sub_kacPathIntegral hf_meas (fun _ ↦ kacPotential_nonneg hα _)
        (fun _ ↦ kacPotential_le hα _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [kacShiftIntegrand]; congr 1
    have hcont_sh : Continuous (fun t : ℝ≥0 ↦
        shiftedBrownian gluedWienerProcess (fun _ ↦ (s.toNNReal : WithTop ℝ≥0)) t ω) :=
      ((continuous_gluedWienerProcess ω).comp (continuous_id.add continuous_const)).sub
        continuous_const
    rw [ratKac_eq_of_continuous α hcont_sh (x + gluedWienerProcess s.toNNReal ω)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    have hadd_nn : w.toNNReal + s.toNNReal = (s + w).toNNReal := by
      ext; simp [Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hw.1.le,
        Real.coe_toNNReal _ (add_nonneg hs.le hw.1.le), add_comm]
    simp only [shiftedBrownian_const, hadd_nn]; ring_nf
  have houter_int : Integrable (fun ω ↦ ∫ s in Ioi (0 : ℝ), kacShiftIntegrand α x ω s)
      stdWienerInfinitePi := by
    refine Integrable.mono' (g := fun _ ↦ α) (integrable_const _)
      (hF_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s _ ↦
        kacShiftIntegrand_nonneg hα x ω s)]
    calc ∫ s in Ioi (0 : ℝ), kacShiftIntegrand α x ω s
        ≤ ∫ s in Ioi (0 : ℝ), α * Real.exp (-s) :=
          setIntegral_mono_on (hF_slice_ω ω) (h_int_exp1.const_mul α) measurableSet_Ioi
            fun s _ ↦ kacShiftIntegrand_le hα x ω s
      _ = α := by
          rw [integral_const_mul]
          simpa using congrArg (α * ·) (integral_Ioi_exp_neg_mul 0 zero_lt_one)
  rw [h_one_sub, ofReal_integral_eq_lintegral_ofReal houter_int
    (Eventually.of_forall fun ω ↦
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ kacShiftIntegrand_nonneg hα x ω s)]
  have h1 : (∫⁻ ω, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), kacShiftIntegrand α x ω s)
        ∂stdWienerInfinitePi) =
      ∫⁻ ω, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kacShiftIntegrand α x ω s) ∂volume)
        ∂stdWienerInfinitePi :=
    lintegral_congr fun ω ↦ ofReal_integral_eq_lintegral_ofReal (hF_slice_ω ω)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ kacShiftIntegrand_nonneg hα x ω s)
  rw [h1, lintegral_lintegral_swap hF_meas.ennreal_ofReal.aemeasurable]

private lemma lintegral_kacShiftIntegrand_eq {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ ω, ENNReal.ofReal (kacShiftIntegrand α x ω s) ∂stdWienerInfinitePi) =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s) * gaussianPDFReal 0 s.toNNReal (x - y) *
        (kacPotential α y * kacResolvent α y)) := by
  have hF_meas := measurable_kacShiftIntegrand α x
  have hF_slice_s : Integrable (fun ω ↦ kacShiftIntegrand α x ω s) stdWienerInfinitePi :=
    Integrable.mono' (g := fun _ ↦ α * Real.exp (-s)) (integrable_const _)
      ((hF_meas.comp (measurable_id.prodMk (measurable_const (a := s)))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (kacShiftIntegrand_nonneg hα x ω s)]
        exact kacShiftIntegrand_le hα x ω s)
  rw [← ofReal_integral_eq_lintegral_ofReal hF_slice_s
    (Eventually.of_forall fun ω ↦ kacShiftIntegrand_nonneg hα x ω s)]
  have hpull : ∫ ω, kacShiftIntegrand α x ω s ∂stdWienerInfinitePi =
      Real.exp (-s) * ∫ ω, kacPotential α (x + gluedWienerProcess s.toNNReal ω) *
        ratKac α (x + gluedWienerProcess s.toNNReal ω)
          (fun q : ℚ≥0 ↦
            shiftedBrownian gluedWienerProcess (fun _ ↦ (s.toNNReal : WithTop ℝ≥0)) q ω)
        ∂stdWienerInfinitePi := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [kacShiftIntegrand]; ring)
  rw [hpull, integral_kacPotential_mul_ratKac_shifted hα x hs, ← integral_const_mul]
  have hg_int : Integrable (fun y : ℝ ↦
      Real.exp (-s) * (gaussianPDFReal 0 s.toNNReal (x - y) *
        (kacPotential α y * kacResolvent α y))) volume := by
    refine Integrable.mono'
      (g := fun y : ℝ ↦ Real.exp (-s) * α * gaussianPDFReal 0 s.toNNReal (x - y))
      (((integrable_gaussianPDFReal 0 s.toNNReal).comp_sub_left x).const_mul _)
      ((measurable_const.mul
        (((measurable_gaussianPDFReal 0 s.toNNReal).comp (measurable_const.sub measurable_id)).mul
          ((measurable_kacPotential α).mul (measurable_kacResolvent α)))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (mul_nonneg (kacPotential_nonneg hα y) (kacResolvent_nonneg α y))))]
    have h1 := mul_le_mul (kacPotential_le hα y) (kacResolvent_le_one hα y)
      (kacResolvent_nonneg α y) hα
    rw [mul_one] at h1
    calc Real.exp (-s) * (gaussianPDFReal 0 s.toNNReal (x - y) *
          (kacPotential α y * kacResolvent α y))
        ≤ Real.exp (-s) * (gaussianPDFReal 0 s.toNNReal (x - y) * α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le
      _ = Real.exp (-s) * α * gaussianPDFReal 0 s.toNNReal (x - y) := by ring
  rw [ofReal_integral_eq_lintegral_ofReal hg_int
    (Eventually.of_forall fun y ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (mul_nonneg (kacPotential_nonneg hα y) (kacResolvent_nonneg α y))))]
  exact lintegral_congr fun y ↦ by ring_nf

private lemma kacResolvent_integral_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    kacResolvent α x +
      ∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) *
        kacPotential α y * kacResolvent α y = 1 := by
  have hα0 : 0 ≤ α := hα.1.le
  have hkern_int := integrable_resolventKernel_mul hα0 x (measurable_kacResolvent α)
    (kacResolvent_nonneg α) (kacResolvent_le_one hα0)
  suffices hdiff : 1 - kacResolvent α x =
      ∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) *
        kacPotential α y * kacResolvent α y by linarith
  refine (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr (kacResolvent_le_one hα0 x))
    (integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (by positivity) (kacPotential_nonneg hα0 y))
      (kacResolvent_nonneg α y))).mp ?_
  rw [one_sub_kacResolvent_eq_lintegral hα0 x]
  have heval_s : (∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ ω, ENNReal.ofReal (kacShiftIntegrand α x ω s) ∂stdWienerInfinitePi) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
        ENNReal.ofReal (Real.exp (-s) * gaussianPDFReal 0 s.toNNReal (x - y) *
          (kacPotential α y * kacResolvent α y)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ lintegral_kacShiftIntegrand_eq hα0 x hs
  rw [heval_s]
  have hjoint_sy : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 p.1.toNNReal (x - p.2) *
        (kacPotential α p.2 * kacResolvent α p.2))) :=
    (((measurable_fst.neg.exp.mul (measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        (measurable_const.sub measurable_snd))))).mul
      (((measurable_kacPotential α).comp measurable_snd).mul
        ((measurable_kacResolvent α).comp measurable_snd))).ennreal_ofReal)
  rw [lintegral_lintegral_swap hjoint_sy.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hkern_int
      (Eventually.of_forall fun y ↦ mul_nonneg (mul_nonneg (by positivity)
        (kacPotential_nonneg hα0 y)) (kacResolvent_nonneg α y))]
  refine lintegral_congr fun y ↦ ?_
  have hm : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (Real.exp (-s) * gaussianPDFReal 0 s.toNNReal (x - y))) :=
    (measurable_id.neg.exp.mul (measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk
        (continuous_real_toNNReal.measurable.prodMk measurable_const)))).ennreal_ofReal
  have hmul_c : (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s) * gaussianPDFReal 0 s.toNNReal (x - y) *
          (kacPotential α y * kacResolvent α y))) =
      (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s) * gaussianPDFReal 0 s.toNNReal (x - y))) *
        ENNReal.ofReal (kacPotential α y * kacResolvent α y) := by
    rw [← lintegral_mul_const _ hm]
    exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
  rw [hmul_c]
  have hint_s := integrableOn_exp_mul_gaussianPDFReal zero_lt_one (x - y)
  simp only [neg_mul, one_mul] at hint_s
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
  have hk := integral_exp_mul_gaussianPDFReal zero_lt_one (x - y)
  simp only [neg_mul, one_mul, mul_one] at hk
  rw [hk, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [neg_mul]
  ring

end KacResolvent

/-! ### 2. Closed-Form Solution, Contraction Uniqueness, and Brownian Scaling -/

section ContractionAndScaling

private def kacStar (α x : ℝ) : ℝ :=
  if x < 0 then
    1 - (1 - (Real.sqrt (1 + α))⁻¹) * Real.exp (Real.sqrt 2 * x)
  else
    (1 + α)⁻¹ +
      (Real.sqrt 2 * (Real.sqrt (2 * (1 + α)) - Real.sqrt 2) / (2 * (1 + α))) *
        Real.exp (-Real.sqrt (2 * (1 + α)) * x)

private lemma kacStar_zero {α : ℝ} (hα : 0 < α) :
    kacStar α 0 = (Real.sqrt (1 + α))⁻¹ := by
  have h1α : 0 < 1 + α := by linarith
  simp only [kacStar, lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
  rw [Real.sqrt_mul zero_le_two]
  set a : ℝ := Real.sqrt 2
  set r : ℝ := Real.sqrt (1 + α)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr h1α).ne'
  have ha2 : a ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr2 : r ^ 2 = 1 + α := Real.sq_sqrt h1α.le
  rw [← hr2, ← ha2]
  field_simp [ha, hr]
  ring

private lemma kacStar_mem_Icc {α : ℝ} (hα : 0 < α) (x : ℝ) :
    kacStar α x ∈ Icc (0 : ℝ) 1 := by
  have h1α : 1 < 1 + α := by linarith
  have hs_gt : 1 < Real.sqrt (1 + α) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + α) := Real.sqrt_lt_sqrt zero_le_one h1α
  have hinv_lt : (Real.sqrt (1 + α))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
  unfold kacStar
  split_ifs with hx
  · have hexp_le : Real.exp (Real.sqrt 2 * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) hx.le)
    have hcoeff_nn : 0 ≤ 1 - (Real.sqrt (1 + α))⁻¹ := by linarith
    have hinv_nn : 0 ≤ (Real.sqrt (1 + α))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hexp_le hcoeff_nn],
      by linarith [mul_nonneg hcoeff_nn (Real.exp_pos (Real.sqrt 2 * x)).le]⟩
  · push Not at hx
    have hdiff_pos : 0 < Real.sqrt (2 * (1 + α)) - Real.sqrt 2 :=
      sub_pos.mpr (Real.sqrt_lt_sqrt zero_le_two (by linarith))
    have hc_pos : 0 < Real.sqrt 2 * (Real.sqrt (2 * (1 + α)) - Real.sqrt 2) / (2 * (1 + α)) := by
      positivity
    have hexp_le : Real.exp (-Real.sqrt (2 * (1 + α)) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ Real.sqrt (2 * (1 + α)) * x := mul_nonneg (Real.sqrt_nonneg _) hx; linarith)
    refine ⟨by positivity, ?_⟩
    have hle0 : (1 + α)⁻¹ +
        (Real.sqrt 2 * (Real.sqrt (2 * (1 + α)) - Real.sqrt 2) / (2 * (1 + α))) *
          Real.exp (-Real.sqrt (2 * (1 + α)) * x) ≤ kacStar α 0 := by
      simp only [kacStar, lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
      linarith [mul_le_mul_of_nonneg_left hexp_le hc_pos.le]
    rw [kacStar_zero hα] at hle0; linarith

private lemma kacStar_tail_integral {α x z : ℝ} (hα : 0 < α) (hxz : x ≤ z) :
    let a : ℝ := Real.sqrt 2
    let b : ℝ := Real.sqrt (2 * (1 + α))
    let c : ℝ := a * (b - a) / (2 * (1 + α))
    ∫ y in Ioi z, Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)) =
      Real.exp (a * x) *
        ((1 + α)⁻¹ * (a⁻¹ * Real.exp (-a * z)) +
          c * ((a + b)⁻¹ * Real.exp (-(a + b) * z))) := by
  intro a b c
  have ha : 0 < a := Real.sqrt_pos.mpr zero_lt_two
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : 0 < a + b := by linarith
  have hsplit : ∫ y in Ioi z, Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)) =
      Real.exp (a * x) *
        ((1 + α)⁻¹ * (∫ y in Ioi z, Real.exp (-a * y)) +
          c * (∫ y in Ioi z, Real.exp (-(a + b) * y))) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_exp_neg_mul_Ioi z ha).const_mul _)
        ((integrableOn_exp_neg_mul_Ioi z hab).const_mul _), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [abs_of_neg (sub_neg.mpr (hxz.trans_lt hy)),
      show Real.exp (-a * -(x - y)) = Real.exp (a * x) * Real.exp (-a * y) by
        rw [← Real.exp_add]; congr 1; ring]
    have he2 : Real.exp (-a * y) * Real.exp (-b * y) = Real.exp (-(a + b) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (a * x) * Real.exp (-a * y) * ((1 + α)⁻¹ + c * Real.exp (-b * y))
        = Real.exp (a * x) * ((1 + α)⁻¹ * Real.exp (-a * y) +
            c * (Real.exp (-a * y) * Real.exp (-b * y))) := by ring
      _ = _ := by rw [he2]
  rw [hsplit, integral_Ioi_exp_neg_mul z ha, integral_Ioi_exp_neg_mul z hab]

private lemma kacStar_left_integral {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    let a : ℝ := Real.sqrt 2
    let b : ℝ := Real.sqrt (2 * (1 + α))
    let c : ℝ := a * (b - a) / (2 * (1 + α))
    ∫ y in Ioc (0 : ℝ) x, Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)) =
      Real.exp (-a * x) * ((1 + α)⁻¹ * ((Real.exp (a * x) - 1) / a) +
        c * ((Real.exp ((a - b) * x) - 1) / (a - b))) := by
  intro a b c
  have ha : 0 < a := Real.sqrt_pos.mpr zero_lt_two
  have hba : 0 < b - a := sub_pos.mpr (Real.sqrt_lt_sqrt zero_le_two (by linarith))
  have hint1 : IntegrableOn (fun y : ℝ ↦ (1 + α)⁻¹ * Real.exp (a * y))
      (Ioc (0 : ℝ) x) volume :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      (1 + α)⁻¹ * Real.exp (a * y)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun y : ℝ ↦ c * Real.exp ((a - b) * y)) (Ioc (0 : ℝ) x) volume :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      c * Real.exp ((a - b) * y)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hsplit : ∫ y in Ioc (0 : ℝ) x,
        Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)) =
      Real.exp (-a * x) * ((1 + α)⁻¹ * (∫ y in Ioc (0 : ℝ) x, Real.exp (a * y)) +
        c * (∫ y in Ioc (0 : ℝ) x, Real.exp ((a - b) * y))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2),
      show Real.exp (-a * (x - y)) = Real.exp (-a * x) * Real.exp (a * y) by
        rw [← Real.exp_add]; congr 1; ring]
    have he2 : Real.exp (a * y) * Real.exp (-b * y) = Real.exp ((a - b) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-a * x) * Real.exp (a * y) * ((1 + α)⁻¹ + c * Real.exp (-b * y))
        = Real.exp (-a * x) * ((1 + α)⁻¹ * Real.exp (a * y) +
            c * (Real.exp (a * y) * Real.exp (-b * y))) := by ring
      _ = _ := by rw [he2]
  rw [hsplit, integral_Ioc_exp_mul hx ha.ne', integral_Ioc_exp_mul hx (by linarith)]

private lemma kacStar_integral_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    kacStar α x +
      ∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) *
        kacPotential α y * kacStar α y = 1 := by
  let a : ℝ := Real.sqrt 2
  let b : ℝ := Real.sqrt (2 * (1 + α))
  let c : ℝ := a * (b - a) / (2 * (1 + α))
  have ha : 0 < a := Real.sqrt_pos.mpr zero_lt_two
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hb2 : b ^ 2 = 2 * (1 + α) := Real.sq_sqrt (by linarith)
  have hba : 0 < b - a := sub_pos.mpr (Real.sqrt_lt_sqrt zero_le_two (by linarith))
  have hab : 0 < a + b := by linarith
  have h1α : 0 < 1 + α := by linarith
  have hα_eq : α = (b ^ 2 - a ^ 2) / 2 := by linarith
  have hI : ∫ y : ℝ, a⁻¹ * Real.exp (-a * |x - y|) * kacPotential α y * kacStar α y =
      (α / a) * ∫ y in Ioi (0 : ℝ),
        Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)) := by
    have h1 : ∫ y : ℝ, a⁻¹ * Real.exp (-a * |x - y|) * kacPotential α y * kacStar α y =
        ∫ y in Ici (0 : ℝ), a⁻¹ * Real.exp (-a * |x - y|) * α * kacStar α y := by
      rw [← integral_indicator measurableSet_Ici]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        by_cases hy : 0 ≤ y <;> simp [Set.indicator, hy, kacPotential])
    rw [h1, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp only [kacStar, not_lt.mpr hy.le, ↓reduceIte, a, b, c]; ring
  rw [show (∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) *
        kacPotential α y * kacStar α y) =
      (α / a) * ∫ y in Ioi (0 : ℝ),
        Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)) from hI]
  have hint_pos : ∀ {z : ℝ}, 0 ≤ z → IntegrableOn
      (fun y : ℝ ↦ Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y)))
      (Ioi z) volume := fun {z} hz ↦ by
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    refine Integrable.mono'
      (g := fun y : ℝ ↦ ((1 + α)⁻¹ + c) * Real.exp (-a * |x - y|))
      ((integrable_exp_neg_mul_abs x ha).const_mul _).integrableOn
      ((by fun_prop : Continuous fun y : ℝ ↦
        Real.exp (-a * |x - y|) * ((1 + α)⁻¹ + c * Real.exp (-b * y))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hexp_le : Real.exp (-b * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hb.le, hz.trans hy.le])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (add_nonneg (inv_nonneg.mpr h1α.le) (mul_nonneg hc_nn (Real.exp_pos _).le))),
      mul_comm ((1 + α)⁻¹ + c)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  by_cases hx : x < 0
  · rw [kacStar_tail_integral hα hx.le]
    simp only [kacStar, hx, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
    have hs1α : Real.sqrt (1 + α) = b / a := by
      have : b = a * Real.sqrt (1 + α) := by dsimp only [a, b]; rw [Real.sqrt_mul zero_le_two]
      rw [this]; field_simp [ha.ne']
    rw [hs1α, inv_div]
    have hcoeff : (α / a) * ((1 + α)⁻¹ * a⁻¹ + c * (a + b)⁻¹) = 1 - a / b := by
      have hc_eq : c = a * (b - a) / b ^ 2 := by dsimp only [c]; rw [hb2]
      have h1α_eq : 1 + α = b ^ 2 / a ^ 2 := by field_simp [ha.ne']; nlinarith [ha2, hb2]
      have hα_ab : α = (b ^ 2 - a ^ 2) / a ^ 2 := by field_simp [ha.ne']; nlinarith [ha2, hb2]
      rw [hc_eq, h1α_eq, hα_ab]
      field_simp [ha.ne', hb.ne', hab.ne']
      linear_combination -b * (b ^ 2 - a ^ 2) * ha2
    change 1 - (1 - a / b) * Real.exp (a * x) +
        (α / a) * (Real.exp (a * x) * ((1 + α)⁻¹ * a⁻¹ + c * (a + b)⁻¹)) = 1
    calc 1 - (1 - a / b) * Real.exp (a * x) +
          (α / a) * (Real.exp (a * x) * ((1 + α)⁻¹ * a⁻¹ + c * (a + b)⁻¹))
        = 1 - (1 - a / b) * Real.exp (a * x) +
            ((α / a) * ((1 + α)⁻¹ * a⁻¹ + c * (a + b)⁻¹)) * Real.exp (a * x) := by ring
      _ = 1 := by rw [hcoeff]; ring
  · push Not at hx
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint_pos le_rfl).mono_set Ioc_subset_Ioi_self) (hint_pos hx),
      kacStar_tail_integral hα le_rfl, kacStar_left_integral hα hx]
    have hks : kacStar α x = (1 + α)⁻¹ + c * Real.exp (-b * x) := by
      simp only [kacStar, not_lt.mpr hx, ↓reduceIte, a, b, c]
    rw [hks]
    have he1 : Real.exp (-a * x) * Real.exp (a * x) = 1 := by rw [← Real.exp_add]; simp
    have he2 : Real.exp (-a * x) * Real.exp ((a - b) * x) = Real.exp (-b * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (a * x) * Real.exp (-a * x) = 1 := by rw [← Real.exp_add]; simp
    have he4 : Real.exp (a * x) * Real.exp (-(a + b) * x) = Real.exp (-b * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_exp :
        Real.exp (-a * x) * ((1 + α)⁻¹ * ((Real.exp (a * x) - 1) / a) +
            c * ((Real.exp ((a - b) * x) - 1) / (a - b))) +
          Real.exp (a * x) * ((1 + α)⁻¹ * (a⁻¹ * Real.exp (-a * x)) +
            c * ((a + b)⁻¹ * Real.exp (-(a + b) * x))) =
        (1 + α)⁻¹ * (2 / a) + (-(1 + α)⁻¹ / a - c / (a - b)) * Real.exp (-a * x) +
          c * ((a - b)⁻¹ + (a + b)⁻¹) * Real.exp (-b * x) := by
      calc _ = (1 + α)⁻¹ / a * (Real.exp (-a * x) * Real.exp (a * x)) -
              (1 + α)⁻¹ / a * Real.exp (-a * x) +
            c / (a - b) * (Real.exp (-a * x) * Real.exp ((a - b) * x)) -
              c / (a - b) * Real.exp (-a * x) +
            (1 + α)⁻¹ * a⁻¹ * (Real.exp (a * x) * Real.exp (-a * x)) +
            c * (a + b)⁻¹ * (Real.exp (a * x) * Real.exp (-(a + b) * x)) := by ring
        _ = _ := by rw [he1, he2, he3, he4]; ring
    rw [hsum_exp]
    have hab_ne : a - b ≠ 0 := by linarith
    have hc1 : (α / a) * ((1 + α)⁻¹ * (2 / a)) = 1 - (1 + α)⁻¹ := by
      field_simp [ha.ne', h1α.ne']; nlinarith [ha2]
    have hc2 : -(1 + α)⁻¹ / a - c / (a - b) = 0 := by
      dsimp only [c]; field_simp [ha.ne', hab_ne, h1α.ne']; nlinarith [ha2]
    have hc3 : (α / a) * (c * ((a - b)⁻¹ + (a + b)⁻¹)) = -c := by
      rw [hα_eq]; field_simp [ha.ne', hab_ne, hab.ne']; ring
    rw [hc2, zero_mul, add_zero]
    calc (1 + α)⁻¹ + c * Real.exp (-b * x) +
          (α / a) * ((1 + α)⁻¹ * (2 / a) +
            c * ((a - b)⁻¹ + (a + b)⁻¹) * Real.exp (-b * x))
        = (1 + α)⁻¹ + c * Real.exp (-b * x) +
            ((α / a) * ((1 + α)⁻¹ * (2 / a)) +
              ((α / a) * (c * ((a - b)⁻¹ + (a + b)⁻¹))) * Real.exp (-b * x)) := by ring
      _ = 1 := by rw [hc1, hc3]; ring

private lemma kacResolvent_eq_kacStar {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    kacResolvent α x = kacStar α x := by
  let S : Set ℝ := range fun z : ℝ ↦ |kacResolvent α z - kacStar α z|
  have hS_ne : S.Nonempty := ⟨|kacResolvent α 0 - kacStar α 0|, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨2, by
    rintro _ ⟨z, rfl⟩
    have h1 := kacResolvent_nonneg α z; have h2 := kacResolvent_le_one hα.1.le z
    have h3 := kacStar_mem_Icc hα.1 z
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2]⟩
  let M : ℝ := sSup S
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_csSup hS_bdd ⟨0, rfl⟩)
  have hle_M : ∀ z : ℝ, |kacResolvent α z - kacStar α z| ≤ M := fun z ↦ le_csSup hS_bdd ⟨z, rfl⟩
  have hmeas_star : Measurable (kacStar α) := by
    unfold kacStar; refine Measurable.ite measurableSet_Iio ?_ ?_ <;> fun_prop
  have hM_le : M ≤ α * M := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨z, rfl⟩
    dsimp only
    have heq1 := kacResolvent_integral_eq hα z
    have heq2 := kacStar_integral_eq hα.1 z
    have hint1 := integrable_resolventKernel_mul hα.1.le z (measurable_kacResolvent α)
      (kacResolvent_nonneg α) (kacResolvent_le_one hα.1.le)
    have hint2 := integrable_resolventKernel_mul hα.1.le z hmeas_star
      (fun y ↦ (kacStar_mem_Icc hα.1 y).1) (fun y ↦ (kacStar_mem_Icc hα.1 y).2)
    have hdiff : kacResolvent α z - kacStar α z =
        ∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|) *
          kacPotential α y * (kacStar α y - kacResolvent α y) := by
      have hsub : kacResolvent α z - kacStar α z =
          (∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|) *
            kacPotential α y * kacStar α y) -
          (∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|) *
            kacPotential α y * kacResolvent α y) := by linarith
      rw [hsub, ← integral_sub hint2 hint1]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have hmaj : Integrable (fun y : ℝ ↦
        (α * M) * ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|))) volume :=
      ((integrable_exp_neg_mul_abs z (Real.sqrt_pos.mpr zero_lt_two)).const_mul _).const_mul _
    rw [hdiff]
    calc |∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|) *
            kacPotential α y * (kacStar α y - kacResolvent α y)|
        ≤ ∫ y : ℝ, |(Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|) *
            kacPotential α y * (kacStar α y - kacResolvent α y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, (α * M) * ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|)) := by
          refine integral_mono
            ((hint2.sub hint1).congr
              (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            hmaj fun y ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
            0 ≤ (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|)),
            abs_of_nonneg (kacPotential_nonneg hα.1.le y),
            abs_sub_comm (kacStar α y) (kacResolvent α y)]
          have h1 := mul_le_mul (kacPotential_le hα.1.le y) (hle_M y) (abs_nonneg _) hα.1.le
          calc (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|) *
                kacPotential α y * |kacResolvent α y - kacStar α y|
              = ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|)) *
                  (kacPotential α y * |kacResolvent α y - kacStar α y|) := by ring
            _ ≤ ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|)) * (α * M) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (α * M) * ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |z - y|)) := by ring
      _ = α * M := by rw [integral_const_mul, integral_resolventKernel_eq_one z, mul_one]
  have hM0 : M = 0 := by nlinarith [hα.2]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hM0 ▸ hle_M x) (abs_nonneg _)))

private lemma kacResolvent_zero_eq_integral_inv {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    kacResolvent α 0 =
      ∫ ω, (1 + α * brownianPosTime gluedWienerProcess 1 ω)⁻¹ ∂stdWienerInfinitePi := by
  have hα0 : 0 ≤ α := hα.1.le
  have h_pos_meas : Measurable (brownianPosTime gluedWienerProcess 1) :=
    measurable_brownianPosTime measurable_gluedWienerProcess continuous_gluedWienerProcess 1
  have h_int_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi 0 zero_lt_one
  have hrhs_int : Integrable
      (fun ω ↦ (1 + α * brownianPosTime gluedWienerProcess 1 ω)⁻¹) stdWienerInfinitePi :=
    Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _)
      ((measurable_const.add (h_pos_meas.const_mul α)).inv.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        have hpos : 0 < 1 + α * brownianPosTime gluedWienerProcess 1 ω := by
          have := brownianPosTime_nonneg gluedWienerProcess 1 ω; positivity
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        exact inv_le_one_of_one_le₀ (by nlinarith [brownianPosTime_nonneg gluedWienerProcess 1 ω]))
  refine (ENNReal.ofReal_eq_ofReal_iff (kacResolvent_nonneg α 0) (integral_nonneg fun ω ↦
    inv_nonneg.mpr (by nlinarith [brownianPosTime_nonneg gluedWienerProcess 1 ω]))).mp ?_
  have hpath : Measurable (fun ω (q : ℚ≥0) ↦ gluedWienerProcess q ω) :=
    Measurable.of_eval fun q ↦ measurable_gluedWienerProcess q
  rw [kacResolvent, ofReal_integral_eq_lintegral_ofReal (integrable_ratKac_glued hα0 0)
        (Eventually.of_forall fun _ ↦ ratKac_nonneg α 0 _),
      ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Eventually.of_forall fun ω ↦ inv_nonneg.mpr
          (by nlinarith [brownianPosTime_nonneg gluedWienerProcess 1 ω]))]
  let A : (ℕ → C(unitInterval, ℝ)) → ℝ → ℝ := fun ω t ↦
    Real.exp (-t - α * max 0 (ratShiftPosTime t 0 (fun q : ℚ≥0 ↦ gluedWienerProcess q ω)))
  have hA_meas : Measurable (Function.uncurry A) :=
    (measurable_snd.neg.sub
      ((measurable_const.max
        (measurable_ratShiftPosTime.comp
          (measurable_snd.prodMk (measurable_const.prodMk (hpath.comp measurable_fst))))).const_mul
        α)).exp
  have hA_slice_ω : ∀ ω, IntegrableOn (A ω) (Ioi (0 : ℝ)) volume := fun ω ↦
    Integrable.mono' h_int_exp1
      ((hA_meas.comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        dsimp only [A]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hmax : 0 ≤ max (0 : ℝ) (ratShiftPosTime t 0 fun q ↦ gluedWienerProcess q ω) :=
          le_max_left _ _
        exact Real.exp_le_exp.mpr (by nlinarith))
  have h1 : (∫⁻ ω, ENNReal.ofReal (ratKac α 0 (fun q : ℚ≥0 ↦ gluedWienerProcess q ω))
        ∂stdWienerInfinitePi) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (A ω t) ∂stdWienerInfinitePi := by
    have heq : (∫⁻ ω, ENNReal.ofReal (ratKac α 0 (fun q : ℚ≥0 ↦ gluedWienerProcess q ω))
          ∂stdWienerInfinitePi) =
        ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (A ω t) ∂volume) ∂stdWienerInfinitePi :=
      lintegral_congr fun ω ↦ ofReal_integral_eq_lintegral_ofReal (hA_slice_ω ω)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
    rw [heq, lintegral_lintegral_swap hA_meas.ennreal_ofReal.aemeasurable]
  let B : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    Real.exp (-t * (1 + α * brownianPosTime gluedWienerProcess 1 ω))
  have hB_meas : Measurable (Function.uncurry B) :=
    (measurable_fst.neg.mul
      (measurable_const.add ((h_pos_meas.comp measurable_snd).const_mul α))).exp
  have h2 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (A ω t) ∂stdWienerInfinitePi) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (B t ω) ∂stdWienerInfinitePi := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hAt_eq : ∀ ω, A ω t =
        Real.exp (-t - α * brownianPosTime gluedWienerProcess t.toNNReal ω) := fun ω ↦ by
      dsimp only [A]
      rw [ratShiftPosTime_eq_of_continuous (continuous_gluedWienerProcess ω) t 0]
      have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) t,
          if 0 ≤ 0 + gluedWienerProcess s.toNNReal ω then (1 : ℝ) else 0 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by split_ifs <;> norm_num
      rw [max_eq_right hnn, brownianPosTime_eq_integral (continuous_gluedWienerProcess ω),
        Real.coe_toNNReal t ht.le, integral_Icc_eq_integral_Ioc]
      simp only [zero_add]
    have hAt_int : Integrable (fun ω ↦ A ω t) stdWienerInfinitePi :=
      Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _)
        ((hA_meas.comp (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [A]
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hmax : 0 ≤ max (0 : ℝ) (ratShiftPosTime t 0 fun q ↦ gluedWienerProcess q ω) :=
            le_max_left _ _
          exact Real.exp_le_one_iff.mpr (by nlinarith [ht.le]))
    have hBt_int : Integrable (B t) stdWienerInfinitePi :=
      Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _)
        ((hB_meas.comp ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [B]
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hpos : 0 ≤ 1 + α * brownianPosTime gluedWienerProcess 1 ω := by
            nlinarith [brownianPosTime_nonneg gluedWienerProcess 1 ω]
          exact Real.exp_le_one_iff.mpr (by nlinarith [ht.le]))
    rw [← ofReal_integral_eq_lintegral_ofReal hAt_int
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        ← ofReal_integral_eq_lintegral_ofReal hBt_int
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    have hθ : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hid := (isBrownianReal_gluedWienerProcess.identDistrib_brownianPosTime_mul
      measurable_gluedWienerProcess hθ).comp
      (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-t - α * y))
    have h1' : (fun ω ↦ A ω t) = (fun y : ℝ ↦ Real.exp (-t - α * y)) ∘
        brownianPosTime gluedWienerProcess t.toNNReal := funext hAt_eq
    have h2' : B t = (fun y : ℝ ↦ Real.exp (-t - α * y)) ∘
        (fun ω ↦ (t.toNNReal : ℝ) * brownianPosTime gluedWienerProcess 1 ω) :=
      funext fun ω ↦ by
        dsimp only [B, Function.comp_apply]; rw [Real.coe_toNNReal t ht.le]; congr 1; ring
    rw [h1', h2']
    exact hid.integral_eq
  have h3 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (B t ω) ∂stdWienerInfinitePi) =
      ∫⁻ ω, ENNReal.ofReal ((1 + α * brownianPosTime gluedWienerProcess 1 ω)⁻¹)
        ∂stdWienerInfinitePi := by
    rw [lintegral_lintegral_swap hB_meas.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    let c : ℝ := 1 + α * brownianPosTime gluedWienerProcess 1 ω
    have hc : 0 < c := by dsimp only [c]; nlinarith [brownianPosTime_nonneg gluedWienerProcess 1 ω]
    have heq_B : ∀ t : ℝ, B t ω = Real.exp (-c * t) := fun t ↦ by
      dsimp only [B, c]; congr 1; ring
    simp_rw [heq_B]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi 0 hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le),
      integral_Ioi_exp_neg_mul 0 hc]
    simp [c]
  rw [h1, h2, h3]

private lemma hasLaw_brownianPosTime_gluedWienerProcess :
    HasLaw (brownianPosTime gluedWienerProcess 1) arcsineMeasure stdWienerInfinitePi := by
  have hmeas : Measurable (brownianPosTime gluedWienerProcess 1) :=
    measurable_brownianPosTime measurable_gluedWienerProcess continuous_gluedWienerProcess 1
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hsupp_glued : ∀ᵐ x ∂(stdWienerInfinitePi.map (brownianPosTime gluedWienerProcess 1)),
      x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hmeas.aemeasurable measurableSet_Icc).mpr (Eventually.of_forall fun ω ↦
      ⟨brownianPosTime_nonneg gluedWienerProcess 1 ω,
       by simpa using brownianPosTime_le gluedWienerProcess 1 ω⟩)
  have hsupp_arc : ∀ᵐ x ∂arcsineMeasure, x ∈ Icc (0 : ℝ) 1 :=
    ae_mem_Ioo_arcsineMeasure.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  refine eq_of_integral_inv_one_add_mul_eq_of_ae_mem_Icc hsupp_glued hsupp_arc fun α hα ↦ ?_
  have hmap_int :
      ∫ x, (1 + α * x)⁻¹ ∂(stdWienerInfinitePi.map (brownianPosTime gluedWienerProcess 1)) =
      ∫ ω, (1 + α * brownianPosTime gluedWienerProcess 1 ω)⁻¹ ∂stdWienerInfinitePi :=
    integral_map hmeas.aemeasurable
      ((by fun_prop : Measurable fun x : ℝ ↦ (1 + α * x)⁻¹).aestronglyMeasurable)
  rw [hmap_int, ← kacResolvent_zero_eq_integral_inv hα, kacResolvent_eq_kacStar hα 0,
    kacStar_zero hα.1]
  simpa only [one_mul] using (integral_inv_add_mul_arcsineMeasure zero_lt_one hα.1.le).symm

end ContractionAndScaling

/-! ### 3. Lévy's First Arcsine Law for General Real Brownian Motion -/

section LevyFirstArcsineLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Lévy's First Arcsine Law**: for every standard real Brownian motion `W` with measurable
coordinates, the positive occupation time `brownianPosTime W 1` on `[0, 1]` follows the standard
arcsine distribution `arcsineMeasure`. -/
theorem IsBrownianReal.hasLaw_brownianPosTime
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) :
    HasLaw (brownianPosTime W 1) arcsineMeasure P := by
  have hid := hW.identDistrib_brownianPosTime isBrownianReal_gluedWienerProcess hmeas
    measurable_gluedWienerProcess 1
  exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hasLaw_brownianPosTime_gluedWienerProcess.map_eq⟩

/-- **CDF form of Lévy's First Arcsine Law**: for every standard real Brownian motion `W` with
measurable coordinates and every `t ∈ [0, 1]`,
`P.real {ω | brownianPosTime W 1 ω ≤ t} = 2 / π * arcsin (√t)`. -/
theorem IsBrownianReal.measureReal_brownianPosTime_le
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | brownianPosTime W 1 ω ≤ t} = 2 / Real.pi * Real.arcsin (Real.sqrt t) := by
  have hlaw := hW.hasLaw_brownianPosTime hmeas
  have hmeas_Iic : P {ω | brownianPosTime W 1 ω ≤ t} = arcsineMeasure (Iic t) := by
    have hpre : {ω | brownianPosTime W 1 ω ≤ t} = brownianPosTime W 1 ⁻¹' Iic t := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq]
  rw [Measure.real, hmeas_Iic, ← Measure.real, ← cdf_eq_real]
  rcases ht.1.eq_or_lt with rfl | _
  · simp [cdf_arcsineMeasure_of_nonpos]
  · rcases ht.2.eq_or_lt with rfl | _
    · rw [cdf_arcsineMeasure_of_one_le le_rfl, Real.sqrt_one, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    · exact cdf_arcsineMeasure_eq t

/-- **Positive-horizon Lévy First Arcsine Law**: for every standard real Brownian motion `W` with
measurable coordinates and every horizon `0 < θ`, `brownianPosTime W θ` has law
`arcsineMeasure.map ((θ : ℝ) * ·)`. -/
theorem IsBrownianReal.hasLaw_brownianPosTime_of_pos
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    HasLaw (brownianPosTime W θ) (arcsineMeasure.map ((θ : ℝ) * ·)) P := by
  have hid := hW.identDistrib_brownianPosTime_mul hmeas hθ
  have hlaw := hW.hasLaw_brownianPosTime hmeas
  refine ⟨hid.aemeasurable_fst, ?_⟩
  rw [hid.map_eq, ← hlaw.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (θ : ℝ)).aemeasurable
      hlaw.aemeasurable]
  rfl

/-- **Positive-horizon scaling of the occupation-time CDF**: for every standard real Brownian
motion `W` with measurable coordinates, every `0 < θ`, and every `t : ℝ`,
`P.real {ω | brownianPosTime W θ ω ≤ t} = P.real {ω | brownianPosTime W 1 ω ≤ t / θ}`. -/
theorem IsBrownianReal.measureReal_brownianPosTime_le_of_pos
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) (t : ℝ) :
    P.real {ω | brownianPosTime W θ ω ≤ t} =
      P.real {ω | brownianPosTime W 1 ω ≤ t / (θ : ℝ)} := by
  have hid := hW.identDistrib_brownianPosTime_mul hmeas hθ
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.mpr hθ
  have hmeas_eq : P {ω | brownianPosTime W θ ω ≤ t} =
      P {ω | brownianPosTime W 1 ω ≤ t / (θ : ℝ)} := by
    have h1 : P {ω | brownianPosTime W θ ω ≤ t} =
        P {ω | (θ : ℝ) * brownianPosTime W 1 ω ≤ t} :=
      hid.measure_mem_eq measurableSet_Iic
    rw [h1]; congr 1; ext ω; exact le_div_iff₀' hθ_pos |>.symm
  rw [Measure.real, Measure.real, hmeas_eq]

/-- **Resolvent identity for Brownian positive occupation time**: for every standard real Brownian
motion `W` with measurable coordinates, every `0 < lam`, and every `0 ≤ α`,
`∫ ω, (lam + α * brownianPosTime W 1 ω)⁻¹ ∂P = (√(lam * (lam + α)))⁻¹`. -/
theorem IsBrownianReal.integral_inv_add_mul_brownianPosTime
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α) :
    ∫ ω, (lam + α * brownianPosTime W 1 ω)⁻¹ ∂P = (Real.sqrt (lam * (lam + α)))⁻¹ := by
  have hlaw := hW.hasLaw_brownianPosTime hmeas
  rw [← integral_inv_add_mul_arcsineMeasure hlam hα, ← hlaw.map_eq,
    integral_map hlaw.aemeasurable
      ((by fun_prop : Measurable fun x : ℝ ↦ (lam + α * x)⁻¹).aestronglyMeasurable)]

/-- **Domain-authentic Wiener-space witness for Lévy's First Arcsine Law**: on the canonical
infinite-product Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, the glued Brownian
motion `gluedWienerProcess` has arcsine-distributed positive occupation time on `[0, 1]`, with
median probability `1 / 2` at `t = 1 / 2`. -/
theorem exists_gluedWiener_occupationTime_arcsine_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
    HasLaw (brownianPosTime gluedWienerProcess 1) arcsineMeasure stdWienerInfinitePi ∧
    stdWienerInfinitePi.real {ω | brownianPosTime gluedWienerProcess 1 ω ≤ 1 / 2} = 1 / 2 := by
  refine ⟨inferInstance, isBrownianReal_gluedWienerProcess,
    hasLaw_brownianPosTime_gluedWienerProcess, ?_⟩
  rw [isBrownianReal_gluedWienerProcess.measureReal_brownianPosTime_le
    measurable_gluedWienerProcess (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
    exact (Real.sq_sqrt zero_le_two).symm
  rw [hsqrt, ← Real.sin_pi_div_four,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  norm_num

end LevyFirstArcsineLaw

end ProbabilityTheory
