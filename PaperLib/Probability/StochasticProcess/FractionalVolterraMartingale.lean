module

public import PaperLib.Probability.StochasticProcess.FractionalBrownianHolder
public import PaperLib.Probability.StochasticProcess.FractionalVolterraAbel

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Fundamental Martingale and Weighted `L²(P)` Theory for Fractional Brownian Motion

This module defines the Norros--Valkeila--Virtamo fundamental martingale
`fbmFundamentalMartingale H W` and underlying standard Brownian motion `fbmUnderlyingBrownian H W`
associated with a fractional Brownian motion `W` of Hurst parameter `H ∈ (0, 1)`, establishes
almost sure sample-path continuity, builds a weighted `L²(P)` Bochner-integral and Riemann-sum
toolkit on product spaces, and proves the exact second-order covariance structure of `M`.

## Main definitions

* `ProbabilityTheory.fbmFundamentalMartingale H W`: the fundamental Gaussian martingale
  `M_t(ω) = fbmPathM H (fun s ↦ W s.toNNReal ω) t`.
* `ProbabilityTheory.fbmUnderlyingBrownian H W`: the underlying standard Brownian motion
  `B_t(ω) = fbmPathB H (fun s ↦ W s.toNNReal ω) t`.

## Main results

* `ProbabilityTheory.ae_continuous_fbmFundamentalMartingale`,
  `ProbabilityTheory.ae_continuous_fbmUnderlyingBrownian`: almost sure path continuity on `ℝ≥0`.
* `ProbabilityTheory.aemeasurable_toNNReal_of_ae_continuous`,
  `ProbabilityTheory.integrable_prod_mul_of_L2_bound`,
  `ProbabilityTheory.eLpNorm_two_setIntegral_le`,
  `ProbabilityTheory.memLp_two_setIntegral_mul_eq`,
  `ProbabilityTheory.exists_riemannSum_eLpNorm_two_le`: joint measurability, weighted Minkowski
  `L²(P)` inequality, Fubini swap, and `L²(P)` Riemann-sum approximation.
* `ProbabilityTheory.continuousOn_fbmPartialWeightDeriv`,
  `ProbabilityTheory.integrableOn_fbmPartialWeightDeriv_mul_rpow_left`,
  `ProbabilityTheory.integrableOn_fbmPartialWeightDeriv_mul_rpow_right`: continuity and weighted
  integrability estimates for `fbmPartialWeightDeriv`.
* `ProbabilityTheory.fbmFundamentalMartingale_memLp_and_fubini`,
  `ProbabilityTheory.covariance_fbmFundamentalMartingale_self_and_fbm`: square-integrability, zero
  mean, cross-covariance `cov[M_t, W_v] = v` (`v ≤ t`), and self-covariance
  `cov[M_s, M_t] = c₂(H)² (min s t)^{2 - 2H}`.
-/

open MeasureTheory Set Filter Topology NNReal ENNReal
open scoped Real ProbabilityTheory

public section

namespace ProbabilityTheory

variable {Ω : Type*}

/-! ### Definitions and basic pointwise API -/

/-- The Norros--Valkeila--Virtamo fundamental martingale associated with a process `W` and Hurst
parameter `H`, defined pathwise by `M_t(ω) = fbmPathM H (fun s ↦ W s.toNNReal ω) t`. -/
noncomputable def fbmFundamentalMartingale (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  fbmPathM H (fun s ↦ W s.toNNReal ω) (t : ℝ)

/-- Unapplied definitional equality for `fbmFundamentalMartingale`. -/
theorem fbmFundamentalMartingale_def (H : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    fbmFundamentalMartingale H W =
      fun (t : ℝ≥0) ω ↦ fbmPathM H (fun s ↦ W s.toNNReal ω) (t : ℝ) := by
  rfl

/-- Evaluation of `fbmFundamentalMartingale` at time `t` and sample `ω`. -/
@[simp]
theorem fbmFundamentalMartingale_apply (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fbmFundamentalMartingale H W t ω = fbmPathM H (fun s ↦ W s.toNNReal ω) (t : ℝ) := by
  rfl

/-- `fbmFundamentalMartingale` vanishes identically at time `0`. -/
theorem fbmFundamentalMartingale_zero (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fbmFundamentalMartingale H W 0 ω = 0 := by
  rw [fbmFundamentalMartingale_apply, NNReal.coe_zero, fbmPathM_of_le le_rfl]

/-- The Norros--Valkeila--Virtamo underlying standard Brownian motion associated with a process
`W` and Hurst parameter `H`, defined pathwise by
`B_t(ω) = fbmPathB H (fun s ↦ W s.toNNReal ω) t`. -/
noncomputable def fbmUnderlyingBrownian (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  fbmPathB H (fun s ↦ W s.toNNReal ω) (t : ℝ)

/-- Unapplied definitional equality for `fbmUnderlyingBrownian`. -/
theorem fbmUnderlyingBrownian_def (H : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    fbmUnderlyingBrownian H W =
      fun (t : ℝ≥0) ω ↦ fbmPathB H (fun s ↦ W s.toNNReal ω) (t : ℝ) := by
  rfl

/-- Evaluation of `fbmUnderlyingBrownian` at time `t` and sample `ω`. -/
@[simp]
theorem fbmUnderlyingBrownian_apply (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fbmUnderlyingBrownian H W t ω = fbmPathB H (fun s ↦ W s.toNNReal ω) (t : ℝ) := by
  rfl

/-- `fbmUnderlyingBrownian` vanishes identically at time `0`. -/
theorem fbmUnderlyingBrownian_zero (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fbmUnderlyingBrownian H W 0 ω = 0 := by
  rw [fbmUnderlyingBrownian_apply, NNReal.coe_zero, fbmPathB_apply, fbmPathBFromM_of_le le_rfl]

/-- Expresses `fbmUnderlyingBrownian` directly in terms of `fbmFundamentalMartingale` via
`fbmPathBFromM`. -/
theorem fbmUnderlyingBrownian_eq_fbmPathBFromM (H : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fbmUnderlyingBrownian H W t ω =
      fbmPathBFromM H (fun s ↦ fbmFundamentalMartingale H W s.toNNReal ω) (t : ℝ) := by
  rw [fbmUnderlyingBrownian_apply, fbmPathB_apply]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
  · rw [← ht0, fbmPathBFromM_of_le le_rfl, fbmPathBFromM_of_le le_rfl]
  · rw [fbmPathBFromM_apply_of_pos ht_pos, fbmPathBFromM_apply_of_pos ht_pos]
    congr 2
    · simp only [fbmFundamentalMartingale_apply, Real.toNNReal_coe]
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp only [fbmFundamentalMartingale_apply, Real.coe_toNNReal s hs.1.le]

/-! ### Almost sure sample-path continuity -/

private lemma continuous_nnreal_of_forall_continuousOn_Icc {g : ℝ → ℝ}
    (hg : ∀ n : ℕ, ContinuousOn g (Icc (0 : ℝ) ((n : ℝ) + 1))) :
    Continuous (fun t : ℝ≥0 ↦ g (t : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set n : ℕ := Nat.floor (t₀ : ℝ) + 1
  have ht₀_lt : (t₀ : ℝ) < (n : ℝ) + 1 := by
    have h1 : (t₀ : ℝ) < (Nat.floor (t₀ : ℝ) : ℝ) + 1 := Nat.lt_floor_add_one (t₀ : ℝ)
    push_cast [n]
    linarith
  have hmem : Set.Iio (⟨(n : ℝ) + 1, by positivity⟩ : ℝ≥0) ∈ 𝓝 t₀ :=
    isOpen_Iio.mem_nhds (by exact_mod_cast ht₀_lt)
  have hcontOn : ContinuousOn (fun t : ℝ≥0 ↦ g (t : ℝ))
      (Set.Iio (⟨(n : ℝ) + 1, by positivity⟩ : ℝ≥0)) :=
    (hg n).comp NNReal.continuous_coe.continuousOn fun t ht ↦
      ⟨t.coe_nonneg, le_of_lt (by exact_mod_cast ht)⟩
  exact hcontOn.continuousAt hmem

private lemma holderOnWith_real_toNNReal {γ C : ℝ≥0} {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : HolderOnWith C γ f (Icc 0 T)) :
    HolderOnWith C γ (fun s : ℝ ↦ f s.toNNReal) (Icc (0 : ℝ) (T : ℝ)) := by
  intro x hx y hy
  have hx' : x.toNNReal ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
  have hy' : y.toNNReal ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hy.2⟩
  have hed : edist x.toNNReal y.toNNReal = edist x y := by
    rw [edist_dist, edist_dist, NNReal.dist_eq, Real.dist_eq,
      Real.coe_toNNReal x hx.1, Real.coe_toNNReal y hy.1]
  simpa only [hed] using hf x.toNNReal hx' y.toNNReal hy'

private lemma ae_holderOn_fbm_toNNReal {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {W : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hW : IsFractionalBrownianMotion H W P) :
    ∃ γ : ℝ, 0 < γ ∧ 2 * H - 1 < γ ∧
      ∀ᵐ ω ∂P, W 0 ω = 0 ∧ ∀ n : ℕ, ∃ C : ℝ≥0,
        HolderOnWith C γ.toNNReal (fun s : ℝ ↦ W s.toNNReal ω) (Icc (0 : ℝ) ((n : ℝ) + 1)) := by
  let γ : ℝ := (max 0 (2 * H - 1) + H) / 2
  have hγ0 : 0 < γ := by have := le_max_left (0 : ℝ) (2 * H - 1); dsimp only [γ]; linarith
  have hγ2H : 2 * H - 1 < γ := by have := le_max_right (0 : ℝ) (2 * H - 1); dsimp only [γ]; linarith
  have hγH : γ < H := by
    have : max 0 (2 * H - 1) < H := max_lt hH0 (by linarith); dsimp only [γ]; linarith
  refine ⟨γ, hγ0, hγ2H, ?_⟩
  have hγ_coe : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ0.le
  filter_upwards [hW.ae_eval_zero_and_memHolderOn_Icc hH0] with ω ⟨h0, hhold⟩
  refine ⟨h0, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hhold γ.toNNReal (by rwa [hγ_coe]) (by rwa [hγ_coe]) ((n : ℝ≥0) + 1)
  exact ⟨C, by simpa using holderOnWith_real_toNNReal hC⟩

/-- Almost sure sample-path continuity of the fundamental martingale `fbmFundamentalMartingale` on
`ℝ≥0` for any fractional Brownian motion with Hurst parameter `H ∈ (0, 1)`. -/
theorem ae_continuous_fbmFundamentalMartingale {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {W : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hW : IsFractionalBrownianMotion H W P) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ fbmFundamentalMartingale H W t ω) := by
  obtain ⟨γ, hγ0, hγ2H, hae⟩ := ae_holderOn_fbm_toNNReal hH0 hH1 hW
  filter_upwards [hae] with ω ⟨h0, hhold⟩
  refine continuous_nnreal_of_forall_continuousOn_Icc fun n ↦ ?_
  obtain ⟨C, hC⟩ := hhold n
  obtain ⟨_, _, _, hcont⟩ :=
    fbmPathM_abs_le_and_continuousOn hH0 hH1 (by positivity) (by simpa using h0) hγ0 hγ2H hC
  exact hcont

/-- Almost sure sample-path continuity of the underlying Brownian motion `fbmUnderlyingBrownian` on
`ℝ≥0` for any fractional Brownian motion with Hurst parameter `H ∈ (0, 1)`. -/
theorem ae_continuous_fbmUnderlyingBrownian {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {W : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hW : IsFractionalBrownianMotion H W P) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ fbmUnderlyingBrownian H W t ω) := by
  obtain ⟨γ, hγ0, hγ2H, hae⟩ := ae_holderOn_fbm_toNNReal hH0 hH1 hW
  filter_upwards [hae] with ω ⟨h0, hhold⟩
  refine continuous_nnreal_of_forall_continuousOn_Icc fun n ↦ ?_
  obtain ⟨C, hC⟩ := hhold n
  obtain ⟨_, _, _, hcont⟩ :=
    fbmPathB_abs_le_and_continuousOn hH0 hH1 (by positivity) (by simpa using h0) hγ0 hγ2H hC
  exact hcont

/-! ### Joint measurability, weighted `L²(P)` integral bounds, Fubini, and Riemann sums -/

section L2IntegralEngine

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma tendsto_dyadic_floor (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((Nat.floor (max s 0 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n).toNNReal)
      atTop (𝓝 s.toNNReal) := by
  have hreal : Tendsto (fun n : ℕ ↦ (Nat.floor (max s 0 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (max s 0)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ max s 0 - (1 / 2 : ℝ) ^ n) (h := fun _ ↦ max s 0) ?_
      tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · simpa using (tendsto_const_nhds (x := max s 0)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    · have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : max s 0 * (2 : ℝ) ^ n - 1 ≤ (Nat.floor (max s 0 * (2 : ℝ) ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (max s 0 * (2 : ℝ) ^ n)]
      have h2 : (max s 0 * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = max s 0 - (1 / 2 : ℝ) ^ n := by
        rw [one_div_pow]; field_simp [hp.ne']
      exact h2.symm.le.trans ((div_le_div_iff_of_pos_right hp).mpr h1)
    · exact (div_le_iff₀ (by positivity)).mpr
        (Nat.floor_le (mul_nonneg (le_max_right s 0) (by positivity)))
  have hmax : (max s 0).toNNReal = s.toNNReal := by ext; simp [Real.coe_toNNReal']
  rw [← hmax]
  exact (continuous_real_toNNReal.tendsto (max s 0)).comp hreal

/-- Joint `AEMeasurable` of `(s, ω) ↦ X s.toNNReal ω` on `(volume.restrict S).prod P` whenever `X`
is coordinatewise `AEMeasurable` and almost surely sample-path continuous. -/
theorem aemeasurable_toNNReal_of_ae_continuous {S : Set ℝ}
    {X : ℝ≥0 → Ω → ℝ} (hX_meas : ∀ t, AEMeasurable (X t) P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    AEMeasurable (Function.uncurry fun s : ℝ ↦ fun ω ↦ X s.toNNReal ω)
      ((volume.restrict S).prod P) := by
  have hY_ex : ∀ n k : ℕ, ∃ g : Ω → ℝ, Measurable g ∧
      ∀ᵐ ω ∂P, g ω = X (((k : ℝ) / (2 : ℝ) ^ n).toNNReal) ω := fun n k ↦
    ⟨(hX_meas _).mk _, (hX_meas _).measurable_mk, (hX_meas _).ae_eq_mk.symm⟩
  choose Y hY_meas hY_ae using hY_ex
  have hf_meas : ∀ n : ℕ,
      Measurable (fun p : ℝ × Ω ↦ Y n (Nat.floor (max p.1 0 * (2 : ℝ) ^ n)) p.2) := fun n ↦ by
    have h1 : Measurable (fun r : ℕ × Ω ↦ Y n r.1 r.2) :=
      measurable_from_prod_countable_right fun k ↦ hY_meas n k
    have h2 : Measurable (fun p : ℝ × Ω ↦ (Nat.floor (max p.1 0 * (2 : ℝ) ^ n), p.2)) :=
      (Nat.measurable_floor.comp
        ((measurable_fst.max measurable_const).mul measurable_const)).prodMk measurable_snd
    exact h1.comp h2
  have h_ae : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      ∀ n k : ℕ, Y n k ω = X (((k : ℝ) / (2 : ℝ) ^ n).toNNReal) ω := by
    filter_upwards [hX_cont, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hY_ae n k]
      with ω h1 h2 using ⟨h1, h2⟩
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hf_meas n).aemeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h_ae] with p ⟨hcont, heq⟩
  rw [show (fun n ↦ Y n (Nat.floor (max p.1 0 * (2 : ℝ) ^ n)) p.2) =
      fun n ↦ X (((Nat.floor (max p.1 0 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n).toNNReal) p.2 from
      funext fun n ↦ heq n _]
  exact (hcont.tendsto p.1.toNNReal).comp (tendsto_dyadic_floor p.1)

private lemma aemeasurable_slice_of_prod [IsProbabilityMeasure P] {S : Set ℝ}
    {Z : ℝ → Ω → ℝ} (hZ_meas : AEMeasurable (Function.uncurry Z) ((volume.restrict S).prod P)) :
    ∀ᵐ ω ∂P, AEMeasurable (fun s ↦ Z s ω) (volume.restrict S) := by
  obtain ⟨g, hg_meas, hg_ae⟩ : ∃ g, Measurable g ∧
      Function.uncurry Z =ᵐ[(volume.restrict S).prod P] g :=
    ⟨hZ_meas.mk _, hZ_meas.measurable_mk, hZ_meas.ae_eq_mk⟩
  have hswap := (Measure.measurePreserving_swap (μ := P) (ν := volume.restrict S))
    |>.quasiMeasurePreserving.ae hg_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
  exact ⟨fun s ↦ g (s, ω), hg_meas.comp (measurable_id.prodMk measurable_const), hω⟩

private lemma aestronglyMeasurable_setIntegral_of_prod [IsProbabilityMeasure P] {S : Set ℝ}
    {F : ℝ → Ω → ℝ} (hF_meas : AEMeasurable (Function.uncurry F) ((volume.restrict S).prod P)) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in S, F s ω) P :=
  (hF_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := P)
      (ν := volume.restrict S)).quasiMeasurePreserving).integral_prod_right'

private lemma eLpNorm_two_eq_lintegral {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) ^ (2⁻¹ : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]

private lemma abs_integral_mul_le_of_L2 {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    (hXa : ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal a ^ (2 : ℝ))
    (hYb : ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal b ^ (2 : ℝ)) :
    |∫ ω, X ω * Y ω ∂P| ≤ a * b := by
  have hle : ‖∫ ω, X ω * Y ω ∂P‖ₑ ≤ ENNReal.ofReal (a * b) := by
    calc ‖∫ ω, X ω * Y ω ∂P‖ₑ
        ≤ ∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun _ ↦ eNorm_mul _ _)
      _ ≤ (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hXm.eNorm hYm.eNorm
      _ = ENNReal.ofReal (a * b) := by
          rw [hXa, hYb, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num [ENNReal.ofReal_mul ha]
  rw [Real.eNorm_eq_ofReal_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hb)).mp hle

/-- Joint product integrability on `(volume.restrict S).prod P` of `(s, ω) ↦ φ s * Z s ω * U ω`
under a slicewise `L²(P)` bound `ψ` on `Z` with `‖φ‖ * ψ ∈ L¹(S)` and `U ∈ L²(P)`. -/
theorem integrable_prod_mul_of_L2_bound [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : MeasurableSet S) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {Z : ℝ → Ω → ℝ} (hZ_meas : AEMeasurable (Function.uncurry Z) ((volume.restrict S).prod P))
    {ψ : ℝ → ℝ} (hZ_L2 : ∀ s ∈ S, ∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (ψ s) ^ (2 : ℝ))
    (hI_lt : ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) < ⊤)
    {U : Ω → ℝ} (hU : MemLp U 2 P) :
    Integrable (fun p : ℝ × Ω ↦ φ p.1 * Z p.1 p.2 * U p.2) ((volume.restrict S).prod P) := by
  have hF_asm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ φ p.1 * Z p.1 p.2 * U p.2)
      ((volume.restrict S).prod P) :=
    (((hφ.comp measurable_fst).aemeasurable.mul hZ_meas).aestronglyMeasurable).mul
      (hU.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  obtain ⟨g, hg_meas, hg_ae⟩ : ∃ g, Measurable g ∧
      Function.uncurry Z =ᵐ[(volume.restrict S).prod P] g :=
    ⟨hZ_meas.mk _, hZ_meas.measurable_mk, hZ_meas.ae_eq_mk⟩
  have hZ_s_ae : ∀ᵐ s ∂(volume.restrict S), AEMeasurable (Z s) P := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg_ae] with s hs
    exact ⟨fun ω ↦ g (s, ω), hg_meas.comp (measurable_const.prodMk measurable_id), hs⟩
  refine ⟨hF_asm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_asm.eNorm]
  have hbound : ∫⁻ s in S, (∫⁻ ω, ‖φ s * Z s ω * U ω‖ₑ ∂P) ≤
      (∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s)) * eLpNorm U 2 P := by
    rw [← lintegral_mul_const' _ _ hU.eLpNorm_lt_top.ne]
    refine lintegral_mono_ae ?_
    filter_upwards [hZ_s_ae, ae_restrict_mem hS] with s hZs hs
    calc ∫⁻ ω, ‖φ s * Z s ω * U ω‖ₑ ∂P
        = ‖φ s‖ₑ * ∫⁻ ω, ‖Z s ω‖ₑ * ‖U ω‖ₑ ∂P := by
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]
          exact lintegral_congr fun ω ↦ by rw [eNorm_mul, eNorm_mul, mul_assoc]
      _ ≤ ‖φ s‖ₑ * ((∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) := by
          gcongr; exact ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
            hZs.eNorm hU.aestronglyMeasurable.eNorm
      _ ≤ ‖φ s‖ₑ * (ENNReal.ofReal (ψ s) * eLpNorm U 2 P) := by
          gcongr
          · exact (ENNReal.rpow_le_rpow (hZ_L2 s hs) (by positivity)).trans_eq
              (by rw [← ENNReal.rpow_mul]; norm_num)
          · rw [eLpNorm_two_eq_lintegral hU.aestronglyMeasurable, one_div]
      _ = ‖φ s‖ₑ * ENNReal.ofReal (ψ s) * eLpNorm U 2 P := (mul_assoc _ _ _).symm
  exact hbound.trans_lt (ENNReal.mul_lt_top hI_lt hU.eLpNorm_lt_top)

/-- Weighted Minkowski `L²(P)` bound for a Bochner integral over a measurable set `S ⊆ ℝ`. -/
theorem eLpNorm_two_setIntegral_le [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : MeasurableSet S) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {Z : ℝ → Ω → ℝ} (hZ_meas : AEMeasurable (Function.uncurry Z) ((volume.restrict S).prod P))
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_pos : ∀ s ∈ S, 0 < ψ s)
    (hZ_L2 : ∀ s ∈ S, ∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (ψ s) ^ (2 : ℝ)) :
    eLpNorm (fun ω ↦ ∫ s in S, φ s * Z s ω) 2 P ≤
      ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) := by
  set I : ℝ≥0∞ := ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s)
  by_cases hI_top : I = ⊤
  · rw [hI_top]; exact le_top
  set g : ℝ → ℝ≥0∞ := fun s ↦ ‖φ s‖ₑ / ENNReal.ofReal (ψ s)
  have hg_meas : Measurable g := hφ.eNorm.div (ENNReal.measurable_ofReal.comp hψ_meas)
  rw [eLpNorm_two_eq_lintegral (aestronglyMeasurable_setIntegral_of_prod
    ((hφ.comp measurable_fst).aemeasurable.mul hZ_meas))]
  have hmain : ∫⁻ ω, ‖∫ s in S, φ s * Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤ I ^ (2 : ℝ) := by
    have ha_meas : Measurable (fun s : ℝ ↦ (‖φ s‖ₑ * ENNReal.ofReal (ψ s)) ^ (2⁻¹ : ℝ)) :=
      (hφ.eNorm.mul (ENNReal.measurable_ofReal.comp hψ_meas)).pow_const _
    have hpt : ∀ᵐ ω ∂P,
        ‖∫ s in S, φ s * Z s ω‖ₑ ^ (2 : ℝ) ≤ I * ∫⁻ s in S, g s * ‖Z s ω‖ₑ ^ (2 : ℝ) := by
      filter_upwards [aemeasurable_slice_of_prod hZ_meas] with ω hZω
      have hle1 : ‖∫ s in S, φ s * Z s ω‖ₑ ≤
          ∫⁻ s in S, (‖φ s‖ₑ * ENNReal.ofReal (ψ s)) ^ (2⁻¹ : ℝ) *
            (g s ^ (2⁻¹ : ℝ) * ‖Z s ω‖ₑ) := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        refine (lintegral_congr fun s ↦ eNorm_mul _ _).trans
          (setLIntegral_congr_fun hS fun s hs ↦ ?_)
        have hψ0 : ENNReal.ofReal (ψ s) ≠ 0 := (ENNReal.ofReal_pos.mpr (hψ_pos s hs)).ne'
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        have hp : ‖φ s‖ₑ * ENNReal.ofReal (ψ s) * g s = ‖φ s‖ₑ ^ (2 : ℝ) := by
          dsimp [g]; rw [div_eq_mul_inv, mul_comm ‖φ s‖ₑ (ENNReal.ofReal (ψ s))⁻¹, ← mul_assoc,
            mul_assoc ‖φ s‖ₑ, ENNReal.mul_inv_cancel hψ0 ENNReal.ofReal_ne_top, mul_one,
            show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
        rw [hp, ← ENNReal.rpow_mul]; norm_num
      have hh := hle1.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
        Real.HolderConjugate.two_two ha_meas.aemeasurable
        ((hg_meas.pow_const (2⁻¹ : ℝ)).aemeasurable.mul hZω.eNorm))
      have ha_sq : ∫⁻ s in S, ((‖φ s‖ₑ * ENNReal.ofReal (ψ s)) ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = I :=
        lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul]; norm_num
      have hb_sq : ∫⁻ s in S, (g s ^ (2⁻¹ : ℝ) * ‖Z s ω‖ₑ) ^ (2 : ℝ) =
          ∫⁻ s in S, g s * ‖Z s ω‖ₑ ^ (2 : ℝ) :=
        lintegral_congr fun _ ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; norm_num
      rw [ha_sq, hb_sq, one_div] at hh
      exact (ENNReal.rpow_le_rpow hh (by positivity)).trans_eq (by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num)
    have hprod_meas : AEMeasurable (Function.uncurry fun ω s ↦ g s * ‖Z s ω‖ₑ ^ (2 : ℝ))
        (P.prod (volume.restrict S)) :=
      (hg_meas.comp measurable_snd).aemeasurable.mul
        ((hZ_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_swap
          (μ := P) (ν := volume.restrict S)).quasiMeasurePreserving).eNorm.pow_const _)
    calc ∫⁻ ω, ‖∫ s in S, φ s * Z s ω‖ₑ ^ (2 : ℝ) ∂P
        ≤ I * ∫⁻ ω, (∫⁻ s in S, g s * ‖Z s ω‖ₑ ^ (2 : ℝ)) ∂P :=
          (lintegral_mono_ae hpt).trans_eq (lintegral_const_mul' I _ hI_top)
      _ = I * ∫⁻ s in S, (∫⁻ ω, g s * ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P) := by
          rw [lintegral_lintegral_swap hprod_meas]
      _ ≤ I * I := by
          gcongr
          calc ∫⁻ s in S, (∫⁻ ω, g s * ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P)
              = ∫⁻ s in S, g s * ∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P := setLIntegral_congr_fun hS
                  fun s hs ↦ lintegral_const_mul' _ _ (ENNReal.div_ne_top eNorm_ne_top
                    (ENNReal.ofReal_pos.mpr (hψ_pos s hs)).ne')
            _ ≤ ∫⁻ s in S, g s * ENNReal.ofReal (ψ s) ^ (2 : ℝ) :=
                setLIntegral_mono_ae' hS (ae_of_all _ fun s hs ↦ by gcongr; exact hZ_L2 s hs)
            _ = I := setLIntegral_congr_fun hS fun s hs ↦ by
                dsimp [g]; rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq,
                  div_eq_mul_inv, mul_assoc, ← mul_assoc (ENNReal.ofReal (ψ s))⁻¹,
                  ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hψ_pos s hs)).ne'
                    ENNReal.ofReal_ne_top, one_mul]
      _ = I ^ (2 : ℝ) := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
  exact (ENNReal.rpow_le_rpow hmain (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul]; norm_num)

/-- `MemLp · 2 P` and Fubini swap against any `U ∈ L²(P)` for `ω ↦ ∫ s in S, φ s * Z s ω`. -/
theorem memLp_two_setIntegral_mul_eq [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : MeasurableSet S) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {Z : ℝ → Ω → ℝ} (hZ_meas : AEMeasurable (Function.uncurry Z) ((volume.restrict S).prod P))
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_pos : ∀ s ∈ S, 0 < ψ s)
    (hZ_L2 : ∀ s ∈ S, ∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (ψ s) ^ (2 : ℝ))
    (hI_lt : ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) < ⊤) :
    MemLp (fun ω ↦ ∫ s in S, φ s * Z s ω) 2 P ∧
      ∀ {U : Ω → ℝ}, MemLp U 2 P →
        ∫ ω, (∫ s in S, φ s * Z s ω) * U ω ∂P = ∫ s in S, φ s * ∫ ω, Z s ω * U ω ∂P := by
  refine ⟨(eLpNorm_two_setIntegral_le hS hφ hZ_meas hψ_meas hψ_pos hZ_L2).trans_lt hI_lt,
    fun {U} hU ↦ ?_⟩
  have hF_int : Integrable (Function.uncurry fun s ω ↦ φ s * Z s ω * U ω)
      ((volume.restrict S).prod P) := integrable_prod_mul_of_L2_bound hS hφ hZ_meas hZ_L2 hI_lt hU
  calc ∫ ω, (∫ s in S, φ s * Z s ω) * U ω ∂P
      = ∫ ω, (∫ s in S, φ s * Z s ω * U ω) ∂P := by
        congr 1; ext ω; exact (integral_mul_const (U ω) _).symm
    _ = ∫ s in S, (∫ ω, φ s * Z s ω * U ω ∂P) := (integral_integral_swap hF_int).symm
    _ = ∫ s in S, φ s * ∫ ω, Z s ω * U ω ∂P := setIntegral_congr_fun hS fun s _ ↦ by
        simp_rw [mul_assoc]; exact integral_const_mul (φ s) _

private lemma setIntegral_Ico_eq_sum_grid {a h : ℝ} (hh : 0 ≤ h) {g : ℝ → ℝ} :
    ∀ m : ℕ, IntegrableOn g (Ico a (a + (m : ℝ) * h)) →
      ∫ s in Ico a (a + (m : ℝ) * h), g s =
        ∑ k : Fin m, ∫ s in Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h), g s
  | 0, _ => by simp
  | m + 1, hg => by
    have hsplit : Ico a (a + ((m + 1 : ℕ) : ℝ) * h) =
        Ico a (a + (m : ℝ) * h) ∪ Ico (a + (m : ℝ) * h) (a + ((m : ℝ) + 1) * h) := by
      push_cast; exact (Ico_union_Ico_eq_Ico (by nlinarith) (by nlinarith)).symm
    have hdisj : Disjoint (Ico a (a + (m : ℝ) * h))
        (Ico (a + (m : ℝ) * h) (a + ((m : ℝ) + 1) * h)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have h1 := hg.mono_set (hsplit ▸ subset_union_left)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico h1
      (hg.mono_set (hsplit ▸ subset_union_right)),
      setIntegral_Ico_eq_sum_grid hh m h1, Fin.sum_univ_castSucc]
    simp

/-- `L²(P)` Riemann-sum approximation of `ω ↦ ∫ s in Ioo a b, φ s * Z s ω`. -/
theorem exists_riemannSum_eLpNorm_two_le [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b))
    {Z : ℝ → Ω → ℝ}
    (hZ_meas : AEMeasurable (Function.uncurry Z) ((volume.restrict (Ioo a b)).prod P))
    (hZ_asm : ∀ s ∈ Icc a b, AEStronglyMeasurable (Z s) P)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ Z s ω) (Icc a b))
    {M : ℝ} (hM_pos : 0 < M) (hZ_bdd : ∀ s ∈ Icc a b, eLpNorm (Z s) 2 P ≤ ENNReal.ofReal M)
    (hZ_uc : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      |s - u| ≤ δ → eLpNorm (Z s - Z u) 2 P ≤ ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (t : Fin m → ℝ) (c : Fin m → ℝ),
      (∀ k, t k ∈ Icc a b) ∧
      eLpNorm ((fun ω ↦ ∑ k : Fin m, c k * Z (t k) ω) -
        (fun ω ↦ ∫ s in Ioo a b, φ s * Z s ω)) 2 P ≤ ENNReal.ofReal ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  set K : ℝ := max K₀ 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) (ε / (2 * (b - a) * M))
    (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hZ_uc (ε / (2 * (b - a) * K)) (by positivity)
  set δ : ℝ := min (δ₁ / 2) δ₂
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) hδ₂_pos
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((b - a) / δ)
  set m : ℕ := m₀ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set h : ℝ := (b - a) / (m : ℝ)
  have hh_pos : 0 < h := div_pos hba hm_pos
  have hh_le_δ : h ≤ δ := by
    have hlt : b - a < (m : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp (hm₀.trans (by push_cast [m]; linarith))
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  let t : Fin m → ℝ := fun k ↦ a + (k : ℝ) * h
  let c : Fin m → ℝ := fun k ↦ h * φ (t k)
  let J : Fin m → Set ℝ := fun k ↦ Ico (t k) (a + ((k : ℝ) + 1) * h)
  have hmh : a + (m : ℝ) * h = b := by linarith [mul_div_cancel₀ (b - a) hm_pos.ne']
  have ht_mem : ∀ k : Fin m, t k ∈ Icc a b := fun k ↦ by
    have hk : (k : ℝ) ≤ (m : ℝ) := le_of_lt (Nat.cast_lt.mpr k.2)
    exact ⟨by dsimp [t]; nlinarith, by dsimp [t]; nlinarith⟩
  have hk_sub : ∀ k : Fin m, J k ⊆ Ico a b := fun k s hs ↦ by
    have hk1 : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
    exact ⟨le_trans (by dsimp [t]; nlinarith) hs.1, lt_of_lt_of_le hs.2 (by nlinarith)⟩
  refine ⟨m, t, c, ht_mem, ?_⟩
  have hφ_aem : AEMeasurable φ (volume.restrict (Ico a b)) :=
    (hφ_cont.aemeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ico_subset_Icc_self le_rfl)
  have hZ_Ico : AEMeasurable (Function.uncurry Z) ((volume.restrict (Ico a b)).prod P) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hae_sub : ((fun ω ↦ ∑ k : Fin m, c k * Z (t k) ω) -
      (fun ω ↦ ∫ s in Ioo a b, φ s * Z s ω)) =ᵐ[P]
      (∑ k : Fin m, fun ω ↦ ∫ s in J k, (φ (t k) * Z (t k) ω - φ s * Z s ω)) := by
    filter_upwards [hZ_cont] with ω hωc
    have hω : IntegrableOn (fun s ↦ φ s * Z s ω) (Ico a b) :=
      (hφ_cont.mul hωc).integrableOn_Icc.mono_set Ico_subset_Icc_self
    rw [Pi.sub_apply, Finset.sum_apply, Measure.restrict_congr_set Ioo_ae_eq_Ico, ← hmh,
      setIntegral_Ico_eq_sum_grid hh_pos.le m (hmh.symm ▸ hω), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : c k * Z (t k) ω = ∫ _ in J k, φ (t k) * Z (t k) ω := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (by dsimp [t]; linarith)]; dsimp [c, t]; ring
    rw [hconst, ← integral_sub (integrableOn_const (hs := measure_Ico_lt_top.ne))
      (hω.mono_set (hk_sub k))]
  rw [eLpNorm_congr_ae hae_sub]
  have hterm : ∀ k : Fin m,
      eLpNorm (fun ω ↦ ∫ s in J k, (φ (t k) * Z (t k) ω - φ s * Z s ω)) 2 P ≤
      ENNReal.ofReal h * ENNReal.ofReal (ε / (b - a)) := fun k ↦ by
    have hdiff_len : a + ((k : ℝ) + 1) * h - t k = h := by dsimp [t]; ring
    have hF_meas : AEMeasurable
        (Function.uncurry fun s ω ↦ φ (t k) * Z (t k) ω - φ s * Z s ω)
        ((volume.restrict (J k)).prod P) :=
      (aemeasurable_const.mul ((hZ_asm (t k) (ht_mem k)).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).sub
        (((hφ_aem.mono_measure (Measure.restrict_mono (hk_sub k) le_rfl)
          ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hZ_Ico.mono_measure
            (Measure.prod_mono (Measure.restrict_mono (hk_sub k) le_rfl) le_rfl)))
    have hbd_s : ∀ s ∈ J k, ∫⁻ ω, ‖φ (t k) * Z (t k) ω - φ s * Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (ε / (b - a)) ^ (2 : ℝ) := fun s hs ↦ by
      have hs_Icc : s ∈ Icc a b := Ico_subset_Icc_self (hk_sub k hs)
      have hdist : |t k - s| ≤ h :=
        abs_le.mpr ⟨by linarith [hs.1, hs.2, hdiff_len], by linarith [hs.1]⟩
      have hF_asm : AEStronglyMeasurable (fun ω ↦ φ (t k) * Z (t k) ω - φ s * Z s ω) P :=
        ((hZ_asm (t k) (ht_mem k)).const_mul _).sub ((hZ_asm s hs_Icc).const_mul _)
      have hle_norm : eLpNorm (fun ω ↦ φ (t k) * Z (t k) ω - φ s * Z s ω) 2 P ≤
          ENNReal.ofReal (ε / (b - a)) := by
        rw [show (fun ω ↦ φ (t k) * Z (t k) ω - φ s * Z s ω) =
            (φ (t k) - φ s) • Z (t k) + φ s • (Z (t k) - Z s) from
          funext fun ω ↦ by simp [Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring]
        have h1 : eLpNorm ((φ (t k) - φ s) • Z (t k)) 2 P ≤ ENNReal.ofReal (ε / (2 * (b - a))) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
          have hd1 : dist (t k) s < δ₁ := by
            rw [Real.dist_eq]
            exact lt_of_le_of_lt
              (hdist.trans (hh_le_δ.trans (min_le_left _ _))) (half_lt_self hδ₁_pos)
          calc ENNReal.ofReal |φ (t k) - φ s| * eLpNorm (Z (t k)) 2 P
              ≤ ENNReal.ofReal (ε / (2 * (b - a) * M)) * ENNReal.ofReal M := by
                gcongr; exacts [(hδ₁ (t k) (ht_mem k) s hs_Icc hd1).le, hZ_bdd (t k) (ht_mem k)]
            _ = ENNReal.ofReal (ε / (2 * (b - a))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hM_pos.ne']
        have h2 : eLpNorm (φ s • (Z (t k) - Z s)) 2 P ≤ ENNReal.ofReal (ε / (2 * (b - a))) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
          calc ENNReal.ofReal |φ s| * eLpNorm (Z (t k) - Z s) 2 P
              ≤ ENNReal.ofReal K * ENNReal.ofReal (ε / (2 * (b - a) * K)) := by
                gcongr
                · exact (hK₀ s hs_Icc).trans (le_max_left _ _)
                · exact hδ₂ (t k) (ht_mem k) s hs_Icc
                    (hdist.trans (hh_le_δ.trans (min_le_right _ _)))
            _ = ENNReal.ofReal (ε / (2 * (b - a))) := by
                rw [← ENNReal.ofReal_mul hK_pos.le]; congr 1; field_simp [hK_pos.ne']
        exact ((eLpNorm_add_le (by norm_num)).trans (add_le_add h1 h2)).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp [hba.ne']; ring)
      rw [eLpNorm_two_eq_lintegral hF_asm] at hle_norm
      exact (by rw [← ENNReal.rpow_mul]; norm_num : _ = _).symm.trans_le
        (ENNReal.rpow_le_rpow hle_norm (by positivity))
    have hbound := eLpNorm_two_setIntegral_le (P := P) measurableSet_Ico
      (φ := fun _ ↦ (1 : ℝ)) measurable_const hF_meas (ψ := fun _ ↦ ε / (b - a)) measurable_const
      (fun _ _ ↦ by positivity) hbd_s
    have hbound' : eLpNorm (fun ω ↦ ∫ s in J k, (φ (t k) * Z (t k) ω - φ s * Z s ω)) 2 P ≤
        ENNReal.ofReal (ε / (b - a)) * ENNReal.ofReal h := by
      simpa only [one_mul, eNorm_one, setLIntegral_const, Real.volume_Ico, hdiff_len] using hbound
    exact hbound'.trans_eq (mul_comm _ _)
  calc eLpNorm _ 2 P
      ≤ ∑ k : Fin m, ENNReal.ofReal h * ENNReal.ofReal (ε / (b - a)) :=
        (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
    _ = ENNReal.ofReal ((m : ℝ) * (h * (ε / (b - a)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_mul hh_pos.le, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    _ = ENNReal.ofReal ε := by congr 1; dsimp [h]; field_simp [hm_pos.ne', hba.ne']

end L2IntegralEngine

/-! ### Square-integrability, mean, and covariance of `fbmFundamentalMartingale` -/

section MartingaleCovariance

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrableOn_Ioo_rpow_of_gt_neg_one {α a : ℝ} (hα : -1 < α) (_ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 a) :=
  (intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b := a)).1.mono_set Ioo_subset_Ioc_self

private lemma setIntegral_Ioo_split {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) :
    ∫ s in Ioo a b, f s = (∫ s in Ioo a m, f s) + ∫ s in Ioo m b, f s := by
  have h1 : IntegrableOn f (Ioc a m) :=
    (hf.mono_set (Ioo_subset_Ioo_right hmb)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have h2 : IntegrableOn f (Ioc m b) :=
    (hf.mono_set (Ioo_subset_Ioo_left ham)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hdisj : Disjoint (Ioc a m) (Ioc m b) :=
    disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union hdisj measurableSet_Ioc h1 h2,
    Ioc_union_Ioc_eq_Ioc ham hmb]

private lemma tendsto_setIntegral_Ioo_of_tendsto {a b : ℕ → ℝ} {c d : ℝ} {f : ℝ → ℝ}
    (ha_ge : ∀ n, c ≤ a n) (hb_le : ∀ n, b n ≤ d)
    (ha_lim : Tendsto a atTop (𝓝 c)) (hb_lim : Tendsto b atTop (𝓝 d))
    (hf : IntegrableOn f (Ioo c d)) :
    Tendsto (fun n ↦ ∫ s in Ioo (a n) (b n), f s) atTop (𝓝 (∫ s in Ioo c d, f s)) := by
  have heq : ∀ n, ∫ s in Ioo (a n) (b n), f s =
      ∫ s in Ioo c d, Set.indicator (Ioo (a n) (b n)) f s := fun n ↦ by
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo (ha_ge n) (hb_le n))]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖f s‖)
    (fun n ↦ hf.1.indicator measurableSet_Ioo) hf.norm
    (fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hev : ∀ᶠ n in atTop, s ∈ Ioo (a n) (b n) := by
    filter_upwards [ha_lim.eventually (gt_mem_nhds hs.1),
      hb_lim.eventually (lt_mem_nhds hs.2)] with n h1 h2 using ⟨h1, h2⟩
  exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn f).symm)

/-- Continuity of `fbmPartialWeightDeriv H t` on any compact subinterval `[a, b] ⊂ (0, t)`. -/
theorem continuousOn_fbmPartialWeightDeriv {H t a b : ℝ} (ha : 0 < a) (hbt : b < t) :
    ContinuousOn (fbmPartialWeightDeriv H t) (Icc a b) := by
  change ContinuousOn (fun s ↦ fbmPartialWeightDeriv H t s) (Icc a b)
  simp only [fbmPartialWeightDeriv_def]
  have hp1 : ∀ p : ℝ, ContinuousOn (fun s : ℝ ↦ s ^ p) (Icc a b) := fun p ↦
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (ha.trans_le hs.1).ne'
  have hp2 : ∀ p : ℝ, ContinuousOn (fun s : ℝ ↦ (t - s) ^ p) (Icc a b) := fun p ↦
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_pos.mpr (hs.2.trans_lt hbt)).ne'
  exact continuousOn_const.mul (((hp1 _).mul (hp2 _)).sub ((hp1 _).mul (hp2 _)))

/-- Weighted integrability of `|fbmPartialWeightDeriv H t s| * s ^ H` on `Set.Ioo 0 (t / 2)` for
`H ∈ (0, 1)` and `t > 0`. -/
theorem integrableOn_fbmPartialWeightDeriv_mul_rpow_left {H t : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ |fbmPartialWeightDeriv H t s| * s ^ H) (Ioo 0 (t / 2)) := by
  have hc1_pos : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
  set C₁ : ℝ := max ((t / 2) ^ (1 / 2 - H)) (t ^ (1 / 2 - H))
  set C₂ : ℝ := max ((t / 2) ^ (-1 / 2 - H)) (t ^ (-1 / 2 - H))
  have hdom : IntegrableOn (fun s : ℝ ↦ fbmConstC1 H * |1 / 2 - H| *
      (C₁ * s ^ (-1 / 2 : ℝ) + C₂ * s ^ (1 / 2 : ℝ))) (Ioo 0 (t / 2)) :=
    (((integrableOn_Ioo_rpow_of_gt_neg_one (by norm_num) (half_pos ht).le).const_mul C₁).add
      ((integrableOn_Ioo_rpow_of_gt_neg_one (by norm_num)
        (half_pos ht).le).const_mul C₂)).const_mul _
  have hm : Measurable (fun s : ℝ ↦ |fbmPartialWeightDeriv H t s| * s ^ H) := by
    simp only [fbmPartialWeightDeriv_def]; fun_prop
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := hs.1
  have hts : t / 2 < t - s := by linarith [hs.2]
  have hts_pos : 0 < t - s := by linarith [half_pos ht]
  have h1 : (t - s) ^ (1 / 2 - H) ≤ C₁ := by
    rcases le_or_gt 0 (1 / 2 - H) with h | h
    · exact (Real.rpow_le_rpow hts_pos.le (by linarith) h).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (half_pos ht) hts.le h.le).trans (le_max_left _ _)
  have h2 : (t - s) ^ (-1 / 2 - H) ≤ C₂ :=
    (Real.rpow_le_rpow_of_nonpos (half_pos ht) hts.le (by linarith)).trans (le_max_left _ _)
  have hpow1 : s ^ (-1 / 2 - H) * s ^ H = s ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  have hpow2 : s ^ (1 / 2 - H) * s ^ H = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hs0.le _)),
    fbmPartialWeightDeriv_apply, abs_mul, abs_mul, abs_of_pos hc1_pos]
  have habs : |s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) -
      s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)| ≤
      s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) + s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H) :=
    (abs_sub _ _).trans_eq (by
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hts_pos _)),
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hts_pos _))])
  calc fbmConstC1 H * |1 / 2 - H| * |s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) -
          s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)| * s ^ H
      ≤ fbmConstC1 H * |1 / 2 - H| * (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) +
          s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)) * s ^ H := by gcongr
    _ = fbmConstC1 H * |1 / 2 - H| * ((t - s) ^ (1 / 2 - H) * (s ^ (-1 / 2 - H) * s ^ H) +
          (t - s) ^ (-1 / 2 - H) * (s ^ (1 / 2 - H) * s ^ H)) := by ring
    _ = fbmConstC1 H * |1 / 2 - H| * ((t - s) ^ (1 / 2 - H) * s ^ (-1 / 2 : ℝ) +
          (t - s) ^ (-1 / 2 - H) * s ^ (1 / 2 : ℝ)) := by rw [hpow1, hpow2]
    _ ≤ fbmConstC1 H * |1 / 2 - H| * (C₁ * s ^ (-1 / 2 : ℝ) + C₂ * s ^ (1 / 2 : ℝ)) := by gcongr

/-- Weighted integrability of `|fbmPartialWeightDeriv H t s| * (t - s) ^ H` on
`Set.Ioo (t / 2) t` for `H ∈ (0, 1)` and `t > 0`. -/
theorem integrableOn_fbmPartialWeightDeriv_mul_rpow_right {H t : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ |fbmPartialWeightDeriv H t s| * (t - s) ^ H) (Ioo (t / 2) t) := by
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo 0 (t / 2) = Ioo (t / 2) t := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (s := Ioo 0 (t / 2)) measurableSet_Ioo
  rw [hpre] at hmp
  have hcomp : IntegrableOn (fun s : ℝ ↦ |fbmPartialWeightDeriv H t (t - s)| * (t - s) ^ H)
      (Ioo (t / 2) t) :=
    hmp.integrable_comp_of_integrable (integrableOn_fbmPartialWeightDeriv_mul_rpow_left hH0 hH1 ht)
  refine hcomp.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [show fbmPartialWeightDeriv H t (t - s) = -fbmPartialWeightDeriv H t s by
    simp only [fbmPartialWeightDeriv_apply, _root_.sub_sub_cancel]; ring, abs_neg]

private lemma lintegral_enorm_mul_ofReal_lt_top {S : Set ℝ} (hS : MeasurableSet S)
    {φ ψ : ℝ → ℝ} (hψ : ∀ s ∈ S, 0 ≤ ψ s)
    (hint : IntegrableOn (fun s ↦ |φ s| * ψ s) S) :
    ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) < ⊤ := by
  rw [show ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) = ∫⁻ s in S, ‖|φ s| * ψ s‖ₑ from
    setLIntegral_congr_fun hS fun s hs ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs,
        abs_of_nonneg (hψ s hs), ENNReal.ofReal_mul (abs_nonneg _)]]
  exact hint.2

private lemma hasDerivAt_fbmWeightKernel {H t s : ℝ} (hs0 : 0 < s) (hst : s < t) :
    HasDerivAt (fbmWeightKernel H t) (fbmPartialWeightDeriv H t s) s := by
  have h1 := Real.hasDerivAt_rpow_const (p := 1 / 2 - H) (Or.inl hs0.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (1 / 2 - H))
      (-((1 / 2 - H) * (t - s) ^ (1 / 2 - H - 1))) s :=
    ((Real.hasDerivAt_rpow_const (p := 1 / 2 - H) (Or.inl (sub_pos.mpr hst).ne')).comp s
      ((hasDerivAt_id s).const_sub t)).congr_deriv (by ring)
  have hev : fbmWeightKernel H t =ᶠ[𝓝 s]
      fun x : ℝ ↦ fbmConstC1 H * x ^ (1 / 2 - H) * (t - x) ^ (1 / 2 - H) := by
    filter_upwards [Ioo_mem_nhds hs0 hst] with x hx
    exact fbmWeightKernel_apply_of_mem_Ioo hx
  refine (((h1.const_mul (fbmConstC1 H)).mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [fbmPartialWeightDeriv_apply, show (1 / 2 : ℝ) - H - 1 = -1 / 2 - H by ring]; ring

private lemma continuous_fbmCov_left {H : ℝ} (hH0 : 0 < H) (v : ℝ≥0) :
    Continuous (fun s : ℝ ↦ fbmCov H s.toNNReal v) := by
  have h2H : (0 : ℝ) ≤ 2 * H := by positivity
  simp only [fbmCov_apply]
  have h1 : Continuous (fun s : ℝ ↦ (s.toNNReal : ℝ)) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  exact continuous_const.mul
    (((h1.rpow_const fun _ ↦ Or.inr h2H).add continuous_const).sub
      (((continuous_const.sub h1).abs).rpow_const fun _ ↦ Or.inr h2H))

private lemma fbmPathM_fbmCov_eq {H t v : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hv0 : 0 ≤ v) (hvt : v ≤ t)
    (hR_le : ∀ s ∈ Icc 0 t, |fbmCov H s.toNNReal v.toNNReal| ≤ s ^ H * v ^ H)
    (hR_sub : ∀ s ∈ Icc 0 t,
      |fbmCov H s.toNNReal v.toNNReal - fbmCov H t.toNNReal v.toNNReal| ≤ (t - s) ^ H * v ^ H) :
    fbmPathM H (fun s ↦ fbmCov H s.toNNReal v.toNNReal) t = v := by
  rcases eq_or_lt_of_le (hv0.trans hvt) with rfl | ht_pos
  · rw [le_antisymm hvt hv0, fbmPathM_of_le le_rfl]
  let R : ℝ → ℝ := fun s ↦ fbmCov H s.toNNReal v.toNNReal
  have hR_cont : Continuous R := continuous_fbmCov_left hH0 v.toNNReal
  have hm_deriv : Measurable (fbmPartialWeightDeriv H t) := by
    change Measurable fun s ↦ fbmPartialWeightDeriv H t s
    simp only [fbmPartialWeightDeriv_def]; fun_prop
  have hR_int_l : IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * R s) (Ioo 0 (t / 2)) :=
    ((integrableOn_fbmPartialWeightDeriv_mul_rpow_left hH0 hH1 ht_pos).mul_const (v ^ H)).mono'
      (hm_deriv.mul hR_cont.measurable).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hR_le s ⟨hs.1.le, by linarith [hs.2]⟩) (abs_nonneg _))
  have hR_int_r :
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * (R s - R t)) (Ioo (t / 2) t) :=
    ((integrableOn_fbmPartialWeightDeriv_mul_rpow_right hH0 hH1 ht_pos).mul_const (v ^ H)).mono'
      (hm_deriv.mul (hR_cont.measurable.sub measurable_const)).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hR_sub s ⟨by linarith [hs.1], hs.2.le⟩) (abs_nonneg _))
  have hwd_int : IntegrableOn (fun s ↦ fbmWeightKernel H t s * fbmCovDerivLeft H s v) (Ioo 0 t) :=
    integrableOn_fbmWeightKernel_mul_fbmCovDerivLeft hH0 hH1 t v
  have hint_sub : ∀ {a b c : ℝ}, 0 < a → b < t →
      IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * (R s - c) +
        fbmWeightKernel H t s * fbmCovDerivLeft H s v) (Ioo a b) := fun ha hbt ↦
    (((continuousOn_fbmPartialWeightDeriv ha hbt).mul
      (hR_cont.continuousOn.sub continuousOn_const)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).add (hwd_int.mono_set (Ioo_subset_Ioo ha.le hbt.le))
  have hftc_no_v : ∀ {a b c : ℝ}, 0 < a → a ≤ b → b < t → v ∉ Ioo a b →
      ∫ s in Ioo a b, (fbmPartialWeightDeriv H t s * (R s - c) +
          fbmWeightKernel H t s * fbmCovDerivLeft H s v) =
        fbmWeightKernel H t b * (R b - c) - fbmWeightKernel H t a * (R a - c) := by
    intro a b c ha hab hbt hv_not
    have hw_base : ContinuousOn (fun s : ℝ ↦ fbmConstC1 H * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H))
        (Icc a b) := by
      refine (continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ ?_)).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ ?_)
      · exact Or.inl (ha.trans_le hs.1).ne'
      · exact Or.inl (sub_pos.mpr (hs.2.trans_lt hbt)).ne'
    have hw_cont : ContinuousOn (fbmWeightKernel H t) (Icc a b) :=
      hw_base.congr fun s hs ↦
        fbmWeightKernel_apply_of_mem_Ioo ⟨ha.trans_le hs.1, hs.2.trans_lt hbt⟩
    have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (fun x ↦ fbmWeightKernel H t x * (R x - c))
        (fbmPartialWeightDeriv H t s * (R s - c) +
          fbmWeightKernel H t s * fbmCovDerivLeft H s v) s := fun s hs ↦
      (hasDerivAt_fbmWeightKernel (ha.trans hs.1) (hs.2.trans hbt)).mul (by
        rcases lt_or_gt_of_ne (show s ≠ v from fun h ↦ hv_not (h ▸ hs)) with hsv | hvs
        · exact (hasDerivAt_fbmCov_of_lt H (ha.trans hs.1) hsv).sub_const c
        · exact (hasDerivAt_fbmCov_of_gt H hv0 hvs).sub_const c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hw_cont.mul (hR_cont.continuousOn.sub continuousOn_const)) hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hint_sub ha hbt))
    rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc
  have hftc : ∀ {a b c : ℝ}, 0 < a → a ≤ b → b < t →
      ∫ s in Ioo a b, (fbmPartialWeightDeriv H t s * (R s - c) +
          fbmWeightKernel H t s * fbmCovDerivLeft H s v) =
        fbmWeightKernel H t b * (R b - c) - fbmWeightKernel H t a * (R a - c) := by
    intro a b c ha hab hbt
    by_cases hv_mem : v ∈ Ioo a b
    · rw [setIntegral_Ioo_split hv_mem.1.le hv_mem.2.le (hint_sub ha hbt),
        hftc_no_v ha hv_mem.1.le (hv_mem.2.trans hbt) (fun h ↦ lt_irrefl _ h.2),
        hftc_no_v (ha.trans hv_mem.1) hv_mem.2.le hbt (fun h ↦ lt_irrefl _ h.1)]; ring
    · exact hftc_no_v ha hab hbt hv_mem
  have hc1_pos : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
  set C₁ : ℝ := max ((t / 2) ^ (1 / 2 - H)) (t ^ (1 / 2 - H))
  let ε : ℕ → ℝ := fun n ↦ t / (2 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n, ε n < t / 2 := fun n ↦ by
    dsimp [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have hε_half : Tendsto (fun n ↦ (ε n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hε_tend
  have hbd_end : ∀ {n : ℕ} {x y : ℝ}, (x = ε n ∨ x = t - ε n) → |y| ≤ (ε n) ^ H * v ^ H →
      ‖fbmWeightKernel H t x * y‖ ≤ fbmConstC1 H * C₁ * v ^ H * (ε n) ^ (1 / 2 : ℝ) := by
    intro n x y hx hy
    have hpow : (ε n) ^ (1 / 2 - H) * (ε n) ^ H = (ε n) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (hε_pos n)]; congr 1; ring
    have hbig : 0 < t - ε n := by linarith [hε_lt n, half_pos ht_pos]
    have hbig_bd : (t - ε n) ^ (1 / 2 - H) ≤ C₁ := by
      rcases le_or_gt 0 (1 / 2 - H) with h | h
      · exact (Real.rpow_le_rpow hbig.le (by linarith [hε_pos n]) h).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (half_pos ht_pos) (by linarith [hε_lt n]) h.le).trans
          (le_max_left _ _)
    have hw_eq : |fbmWeightKernel H t x| =
        fbmConstC1 H * (t - ε n) ^ (1 / 2 - H) * (ε n) ^ (1 / 2 - H) := by
      rcases hx with rfl | rfl
      · rw [fbmWeightKernel_apply_of_mem_Ioo ⟨hε_pos n, (hε_lt n).trans (half_lt_self ht_pos)⟩,
          abs_of_pos (by positivity)]; ring
      · rw [fbmWeightKernel_apply_of_mem_Ioo ⟨hbig, by linarith [hε_pos n]⟩,
          _root_.sub_sub_cancel, abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs, abs_mul, hw_eq]
    calc fbmConstC1 H * (t - ε n) ^ (1 / 2 - H) * (ε n) ^ (1 / 2 - H) * |y|
        ≤ fbmConstC1 H * (t - ε n) ^ (1 / 2 - H) * (ε n) ^ (1 / 2 - H) * ((ε n) ^ H * v ^ H) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = fbmConstC1 H * (t - ε n) ^ (1 / 2 - H) * v ^ H *
            ((ε n) ^ (1 / 2 - H) * (ε n) ^ H) := by ring
      _ = fbmConstC1 H * (t - ε n) ^ (1 / 2 - H) * v ^ H * (ε n) ^ (1 / 2 : ℝ) := by rw [hpow]
      _ ≤ fbmConstC1 H * C₁ * v ^ H * (ε n) ^ (1 / 2 : ℝ) := by gcongr
  have hwd_l := hwd_int.mono_set (Ioo_subset_Ioo_right (half_lt_self ht_pos).le)
  have hwd_r := hwd_int.mono_set (Ioo_subset_Ioo_left (half_pos ht_pos).le)
  have hleft : ∫ s in Ioo 0 (t / 2), (fbmPartialWeightDeriv H t s * R s +
      fbmWeightKernel H t s * fbmCovDerivLeft H s v) = fbmWeightKernel H t (t / 2) * R (t / 2) := by
    have h0 : Tendsto (fun n ↦ fbmWeightKernel H t (ε n) * R (ε n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ hbd_end (Or.inl rfl)
        (hR_le (ε n) ⟨(hε_pos n).le, (hε_lt n).le.trans (half_lt_self ht_pos).le⟩))
        (by simpa using hε_half.const_mul (fbmConstC1 H * C₁ * v ^ H))
    have hlim : Tendsto (fun n ↦ fbmWeightKernel H t (t / 2) * R (t / 2) -
        fbmWeightKernel H t (ε n) * R (ε n)) atTop
        (𝓝 (fbmWeightKernel H t (t / 2) * R (t / 2))) := by
      simpa using (tendsto_const_nhds (x := fbmWeightKernel H t (t / 2) * R (t / 2))).sub h0
    refine tendsto_nhds_unique (tendsto_setIntegral_Ioo_of_tendsto (a := ε) (b := fun _ ↦ t / 2)
      (fun n ↦ (hε_pos n).le) (fun _ ↦ le_rfl) hε_tend tendsto_const_nhds (hR_int_l.add hwd_l))
      (hlim.congr fun n ↦ by
        simpa only [sub_zero] using
          (hftc (c := 0) (hε_pos n) (hε_lt n).le (half_lt_self ht_pos)).symm)
  have hright : ∫ s in Ioo (t / 2) t, (fbmPartialWeightDeriv H t s * (R s - R t) +
      fbmWeightKernel H t s * fbmCovDerivLeft H s v) =
      -(fbmWeightKernel H t (t / 2) * (R (t / 2) - R t)) := by
    have h0 : Tendsto (fun n ↦ fbmWeightKernel H t (t - ε n) * (R (t - ε n) - R t)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ hbd_end (Or.inr rfl) (by
        simpa [_root_.sub_sub_cancel] using hR_sub (t - ε n)
          ⟨by linarith [hε_lt n, half_pos ht_pos], by linarith [hε_pos n]⟩))
        (by simpa using hε_half.const_mul (fbmConstC1 H * C₁ * v ^ H))
    have hlim : Tendsto (fun n ↦ fbmWeightKernel H t (t - ε n) * (R (t - ε n) - R t) -
        fbmWeightKernel H t (t / 2) * (R (t / 2) - R t)) atTop
        (𝓝 (-(fbmWeightKernel H t (t / 2) * (R (t / 2) - R t)))) := by
      simpa using h0.sub tendsto_const_nhds
    refine tendsto_nhds_unique (tendsto_setIntegral_Ioo_of_tendsto (a := fun _ ↦ t / 2)
      (b := fun n ↦ t - ε n) (fun _ ↦ le_rfl) (fun n ↦ by linarith [hε_pos n]) tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := t)).sub hε_tend) (hR_int_r.add hwd_r))
      (hlim.congr fun n ↦
        (hftc (c := R t) (half_pos ht_pos) (by linarith [hε_lt n]) (by linarith [hε_pos n])).symm)
  rw [integral_add hR_int_l hwd_l] at hleft
  rw [integral_add hR_int_r hwd_r] at hright
  have hwd_sum := setIntegral_Ioo_split (half_pos ht_pos).le (half_lt_self ht_pos).le hwd_int
  have hval := integral_fbmWeightKernel_mul_fbmCovDerivLeft hH0 hH1 hv0 hvt
  rw [fbmPathM_apply_of_pos ht_pos]; dsimp only [R] at hleft hright; linarith

private lemma covariance_eq_integral_mul_of_mean_zero [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    cov[X, Y; P] = ∫ ω, X ω * Y ω ∂P := by
  rw [ProbabilityTheory.covariance_eq_sub hX hY, hX0, hY0]; simp [Pi.mul_apply]

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, (X ω) ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma lintegral_enorm_sq_fbm {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hW : IsFractionalBrownianMotion H W P) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ ω, ‖W s.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (s ^ H) ^ (2 : ℝ) := by
  have hint_sq : ∫ ω, (W s.toNNReal ω) ^ 2 ∂P = s ^ (2 * H) := by
    have h := hW.integral_sub_sq hH0.ne' 0 s.toNNReal
    have hcongr : (fun ω ↦ (W s.toNNReal ω - W 0 ω) ^ 2) =ᵐ[P] fun ω ↦ (W s.toNNReal ω) ^ 2 :=
      (hW.eval_zero_ae_eq_zero hH0).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr] at h
    simpa [Real.coe_toNNReal s hs, abs_of_nonneg hs] using h
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq
    (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
    hint_sq, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hs _), ← Real.rpow_natCast, ← Real.rpow_mul hs]
  congr 2; ring

private lemma lintegral_enorm_sq_fbm_sub {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hW : IsFractionalBrownianMotion H W P) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ ω, ‖W s.toNNReal ω - W t.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P =
      ENNReal.ofReal ((t - s) ^ H) ^ (2 : ℝ) := by
  have hint_sq : ∫ ω, (W s.toNNReal ω - W t.toNNReal ω) ^ 2 ∂P = (t - s) ^ (2 * H) := by
    have h := hW.integral_sub_sq hH0.ne' s.toNNReal t.toNNReal
    rw [show (fun ω ↦ (W t.toNNReal ω - W s.toNNReal ω) ^ 2) =
        fun ω ↦ (W s.toNNReal ω - W t.toNNReal ω) ^ 2 from funext fun ω ↦ by ring] at h
    simpa [Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst),
      abs_of_nonneg (sub_nonneg.mpr hst)] using h
  have hlin := lintegral_enorm_sq_eq_ofReal_integral_sq
    ((hW.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two.sub
      (hW.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two)
  simp only [Pi.sub_apply] at hlin
  rw [hlin, hint_sq, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg (sub_nonneg.mpr hst) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hst)]
  congr 2; ring

/-- Square-integrability `MemLp · 2 P` and `L²(P)` Fubini identity for
`fbmFundamentalMartingale H W t` against any `U ∈ L²(P)`. -/
theorem fbmFundamentalMartingale_memLp_and_fubini {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) (t : ℝ≥0) :
    MemLp (fbmFundamentalMartingale H W t) 2 P ∧
      ∀ {U : Ω → ℝ}, MemLp U 2 P →
        ∫ ω, fbmFundamentalMartingale H W t ω * U ω ∂P =
          fbmPathM H (fun s ↦ ∫ ω, W s.toNNReal ω * U ω ∂P) (t : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    exact ⟨by rw [show fbmFundamentalMartingale H W 0 = 0 by ext ω; simp]; exact MemLp.zero,
      fun _ ↦ by simp⟩
  have hW_mem : ∀ u : ℝ≥0, MemLp (W u) 2 P :=
    fun u ↦ (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hφ_meas : Measurable (fbmPartialWeightDeriv H (t : ℝ)) := by
    change Measurable fun s ↦ fbmPartialWeightDeriv H (t : ℝ) s
    simp only [fbmPartialWeightDeriv_def]; fun_prop
  have h1 := memLp_two_setIntegral_mul_eq (P := P) measurableSet_Ioo hφ_meas
    (aemeasurable_toNNReal_of_ae_continuous hW.aemeasurable hW.ae_continuous)
    (ψ := fun s : ℝ ↦ s ^ H) (by fun_prop) (fun s hs ↦ Real.rpow_pos_of_pos hs.1 H)
    (fun s hs ↦ (lintegral_enorm_sq_fbm hH0 hW s hs.1.le).le)
    (lintegral_enorm_mul_ofReal_lt_top measurableSet_Ioo (fun s hs ↦ Real.rpow_nonneg hs.1.le _)
      (integrableOn_fbmPartialWeightDeriv_mul_rpow_left hH0 hH1 ht_pos))
  have h2 := memLp_two_setIntegral_mul_eq (P := P) measurableSet_Ioo hφ_meas
    (Z := fun s ω ↦ W s.toNNReal ω - W t ω)
    ((aemeasurable_toNNReal_of_ae_continuous hW.aemeasurable hW.ae_continuous).sub
      ((hW.aemeasurable t).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    (ψ := fun s : ℝ ↦ ((t : ℝ) - s) ^ H) (by fun_prop)
    (fun s hs ↦ Real.rpow_pos_of_pos (sub_pos.mpr hs.2) H)
    (fun s hs ↦ by
      simpa only [Real.toNNReal_coe] using
        (lintegral_enorm_sq_fbm_sub hH0 hW s (t : ℝ)
          (by linarith [hs.1, half_pos ht_pos]) hs.2.le).le)
    (lintegral_enorm_mul_ofReal_lt_top measurableSet_Ioo
      (fun s hs ↦ Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (integrableOn_fbmPartialWeightDeriv_mul_rpow_right hH0 hH1 ht_pos))
  have hdecomp : fbmFundamentalMartingale H W t =
      (fun ω ↦ fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2) * W t ω) -
      (fun ω ↦ ∫ s in Ioo 0 ((t : ℝ) / 2), fbmPartialWeightDeriv H (t : ℝ) s * W s.toNNReal ω) -
      (fun ω ↦ ∫ s in Ioo ((t : ℝ) / 2) (t : ℝ),
        fbmPartialWeightDeriv H (t : ℝ) s * (W s.toNNReal ω - W t ω)) := by
    ext ω; simp only [Pi.sub_apply, fbmFundamentalMartingale_apply, fbmPathM_apply_of_pos ht_pos,
      Real.toNNReal_coe]
  refine ⟨by rw [hdecomp]; exact (((hW_mem t).const_mul _).sub h1.1).sub h2.1, fun {U} hU ↦ ?_⟩
  have hm0 : Integrable (fun ω ↦ fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2) * W t ω * U ω) P :=
    ((hW_mem t).const_mul (fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2))).integrable_mul hU
  have hm1 : Integrable (fun ω ↦ (∫ s in Ioo 0 ((t : ℝ) / 2),
      fbmPartialWeightDeriv H (t : ℝ) s * W s.toNNReal ω) * U ω) P := h1.1.integrable_mul hU
  have hm01 : Integrable (fun ω ↦ fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2) * W t ω * U ω -
      (∫ s in Ioo 0 ((t : ℝ) / 2), fbmPartialWeightDeriv H (t : ℝ) s * W s.toNNReal ω) * U ω) P :=
    hm0.sub hm1
  have hm2 : Integrable (fun ω ↦ (∫ s in Ioo ((t : ℝ) / 2) (t : ℝ),
      fbmPartialWeightDeriv H (t : ℝ) s * (W s.toNNReal ω - W t ω)) * U ω) P :=
    h2.1.integrable_mul hU
  rw [hdecomp]; simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub hm01 hm2, integral_sub hm0 hm1, h1.2 hU, h2.2 hU,
    fbmPathM_apply_of_pos ht_pos,
    show ∫ ω, fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2) * W t ω * U ω ∂P =
      fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2) * ∫ ω, W (t : ℝ).toNNReal ω * U ω ∂P by
      simp_rw [mul_assoc, Real.toNNReal_coe]; exact integral_const_mul _ _]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  congr 1; simp_rw [sub_mul]
  have ha : Integrable (fun ω ↦ W s.toNNReal ω * U ω) P := (hW_mem s.toNNReal).integrable_mul hU
  have hb : Integrable (fun ω ↦ W t ω * U ω) P := (hW_mem t).integrable_mul hU
  simpa only [Real.toNNReal_coe] using integral_sub ha hb

/-- **Second-order structure of the fundamental martingale**: for any fractional Brownian motion `W`
with Hurst parameter `H ∈ (0, 1)`, the fundamental martingale `M = fbmFundamentalMartingale H W`
satisfies:
1. `MemLp (M t) 2 P` for all `t : ℝ≥0`,
2. `∫ ω, M t ω ∂P = 0` for all `t : ℝ≥0`,
3. `cov[M t, W v; P] = v` for all `v ≤ t`, and
4. `cov[M s, M t; P] = (fbmConstC2 H) ^ 2 * (min s t) ^ (2 - 2 * H)` for all `s, t : ℝ≥0`. -/
theorem covariance_fbmFundamentalMartingale_self_and_fbm {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) :
    (∀ t : ℝ≥0, MemLp (fbmFundamentalMartingale H W t) 2 P) ∧
    (∀ t : ℝ≥0, ∫ ω, fbmFundamentalMartingale H W t ω ∂P = 0) ∧
    (∀ t v : ℝ≥0, v ≤ t → cov[fbmFundamentalMartingale H W t, W v; P] = (v : ℝ)) ∧
    (∀ s t : ℝ≥0, cov[fbmFundamentalMartingale H W s, fbmFundamentalMartingale H W t; P] =
      (fbmConstC2 H) ^ 2 * (min (s : ℝ) (t : ℝ)) ^ (2 - 2 * H)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hM_mem : ∀ t : ℝ≥0, MemLp (fbmFundamentalMartingale H W t) 2 P :=
    fun t ↦ (fbmFundamentalMartingale_memLp_and_fubini hH0 hH1 hW t).1
  have hM_mean : ∀ t : ℝ≥0, ∫ ω, fbmFundamentalMartingale H W t ω ∂P = 0 := fun t ↦ by
    have hfub := (fbmFundamentalMartingale_memLp_and_fubini hH0 hH1 hW t).2
      (U := fun _ ↦ (1 : ℝ)) (memLp_const 1)
    simp only [mul_one, hW.integral_eval] at hfub
    rw [hfub]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
    · rw [← ht0, fbmPathM_of_le le_rfl]
    · simp [fbmPathM_apply_of_pos ht_pos]
  have hW_mem : ∀ v : ℝ≥0, MemLp (W v) 2 P :=
    fun v ↦ (hW.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
  have hcov_MW : ∀ t v : ℝ≥0, v ≤ t → cov[fbmFundamentalMartingale H W t, W v; P] = (v : ℝ) := by
    intro t v hvt
    rw [covariance_eq_integral_mul_of_mean_zero (hM_mem t) (hW_mem v) (hM_mean t)
      (hW.integral_eval v), (fbmFundamentalMartingale_memLp_and_fubini hH0 hH1 hW t).2 (hW_mem v),
      show (fun s : ℝ ↦ ∫ ω, W s.toNNReal ω * W v ω ∂P) =
          fun s : ℝ ↦ fbmCov H s.toNNReal (v : ℝ).toNNReal from funext fun s ↦ by
        rw [Real.toNNReal_coe, ← covariance_eq_integral_mul_of_mean_zero (hW_mem _) (hW_mem _)
          (hW.integral_eval _) (hW.integral_eval _), hW.covariance_eval]]
    refine fbmPathM_fbmCov_eq hH0 hH1 v.coe_nonneg (by exact_mod_cast hvt) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)
    · rw [Real.toNNReal_coe, ← hW.covariance_eval, covariance_eq_integral_mul_of_mean_zero
        (hW_mem _) (hW_mem _) (hW.integral_eval _) (hW.integral_eval _)]
      exact abs_integral_mul_le_of_L2 (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg v.coe_nonneg _)
        (hW.aemeasurable _) (hW.aemeasurable _) (lintegral_enorm_sq_fbm hH0 hW s hs.1)
        (by simpa only [Real.toNNReal_coe] using lintegral_enorm_sq_fbm hH0 hW (v : ℝ) v.coe_nonneg)
    · have hm1 : Integrable (fun ω ↦ W s.toNNReal ω * W v ω) P :=
        (hW_mem _).integrable_mul (hW_mem v)
      have hm2 : Integrable (fun ω ↦ W t ω * W v ω) P := (hW_mem t).integrable_mul (hW_mem v)
      rw [Real.toNNReal_coe, Real.toNNReal_coe, ← hW.covariance_eval, ← hW.covariance_eval,
        covariance_eq_integral_mul_of_mean_zero (hW_mem _) (hW_mem _) (hW.integral_eval _)
          (hW.integral_eval _),
        covariance_eq_integral_mul_of_mean_zero (hW_mem _) (hW_mem _) (hW.integral_eval _)
          (hW.integral_eval _), ← integral_sub hm1 hm2]
      simp_rw [← sub_mul]
      exact abs_integral_mul_le_of_L2 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        (Real.rpow_nonneg v.coe_nonneg _) ((hW.aemeasurable _).sub (hW.aemeasurable _))
        (hW.aemeasurable _)
        (by
          simpa only [Real.toNNReal_coe] using
            lintegral_enorm_sq_fbm_sub hH0 hW s (t : ℝ) hs.1 hs.2)
        (by simpa only [Real.toNNReal_coe] using lintegral_enorm_sq_fbm hH0 hW (v : ℝ) v.coe_nonneg)
  have hcov_MM_le : ∀ {s t : ℝ≥0}, s ≤ t →
      cov[fbmFundamentalMartingale H W s, fbmFundamentalMartingale H W t; P] =
        (fbmConstC2 H) ^ 2 * (s : ℝ) ^ (2 - 2 * H) := by
    intro s t hst
    rw [covariance_eq_integral_mul_of_mean_zero (hM_mem s) (hM_mem t) (hM_mean s) (hM_mean t),
      (fbmFundamentalMartingale_memLp_and_fubini hH0 hH1 hW s).2 (hM_mem t)]
    have hcongr : fbmPathM H (fun u ↦ ∫ ω, W u.toNNReal ω * fbmFundamentalMartingale H W t ω ∂P)
        (s : ℝ) = fbmPathM H (fun u ↦ ∫ _ in Ioo 0 u, (1 : ℝ)) (s : ℝ) := by
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.coe_nonneg) with hs0 | hs_pos
      · rw [← hs0, fbmPathM_of_le le_rfl, fbmPathM_of_le le_rfl]
      · have hval_u : ∀ u ∈ Icc (0 : ℝ) (s : ℝ),
            (∫ ω, W u.toNNReal ω * fbmFundamentalMartingale H W t ω ∂P) =
              ∫ _ in Ioo 0 u, (1 : ℝ) := fun u hu ↦ by
          have h1 :
              ∫ ω, W u.toNNReal ω * fbmFundamentalMartingale H W t ω ∂P = (u.toNNReal : ℝ) := by
            rw [← covariance_eq_integral_mul_of_mean_zero (hW_mem _) (hM_mem t)
              (hW.integral_eval _) (hM_mean t), covariance_comm,
              hcov_MW t u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hst)]
          rw [h1, Real.coe_toNNReal u hu.1, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1]
        rw [fbmPathM_apply_of_pos hs_pos, fbmPathM_apply_of_pos hs_pos,
          hval_u (s : ℝ) ⟨hs_pos.le, le_rfl⟩]
        congr 1
        · congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [hval_u u ⟨hu.1.le, by linarith [hu.2]⟩]
        · exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [hval_u u ⟨by linarith [hu.1, half_pos hs_pos], hu.2.le⟩]
    rw [hcongr, fbmPathM_integral hH0 hH1 s.coe_nonneg aemeasurable_const.aestronglyMeasurable
      (M := 1) (fun _ _ ↦ by norm_num) (s : ℝ) ⟨s.coe_nonneg, le_rfl⟩]
    simp_rw [mul_one]
    exact integral_fbmWeightKernel_Ioo hH0 hH1 s.coe_nonneg
  refine ⟨hM_mem, hM_mean, hcov_MW, fun s t ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [min_eq_left (by exact_mod_cast hst), hcov_MM_le hst]
  · rw [min_eq_right (by exact_mod_cast hts), covariance_comm, hcov_MM_le hts]

end MartingaleCovariance

end ProbabilityTheory
