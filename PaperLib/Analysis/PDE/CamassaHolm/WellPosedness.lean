module

public import PaperLib.Analysis.PDE.CamassaHolm.Solution

import PaperLib.Analysis.PDE.CamassaHolm.BesselBridge
import PaperLib.Analysis.PDE.CamassaHolm.EnergyStability
import PaperLib.Analysis.Sobolev.BesselPotential.FourierEstimates
import PaperLib.Analysis.PDE.CamassaHolm.MollifiedFlow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Well-Posedness in Fractional Sobolev Spaces for Generalized Camassa–Holm

Proves the local existence and common-horizon uniqueness theorems of Hakkaev–Kirchev (2005,
Theorem 3.4) and Lai–Wu (2010, Theorem 2) for the generalized Camassa–Holm Cauchy problem in
`H^s(ℝ)` (`n ≥ 1`, `s > 3 / 2`) under standard Lean axioms, derives their combined local
well-posedness and continuous-datum corollaries, and records base-case and hypothesis-sharpness
results.

## Main declarations
* `CamassaHolm.one_half_lt_of_three_halves_lt`: Sobolev trace order bound `1 / 2 < s` from
  `3 / 2 < s`.
* `CamassaHolm.exists_isSolution_of_eq_zero`: zero-datum existence.
* `CamassaHolm.exists_mem_realSobolevFunctions_not_contDiff_one`: regularity-threshold sharpness
  for `s < 3 / 2` via the peakon profile `exp (-|x|)`.
* `CamassaHolm.exists_isSolution_same_initial_ne_at_min`: sharpness of restricting uniqueness to
  `[0, min T₁ T₂)`.
* `CamassaHolm.hakkaevKirchev_laiWu_localExistence`,
  `CamassaHolm.hakkaevKirchev_laiWu_uniqueness`: Hakkaev–Kirchev / Lai–Wu local existence and
  common-horizon uniqueness theorems in `H^s(ℝ)` for `s > 3 / 2`.
* `CamassaHolm.hakkaevKirchev_laiWu_localWellPosedness`,
  `CamassaHolm.exists_isSolution_of_realSobolevFunction`,
  `CamassaHolm.exists_isSolution_smoothExpTail`: Cauchy problem corollaries.

## References

* S. Hakkaev and K. Kirchev, *Commun. Partial Differential Equations* 30 (2005), 761–781,
  Theorem 3.4.
* S. Lai and Y. Wu, *J. Differential Equations* 248 (2010), 2038–2063, Theorem 2.
-/

public section
noncomputable section

open BesselPotentialSpace Filter FractionalSobolev MeasureTheory Metric PaperLib.Analysis.Sobolev
  PaperLib.CamassaHolm Set TauCeti TemperedDistribution
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped BesselPotentialSpace ContDiff ENNReal FourierTransform Real Topology ZeroAtInfty

namespace CamassaHolm

/-! ### 1. Base Case and Hypothesis-Sharpness -/

/-- Auxiliary order bound `1 / 2 < s` from `3 / 2 < s` for `toZeroAtInfty` Sobolev trace. -/
theorem one_half_lt_of_three_halves_lt {s : ℝ} (hs : 3 / 2 < s) : 1 / 2 < s := by
  linarith

/-- Zero-datum base case: when `u₀ = 0` in `RealFracSobolev ℝ s` (`n ≥ 1`, `s > 3 / 2`), the
Cauchy problem admits a global strong Sobolev solution matching `u₀` at `t = 0`. -/
theorem exists_isSolution_of_eq_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {u₀ : RealFracSobolev ℝ s} (hu₀ : u₀ = 0) :
    ∃ T : ℝ, ∃ u : ℝ → ℝ → ℝ, IsSolution n s T u ∧
      ∀ x : ℝ, u 0 x = toZeroAtInfty (finrank_real_lt_two_mul
        (one_half_lt_of_three_halves_lt hs)) u₀ x := by
  refine ⟨1, fun _ _ ↦ 0, isSolution_zero hn hs zero_lt_one, fun x ↦ ?_⟩
  simp [hu₀]

/-- Regularity-threshold sharpness at `s < 3 / 2`: for every `s < 3 / 2`, there exists a continuous
profile in `realSobolevFunctions ℝ s 2` that fails `C¹` regularity and hence cannot arise as an
initial slice of any strong Sobolev solution at regularity `r > 3 / 2`. -/
theorem exists_mem_realSobolevFunctions_not_contDiff_one {s : ℝ} (hs : s < 3 / 2) :
    ∃ p : ℝ → ℝ, Continuous p ∧ p ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 ∧
      ¬ ContDiff ℝ 1 p ∧ ∀ {n : ℕ} {r T : ℝ} {u : ℝ → ℝ → ℝ},
        IsSolution n r T u → ¬ ∀ x : ℝ, u 0 x = p x := by
  refine ⟨fun x ↦ Real.exp (-|x|), Real.continuous_exp.comp continuous_abs.neg,
    mem_realSobolevFunctions_exp_neg_abs_iff.mpr hs, not_contDiff_one_exp_neg_abs,
    fun {n r T u} hu h0 ↦ not_contDiff_one_exp_neg_abs ?_⟩
  rw [← funext h0]
  exact hu.contDiff_one_space ⟨le_rfl, hu.pos_horizon⟩

/-- Horizon-restriction sharpness: two strong Sobolev solutions on `[0, T₁)` and `[0, T₂)` (`T₁ ≤
T₂`) with identical zero initial data need not agree at the endpoint `min T₁ T₂` outside
`Ico 0 (min T₁ T₂)`. -/
theorem exists_isSolution_same_initial_ne_at_min {n : ℕ} (hn : 1 ≤ n) {s T₁ T₂ : ℝ}
    (hs : 3 / 2 < s) (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) :
    ∃ u₁ u₂ : ℝ → ℝ → ℝ, IsSolution n s T₁ u₁ ∧ IsSolution n s T₂ u₂ ∧
      (∀ x : ℝ, u₁ 0 x = u₂ 0 x) ∧ u₁ (min T₁ T₂) 0 ≠ u₂ (min T₁ T₂) 0 := by
  have hT₂ : 0 < T₂ := hT₁.trans_le hT₁₂
  let u₁ : ℝ → ℝ → ℝ := fun t _ ↦ if t < T₁ then 0 else 1
  have hu₁ : IsSolution n s T₁ u₁ := by
    rw [isSolution_iff]
    refine ⟨hn, hT₁, hs, fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
      fun t _ ↦ by simpa only [map_zero] using
        hasDerivWithinAt_const t (Ico 0 T₁) (0 : RealFracSobolev ℝ (s - 1)),
      fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · simp [u₁, ht.2]
    · have hslice : u₁ t = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [u₁, ht.2]
      simp [hslice, deriv_const']
  refine ⟨u₁, fun _ _ ↦ 0, hu₁, isSolution_zero hn hs hT₂, fun x ↦ by simp [u₁, hT₁], ?_⟩
  rw [min_eq_left hT₁₂]
  simp [u₁]

/-! ### 2. Private Existence Machinery: Limit Passage, Strong Continuity, and `C¹` Upgrade -/

private lemma inclusion_inclusion_wp {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃)
    (u : H^{r₃}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion h₁₂ (BesselPotentialSpace.inclusion h₂₃ u) =
      BesselPotentialSpace.inclusion (h₁₂.trans h₂₃) u :=
  BesselPotentialSpace.ext <| by simp

private lemma norm_inclusion_apply_le_wp {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ, ℂ)) :
    ‖BesselPotentialSpace.inclusion h u‖ ≤ ‖u‖ :=
  ((BesselPotentialSpace.inclusion h).le_opNorm u).trans <|
    (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h) (norm_nonneg u)).trans_eq
      (one_mul _)

/-- If a bounded sequence `u_k` in `H^s(ℝ, ℂ)` (`s ≥ 0`, `‖u_k‖ ≤ B`) converges in `L²(ℝ, ℂ)` to
`g`, then `g` lifts to an element `U ∈ H^s(ℝ, ℂ)` with `‖U‖ ≤ B` and `inclusion U = g`. -/
private lemma exists_bessel_of_tendsto_l2_norm_le {s B : ℝ} (hs0 : 0 ≤ s) (hB : 0 ≤ B)
    {u : ℕ → H^{s}(ℝ, ℂ)} {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hbd : ∀ k, ‖u k‖ ≤ B)
    (hl2 : Tendsto (fun k ↦ (BesselPotentialSpace.inclusion hs0 (u k)).toLp) atTop (𝓝 g)) :
    ∃ U : H^{s}(ℝ, ℂ), (BesselPotentialSpace.inclusion hs0 U).toLp = g ∧ ‖U‖ ≤ B := by
  let ghat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ g
  let uhat : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun k ↦ Lp.fourierTransformₗᵢ ℝ ℂ (BesselPotentialSpace.inclusion hs0 (u k)).toLp
  have hhat_lim : Tendsto uhat atTop (𝓝 ghat) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto g).comp hl2
  obtain ⟨ns, _hns_mono, hns_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hhat_lim).exists_seq_tendsto_ae
  let w : ℝ → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)
  have hw_cont : Continuous w :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  have hw_pos : ∀ ξ : ℝ, 0 < w ξ := fun ξ ↦ by dsimp only [w]; positivity
  let target : ℝ → ℂ := fun ξ ↦ (w ξ : ℂ) * (ghat : ℝ → ℂ) ξ
  have htarget_meas : AEStronglyMeasurable target volume :=
    (Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ghat)
  have hae_j : ∀ j, ((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp : Lp ℂ 2 (volume : Measure ℝ)) :
      ℝ → ℂ) =ᵐ[volume] fun ξ ↦ (w ξ : ℂ) * (uhat (ns j) : ℝ → ℂ) ξ := fun j ↦
    TauCeti.fourier_toLp_ae_eq_weight_mul_fourier_inclusion hs0 (u (ns j))
  have hae_lim_sq : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖target ξ‖ₑ ^ (2 : ℝ) =
        liminf (fun j ↦ ‖((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ)) atTop := by
    have hae_all : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ j,
        ((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
          (w ξ : ℂ) * (uhat (ns j) : ℝ → ℂ) ξ := ae_all_iff.mpr hae_j
    filter_upwards [hns_ae, hae_all] with ξ hξ heq
    have ht1 : Tendsto (fun j ↦ (w ξ : ℂ) * (uhat (ns j) : ℝ → ℂ) ξ) atTop (𝓝 (target ξ)) :=
      tendsto_const_nhds.mul hξ
    have ht2 : Tendsto (fun j ↦ ‖(w ξ : ℂ) * (uhat (ns j) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ)) atTop
        (𝓝 (‖target ξ‖ₑ ^ (2 : ℝ))) :=
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
        continuous_eNorm).continuousAt.tendsto.comp ht1
    have ht3 : Tendsto (fun j ↦ ‖((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ)) atTop
        (𝓝 (‖target ξ‖ₑ ^ (2 : ℝ))) :=
      ht2.congr fun j ↦ by rw [heq j]
    exact ht3.liminf_eq.symm
  have hlint_j : ∀ j,
      ∫⁻ ξ, ‖((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂volume ≤
        (ENNReal.ofReal B) ^ (2 : ℝ) := fun j ↦ by
    set F : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp
    have hnormF : ‖F‖ ≤ B := by
      simpa only [F, LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_toLp_eq] using
        hbd (ns j)
    have hsq : ∫⁻ ξ, ‖(F : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂volume =
        (eLpNorm (F : ℝ → ℂ) 2 volume) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable F)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul]
      norm_num
    have hF_el : eLpNorm (F : ℝ → ℂ) 2 volume = ENNReal.ofReal ‖F‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp F).eLpNorm_ne_top]
    rw [hsq, hF_el]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnormF) (by norm_num)
  have hlint_target : ∫⁻ ξ, ‖target ξ‖ₑ ^ (2 : ℝ) ∂volume ≤ (ENNReal.ofReal B) ^ (2 : ℝ) := by
    calc ∫⁻ ξ, ‖target ξ‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ ξ, liminf (fun j ↦ ‖((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp :
            Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ)) atTop ∂volume :=
          lintegral_congr_ae hae_lim_sq
      _ ≤ liminf (fun j ↦ ∫⁻ ξ, ‖((Lp.fourierTransformₗᵢ ℝ ℂ (u (ns j)).toLp :
            Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂volume) atTop :=
          MeasureTheory.lintegral_liminf_le' fun j ↦
            ((Lp.aestronglyMeasurable _).eNorm).pow_const (2 : ℝ)
      _ ≤ (ENNReal.ofReal B) ^ (2 : ℝ) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hlint_j)
  have hel_target : eLpNorm target 2 volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) htarget_meas]
    simp only [ENNReal.toReal_ofNat, one_div]
    calc (∫⁻ ξ, ‖target ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹
        ≤ ((ENNReal.ofReal B) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hlint_target (by norm_num)
      _ = ENNReal.ofReal B := by rw [← ENNReal.rpow_mul]; norm_num
  have hmem : MemLp target 2 volume :=
    hel_target.trans_lt ENNReal.ofReal_lt_top
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmem.toLp target)
  let U : H^{s}(ℝ, ℂ) := BesselPotentialSpace.ofLp s fLp
  refine ⟨U, ?_, ?_⟩
  · apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    apply Lp.ext
    have h1 : ((Lp.fourierTransformₗᵢ ℝ ℂ U.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        target := by
      have heq : Lp.fourierTransformₗᵢ ℝ ℂ U.toLp = hmem.toLp target := by
        simp only [U, fLp, BesselPotentialSpace.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]
      rw [heq]
      exact hmem.coeFn_toLp
    filter_upwards [h1, TauCeti.fourier_toLp_ae_eq_weight_mul_fourier_inclusion hs0 U] with
      ξ hξ1 hξ2
    have hmul : (w ξ : ℂ) * ((Lp.fourierTransformₗᵢ ℝ ℂ
        (BesselPotentialSpace.inclusion hs0 U).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
        (w ξ : ℂ) * (ghat : ℝ → ℂ) ξ := hξ2.symm.trans hξ1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos ξ).ne') hmul
  · have hnormU : ‖U‖ = ‖hmem.toLp target‖ := by
      rw [← BesselPotentialSpace.norm_toLp_eq]
      simp only [U, fLp, BesselPotentialSpace.toLp_ofLp, LinearIsometryEquiv.norm_map]
    rw [hnormU, Lp.norm_def]
    have hcoe : eLpNorm (hmem.toLp target : ℝ → ℂ) 2 volume = eLpNorm target 2 volume :=
      eLpNorm_congr_ae hmem.coeFn_toLp
    rw [hcoe]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel_target).trans_eq (ENNReal.toReal_ofReal hB)

/-- Limit passage for the mollified generalized Camassa–Holm ODE in either time direction
(`|dir| ≤ 1`): constructs a uniform-in-`ε` sequence `u_seq` (`ε_k = 1 / (k + 1)`) and its limit
curve `U : ℝ → H^s(ℝ, ℂ)` on `[0, T]` with uniform `L²` convergence and `H^s` energy bound. -/
private lemma exists_ch_mollified_limit {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {dir : ℝ} (hdir : |dir| ≤ 1) {U₀ : H^{s}(ℝ, ℂ)}
    (hU₀ : TauCeti.besselConj (by linarith) U₀ = U₀) :
    ∃ (R Φ T : ℝ) (u_seq : ℕ → ℝ → H^{s}(ℝ, ℂ)) (U : ℝ → H^{s}(ℝ, ℂ)),
      0 < R ∧ 0 < Φ ∧ 0 < T ∧
      (∀ k, u_seq k 0 = U₀) ∧
      (∀ k, ContinuousOn (u_seq k) (Set.Icc 0 T)) ∧
      (∀ k, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (u_seq k)
          (chMollRhs n hn hs dir (1 / ((k : ℝ) + 1)) (by positivity) (u_seq k t))
          (Set.Icc 0 T) t) ∧
      (∀ k, ∀ t ∈ Set.Icc 0 T, ‖u_seq k t‖ ≤ R) ∧
      (∀ k, ∀ t ∈ Set.Icc 0 T, TauCeti.besselConj (by linarith) (u_seq k t) = u_seq k t) ∧
      U 0 = U₀ ∧
      (∀ t ∈ Set.Icc 0 T, ‖U t‖ ≤ R) ∧
      (∀ t ∈ Set.Icc 0 T, ‖U t‖ ^ 2 ≤ ‖U₀‖ ^ 2 + Φ * t) ∧
      (∀ t ∈ Set.Icc 0 T, TauCeti.besselConj (by linarith) (U t) = U t) ∧
      TendstoUniformlyOn
        (fun k t ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (u_seq k t)).toLp)
        (fun t ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (U t)).toLp)
        atTop (Set.Icc 0 T) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  obtain ⟨R, Φ, T, hR_pos, hΦ_pos, hT_pos, hsol⟩ := exists_ch_mollified_solution hn hs hdir hU₀
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  choose u_seq hu0 hu_cont hu_deriv hu_bd hu_E hu_real using fun k ↦ hsol (ε k) (hε_pos k)
  obtain ⟨K, C, hK_nn, hC_nn, hest⟩ := exists_ch_hr_diff_estimate hn hs hR_pos.le
  set r : ℝ := chStabOrder s
  set σ : ℝ := chStabExp s
  have hr0 : 0 ≤ r := by linarith [one_half_lt_chStabOrder hs]
  have hrs : r ≤ s := by linarith [chStabOrder_lt_sub_one hs]
  have hσ_pos : 0 < σ := chStabExp_pos hs
  have hderiv_sub (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u_seq k τ))
        (chRhsSub1 n hn hs dir (ε k) (u_seq k t)) (Set.Icc 0 T) t := by
    have h1 := ((BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)).restrictScalars ℝ
      |>.hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv k t ht))
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      inclusion_chMollRhs] using h1
  set M : ℝ := Real.sqrt (Real.exp (K * T) * C * T)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hcauchy_l2 : ∀ k m : ℕ, ∀ t ∈ Set.Icc 0 T,
      ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
        (BesselPotentialSpace.inclusion hs0 (u_seq m t)).toLp‖ ≤
        M * ((ε k) ^ σ + (ε m) ^ σ) := by
    intro k m t ht
    have hsub : ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
        (BesselPotentialSpace.inclusion hs0 (u_seq m t)).toLp‖ ≤
        ‖BesselPotentialSpace.inclusion hrs (u_seq k t - u_seq m t)‖ := by
      rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq,
        ← inclusion_inclusion_wp hr0 hrs]
      exact norm_inclusion_apply_le_wp hr0 _
    have hdiff := hest hdir hT_pos.le (hε_pos k).le (hε_pos m).le
      (hderiv_sub k) (hderiv_sub m) (fun τ hτ ↦ ⟨hu_bd k τ hτ, hu_bd m τ hτ⟩)
      (fun τ hτ ↦ ⟨hu_real k τ hτ, hu_real m τ hτ⟩) t ht
    rw [hu0 k, hu0 m, sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hdiff
    have hdiff_le : ‖BesselPotentialSpace.inclusion hrs (u_seq k t - u_seq m t)‖ ^ 2 ≤
        (M * ((ε k) ^ σ + (ε m) ^ σ)) ^ 2 := by
      have hexp : Real.exp (K * t) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)
      have hmid : Real.exp (K * t) * (C * ((ε k) ^ σ + (ε m) ^ σ) ^ 2 * t) ≤
          Real.exp (K * T) * (C * ((ε k) ^ σ + (ε m) ^ σ) ^ 2 * T) := by
        have ht1 : 0 ≤ t := ht.1
        have h1 : C * ((ε k) ^ σ + (ε m) ^ σ) ^ 2 * t ≤ C * ((ε k) ^ σ + (ε m) ^ σ) ^ 2 * T :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        exact mul_le_mul hexp h1 (by positivity) (Real.exp_pos _).le
      have hsqM : M ^ 2 = Real.exp (K * T) * C * T := Real.sq_sqrt (by positivity)
      calc ‖BesselPotentialSpace.inclusion hrs (u_seq k t - u_seq m t)‖ ^ 2
          ≤ Real.exp (K * T) * (C * ((ε k) ^ σ + (ε m) ^ σ) ^ 2 * T) := hdiff.trans hmid
        _ = M ^ 2 * ((ε k) ^ σ + (ε m) ^ σ) ^ 2 := by rw [hsqM]; ring
        _ = (M * ((ε k) ^ σ + (ε m) ^ σ)) ^ 2 := by ring
    have hnn_rhs : 0 ≤ M * ((ε k) ^ σ + (ε m) ^ σ) := by positivity
    have hnorm_le : ‖BesselPotentialSpace.inclusion hrs (u_seq k t - u_seq m t)‖ ≤
        M * ((ε k) ^ σ + (ε m) ^ σ) := by
      nlinarith [norm_nonneg (BesselPotentialSpace.inclusion hrs (u_seq k t - u_seq m t))]
    exact hsub.trans hnorm_le
  have hε_pow : Tendsto (fun k : ℕ ↦ (ε k) ^ σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
    rwa [Real.zero_rpow hσ_pos.ne'] at h2
  have hex_U : ∀ t ∈ Set.Icc 0 T, ∃ Ut : H^{s}(ℝ, ℂ),
      Tendsto (fun k ↦ (BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp) atTop
        (𝓝 (BesselPotentialSpace.inclusion hs0 Ut).toLp) ∧
      ‖Ut‖ ≤ R ∧ ‖Ut‖ ^ 2 ≤ ‖U₀‖ ^ 2 + Φ * t := by
    intro t ht
    have hcauchy : CauchySeq (fun k ↦ (BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_pow) (δ / (2 * (M + 1))) (by positivity)
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      rw [dist_eq_norm]
      have hk' : (ε k) ^ σ < δ / (2 * (M + 1)) := by
        have h := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
      have hm' : (ε m) ^ σ < δ / (2 * (M + 1)) := by
        have h := hN m hm; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
      have hk_nn : 0 ≤ (ε k) ^ σ := Real.rpow_nonneg (hε_pos k).le σ
      have hm_nn : 0 ≤ (ε m) ^ σ := Real.rpow_nonneg (hε_pos m).le σ
      have hM1 : M + 1 ≠ 0 := by positivity
      calc ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
              (BesselPotentialSpace.inclusion hs0 (u_seq m t)).toLp‖
          ≤ M * ((ε k) ^ σ + (ε m) ^ σ) := hcauchy_l2 k m t ht
        _ ≤ (M + 1) * ((ε k) ^ σ + (ε m) ^ σ) := by nlinarith
        _ < (M + 1) * (δ / (2 * (M + 1)) + δ / (2 * (M + 1))) := by gcongr
        _ = δ := by field_simp [hM1]; ring
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
    set B : ℝ := min R (Real.sqrt (‖U₀‖ ^ 2 + Φ * t))
    have hB_nn : 0 ≤ B := le_min hR_pos.le (Real.sqrt_nonneg _)
    have hbd_k : ∀ k, ‖u_seq k t‖ ≤ B := fun k ↦ by
      refine le_min (hu_bd k t ht) ?_
      have hsq : ‖u_seq k t‖ ^ 2 ≤ (Real.sqrt (‖U₀‖ ^ 2 + Φ * t)) ^ 2 := by
        rw [Real.sq_sqrt (by have := ht.1; positivity)]
        exact hu_E k t ht
      nlinarith [norm_nonneg (u_seq k t), Real.sqrt_nonneg (‖U₀‖ ^ 2 + Φ * t)]
    obtain ⟨Ut, hUt_lp, hUt_bd⟩ := exists_bessel_of_tendsto_l2_norm_le hs0 hB_nn hbd_k hg
    refine ⟨Ut, hUt_lp.symm ▸ hg, hUt_bd.trans (min_le_left _ _), ?_⟩
    have hUt_rt : ‖Ut‖ ≤ Real.sqrt (‖U₀‖ ^ 2 + Φ * t) := hUt_bd.trans (min_le_right _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg Ut) hUt_rt 2
    rwa [Real.sq_sqrt (by have := ht.1; positivity)] at hsq
  let U : ℝ → H^{s}(ℝ, ℂ) := fun t ↦ if ht : t ∈ Set.Icc 0 T then (hex_U t ht).choose else U₀
  have hU_lim : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ (BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp) atTop
        (𝓝 (BesselPotentialSpace.inclusion hs0 (U t)).toLp) := fun t ht ↦ by
    simp only [U, ht, ↓reduceDIte]; exact (hex_U t ht).choose_spec.1
  have hU_bd : ∀ t ∈ Set.Icc 0 T, ‖U t‖ ≤ R := fun t ht ↦ by
    simp only [U, ht, ↓reduceDIte]; exact (hex_U t ht).choose_spec.2.1
  have hU_E : ∀ t ∈ Set.Icc 0 T, ‖U t‖ ^ 2 ≤ ‖U₀‖ ^ 2 + Φ * t := fun t ht ↦ by
    simp only [U, ht, ↓reduceDIte]; exact (hex_U t ht).choose_spec.2.2
  have hU_real : ∀ t ∈ Set.Icc 0 T, TauCeti.besselConj hs0 (U t) = U t := fun t ht ↦
    besselConj_eq_of_tendsto_l2 hs0 (fun k ↦ hu_real k t ht) (hU_lim t ht)
  have hU0 : U 0 = U₀ := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
    have hlim0 := hU_lim 0 h0_mem
    have hconst : (fun k ↦ (BesselPotentialSpace.inclusion hs0 (u_seq k 0)).toLp) =
        fun _ ↦ (BesselPotentialSpace.inclusion hs0 U₀).toLp := funext fun k ↦ by rw [hu0 k]
    rw [hconst] at hlim0
    have heq_lp : (BesselPotentialSpace.inclusion hs0 U₀).toLp =
        (BesselPotentialSpace.inclusion hs0 (U 0)).toLp :=
      tendsto_nhds_unique tendsto_const_nhds hlim0
    exact (BesselPotentialSpace.inclusion_injective hs0
      ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).injective
        (by simpa only [BesselPotentialSpace.toLpₗᵢ_apply] using heq_lp))).symm
  have hunif : TendstoUniformlyOn
      (fun k t ↦ (BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp)
      (fun t ↦ (BesselPotentialSpace.inclusion hs0 (U t)).toLp) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.mp hε_pow) (δ / (M + 1)) (by positivity)] with k hk
    intro t ht
    rw [dist_comm, dist_eq_norm]
    have hle_k : ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
        (BesselPotentialSpace.inclusion hs0 (U t)).toLp‖ ≤ M * (ε k) ^ σ := by
      have hlim_norm : Tendsto
          (fun m ↦ ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
            (BesselPotentialSpace.inclusion hs0 (u_seq m t)).toLp‖) atTop
          (𝓝 ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
            (BesselPotentialSpace.inclusion hs0 (U t)).toLp‖) :=
        (tendsto_const_nhds.sub (hU_lim t ht)).norm
      have hrhs_lim : Tendsto (fun m ↦ M * ((ε k) ^ σ + (ε m) ^ σ)) atTop
          (𝓝 (M * (ε k) ^ σ)) := by
        simpa only [add_zero] using (tendsto_const_nhds.add hε_pow).const_mul M
      exact le_of_tendsto_of_tendsto hlim_norm hrhs_lim
        (Eventually.of_forall fun m ↦ hcauchy_l2 k m t ht)
    have hk' : (ε k) ^ σ < δ / (M + 1) := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
    calc ‖(BesselPotentialSpace.inclusion hs0 (u_seq k t)).toLp -
            (BesselPotentialSpace.inclusion hs0 (U t)).toLp‖
        ≤ M * (ε k) ^ σ := hle_k
      _ ≤ (M + 1) * (ε k) ^ σ := by nlinarith [Real.rpow_nonneg (hε_pos k).le σ]
      _ < (M + 1) * (δ / (M + 1)) := by gcongr
      _ = δ := mul_div_cancel₀ δ (by positivity)
  exact ⟨R, Φ, T, u_seq, U, hR_pos, hΦ_pos, hT_pos, hu0, hu_cont, hu_deriv, hu_bd, hu_real,
    hU0, hU_bd, hU_E, hU_real, hunif⟩

private lemma chMollRhs_neg_one {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) {ε : ℝ}
    (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) :
    chMollRhs n hn hs (-1) ε hε u = -chMollRhs n hn hs 1 ε hε u := by
  rw [chMollRhs_def, chMollRhs_def]
  simp
  abel

/-- Strong `H^s(ℝ, ℂ)` continuity of the forward mollified limit `U` on `[0, T]`, proved by
combining forward (`dir = 1`) and time-reversed (`dir = -1`) energy bounds with
`ch_mollified_seq_eq_of_l2_tendsto` and `tendsto_hs_of_tendsto_l2_and_norm_sq`. -/
private lemma continuousOn_ch_mollified_limit {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u_seq : ℕ → ℝ → H^{s}(ℝ, ℂ)} {U : ℝ → H^{s}(ℝ, ℂ)}
    (hu_cont : ∀ k, ContinuousOn (u_seq k) (Set.Icc 0 T))
    (hu_deriv : ∀ k, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (u_seq k)
        (chMollRhs n hn hs 1 (1 / ((k : ℝ) + 1)) (by positivity) (u_seq k t))
        (Set.Icc 0 T) t)
    (hu_bd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖u_seq k t‖ ≤ R)
    (hu_real : ∀ k, ∀ t ∈ Set.Icc 0 T, TauCeti.besselConj (by linarith) (u_seq k t) = u_seq k t)
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ‖U t‖ ≤ R)
    (hU_real : ∀ t ∈ Set.Icc 0 T, TauCeti.besselConj (by linarith) (U t) = U t)
    (hunif : TendstoUniformlyOn
      (fun k t ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (u_seq k t)).toLp)
      (fun t ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (U t)).toLp)
      atTop (Set.Icc 0 T)) :
    ContinuousOn U (Set.Icc 0 T) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hU_l2_cont : ContinuousOn
      (fun t ↦ (BesselPotentialSpace.inclusion hs0 (U t)).toLp) (Set.Icc 0 T) := by
    refine hunif.continuousOn (Frequently.of_forall fun k ↦ ?_)
    have hcont_k := ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).continuous.comp
      (BesselPotentialSpace.inclusion hs0).continuous).comp_continuousOn (hu_cont k)
    simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using hcont_k
  have hright : ∀ t₀ ∈ Set.Ico 0 T, ContinuousWithinAt U (Set.Icc t₀ T) t₀ := by
    intro t₀ ht₀
    have ht₀_mem : t₀ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht₀
    obtain ⟨R', Φ', T', v_seq, V, hR'_pos, hΦ'_pos, hT'_pos, _hv0, _hv_cont, hv_deriv, hv_bd,
      hv_real, hV0, _hV_bd, hV_E, _hV_real, hv_unif⟩ :=
      exists_ch_mollified_limit hn hs (dir := 1) (by norm_num) (hU_real t₀ ht₀_mem)
    set δ : ℝ := min (T - t₀) T'
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht₀.2) hT'_pos
    have hshift_mem : ∀ τ ∈ Set.Icc 0 δ, t₀ + τ ∈ Set.Icc 0 T := fun τ hτ ↦
      ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2, min_le_left (T - t₀) T']⟩
    have hsub_T' : Set.Icc 0 δ ⊆ Set.Icc 0 T' :=
      fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    have hU_eq_V : ∀ τ ∈ Set.Icc 0 δ, U (t₀ + τ) = V τ := by
      refine ch_mollified_seq_eq_of_l2_tendsto hn hs (dir := 1) (T := δ) (R := max R R')
        (by norm_num) hδ_pos.le (le_max_of_le_left hR.le)
        (a := fun k τ ↦ u_seq k (t₀ + τ)) (b := v_seq) (A := fun τ ↦ U (t₀ + τ)) (B := V)
        (fun k τ hτ ↦ ?_) (fun k τ hτ ↦ (hv_deriv k τ (hsub_T' hτ)).mono hsub_T')
        (fun k τ hτ ↦ (hu_bd k (t₀ + τ) (hshift_mem τ hτ)).trans (le_max_left _ _))
        (fun k τ hτ ↦ (hv_bd k τ (hsub_T' hτ)).trans (le_max_right _ _))
        (fun k τ hτ ↦ hu_real k (t₀ + τ) (hshift_mem τ hτ))
        (fun k τ hτ ↦ hv_real k τ (hsub_T' hτ))
        (fun τ hτ ↦ hunif.tendsto_at (hshift_mem τ hτ))
        (fun τ hτ ↦ hv_unif.tendsto_at (hsub_T' hτ))
        (by rw [add_zero, hV0])
      have hcomp := (hu_deriv k (t₀ + τ) (hshift_mem τ hτ)).scomp τ
        ((hasDerivAt_id' τ).const_add t₀).hasDerivWithinAt
        (fun x hx ↦ hshift_mem x hx)
      simpa only [Function.comp_def, one_smul] using hcomp
    refine tendsto_hs_of_tendsto_l2_and_norm_sq hs0 hR.le
      (eventually_nhdsWithin_of_forall fun t ht ↦ hU_bd t ⟨ht₀.1.trans ht.1, ht.2⟩)
      (hU_bd t₀ ht₀_mem)
      ((hU_l2_cont t₀ ht₀_mem).mono fun t ht ↦ ⟨ht₀.1.trans ht.1, ht.2⟩)
      (fun η hη ↦ ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show t₀ < t₀ + min δ (η / Φ') by
        have : 0 < min δ (η / Φ') := lt_min hδ_pos (div_pos hη hΦ'_pos)
        linarith))] with t ht hlt
    have hlt' : t < t₀ + min δ (η / Φ') := Set.mem_Iio.mp hlt
    have hτ_mem : t - t₀ ∈ Set.Icc 0 δ :=
      ⟨sub_nonneg.mpr ht.1, by linarith [min_le_left δ (η / Φ')]⟩
    have heq : U t = V (t - t₀) := by
      have := hU_eq_V (t - t₀) hτ_mem
      rwa [add_sub_cancel] at this
    rw [heq]
    have hΦ_le : Φ' * (t - t₀) ≤ η := by
      have h1 : t - t₀ ≤ η / Φ' := by linarith [min_le_right δ (η / Φ')]
      exact (mul_le_mul_of_nonneg_left h1 hΦ'_pos.le).trans_eq (mul_div_cancel₀ η hΦ'_pos.ne')
    exact (hV_E (t - t₀) (hsub_T' hτ_mem)).trans (by linarith)
  have hleft : ∀ t₀ ∈ Set.Ioc 0 T, ContinuousWithinAt U (Set.Icc 0 t₀) t₀ := by
    intro t₀ ht₀
    have ht₀_mem : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₀
    obtain ⟨R', Φ', T', w_seq, W, hR'_pos, hΦ'_pos, hT'_pos, _hw0, _hw_cont, hw_deriv, hw_bd,
      hw_real, hW0, _hW_bd, hW_E, _hW_real, hw_unif⟩ :=
      exists_ch_mollified_limit hn hs (dir := -1) (by norm_num) (hU_real t₀ ht₀_mem)
    set δ : ℝ := min t₀ T'
    have hδ_pos : 0 < δ := lt_min ht₀.1 hT'_pos
    have hrev_mem : ∀ τ ∈ Set.Icc 0 δ, t₀ - τ ∈ Set.Icc 0 T := fun τ hτ ↦
      ⟨by linarith [hτ.2, min_le_left t₀ T'], by linarith [ht₀.2, hτ.1]⟩
    have hsub_T' : Set.Icc 0 δ ⊆ Set.Icc 0 T' :=
      fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    have hU_eq_W : ∀ τ ∈ Set.Icc 0 δ, U (t₀ - τ) = W τ := by
      refine ch_mollified_seq_eq_of_l2_tendsto hn hs (dir := -1) (T := δ) (R := max R R')
        (by norm_num) hδ_pos.le (le_max_of_le_left hR.le)
        (a := fun k τ ↦ u_seq k (t₀ - τ)) (b := w_seq) (A := fun τ ↦ U (t₀ - τ)) (B := W)
        (fun k τ hτ ↦ ?_) (fun k τ hτ ↦ (hw_deriv k τ (hsub_T' hτ)).mono hsub_T')
        (fun k τ hτ ↦ (hu_bd k (t₀ - τ) (hrev_mem τ hτ)).trans (le_max_left _ _))
        (fun k τ hτ ↦ (hw_bd k τ (hsub_T' hτ)).trans (le_max_right _ _))
        (fun k τ hτ ↦ hu_real k (t₀ - τ) (hrev_mem τ hτ))
        (fun k τ hτ ↦ hw_real k τ (hsub_T' hτ))
        (fun τ hτ ↦ hunif.tendsto_at (hrev_mem τ hτ))
        (fun τ hτ ↦ hw_unif.tendsto_at (hsub_T' hτ))
        (by rw [sub_zero, hW0])
      have hcomp := (hu_deriv k (t₀ - τ) (hrev_mem τ hτ)).scomp τ
        ((hasDerivAt_const τ t₀).sub (hasDerivAt_id' τ)).hasDerivWithinAt
        (fun x hx ↦ hrev_mem x hx)
      simpa only [Function.comp_def, zero_sub, neg_one_smul, ← chMollRhs_neg_one] using hcomp
    refine tendsto_hs_of_tendsto_l2_and_norm_sq hs0 hR.le
      (eventually_nhdsWithin_of_forall fun t ht ↦ hU_bd t ⟨ht.1, ht.2.trans ht₀.2⟩)
      (hU_bd t₀ ht₀_mem)
      ((hU_l2_cont t₀ ht₀_mem).mono fun t ht ↦ ⟨ht.1, ht.2.trans ht₀.2⟩)
      (fun η hη ↦ ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show t₀ - min δ (η / Φ') < t₀ by
        have : 0 < min δ (η / Φ') := lt_min hδ_pos (div_pos hη hΦ'_pos)
        linarith))] with t ht hgt
    have hgt' : t₀ - min δ (η / Φ') < t := Set.mem_Ioi.mp hgt
    have hτ_mem : t₀ - t ∈ Set.Icc 0 δ :=
      ⟨sub_nonneg.mpr ht.2, by linarith [min_le_left δ (η / Φ')]⟩
    have heq : U t = W (t₀ - t) := by
      have := hU_eq_W (t₀ - t) hτ_mem
      rwa [sub_sub_cancel] at this
    rw [heq]
    have hΦ_le : Φ' * (t₀ - t) ≤ η := by
      have h1 : t₀ - t ≤ η / Φ' := by linarith [min_le_right δ (η / Φ')]
      exact (mul_le_mul_of_nonneg_left h1 hΦ'_pos.le).trans_eq (mul_div_cancel₀ η hΦ'_pos.ne')
    exact (hW_E (t₀ - t) (hsub_T' hτ_mem)).trans (by linarith)
  intro t₀ ht₀
  by_cases h0 : t₀ = 0
  · subst h0; exact hright 0 ⟨le_rfl, hT⟩
  · by_cases h1 : t₀ = T
    · subst h1; exact hleft t₀ ⟨hT, le_rfl⟩
    · have ht₀_oo : t₀ ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne ht₀.1 (Ne.symm h0), lt_of_le_of_ne ht₀.2 h1⟩
      have hunion : Set.Icc 0 t₀ ∪ Set.Icc t₀ T = Set.Icc 0 T :=
        Set.Icc_union_Icc_eq_Icc ht₀.1 ht₀.2
      rw [← hunion]
      exact (hleft t₀ ⟨ht₀_oo.1, ht₀.2⟩).union (hright t₀ ⟨ht₀.1, ht₀_oo.2⟩)

/-- Pointwise convergence of the regularized right-hand side `chRhsSub1` in `H^r(ℝ, ℂ)`
(`r = chStabOrder s`) along a bounded sequence converging in `L²(ℝ, ℂ)`. -/
private lemma tendsto_inclusion_chRhsSub1_hr {n : ℕ} (hn : 1 ≤ n) {s R : ℝ} (hs : 3 / 2 < s)
    (hR : 0 ≤ R) {u : ℕ → H^{s}(ℝ, ℂ)} {U : H^{s}(ℝ, ℂ)}
    (hu_bd : ∀ k, ‖u k‖ ≤ R) (hU_bd : ‖U‖ ≤ R)
    (hl2 : Tendsto (fun k ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (u k)).toLp)
      atTop (𝓝 (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) U).toLp)) :
    Tendsto (fun k : ℕ ↦ BesselPotentialSpace.inclusion
        (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s - 1)
        (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u k)))
      atTop (𝓝 (BesselPotentialSpace.inclusion
        (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s - 1)
        (chRhsSub1 n hn hs 1 0 U))) := by
  set r : ℝ := chStabOrder s
  set σ : ℝ := chStabExp s
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hr_lo : 1 / 2 < r := one_half_lt_chStabOrder hs
  have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
  have hr_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * r := FractionalSobolev.finrank_real_lt_two_mul hr_lo
  have hσ_pos : 0 < σ := chStabExp_pos hs
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hinterp : ∀ {q : ℝ} (hq0 : 0 ≤ q) (hqs : q < s),
      Tendsto (fun k ↦ BesselPotentialSpace.inclusion hqs.le (u k)) atTop
        (𝓝 (BesselPotentialSpace.inclusion hqs.le U)) := by
    intro q hq0 hqs
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0_l2 : Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion hs0 (u k - U)‖) atTop (𝓝 0) := by
      have h1 := (hl2.sub
        (tendsto_const_nhds (x := (BesselPotentialSpace.inclusion hs0 U).toLp))).norm
      rw [sub_self, norm_zero] at h1
      refine h1.congr fun k ↦ ?_
      rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
    have hexp_pos : 0 < 1 - q / s := sub_pos.mpr ((div_lt_one (by linarith)).mpr hqs)
    have hup : Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion hs0 (u k - U)‖ ^ (1 - q / s) *
        (2 * R) ^ (q / s)) atTop (𝓝 0) := by
      have hrp := (Real.continuousAt_rpow_const 0 (1 - q / s) (Or.inr hexp_pos.le)).tendsto.comp
        h0_l2
      rw [Real.zero_rpow hexp_pos.ne'] at hrp
      simpa only [Function.comp_def, zero_mul] using hrp.mul_const ((2 * R) ^ (q / s))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hup
    rw [← map_sub]
    have hint := TauCeti.norm_inclusion_le_rpow_mul_rpow hq0 hqs.le (by linarith : 0 < s) (u k - U)
    have hdiff_bd : ‖u k - U‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hu_bd k, hU_bd])
    exact hint.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdiff_bd (div_nonneg hq0 (by linarith)))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hu_r : Tendsto (fun k ↦ BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k)) atTop
      (𝓝 (BesselPotentialSpace.inclusion (by linarith : r ≤ s) U)) :=
    hinterp (by linarith) (by linarith)
  have hu_r1 : Tendsto (fun k ↦ BesselPotentialSpace.inclusion (by linarith : r + 1 ≤ s) (u k))
      atTop (𝓝 (BesselPotentialSpace.inclusion (by linarith : r + 1 ≤ s) U)) :=
    hinterp (by linarith) (by linarith)
  have hux_r : Tendsto (fun k ↦ BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (besselLineDerivCLM s (1 : ℝ) (u k))) atTop
      (𝓝 (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (besselLineDerivCLM s (1 : ℝ) U))) := by
    have h1 := (((BesselPotentialSpace.inclusion (by linarith : r ≤ r + 1 - 1)).continuous.comp
      (besselLineDerivCLM (r + 1) (1 : ℝ)).continuous).tendsto _).comp hu_r1
    have hrew : ∀ v : H^{s}(ℝ, ℂ),
        BesselPotentialSpace.inclusion (by linarith : r ≤ r + 1 - 1)
          (besselLineDerivCLM (r + 1) (1 : ℝ) (BesselPotentialSpace.inclusion (by linarith) v)) =
          BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) v) := fun v ↦
      BesselPotentialSpace.ext <| by simp
    simpa only [Function.comp_def, hrew] using h1
  have hε_pow : Tendsto (fun k : ℕ ↦ (ε k) ^ σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
    rwa [Real.zero_rpow hσ_pos.ne'] at h2
  have hflux_lim : Tendsto (fun k ↦ BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (chMollFluxSub1 n hn hs (ε k) (u k))) atTop
      (𝓝 (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (chMollFluxSub1 n hn hs 0 U))) := by
    have hpow_r : Tendsto (fun k ↦ chPow n hn hr_lo
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k))) atTop
        (𝓝 (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) U))) :=
      ((continuous_chPow n hn hr_lo).tendsto _).comp hu_r
    have hmoll_ux : Tendsto (fun k ↦ kmMollCLM r (ε k)
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) (u k)))) atTop
        (𝓝 (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
          (besselLineDerivCLM s (1 : ℝ) U))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd_step : ∀ k,
          ‖kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) (u k))) -
              BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) U)‖ ≤
            ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) (u k)) -
              BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) U)‖ +
            (ε k) ^ σ * ‖besselLineDerivCLM s (1 : ℝ) U‖ := fun k ↦ by
        have htri : kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
              (besselLineDerivCLM s (1 : ℝ) (u k))) -
            BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
              (besselLineDerivCLM s (1 : ℝ) U) =
            kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) (u k)) -
              BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) U)) -
            (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) U) -
              kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) U))) := by
          rw [map_sub]; abel
        rw [htri]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact ((kmMollCLM r (ε k)).le_opNorm _).trans <|
            (mul_le_mul_of_nonneg_right (norm_kmMollCLM_le r (ε k)) (norm_nonneg _)).trans_eq
              (one_mul _)
        · exact (norm_sub_kmMollCLM_inclusion_le (by linarith : r ≤ s - 1) hσ_pos.le
            (chStabOrder_add_chStabExp_le s) (hε_pos k).le
            (besselLineDerivCLM s (1 : ℝ) U)).trans
            (mul_le_mul_of_nonneg_left (norm_inclusion_apply_le_wp _ _) (by positivity))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd_step ?_
      simpa only [zero_mul, add_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hux_r).add (hε_pow.mul_const _)
    have hprod_lim : Tendsto (fun k ↦ besselMul hr_gt
          (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k)))
          (kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) (u k))))) atTop
        (𝓝 (besselMul hr_gt
          (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) U))
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) U)))) :=
      ((besselMul (E := ℝ) hr_gt).isBoundedBilinearMap.continuous.tendsto _).comp
        (hpow_r.prodMk_nhds hmoll_ux)
    have hrew_k : ∀ k, BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (chMollFluxSub1 n hn hs (ε k) (u k)) =
        kmMollCLM r (ε k) (besselMul hr_gt
          (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k)))
          (kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) (u k))))) := fun k ↦ by
      rw [chMollFluxSub1_def, TauCeti.inclusion_kmMollCLM (by linarith : r ≤ s - 1),
        TauCeti.inclusion_besselMul hr_gt (by linarith : r ≤ s - 1),
        inclusion_inclusion_wp (by linarith : r ≤ s - 1) (sub_le_self s zero_le_one),
        inclusion_chPow n hn hr_lo (by linarith : r ≤ s),
        TauCeti.inclusion_kmMollCLM (by linarith : r ≤ s - 1)]
    have hrew_0 : BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (chMollFluxSub1 n hn hs 0 U) =
        besselMul hr_gt
          (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) U))
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) U)) := by
      rw [chMollFluxSub1_zero, TauCeti.inclusion_besselMul hr_gt (by linarith : r ≤ s - 1),
        inclusion_inclusion_wp (by linarith : r ≤ s - 1) (sub_le_self s zero_le_one),
        inclusion_chPow n hn hr_lo (by linarith : r ≤ s)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set W₀ : H^{s - 1}(ℝ, ℂ) := chMollFluxSub1 n hn hs 0 U
    have hbd_outer : ∀ k,
        ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
              (chMollFluxSub1 n hn hs (ε k) (u k)) -
            BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀‖ ≤
          ‖besselMul hr_gt
              (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k)))
              (kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselLineDerivCLM s (1 : ℝ) (u k)))) -
            BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀‖ +
          (ε k) ^ σ * ‖W₀‖ := fun k ↦ by
      rw [hrew_k k]
      set Zk := besselMul hr_gt
        (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k)))
        (kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
          (besselLineDerivCLM s (1 : ℝ) (u k))))
      have htri : kmMollCLM r (ε k) Zk -
            BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀ =
          kmMollCLM r (ε k) (Zk - BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀) -
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀ -
            kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀)) := by
        rw [map_sub]; abel
      rw [htri]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact ((kmMollCLM r (ε k)).le_opNorm _).trans <|
          (mul_le_mul_of_nonneg_right (norm_kmMollCLM_le r (ε k)) (norm_nonneg _)).trans_eq
            (one_mul _)
      · exact (norm_sub_kmMollCLM_inclusion_le (by linarith : r ≤ s - 1) hσ_pos.le
          (chStabOrder_add_chStabExp_le s) (hε_pos k).le W₀).trans
          (mul_le_mul_of_nonneg_left (norm_inclusion_apply_le_wp _ _) (by positivity))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd_outer ?_
    have hprod_norm : Tendsto (fun k ↦ ‖besselMul hr_gt
          (chPow n hn hr_lo (BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u k)))
          (kmMollCLM r (ε k) (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselLineDerivCLM s (1 : ℝ) (u k)))) -
        BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) W₀‖) atTop (𝓝 0) := by
      simpa only [W₀, hrew_0] using tendsto_iff_norm_sub_tendsto_zero.mp hprod_lim
    simpa only [zero_mul, add_zero] using hprod_norm.add (hε_pow.mul_const ‖W₀‖)
  have hnl_lim : Tendsto (fun k ↦ BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chNonlocal n hn hs (u k))))
      atTop (𝓝 (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chNonlocal n hn hs U)))) := by
    obtain ⟨Cnl, hCnl_nn, hnl⟩ := exists_norm_inclusion_chNonlocal_sub_le hn hs hR
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ Cnl * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s)
        (u k - U)‖) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [inclusion_inclusion_wp, inclusion_inclusion_wp, ← map_sub]
      exact hnl (u k) U (hu_bd k) hU_bd
    · have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hu_r).const_mul Cnl
      simpa only [← map_sub, mul_zero] using h1
  have hcomb := hflux_lim.neg.add hnl_lim
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans ?_
  · rw [chRhsSub1_def]; simp [map_add, map_neg, ε]
  · rw [chRhsSub1_def]; simp [map_add, map_neg]

/-- `C¹([0, T); H^{s-1}(ℝ, ℂ))` differentiability of the strong `H^s`-continuous mollified limit
`U`, obtained by passing to the limit in the `H^r` integral equation via dominated convergence and
lifting back to `H^{s-1}` by injectivity of `H^{s-1} ↪ H^r` and the fundamental theorem of
calculus. -/
private lemma hasDerivWithinAt_ch_mollified_limit {n : ℕ} (hn : 1 ≤ n) {s R T : ℝ}
    (hs : 3 / 2 < s) (hR : 0 < R) (hT : 0 < T)
    {u_seq : ℕ → ℝ → H^{s}(ℝ, ℂ)} {U : ℝ → H^{s}(ℝ, ℂ)}
    (hu0 : ∀ k, u_seq k 0 = U 0)
    (hu_cont : ∀ k, ContinuousOn (u_seq k) (Set.Icc 0 T))
    (hu_deriv : ∀ k, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (u_seq k)
        (chMollRhs n hn hs 1 (1 / ((k : ℝ) + 1)) (by positivity) (u_seq k t))
        (Set.Icc 0 T) t)
    (hu_bd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖u_seq k t‖ ≤ R)
    (hU_cont : ContinuousOn U (Set.Icc 0 T))
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ‖U t‖ ≤ R)
    (hl2 : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (u_seq k t)).toLp)
        atTop (𝓝 (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (U t)).toLp)) :
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U τ))
        (chRhsSub1 n hn hs 1 0 (U t)) (Set.Ico 0 T) t := by
  set r : ℝ := chStabOrder s
  have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
  let inc_r1 : H^{s - 1}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
  let inc_r : H^{s}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : r ≤ s)
  let f : ℝ → H^{s - 1}(ℝ, ℂ) := fun τ ↦ chRhsSub1 n hn hs 1 0 (U τ)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (continuous_chRhsSub1 n hn hs 1 0).comp_continuousOn hU_cont
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_norm_chRhsSub1_le hn hs hR.le
  have hint_eq : ∀ t ∈ Set.Icc 0 T,
      BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U t) -
        BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U 0) =
        ∫ τ in (0 : ℝ)..t, f τ := by
    intro t ht
    apply BesselPotentialSpace.inclusion_injective (by linarith : r ≤ s - 1)
    have hf_int : IntervalIntegrable f volume 0 t :=
      (hf_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable
    have hcomm : (∫ τ in (0 : ℝ)..t, inc_r1 (f τ)) = inc_r1 (∫ τ in (0 : ℝ)..t, f τ) := by
      simpa only [ContinuousLinearMap.coe_restrictScalars'] using
        (inc_r1.restrictScalars ℝ).intervalIntegral_comp_comm hf_int
    change inc_r1 _ = inc_r1 _
    rw [← hcomm]
    have hfk_eq : ∀ k,
        inc_r (u_seq k t) - inc_r (U 0) =
          ∫ τ in (0 : ℝ)..t, inc_r1 (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u_seq k τ)) := by
      intro k
      have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
      have hderiv_r : ∀ τ ∈ Set.Ioo 0 t,
          HasDerivAt (fun σ ↦ inc_r (u_seq k σ))
            (inc_r1 (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u_seq k τ))) τ := fun τ hτ ↦ by
        have h1 := ((inc_r.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
          (hu_deriv k τ (hsub_t (Set.Ioo_subset_Icc_self hτ)))).hasDerivAt
            (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
        have hval : inc_r (chMollRhs n hn hs 1 (1 / ((k : ℝ) + 1)) (by positivity) (u_seq k τ)) =
            inc_r1 (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u_seq k τ)) := by
          rw [← inclusion_chMollRhs, inclusion_inclusion_wp]
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', hval] using h1
      have hcont_r : ContinuousOn (fun σ ↦ inc_r (u_seq k σ)) (Set.Icc 0 t) :=
        (inc_r.continuous.comp_continuousOn (hu_cont k)).mono hsub_t
      have hcont_rhs : ContinuousOn
          (fun τ ↦ inc_r1 (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u_seq k τ))) (Set.Icc 0 t) :=
        (inc_r1.continuous.comp (continuous_chRhsSub1 n hn hs 1 _)).comp_continuousOn
          ((hu_cont k).mono hsub_t)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_r hderiv_r
        (hcont_rhs.mono (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable
      rw [hu0 k] at hftc
      exact hftc.symm
    have hlhs_lim : Tendsto (fun k ↦ inc_r (u_seq k t) - inc_r (U 0)) atTop
        (𝓝 (inc_r (U t) - inc_r (U 0))) := by
      have h1 : Tendsto (fun k ↦ inc_r (u_seq k t)) atTop (𝓝 (inc_r (U t))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hr0 : 0 ≤ r := by linarith [one_half_lt_chStabOrder hs]
        have hrs : r < s := by linarith
        have h0_l2 : Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s)
            (u_seq k t - U t)‖) atTop (𝓝 0) := by
          have h := ((hl2 t ht).sub
            (tendsto_const_nhds (x :=
              (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (U t)).toLp))).norm
          rw [sub_self, norm_zero] at h
          refine h.congr fun k ↦ ?_
          rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
        have hexp_pos : 0 < 1 - r / s := sub_pos.mpr ((div_lt_one (by linarith)).mpr hrs)
        have hup : Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s)
            (u_seq k t - U t)‖ ^ (1 - r / s) * (2 * R) ^ (r / s)) atTop (𝓝 0) := by
          have hrp := (Real.continuousAt_rpow_const 0 (1 - r / s) (Or.inr hexp_pos.le)).tendsto.comp
            h0_l2
          rw [Real.zero_rpow hexp_pos.ne'] at hrp
          simpa only [Function.comp_def, zero_mul] using hrp.mul_const ((2 * R) ^ (r / s))
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hup
        rw [← map_sub]
        have hint := TauCeti.norm_inclusion_le_rpow_mul_rpow hr0 hrs.le (by linarith : 0 < s)
          (u_seq k t - U t)
        have hdiff_bd : ‖u_seq k t - U t‖ ≤ 2 * R :=
          (norm_sub_le _ _).trans (by linarith [hu_bd k t ht, hU_bd t ht])
        exact hint.trans <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hdiff_bd (div_nonneg hr0 (by linarith)))
          (Real.rpow_nonneg (norm_nonneg _) _)
      exact h1.sub tendsto_const_nhds
    have hrhs_lim : Tendsto
        (fun k : ℕ ↦ ∫ τ in (0 : ℝ)..t,
          inc_r1 (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u_seq k τ))) atTop
        (𝓝 (∫ τ in (0 : ℝ)..t, inc_r1 (f τ))) := by
      simp only [intervalIntegral.integral_of_le ht.1]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ C1) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · refine Eventually.of_forall fun k ↦ ?_
        have hcont_k : ContinuousOn
            (fun τ ↦ inc_r1 (chRhsSub1 n hn hs 1 (1 / ((k : ℝ) + 1)) (u_seq k τ))) (Set.Ioc 0 t) :=
          ((inc_r1.continuous.comp (continuous_chRhsSub1 n hn hs 1 _)).comp_continuousOn
            (hu_cont k)).mono fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans ht.2⟩
        exact hcont_k.aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_cc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        exact (norm_inclusion_apply_le_wp _ _).trans
          (hC1 (by norm_num : |(1 : ℝ)| ≤ 1) (u_seq k τ) (hu_bd k τ hτ_cc))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_cc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        dsimp only [inc_r1, f]
        exact tendsto_inclusion_chRhsSub1_hr hn hs hR.le
          (fun k ↦ hu_bd k τ hτ_cc) (hU_bd τ hτ_cc) (hl2 τ hτ_cc)
    have hlim_eq : inc_r (U t) - inc_r (U 0) = ∫ τ in (0 : ℝ)..t, inc_r1 (f τ) :=
      tendsto_nhds_unique (hlhs_lim.congr fun k ↦ hfk_eq k) hrhs_lim
    rw [map_sub]
    dsimp only [inc_r, inc_r1] at hlim_eq ⊢
    simpa only [inclusion_inclusion_wp] using hlim_eq
  let g : ℝ → H^{s - 1}(ℝ, ℂ) := fun τ ↦ f (max 0 (min τ T))
  have hg_cont : Continuous g := by
    refine hf_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun τ ↦ ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  intro t ht
  have hd_g := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hd_within : HasDerivWithinAt
      (fun u ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U 0) +
        ∫ τ in (0 : ℝ)..u, g τ) (g t) (Set.Ico 0 T) t :=
    (hd_g.const_add _).hasDerivWithinAt
  have hgt : g t = f t := by
    dsimp only [g]
    rw [min_eq_left ht.2.le, max_eq_right ht.1]
  rw [hgt] at hd_within
  refine hd_within.congr (fun u hu ↦ ?_) ?_
  · have hcc : u ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hu
    have hint_gf : ∫ τ in (0 : ℝ)..u, g τ = ∫ τ in (0 : ℝ)..u, f τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hu.1] at hτ
      dsimp only [g]
      rw [min_eq_left (hτ.2.trans hu.2.le), max_eq_right hτ.1]
    rw [hint_gf, ← hint_eq u hcc, add_sub_cancel]
  · have hcc : t ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht
    have hint_gf : ∫ τ in (0 : ℝ)..t, g τ = ∫ τ in (0 : ℝ)..t, f τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hτ
      dsimp only [g]
      rw [min_eq_left (hτ.2.trans ht.2.le), max_eq_right hτ.1]
    rw [hint_gf, ← hint_eq t hcc, add_sub_cancel]

/-! ### 3. Hakkaev–Kirchev and Lai–Wu Local Existence and Uniqueness Theorems -/

/-- **Hakkaev–Kirchev (2005) and Lai–Wu (2010) local existence theorem**: for every integer `n ≥ 1`,
every Sobolev exponent `s > 3 / 2`, and every initial datum `u₀ : RealFracSobolev ℝ s`, there exist
a positive time horizon `T > 0` and a strong Sobolev solution `IsSolution n s T u` whose initial
slice `u 0` agrees everywhere with the continuous representative of `u₀`. -/
theorem hakkaevKirchev_laiWu_localExistence {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    (u₀ : RealFracSobolev ℝ s) :
    ∃ T : ℝ, ∃ u : ℝ → ℝ → ℝ, IsSolution n s T u ∧
      ∀ x : ℝ, u 0 x = toZeroAtInfty (finrank_real_lt_two_mul
        (one_half_lt_of_three_halves_lt hs)) u₀ x := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs1_nn : (0 : ℝ) ≤ s - 1 := by linarith
  have hgt_s : (Module.finrank ℝ ℝ : ℝ) < 2 * s :=
    finrank_real_lt_two_mul (one_half_lt_of_three_halves_lt hs)
  have hgt_s1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) :=
    finrank_real_lt_two_mul (by linarith)
  obtain ⟨R, _Φ, T, u_seq, U, hR_pos, _hΦ_pos, hT_pos, hu0, hu_cont, hu_deriv, hu_bd, hu_real,
    hU0, hU_bd, _hU_E, hU_real, hunif⟩ :=
    exists_ch_mollified_limit hn hs (dir := 1) (by norm_num) (besselConj_toBessel hs0 u₀)
  have hU_cont : ContinuousOn U (Set.Icc 0 T) :=
    continuousOn_ch_mollified_limit hn hs hR_pos hT_pos hu_cont hu_deriv hu_bd hu_real
      hU_bd hU_real hunif
  have hU_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U τ))
        (chRhsSub1 n hn hs 1 0 (U t)) (Set.Ico 0 T) t :=
    hasDerivWithinAt_ch_mollified_limit hn hs hR_pos hT_pos
      (fun k ↦ (hu0 k).trans hU0.symm) hu_cont hu_deriv hu_bd hU_cont hU_bd
      (fun t ht ↦ hunif.tendsto_at ht)
  let U_real : ℝ → RealFracSobolev ℝ s := fun t ↦ besselToRealFrac hs0 (U t)
  let U'_real : ℝ → RealFracSobolev ℝ (s - 1) :=
    fun t ↦ besselToRealFrac hs1_nn (chRhsSub1 n hn hs 1 0 (U t))
  let u : ℝ → ℝ → ℝ := fun t x ↦ toZeroAtInfty hgt_s (U_real t) x
  have hU_real_cont : ContinuousOn U_real (Set.Ico 0 T) :=
    ((besselToRealFrac hs0).continuous.comp_continuousOn hU_cont).mono Set.Ico_subset_Icc_self
  have hU'_real_cont : ContinuousOn U'_real (Set.Ico 0 T) :=
    (((besselToRealFrac hs1_nn).continuous.comp
      (continuous_chRhsSub1 n hn hs 1 0)).comp_continuousOn hU_cont).mono
      Set.Ico_subset_Icc_self
  have hU_real_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt
        (fun τ ↦ FractionalSobolev.inclusion (sub_le_self s zero_le_one) (U_real τ))
        (U'_real t) (Set.Ico 0 T) t := fun t ht ↦ by
    have hd := (besselToRealFrac hs1_nn).hasFDerivAt.comp_hasDerivWithinAt t (hU_deriv t ht)
    have hfun : (fun τ ↦ besselToRealFrac hs1_nn
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U τ))) =
        fun τ ↦ FractionalSobolev.inclusion (sub_le_self s zero_le_one) (U_real τ) :=
      funext fun τ ↦ (inclusion_besselToRealFrac hs1_nn (sub_le_self s zero_le_one) (U τ)).symm
    simpa only [Function.comp_def, hfun, U'_real] using hd
  have hpde : ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
      toZeroAtInfty hgt_s1 (U'_real t) x =
        -(u t x ^ n * deriv (u t) x + nonlocalForcing n (u t) (deriv (u t)) x) := fun t ht x ↦ by
    have htoB : (U_real t).toBessel = U t :=
      toBessel_besselToRealFrac_of_conj_eq hs0 (hU_real t (Set.Ico_subset_Icc_self ht))
    have hval := toZeroAtInftyCLM_chRhsSub1_zero_toBessel_apply n hn hs 1 (U_real t) x
    rw [htoB, one_mul] at hval
    have hre := toZeroAtInfty_besselToRealFrac_apply hgt_s1 (chRhsSub1 n hn hs 1 0 (U t)) x
    dsimp only [U'_real]
    rw [hre, hval, Complex.ofReal_re]
  refine ⟨T, u, ?_, fun x ↦ ?_⟩
  · rw [isSolution_iff]
    exact ⟨hn, hT_pos, hs, U_real, U'_real, hU_real_cont, hU'_real_cont, hU_real_deriv,
      fun _ _ _ ↦ rfl, hpde⟩
  · dsimp only [u, U_real]
    rw [hU0, besselToRealFrac_toBessel]

/-- **Hakkaev–Kirchev (2005) and Lai–Wu (2010) common-horizon uniqueness theorem**: any two strong
Sobolev solutions `IsSolution n s T₁ u₁` and `IsSolution n s T₂ u₂` agreeing everywhere at `t = 0`
coincide everywhere on `Ico 0 (min T₁ T₂) × ℝ`. -/
theorem hakkaevKirchev_laiWu_uniqueness {n : ℕ} {s T₁ T₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsSolution n s T₁ u₁) (hu₂ : IsSolution n s T₂ u₂)
    (h0 : ∀ x : ℝ, u₁ 0 x = u₂ 0 x) :
    ∀ t ∈ Ico 0 (min T₁ T₂), ∀ x : ℝ, u₁ t x = u₂ t x :=
  ch_uniqueness_isSolution hu₁ hu₂ h0

/-! ### 4. Cauchy Problem Corollaries -/

/-- Combined local well-posedness in `RealFracSobolev ℝ s` (`n ≥ 1`, `s > 3 / 2`): existence of a
local strong Sobolev solution matching `u₀` in `H^s(ℝ)` at `t = 0` together with uniqueness on
every shared existence interval `[0, min T T')`. -/
theorem hakkaevKirchev_laiWu_localWellPosedness {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    (u₀ : RealFracSobolev ℝ s) :
    ∃ T : ℝ, ∃ u : ℝ → ℝ → ℝ, ∃ hu : IsSolution n s T u,
      hu.sobolevCurve 0 = u₀ ∧
      (∀ x : ℝ, u 0 x = toZeroAtInfty (finrank_real_lt_two_mul
        (one_half_lt_of_three_halves_lt hs)) u₀ x) ∧
      ∀ {T' : ℝ} {u' : ℝ → ℝ → ℝ} (hu' : IsSolution n s T' u'),
        (∀ x : ℝ, u' 0 x = u 0 x) →
          ∀ t ∈ Ico 0 (min T T'),
            hu'.sobolevCurve t = hu.sobolevCurve t ∧ ∀ x : ℝ, u' t x = u t x := by
  obtain ⟨T, u, hu, h0⟩ := hakkaevKirchev_laiWu_localExistence hn hs u₀
  refine ⟨T, u, hu, hu.sobolevCurve_eq_of_eq ⟨le_rfl, hu.pos_horizon⟩ h0, h0,
    fun {T' u'} hu' h0' t ht ↦ ?_⟩
  have hpt : ∀ x : ℝ, u' t x = u t x :=
    hakkaevKirchev_laiWu_uniqueness hu' hu h0' t
      ⟨ht.1, by rw [min_comm]; exact ht.2⟩
  refine ⟨hu'.sobolevCurve_eq_of_eq ⟨ht.1, ht.2.trans_le (min_le_right T T')⟩ fun x ↦ ?_, hpt⟩
  rw [hpt x, hu.slice_eq_toZeroAtInfty ⟨ht.1, ht.2.trans_le (min_le_left T T')⟩ x]

/-- Local strong Sobolev solution starting from any continuous profile `f ∈ realSobolevFunctions ℝ
s 2` (`n ≥ 1`, `s > 3 / 2`). -/
theorem exists_isSolution_of_realSobolevFunction {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {f : ℝ → ℝ} (hf : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    ∃ T : ℝ, ∃ u : ℝ → ℝ → ℝ, IsSolution n s T u ∧ ∀ x : ℝ, u 0 x = f x := by
  obtain ⟨T, u, hu, h0⟩ :=
    hakkaevKirchev_laiWu_localExistence hn hs (ofRealSobolevFunction hf)
  refine ⟨T, u, hu, fun x ↦ (h0 x).trans ?_⟩
  exact toZeroAtInfty_ofRealSobolevFunction (finrank_real_lt_two_mul (by linarith)) hf hcont x

/-- Local strong Sobolev solution starting from `smoothExpTailProfile θ` (`θ > 0`, `n ≥ 1`,
`s > 3 / 2`), equal to `exp (-θ * x)` for `x ≥ 2` and `0` for `x ≤ 1` at `t = 0`. -/
theorem exists_isSolution_smoothExpTail {n : ℕ} (hn : 1 ≤ n) {s θ : ℝ} (hs : 3 / 2 < s)
    (hθ : 0 < θ) :
    ∃ T : ℝ, ∃ u : ℝ → ℝ → ℝ, IsSolution n s T u ∧
      (∀ x : ℝ, u 0 x = smoothExpTailProfile θ x) ∧
      (∀ x : ℝ, 2 ≤ x → u 0 x = Real.exp (-θ * x)) ∧
      (∀ x : ℝ, x ≤ 1 → u 0 x = 0) := by
  obtain ⟨T, u, hu, h0⟩ := exists_isSolution_of_realSobolevFunction hn hs
    (smoothExpTailProfile_mem_realSobolevFunctions hθ s)
    (contDiff_smoothExpTailProfile θ).continuous
  exact ⟨T, u, hu, h0,
    fun x hx ↦ (h0 x).trans (smoothExpTailProfile_of_two_le hx),
    fun x hx ↦ (h0 x).trans (smoothExpTailProfile_of_le_one hx)⟩

end CamassaHolm
