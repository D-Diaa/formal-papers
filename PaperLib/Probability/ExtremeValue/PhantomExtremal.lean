module

public import PaperLib.Probability.ExtremeValue.Phantom
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Independence.InfinitePi

/-!
# Extremal Index via Phantom Distributions and Regenerative Phantom Laws

Phantom distribution functions sharpen Leadbetter's extremal index (`HasExtremalIndex`) for
dependent real-valued sequences (`Doukhan–Jakubowski–Lang 2015`, Theorem 2.7) and determine the
uniform asymptotic law of partial maxima for processes with regenerative cycle decompositions
(`Rootzén 1988`, Theorem 3.1; `Doukhan–Jakubowski–Lang 2015`, Theorem 3.1).

## Main declarations

* `ProbabilityTheory.cdfRightEndpoint_eq_of_hasPhantomCdf`,
  `ProbabilityTheory.hasExtremalIndex_zero_of_hasPhantomCdf_tendsto_zero`,
  `ProbabilityTheory.hasExtremalIndex_iff_tendsto_survival_ratio_of_hasPhantomCdf`,
  `ProbabilityTheory.hasExtremalIndex_of_hasPhantomCdf_limits`,
  `ProbabilityTheory.tfae_hasExtremalIndex_of_hasPhantomCdf`: common right endpoint, zero-index
  criterion, fixed-`θ` survival-ratio equivalence, explicit power-limit formula, and 3-way `TFAE`.
* `ProbabilityTheory.regenCycleLen`, `ProbabilityTheory.regenWindowMax`,
  `ProbabilityTheory.regenCycleMax`, `ProbabilityTheory.IsRegenerativeCycleSystem`,
  `ProbabilityTheory.tendsto_sSup_prefixMaxProb_sub_cdf_pow_of_regenerative`,
  `ProbabilityTheory.hasPhantomCdf_of_regenerative`,
  `ProbabilityTheory.exists_continuous_hasPhantomCdf_iff_of_regenerative`: regenerative cycle
  lengths and maxima, cycle-system predicate, Rootzén's uniform partial-maximum theorem, and
  equivalence between continuous phantom laws and O'Brien regularity of `Y 1`.
* `ProbabilityTheory.hasPhantomCdf_iid_expMeasure`,
  `ProbabilityTheory.not_hasPhantomCdf_const_expMeasure`,
  `ProbabilityTheory.not_exists_isOBrienRegular_hasPhantomCdf_const_bernoulli`: positive and
  negative witnesses on `[Nontrivial]` probability carriers.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Extremal Index via Phantom Distribution Functions -/

section ExtremalIndexViaPhantom

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem tendsto_apply_one_of_tendsto_mul_one_sub {G : ℝ → ℝ} {v : ℕ → ℝ} {τ : ℝ}
    (hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ ↦ G (v n)) atTop (𝓝 1) := by
  have hdiv := hmul.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at hdiv
  have hsub : Tendsto (fun n : ℕ ↦ 1 - G (v n)) atTop (𝓝 0) :=
    hdiv.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub

private theorem tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow {G : ℝ → ℝ} (hG : IsCdf G)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {v : ℕ → ℝ}
    (hpow : Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 (-Real.log γ)) ∧
      Tendsto v atTop (cdfRightEndpointLeftFilter G) := by
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 (-Real.log γ)) :=
    (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ hG.mem_Icc (v n))).mp
      (by simpa only [neg_neg, exp_log hγ.1] using hpow)
  have hlt : ∀ᶠ n : ℕ in atTop, G (v n) < 1 := by
    filter_upwards [hmul.eventually (Ioi_mem_nhds (neg_pos.mpr (Real.log_neg hγ.1 hγ.2))),
      eventually_gt_atTop 0] with n hn hn0
    have : 0 < 1 - G (v n) := by nlinarith [(Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)]
    linarith
  exact ⟨hmul, hG.tendsto_cdfRightEndpointLeftFilter_of_tendsto_apply
    (tendsto_apply_one_of_tendsto_mul_one_sub hmul) hlt⟩

private theorem exists_index_sandwich_lt {G : ℝ → ℝ} (hG : IsCdf G) {v : ℕ → ℝ}
    (hG1 : Tendsto (fun n : ℕ ↦ G (v n)) atTop (𝓝 1)) {N : ℕ} {x : ℝ} (hxN : v N < x)
    (hx1 : G x < 1) : ∃ j : ℕ, N ≤ j ∧ v j ≤ x ∧ x < v (j + 1) := by
  have hex : ∃ m : ℕ, N ≤ m ∧ x < v m :=
    let ⟨m, hmN, hGm⟩ := ((eventually_ge_atTop N).and (hG1.eventually (Ioi_mem_nhds hx1))).exists
    ⟨m, hmN, lt_of_not_ge fun hle ↦ hGm.not_ge (hG.monotone hle)⟩
  classical
  have hm := Nat.find_spec hex
  have hm_gt : N < Nat.find hex := lt_of_le_of_ne hm.1 fun heq ↦ hxN.not_gt (heq ▸ hm.2)
  exact ⟨Nat.find hex - 1, Nat.le_sub_one_of_lt hm_gt, le_of_not_gt fun hlt ↦
    Nat.find_min hex (by omega) ⟨Nat.le_sub_one_of_lt hm_gt, hlt⟩,
    by rw [Nat.sub_add_cancel (Nat.one_le_of_lt hm_gt)]; exact hm.2⟩

private theorem rpow_nat_comm {x θ : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ θ) ^ n = (x ^ n) ^ θ := by
  rw [← rpow_natCast _ n, ← rpow_natCast _ n, ← rpow_mul hx, ← rpow_mul hx, mul_comm]

private theorem tendsto_one_sub_rpow_div_one_sub (θ : ℝ) :
    Tendsto (fun y : ℝ ↦ (1 - y ^ θ) / (1 - y)) (𝓝[<] 1) (𝓝 θ) := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ θ) θ 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := θ) (Or.inl one_ne_zero)
  have hcomp : Tendsto (fun y : ℝ ↦ y - 1) (𝓝[<] (1 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun _ hy ↦ sub_neg.mpr hy⟩
    have h0 := (tendsto_id (x := 𝓝 (1 : ℝ))).sub_const 1
    rw [sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
  refine (hd.tendsto_slope_zero_left.comp hcomp).congr'
    (eventually_nhdsWithin_of_forall fun y (hy : y < 1) ↦ ?_)
  dsimp only [Function.comp_apply]; rw [smul_eq_mul, add_sub_cancel, one_rpow]
  field_simp [(sub_neg.mpr hy).ne, (sub_pos.mpr hy).ne']; ring

private theorem tendsto_mul_one_sub_atTop_of_tendsto_ratio_zero {G F : ℝ → ℝ} (hFc : IsCdf F)
    {v : ℕ → ℝ} {c : ℝ} (hc_pos : 0 < c)
    (hmulG : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 c))
    (hv_filtF : Tendsto v atTop (cdfRightEndpointLeftFilter F))
    (hrat : Tendsto (fun x ↦ (1 - G x) / (1 - F x)) (cdfRightEndpointLeftFilter F) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - F (v n))) atTop atTop := by
  rw [tendsto_atTop]; intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [hmulG.eventually (Ioi_mem_nhds (half_lt_self hc_pos)),
    (hrat.comp hv_filtF).eventually (Iio_mem_nhds (div_pos (half_pos hc_pos) hM'_pos)),
    hv_filtF.eventually hFc.eventually_lt_one_cdfRightEndpointLeftFilter] with n hnG hnr hnF
  have h1 : 1 - G (v n) < c / 2 / M' * (1 - F (v n)) := (div_lt_iff₀ (sub_pos.mpr hnF)).mp hnr
  have h2 : c / 2 < c / 2 / M' * ((n : ℝ) * (1 - F (v n))) := by
    linarith [hnG.trans_le (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg n))]
  have h3 : (c / 2) * M' < (c / 2) * ((n : ℝ) * (1 - F (v n))) := by
    have := mul_lt_mul_of_pos_right h2 hM'_pos
    rwa [show c / 2 / M' * ((n : ℝ) * (1 - F (v n))) * M' =
      (c / 2) * ((n : ℝ) * (1 - F (v n))) by field_simp [hM'_pos.ne']] at this
  exact (le_max_left M 1).trans (lt_of_mul_lt_mul_left h3 (half_pos hc_pos).le).le

private theorem one_sub_prefixMaxProb_le_mul {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    (n : ℕ) (x : ℝ) : 1 - prefixMaxProb X P n x ≤ (n : ℝ) * (1 - cdf μ x) := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp hP
  have hnull : NullMeasurableSet {ω | ∀ i < n, X i ω ≤ x} P := by
    rw [show {ω | ∀ i < n, X i ω ≤ x} = ⋂ i ∈ Finset.range n, X i ⁻¹' Iic x by ext ω; simp]
    exact Finset.nullMeasurableSet_biInter _ fun i _ ↦
      (hlaw i).aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  have hterm (i : ℕ) : P.real {ω | x < X i ω} = 1 - cdf μ x := by
    rw [(hlaw i).measureReal_eq (p := fun y ↦ x < y) measurableSet_Ioi,
      Ioi_def, Measure.measureReal_Ioi_eq_one_sub_cdf]
  calc 1 - prefixMaxProb X P n x
      = P.real ({ω | ∀ i < n, X i ω ≤ x})ᶜ := by
        rw [prefixMaxProb_def, measureReal_compl₀ hnull, probReal_univ]
    _ ≤ ∑ i ∈ Finset.range n, P.real {ω | x < X i ω} := by
        rw [show ({ω | ∀ i < n, X i ω ≤ x})ᶜ = ⋃ i ∈ Finset.range n, {ω | x < X i ω} by ext ω; simp]
        exact measureReal_biUnion_finset_le _ _
    _ = (n : ℝ) * (1 - cdf μ x) := by
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Any phantom distribution function `G` of a sequence `X` with common marginal law `μ` has the
same right endpoint as `cdf μ`. -/
theorem cdfRightEndpoint_eq_of_hasPhantomCdf {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    {G : ℝ → ℝ} (hph : HasPhantomCdf X P G) :
    cdfRightEndpoint G = cdfRightEndpoint (cdf μ) := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp hP
  obtain ⟨hGc, hph_lim⟩ := hasPhantomCdf_iff.mp hph
  simp only [cdfRightEndpoint_def]; congr 2; ext x; simp only [mem_ofPred_eq]
  refine ⟨fun hGx ↦ lt_of_le_of_ne (cdf_le_one μ x) fun hFx ↦ ?_,
    fun hFx ↦ lt_of_le_of_ne (hGc.le_one x) fun hGx ↦ ?_⟩
  · have hp1 (n : ℕ) : prefixMaxProb X P n x = 1 := le_antisymm (prefixMaxProb_le_one X P n x) (by
      have := one_sub_prefixMaxProb_le_mul hlaw n x; rw [hFx, sub_self, mul_zero] at this; linarith)
    have hlim1 : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n x - (G x) ^ n) atTop (𝓝 1) := by
      simpa [hp1] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hGc.nonneg x) hGx)
    exact one_ne_zero (tendsto_nhds_unique hlim1 (hph_lim fun _ ↦ x))
  · have hlim1 : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n x) atTop (𝓝 1) := by
      have h := (hph_lim fun _ ↦ x).add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_add] at h; exact h.congr fun n ↦ by simp [hGx]
    have hp_le (n : ℕ) (hn : 1 ≤ n) : prefixMaxProb X P n x ≤ cdf μ x := by
      calc prefixMaxProb X P n x ≤ prefixMaxProb X P 1 x := prefixMaxProb_antitone_nat X P x hn
        _ = cdf μ x := by
            rw [prefixMaxProb_def, show {ω | ∀ i < 1, X i ω ≤ x} = {ω | X 0 ω ≤ x} by ext ω; simp,
              (hlaw 0).measureReal_eq (p := fun y ↦ y ≤ x) measurableSet_Iic, Iic_def, cdf_eq_real]
    exact hFx.not_ge (le_of_tendsto hlim1 ((eventually_ge_atTop 1).mono hp_le))

/-- If `X` admits a CDF `G` as a phantom distribution function, has common marginal law `μ`,
and satisfies `(G (v n)) ^ n → γ ∈ (0, 1)` and `(cdf μ (v n)) ^ n → 0` along a sequence `v`,
then `X` has Leadbetter's extremal index `0`. -/
theorem hasExtremalIndex_zero_of_hasPhantomCdf_tendsto_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    {G : ℝ → ℝ} (hph : HasPhantomCdf X P G) {v : ℕ → ℝ} {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hvG : Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ))
    (hvF : Tendsto (fun n : ℕ ↦ (cdf μ (v n)) ^ n) atTop (𝓝 0)) :
    HasExtremalIndex X P μ 0 := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp hP
  obtain ⟨hGc, hph_lim⟩ := hasPhantomCdf_iff.mp hph
  have hmulG := (tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hGc hγ hvG).1
  have hmulF : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μ (v n))) atTop atTop :=
    (tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop
      (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ (v n), cdf_le_one μ (v n)⟩)).mp hvF
  rw [hasExtremalIndex_iff_forall_lt]
  refine ⟨hP, hlaw, ⟨le_rfl, zero_le_one⟩, fun τ _ u hu ↦ ?_⟩
  rw [neg_zero, zero_mul, exp_zero]
  suffices hGu0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (u n))) atTop (𝓝 0) by
    have hGu1 : Tendsto (fun n : ℕ ↦ (G (u n)) ^ n) atTop (𝓝 1) := by
      simpa only [neg_zero, exp_zero] using (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
        (Eventually.of_forall fun n ↦ hGc.mem_Icc (u n))).mpr hGu0
    simpa only [prefixMaxProb_def, zero_add, sub_add_cancel] using (hph_lim u).add hGu1
  rw [Metric.tendsto_nhds]; intro ε hε
  let c : ℝ := -Real.log γ
  let K : ℕ := ⌈(c + 1) / ε⌉₊ + 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hK_gt : (c + 1) / ε < K := (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  have hdiv_lt : (c + 1) / (K : ℝ) < ε :=
    (div_lt_iff₀ hK_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hK_gt)
  have hm_atTop : Tendsto (fun n : ℕ ↦ K * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.succ_pos _)) tendsto_id
  filter_upwards [eventually_gt_atTop 0, hu.eventually (Iio_mem_nhds (lt_add_one τ)),
    hm_atTop.eventually (hmulG.eventually (Iio_mem_nhds (lt_add_one c))),
    hm_atTop.eventually (hmulF.eventually_gt_atTop ((K : ℝ) * (τ + 1)))]
    with n hn0 hu_lt hvG_lt hvF_gt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hvG_lt' : ((K * n : ℕ) : ℝ) * (1 - G (v (K * n))) < c + 1 := hvG_lt
  have hvF_gt' : (K : ℝ) * (τ + 1) < ((K * n : ℕ) : ℝ) * (1 - cdf μ (v (K * n))) := hvF_gt
  rw [Nat.cast_mul] at hvG_lt' hvF_gt'; rw [survivalFun_def] at hu_lt
  have hF_cmp : cdf μ (v (K * n)) < cdf μ (u n) := by
    have h2 : (K : ℝ) * (n : ℝ) * (1 - cdf μ (u n)) <
        (K : ℝ) * (n : ℝ) * (1 - cdf μ (v (K * n))) := by
      linarith [mul_lt_mul_of_pos_left hu_lt hK_pos]
    linarith [lt_of_mul_lt_mul_left h2 (mul_pos hK_pos hn_pos).le]
  have hv_lt_u : v (K * n) < u n := lt_of_not_ge fun hle ↦ hF_cmp.not_ge (monotone_cdf μ hle)
  have hle_G : (n : ℝ) * (1 - G (u n)) ≤ (c + 1) / (K : ℝ) := by
    calc (n : ℝ) * (1 - G (u n)) ≤ (n : ℝ) * (1 - G (v (K * n))) :=
          mul_le_mul_of_nonneg_left (by linarith [hGc.monotone hv_lt_u.le]) hn_pos.le
      _ ≤ (c + 1) / (K : ℝ) := (le_div_iff₀' hK_pos).mpr (by linarith)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hn_pos.le (sub_nonneg.mpr (hGc.le_one (u n))))]
  exact hle_G.trans_lt hdiv_lt

private theorem tendsto_survival_ratio_iff_isStrictlyTailEquivalent_rpow {G F : ℝ → ℝ}
    (hGc : IsCdf G) (hF : IsOBrienRegular F) (hend : cdfRightEndpoint G = cdfRightEndpoint F)
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x ↦ (1 - G x) / (1 - F x)) (cdfRightEndpointLeftFilter F) (𝓝 θ) ↔
      IsStrictlyTailEquivalent G (fun x ↦ (F x) ^ θ) := by
  obtain ⟨hFc, hF1, _⟩ := isOBrienRegular_iff.mp hF
  have hrpow_rat : Tendsto (fun x ↦ (1 - (F x) ^ θ) / (1 - F x))
      (cdfRightEndpointLeftFilter F) (𝓝 θ) :=
    (tendsto_one_sub_rpow_div_one_sub θ).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hF1, hFc.eventually_lt_one_cdfRightEndpointLeftFilter⟩)
  have hfilt : cdfRightEndpointLeftFilter G = cdfRightEndpointLeftFilter F := by
    simp only [cdfRightEndpointLeftFilter_def, hend]
  rw [isStrictlyTailEquivalent_iff, hfilt]
  refine ⟨fun hlim ↦ ⟨hend.trans (cdfRightEndpoint_rpow hFc hθ).symm, ?_⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  · have hdiv := hrpow_rat.div hlim hθ.ne'
    rw [div_self hθ.ne'] at hdiv; refine hdiv.congr' ?_
    filter_upwards [hFc.eventually_lt_one_cdfRightEndpointLeftFilter,
      hlim.eventually (Ioi_mem_nhds hθ)] with x hxF hx_pos
    have hx_pos' : 0 < (1 - G x) / (1 - F x) := hx_pos
    have hGx_ne : 1 - G x ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hx_pos'; exact lt_irrefl 0 hx_pos'
    change ((1 - F x ^ θ) / (1 - F x)) / ((1 - G x) / (1 - F x)) = (1 - F x ^ θ) / (1 - G x)
    field_simp [(sub_pos.mpr hxF).ne', hGx_ne]
  · have hdiv := hrpow_rat.div heq one_ne_zero
    rw [div_one] at hdiv; refine hdiv.congr' ?_
    filter_upwards [hFc.eventually_lt_one_cdfRightEndpointLeftFilter,
      hfilt ▸ hGc.eventually_lt_one_cdfRightEndpointLeftFilter,
      heq.eventually (Ioi_mem_nhds (zero_lt_one' ℝ))] with x hxF hxG hx_pos
    have hx_pos' : 0 < (1 - F x ^ θ) / (1 - G x) := hx_pos
    have hrpow_ne : 1 - (F x) ^ θ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hx_pos'; exact lt_irrefl 0 hx_pos'
    change ((1 - F x ^ θ) / (1 - F x)) / ((1 - F x ^ θ) / (1 - G x)) = (1 - G x) / (1 - F x)
    field_simp [(sub_pos.mpr hxF).ne', (sub_pos.mpr hxG).ne', hrpow_ne]

/-- **Fixed-`θ` extremal-index identification via survival ratios**: if `X` has O'Brien-regular
marginal law `μ` and admits an O'Brien-regular phantom distribution function `G`, then for every
`θ ∈ [0, 1]`, `HasExtremalIndex X P μ θ` holds iff `(1 - G x) / (1 - cdf μ x) → θ` along
`cdfRightEndpointLeftFilter (cdf μ)`. -/
theorem hasExtremalIndex_iff_tendsto_survival_ratio_of_hasPhantomCdf {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [hP : IsProbabilityMeasure P] {μ : Measure ℝ}
    (hlaw : ∀ i : ℕ, HasLaw (X i) μ P) (hF : IsOBrienRegular (cdf μ)) {G : ℝ → ℝ}
    (hG : IsOBrienRegular G) (hph : HasPhantomCdf X P G) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasExtremalIndex X P μ θ ↔
      Tendsto (fun x ↦ (1 - G x) / (1 - cdf μ x)) (cdfRightEndpointLeftFilter (cdf μ)) (𝓝 θ) := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp hP
  obtain ⟨hGc, _⟩ := isOBrienRegular_iff.mp hG
  obtain ⟨hFc, _, _⟩ := isOBrienRegular_iff.mp hF
  have hend := cdfRightEndpoint_eq_of_hasPhantomCdf hlaw hph
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · constructor
    · intro hext
      obtain ⟨w, _, hwF⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow hFc).mp hF
        (exp (-1)) ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩
      obtain ⟨hmulF_raw, hw_filt⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hFc
        ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩ hwF
      have hmulF : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μ (w n))) atTop (𝓝 1) := by
        simpa [log_exp] using hmulF_raw
      have hmax1 : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (w n)) atTop (𝓝 1) := by
        simpa [prefixMaxProb_def] using (hasExtremalIndex_iff_forall_lt.mp hext).2.2.2 zero_lt_one w
          (hmulF.congr fun n ↦ by rw [survivalFun_def])
      have hmulG : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (w n))) atTop (𝓝 0) :=
        (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
          (Eventually.of_forall fun n ↦ hGc.mem_Icc (w n))).mp
          (by simpa using hmax1.sub ((hasPhantomCdf_iff.mp hph).2 w))
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (((hmulF.eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        (hmulG.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).and
        ((hw_filt.eventually hFc.eventually_lt_one_cdfRightEndpointLeftFilter).and
          (eventually_ge_atTop 1)))
      have hN1 : 1 ≤ N := (hN N le_rfl).2.2
      filter_upwards [hFc.eventually_gt_cdfRightEndpointLeftFilter
          (hFc.coe_lt_cdfRightEndpoint_iff.mpr (hN N le_rfl).2.1),
        hFc.eventually_lt_one_cdfRightEndpointLeftFilter] with x hxN hx1
      obtain ⟨j, hjN, hwk_le, hxk_lt⟩ :=
        exists_index_sandwich_lt hFc (tendsto_apply_one_of_tendsto_mul_one_sub hmulF) hxN hx1
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (zero_lt_one.trans_le (hN1.trans hjN))
      have hm_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hNj := hN j hjN
      have hNm := hN (j + 1) (hjN.trans (Nat.le_succ j))
      have h1Fm_pos : 0 < 1 - cdf μ (w (j + 1)) := sub_pos.mpr hNm.2.1
      have h1Fx_pos : 0 < 1 - cdf μ x := sub_pos.mpr hx1
      have hrat_le : (1 - G x) / (1 - cdf μ x) ≤ (((j + 1 : ℕ) : ℝ) / j) *
          (((j : ℝ) * (1 - G (w j))) / (((j + 1 : ℕ) : ℝ) * (1 - cdf μ (w (j + 1))))) := by
        rw [show (((j + 1 : ℕ) : ℝ) / j) *
              (((j : ℝ) * (1 - G (w j))) / (((j + 1 : ℕ) : ℝ) * (1 - cdf μ (w (j + 1))))) =
            (1 - G (w j)) / (1 - cdf μ (w (j + 1))) by
          field_simp [hj_pos.ne', hm_pos.ne', h1Fm_pos.ne']]
        exact (div_le_div_of_nonneg_right (by linarith [hGc.monotone hwk_le]) h1Fx_pos.le).trans
          (div_le_div_of_nonneg_left (sub_nonneg.mpr (hGc.le_one _)) h1Fm_pos
            (by linarith [hFc.monotone hxk_lt.le]))
      have hmj_le : ((j + 1 : ℕ) : ℝ) / j ≤ 2 := by
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hN1.trans hjN
        rw [Nat.cast_add, Nat.cast_one, add_div, div_self hj_pos.ne']
        linarith [div_le_one_of_le₀ hj1 hj_pos.le]
      have hfrac_lt : ((j : ℝ) * (1 - G (w j))) / (((j + 1 : ℕ) : ℝ) * (1 - cdf μ (w (j + 1)))) <
          (ε / 4) / (1 / 2) :=
        (div_lt_div_of_pos_right hNj.1.2 (mul_pos hm_pos h1Fm_pos)).trans_le
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hNm.1.1.le)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hGc.le_one x)) h1Fx_pos.le)]
      calc (1 - G x) / (1 - cdf μ x)
          ≤ 2 * (((j : ℝ) * (1 - G (w j))) / (((j + 1 : ℕ) : ℝ) * (1 - cdf μ (w (j + 1))))) :=
            hrat_le.trans (mul_le_mul_of_nonneg_right hmj_le
              (div_nonneg (mul_nonneg hj_pos.le (sub_nonneg.mpr (hGc.le_one _)))
                (mul_pos hm_pos h1Fm_pos).le))
        _ < 2 * ((ε / 4) / (1 / 2)) := mul_lt_mul_of_pos_left hfrac_lt two_pos
        _ = ε := by ring
    · intro hrat0
      obtain ⟨v, _, hvG⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow hGc).mp hG
        (1 / 2) ⟨by norm_num, by norm_num⟩
      obtain ⟨hmulG, hv_filtG⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hGc
        ⟨by norm_num, by norm_num⟩ hvG
      have hfilt : cdfRightEndpointLeftFilter G = cdfRightEndpointLeftFilter (cdf μ) := by
        simp only [cdfRightEndpointLeftFilter_def, hend]
      have hmulF_atTop := tendsto_mul_one_sub_atTop_of_tendsto_ratio_zero hFc
        (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) hmulG (hfilt ▸ hv_filtG) hrat0
      exact hasExtremalIndex_zero_of_hasPhantomCdf_tendsto_zero hlaw hph ⟨by norm_num, by norm_num⟩
        hvG ((tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop
          (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ (v n), cdf_le_one μ (v n)⟩)).mpr hmulF_atTop)
  · rw [hasExtremalIndex_iff_hasPhantomCdf_rpow hlaw hF ⟨hθ_pos, hθ.2⟩,
      hasPhantomCdf_iff_of_isOBrienRegular hG hph (hFc.rpow hθ_pos),
      tendsto_survival_ratio_iff_isStrictlyTailEquivalent_rpow hGc hF hend hθ_pos]
    exact ⟨And.right, fun heq ↦ ⟨(isOBrienRegular_rpow_iff hFc hθ_pos).mpr hF, heq⟩⟩

/-- **Extremal-index value identification from power limits**: if `X` has marginal law `μ`, admits
a phantom distribution function `G`, and along a sequence `v : ℕ → ℝ` satisfies
`(G (v n)) ^ n → γ ∈ (0, 1)` and `(cdf μ (v n)) ^ n → γ' ∈ [0, 1)`, then `X` has Leadbetter's
extremal index `if γ' = 0 then 0 else Real.log γ / Real.log γ'`. -/
theorem hasExtremalIndex_of_hasPhantomCdf_limits {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    {G : ℝ → ℝ} (hph : HasPhantomCdf X P G) {v : ℕ → ℝ}
    {γ γ' : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hγ' : γ' ∈ Ico (0 : ℝ) 1)
    (hvG : Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ))
    (hvF : Tendsto (fun n : ℕ ↦ (cdf μ (v n)) ^ n) atTop (𝓝 γ')) :
    HasExtremalIndex X P μ (if γ' = 0 then 0 else Real.log γ / Real.log γ') := by
  by_cases hγ'0 : γ' = 0
  · rw [ite_eq_left hγ'0]
    exact hasExtremalIndex_zero_of_hasPhantomCdf_tendsto_zero hlaw hph hγ hvG (hγ'0 ▸ hvF)
  · rw [ite_eq_right hγ'0]
    let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp hP
    obtain ⟨hGc, _⟩ := hasPhantomCdf_iff.mp hph
    have hFc : IsCdf (cdf μ) := isCdf_cdf μ
    have hγ'_pos : 0 < γ' := lt_of_le_of_ne hγ'.1 (Ne.symm hγ'0)
    have hG_reg : IsOBrienRegular G :=
      (isOBrienRegular_iff_exists_tendsto_pow hGc).mpr ⟨γ, hγ, v, hvG⟩
    have hF_reg : IsOBrienRegular (cdf μ) :=
      (isOBrienRegular_iff_exists_tendsto_pow hFc).mpr ⟨γ', ⟨hγ'_pos, hγ'.2⟩, v, hvF⟩
    let θ : ℝ := Real.log γ / Real.log γ'
    have hlogγ' : Real.log γ' < 0 := Real.log_neg hγ'_pos hγ'.2
    have hθ_pos : 0 < θ := div_pos_of_neg_of_neg (Real.log_neg hγ.1 hγ.2) hlogγ'
    have hvFθ : Tendsto (fun n : ℕ ↦ ((cdf μ (v n)) ^ θ) ^ n) atTop (𝓝 γ) := by
      have h1 := ((continuous_id.rpow_const fun _ ↦ Or.inr hθ_pos.le).tendsto γ').comp hvF
      dsimp only [id_eq] at h1
      rw [show γ' ^ θ = γ by
        rw [rpow_def_of_pos hγ'_pos, show Real.log γ' * θ = Real.log γ by
          dsimp [θ]; field_simp [hlogγ'.ne], exp_log hγ.1]] at h1
      exact h1.congr fun n ↦ (rpow_nat_comm (cdf_nonneg μ (v n)) n).symm
    have hph_rpow : HasPhantomCdf X P (fun x ↦ (cdf μ x) ^ θ) :=
      hph.of_isStrictlyTailEquivalent hG_reg (hFc.rpow hθ_pos)
        (isOBrienRegular_and_isStrictlyTailEquivalent_of_tendsto_pow hG_reg
          (hFc.rpow hθ_pos) hγ hvG hvFθ).2
    have hθ_le_one : θ ≤ 1 := by
      by_contra! hgt1
      let τ : ℝ := min (1 / 2) ((θ - 1) / θ ^ 2)
      have hτ_pos : 0 < τ :=
        lt_min (by norm_num) (div_pos (sub_pos.mpr hgt1) (sq_pos_of_pos hθ_pos))
      obtain ⟨u, _, huF⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow hFc).mp hF_reg
        (exp (-τ)) ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩
      have hmulF : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μ (u n))) atTop (𝓝 τ) :=
        (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
          (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ (u n), cdf_le_one μ (u n)⟩)).mp huF
      have huFθ : Tendsto (fun n : ℕ ↦ ((cdf μ (u n)) ^ θ) ^ n) atTop (𝓝 (exp (-θ * τ))) := by
        have h1 := ((continuous_id.rpow_const fun _ ↦ Or.inr hθ_pos.le).tendsto (exp (-τ))).comp huF
        dsimp only [id_eq] at h1; rw [← exp_mul, show -τ * θ = -θ * τ by ring] at h1
        exact h1.congr fun n ↦ (rpow_nat_comm (cdf_nonneg μ (u n)) n).symm
      have hmax_lim : Tendsto (fun n : ℕ ↦ 1 - prefixMaxProb X P n (u n)) atTop
          (𝓝 (1 - exp (-θ * τ))) := by
        have h := ((hasPhantomCdf_iff.mp hph_rpow).2 u).add huFθ
        rw [zero_add] at h
        exact (tendsto_const_nhds (x := (1 : ℝ))).sub (h.congr fun _ ↦ sub_add_cancel _ _)
      have hle_lim : 1 - exp (-θ * τ) ≤ τ :=
        le_of_tendsto_of_tendsto' hmax_lim hmulF fun n ↦ one_sub_prefixMaxProb_le_mul hlaw n (u n)
      have hpos : 0 < 1 + θ * τ := by positivity
      have hexp_quad : exp (-θ * τ) ≤ 1 / (1 + θ * τ) := by
        rw [le_div_iff₀ hpos]
        calc exp (-θ * τ) * (1 + θ * τ) ≤ exp (-θ * τ) * exp (θ * τ) :=
              mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (θ * τ)]) (exp_pos _).le
          _ = 1 := by rw [← exp_add, show -θ * τ + θ * τ = 0 by ring, exp_zero]
      have hgap : τ < 1 - 1 / (1 + θ * τ) := by
        rw [show 1 - 1 / (1 + θ * τ) = θ * τ / (1 + θ * τ) by field_simp [hpos.ne']; ring,
          lt_div_iff₀ hpos]
        have h1 : θ * τ ≤ (θ - 1) / θ := by
          have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) ((θ - 1) / θ ^ 2)) hθ_pos.le
          rwa [show θ * ((θ - 1) / θ ^ 2) = (θ - 1) / θ by field_simp [hθ_pos.ne']] at this
        nlinarith [h1.trans_lt (div_lt_self (sub_pos.mpr hgt1) hgt1)]
      linarith
    exact hasExtremalIndex_of_hasPhantomCdf_rpow hlaw ⟨hθ_pos, hθ_le_one⟩ hph_rpow

/-- **Three-way characterization of the extremal index via phantom distribution functions**: for a
sequence `X` with O'Brien-regular common marginal law `μ` admitting an O'Brien-regular phantom
distribution function `G`, the following are equivalent: (1) `X` has extremal index `θ ∈ [0, 1]`;
(2) `(1 - G x) / (1 - cdf μ x)` converges to `θ ∈ [0, 1]` along
`cdfRightEndpointLeftFilter (cdf μ)`; (3) there exist monotone `v → cdfRightEndpoint (cdf μ)`,
`γ ∈ (0, 1)`, `γ' ∈ [0, 1)` with `(G (v n)) ^ n → γ` and `(cdf μ (v n)) ^ n → γ'`. -/
theorem tfae_hasExtremalIndex_of_hasPhantomCdf {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    (hF : IsOBrienRegular (cdf μ)) {G : ℝ → ℝ} (hG : IsOBrienRegular G)
    (hph : HasPhantomCdf X P G) :
    List.TFAE [
      ∃ θ ∈ Icc (0 : ℝ) 1, HasExtremalIndex X P μ θ,
      ∃ θ ∈ Icc (0 : ℝ) 1,
        Tendsto (fun x ↦ (1 - G x) / (1 - cdf μ x)) (cdfRightEndpointLeftFilter (cdf μ)) (𝓝 θ),
      ∃ (v : ℕ → ℝ) (γ γ' : ℝ), Monotone v ∧
        Tendsto (fun n ↦ (v n : EReal)) atTop (𝓝 (cdfRightEndpoint (cdf μ))) ∧
        γ ∈ Ioo (0 : ℝ) 1 ∧ γ' ∈ Ico (0 : ℝ) 1 ∧
        Tendsto (fun n ↦ (G (v n)) ^ n) atTop (𝓝 γ) ∧
        Tendsto (fun n ↦ (cdf μ (v n)) ^ n) atTop (𝓝 γ')] := by
  tfae_have 1 ↔ 2 := exists_congr fun θ ↦ and_congr_right fun hθ ↦
    hasExtremalIndex_iff_tendsto_survival_ratio_of_hasPhantomCdf hlaw hF hG hph hθ
  tfae_have 3 → 1
  | ⟨v, γ, γ', _, _, hγ, hγ', hvG, hvF⟩ => by
      have hext := hasExtremalIndex_of_hasPhantomCdf_limits hlaw hph hγ hγ' hvG hvF
      exact ⟨_, (hasExtremalIndex_iff.mp hext).2.2.1, hext⟩
  tfae_have 2 → 3
  | ⟨θ, hθ, hrat⟩ => by
      obtain ⟨hGc, _⟩ := isOBrienRegular_iff.mp hG
      obtain ⟨hFc, _, _⟩ := isOBrienRegular_iff.mp hF
      have hend := cdfRightEndpoint_eq_of_hasPhantomCdf hlaw hph
      obtain ⟨v, hv_mono, hvG⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow hGc).mp hG
        (1 / 2) ⟨by norm_num, by norm_num⟩
      obtain ⟨hmulG, hv_filtG⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hGc
        ⟨by norm_num, by norm_num⟩ hvG
      have hv_filtG' : Tendsto v atTop (comap ((↑) : ℝ → EReal) (𝓝[<] (cdfRightEndpoint G))) := by
        rwa [cdfRightEndpointLeftFilter_def] at hv_filtG
      have hv_ereal : Tendsto (fun n ↦ (v n : EReal)) atTop (𝓝 (cdfRightEndpoint (cdf μ))) :=
        hend ▸ (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hv_filtG')).1
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · have hfilt : cdfRightEndpointLeftFilter G = cdfRightEndpointLeftFilter (cdf μ) := by
          simp only [cdfRightEndpointLeftFilter_def, hend]
        have hmulF := tendsto_mul_one_sub_atTop_of_tendsto_ratio_zero hFc
          (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) hmulG (hfilt ▸ hv_filtG) hrat
        have hvF0 := (tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop
          (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ (v n), cdf_le_one μ (v n)⟩)).mpr hmulF
        exact ⟨v, 1 / 2, 0, hv_mono, hv_ereal, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_lt_one⟩,
          hvG, hvF0⟩
      · have heq := (tendsto_survival_ratio_iff_isStrictlyTailEquivalent_rpow hGc hF hend
          hθ_pos).mp hrat
        have hdiff : Tendsto (fun n : ℕ ↦ ((cdf μ (v n)) ^ θ) ^ n - (G (v n)) ^ n) atTop (𝓝 0) :=
          squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact le_csSup (bddAbove_range_abs_pow_sub hGc (hFc.rpow hθ_pos) n) ⟨v n, rfl⟩)
            (heq.tendsto_sSup_abs_pow_sub hGc (hFc.rpow hθ_pos))
        have hvFθ : Tendsto (fun n : ℕ ↦ ((cdf μ (v n)) ^ θ) ^ n) atTop (𝓝 (1 / 2)) := by
          simpa using hdiff.add hvG
        have hvF : Tendsto (fun n : ℕ ↦ (cdf μ (v n)) ^ n) atTop (𝓝 ((1 / 2 : ℝ) ^ θ⁻¹)) := by
          refine (((continuous_id.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hθ_pos).le).tendsto
            (1 / 2)).comp hvFθ).congr fun n ↦ ?_
          dsimp only [Function.comp_apply, id_eq]; rw [rpow_nat_comm (cdf_nonneg μ (v n)) n,
            ← rpow_mul (pow_nonneg (cdf_nonneg μ (v n)) n), mul_inv_cancel₀ hθ_pos.ne', rpow_one]
        exact ⟨v, 1 / 2, (1 / 2 : ℝ) ^ θ⁻¹, hv_mono, hv_ereal, ⟨by norm_num, by norm_num⟩,
          ⟨(rpow_pos_of_pos (by norm_num) _).le,
            rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hθ_pos)⟩, hvG, hvF⟩
  tfae_finish

end ExtremalIndexViaPhantom

/-! ### 2. Phantom Distributions for Regenerative Processes -/

section RegenerativeCycleDefs

/-- Consecutive regeneration cycle lengths: `regenCycleLen S 0 ω = S 0 ω` and
`regenCycleLen S (k + 1) ω = S (k + 1) ω - S k ω`. -/
def regenCycleLen {Ω : Type*} (S : ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0, ω => S 0 ω
  | k + 1, ω => S (k + 1) ω - S k ω

/-- Zeroth regeneration cycle length `regenCycleLen S 0 ω = S 0 ω`. -/
@[simp, grind =]
theorem regenCycleLen_zero {Ω : Type*} (S : ℕ → Ω → ℕ) (ω : Ω) :
    regenCycleLen S 0 ω = S 0 ω := (rfl)

/-- Successor regeneration cycle length `regenCycleLen S (k + 1) ω = S (k + 1) ω - S k ω`. -/
@[simp, grind =]
theorem regenCycleLen_succ {Ω : Type*} (S : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    regenCycleLen S (k + 1) ω = S (k + 1) ω - S k ω := (rfl)

/-- Maximum of `X j ω` over `a ≤ j < b`, defaulting to `0` when `b ≤ a`. -/
def regenWindowMax {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) : ℝ :=
  if h : a < b then (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ X j ω) else 0

/-- Definitional unfolding of `ProbabilityTheory.regenWindowMax`. -/
theorem regenWindowMax_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) :
    regenWindowMax X a b ω =
      if h : a < b then (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ X j ω)
      else 0 := (rfl)

/-- On a non-empty window `a < b`, `regenWindowMax X a b ω` equals the `Finset.Ico a b` maximum. -/
@[simp, grind =]
theorem regenWindowMax_of_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {a b : ℕ} (h : a < b) (ω : Ω) :
    regenWindowMax X a b ω =
      (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ X j ω) :=
  dite_eq_left h

/-- On an empty window `b ≤ a`, `regenWindowMax X a b ω = 0`. -/
@[simp, grind =]
theorem regenWindowMax_of_le {Ω : Type*} {X : ℕ → Ω → ℝ} {a b : ℕ} (h : b ≤ a) (ω : Ω) :
    regenWindowMax X a b ω = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- Regeneration cycle maxima: `regenCycleMax X S 0 ω = max_{0 ≤ j < S 0 ω} X j ω` and
`regenCycleMax X S (k + 1) ω = max_{S k ω ≤ j < S (k + 1) ω} X j ω`. -/
def regenCycleMax {Ω : Type*} (X : ℕ → Ω → ℝ) (S : ℕ → Ω → ℕ) : ℕ → Ω → ℝ
  | 0, ω => regenWindowMax X 0 (S 0 ω) ω
  | k + 1, ω => regenWindowMax X (S k ω) (S (k + 1) ω) ω

/-- Zeroth regeneration cycle maximum `regenCycleMax X S 0 ω = regenWindowMax X 0 (S 0 ω) ω`. -/
@[simp, grind =]
theorem regenCycleMax_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (S : ℕ → Ω → ℕ) (ω : Ω) :
    regenCycleMax X S 0 ω = regenWindowMax X 0 (S 0 ω) ω := (rfl)

/-- Successor regeneration cycle maximum `regenCycleMax X S (k + 1) ω`. -/
@[simp, grind =]
theorem regenCycleMax_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (S : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    regenCycleMax X S (k + 1) ω = regenWindowMax X (S k ω) (S (k + 1) ω) ω := (rfl)

private theorem regen_prefix_max_iff_cycles {Ω : Type*} {X : ℕ → Ω → ℝ} {S : ℕ → Ω → ℕ}
    {Y : ℕ → Ω → ℝ} {ω : Ω} (h0 : 0 < S 0 ω) (hsm : StrictMono (fun k ↦ S k ω))
    (hY : ∀ k : ℕ, Y k ω = regenCycleMax X S k ω) (k : ℕ) (x : ℝ) :
    (∀ i < S k ω, X i ω ≤ x) ↔ ∀ j ≤ k, Y j ω ≤ x := by
  induction k with
  | zero =>
    have hY0 : Y 0 ω = (Finset.Ico 0 (S 0 ω)).sup' (Finset.nonempty_Ico.mpr h0)
        (fun i ↦ X i ω) := by rw [hY 0, regenCycleMax_zero, regenWindowMax_of_lt h0]
    simp [hY0, Finset.sup'_le_iff]
  | succ k ih =>
    have hlt_k : S k ω < S (k + 1) ω := hsm (Nat.lt_succ_self k)
    have hYk1 : Y (k + 1) ω = (Finset.Ico (S k ω) (S (k + 1) ω)).sup'
        (Finset.nonempty_Ico.mpr hlt_k) (fun i ↦ X i ω) := by
      rw [hY (k + 1), regenCycleMax_succ, regenWindowMax_of_lt hlt_k]
    refine ⟨fun hall j hj ↦ ?_, fun hall i hi ↦ ?_⟩
    · rcases Nat.of_le_succ hj with hjk | rfl
      · exact (ih.mp fun i hi ↦ hall i (hi.trans hlt_k)) j hjk
      · rw [hYk1, Finset.sup'_le_iff]; exact fun i hi ↦ hall i (Finset.mem_Ico.mp hi).2
    · by_cases hik : i < S k ω
      · exact ih.mpr (fun j hj ↦ hall j (Nat.le_succ_of_le hj)) i hik
      · have hle := hall (k + 1) le_rfl; rw [hYk1, Finset.sup'_le_iff] at hle
        exact hle i (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hik, hi⟩)

private theorem regen_sum_cycleLen_eq {Ω : Type*} {S : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ} {ω : Ω}
    (hsm : StrictMono (fun k ↦ S k ω)) (hW : ∀ k : ℕ, W k ω = regenCycleLen S k ω) (k : ℕ) :
    S k ω = W 0 ω + ∑ i ∈ Finset.range k, W (i + 1) ω := by
  induction k with
  | zero => simp [hW 0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, hW (k + 1), regenCycleLen_succ,
      Nat.add_sub_of_le (hsm (Nat.lt_succ_self k)).le]

private theorem rpow_sub_rpow_le_div {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : p ^ a - p ^ b ≤ (b - a) / a := by
  have hb : 0 < b := ha.trans_le hab
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [zero_rpow ha.ne', zero_rpow hb.ne', sub_zero]; exact div_nonneg (sub_nonneg.mpr hab) ha.le
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp [div_nonneg (sub_nonneg.mpr hab) ha.le]
  let t : ℝ := -Real.log p
  have h1 : p ^ a - p ^ b = exp (-(a * t)) * (1 - exp (-((b - a) * t))) := by
    rw [rpow_def_of_pos hp_pos, rpow_def_of_pos hp_pos, mul_sub, mul_one, ← exp_add]
    congr 2 <;> (dsimp [t]; ring)
  have h2 : 1 - exp (-((b - a) * t)) ≤ (b - a) * t := by
    linarith [add_one_le_exp (-((b - a) * t))]
  have h3 : (a * t) * exp (-(a * t)) ≤ 1 := by
    calc (a * t) * exp (-(a * t)) ≤ exp (a * t) * exp (-(a * t)) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (a * t)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc p ^ a - p ^ b = exp (-(a * t)) * (1 - exp (-((b - a) * t))) := h1
    _ ≤ exp (-(a * t)) * ((b - a) * t) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = ((b - a) / a) * ((a * t) * exp (-(a * t))) := by field_simp [ha.ne']
    _ ≤ ((b - a) / a) * 1 := mul_le_mul_of_nonneg_left h3 (div_nonneg (sub_nonneg.mpr hab) ha.le)
    _ = (b - a) / a := mul_one _

end RegenerativeCycleDefs

section RegenerativePhantom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `IsRegenerativeCycleSystem X P S W Y` states that `(S, W, Y)` forms a regenerative cycle
decomposition of `X : ℕ → Ω → ℝ` under `P`:
almost surely `0 < S 0 ω` and `S · ω` is strictly increasing with cycle lengths `W` and cycle
maxima `Y`, the cycle pairs `(W k, Y k)` are mutually independent, and `(W (k + 1), Y (k + 1))`
has the same law as `(W 1, Y 1)` for every `k : ℕ`. -/
def IsRegenerativeCycleSystem (X : ℕ → Ω → ℝ) (P : Measure Ω) (S : ℕ → Ω → ℕ)
    (W : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ) : Prop :=
  (∀ k : ℕ, Measurable (W k)) ∧ (∀ k : ℕ, Measurable (Y k)) ∧
    (∀ᵐ ω ∂P, 0 < S 0 ω ∧ StrictMono (fun k ↦ S k ω) ∧
      (∀ k : ℕ, W k ω = regenCycleLen S k ω) ∧ (∀ k : ℕ, Y k ω = regenCycleMax X S k ω)) ∧
    iIndepFun (fun k ω ↦ (W k ω, Y k ω)) P ∧
    ∀ k : ℕ, IdentDistrib (fun ω ↦ (W (k + 1) ω, Y (k + 1) ω)) (fun ω ↦ (W 1 ω, Y 1 ω)) P P

/-- Definitional unfolding of `ProbabilityTheory.IsRegenerativeCycleSystem`. -/
theorem isRegenerativeCycleSystem_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (S : ℕ → Ω → ℕ)
    (W : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ) :
    IsRegenerativeCycleSystem X P S W Y =
      ((∀ k : ℕ, Measurable (W k)) ∧ (∀ k : ℕ, Measurable (Y k)) ∧
        (∀ᵐ ω ∂P, 0 < S 0 ω ∧ StrictMono (fun k ↦ S k ω) ∧
          (∀ k : ℕ, W k ω = regenCycleLen S k ω) ∧ (∀ k : ℕ, Y k ω = regenCycleMax X S k ω)) ∧
        iIndepFun (fun k ω ↦ (W k ω, Y k ω)) P ∧
        ∀ k : ℕ, IdentDistrib (fun ω ↦ (W (k + 1) ω, Y (k + 1) ω))
          (fun ω ↦ (W 1 ω, Y 1 ω)) P P) := (rfl)

@[simp, grind =]
theorem isRegenerativeCycleSystem_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {S : ℕ → Ω → ℕ}
    {W : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} :
    IsRegenerativeCycleSystem X P S W Y ↔
      (∀ k : ℕ, Measurable (W k)) ∧ (∀ k : ℕ, Measurable (Y k)) ∧
        (∀ᵐ ω ∂P, 0 < S 0 ω ∧ StrictMono (fun k ↦ S k ω) ∧
          (∀ k : ℕ, W k ω = regenCycleLen S k ω) ∧ (∀ k : ℕ, Y k ω = regenCycleMax X S k ω)) ∧
        iIndepFun (fun k ω ↦ (W k ω, Y k ω)) P ∧
        ∀ k : ℕ, IdentDistrib (fun ω ↦ (W (k + 1) ω, Y (k + 1) ω))
          (fun ω ↦ (W 1 ω, Y 1 ω)) P P := Iff.rfl

/-- In any regenerative cycle system with integrable post-zero cycle length `W 1`, the expected
cycle length satisfies `1 ≤ ∫ ω, (W 1 ω : ℝ) ∂P`. -/
theorem IsRegenerativeCycleSystem.one_le_integral_cycleLen {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hreg : IsRegenerativeCycleSystem X P S W Y)
    (hint : Integrable (fun ω ↦ (W 1 ω : ℝ)) P) :
    1 ≤ ∫ ω, (W 1 ω : ℝ) ∂P := by
  have hae : ∀ᵐ ω ∂P, (1 : ℝ) ≤ (W 1 ω : ℝ) :=
    hreg.2.2.1.mono fun ω ⟨_, hsm, hW, _⟩ ↦ by
      have hpos : 1 ≤ W 1 ω := by
        rw [hW 1, regenCycleLen_succ]; exact Nat.sub_pos_of_lt (hsm Nat.zero_lt_one)
      exact_mod_cast hpos
  simpa using integral_mono_ae (integrable_const (1 : ℝ)) hint hae

/-- In any regenerative cycle system with integrable `W 1`, `0 < ∫ ω, (W 1 ω : ℝ) ∂P`. -/
theorem IsRegenerativeCycleSystem.integral_cycleLen_pos {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hreg : IsRegenerativeCycleSystem X P S W Y)
    (hint : Integrable (fun ω ↦ (W 1 ω : ℝ)) P) :
    0 < ∫ ω, (W 1 ω : ℝ) ∂P :=
  zero_lt_one.trans_le (hreg.one_le_integral_cycleLen hint)

private theorem measureReal_subset_add₃ (P : Measure Ω) [IsProbabilityMeasure P]
    {A B C D : Set Ω} (hsub : A ⊆ (B ∪ C) ∪ D) :
    P.real A ≤ P.real B + P.real C + P.real D := by
  linarith [measureReal_mono hsub (measure_ne_top P _),
    measureReal_union_le (μ := P) (B ∪ C) D, measureReal_union_le (μ := P) B C]

private theorem measureReal_subset_add₄ (P : Measure Ω) [IsProbabilityMeasure P]
    {A B C D E : Set Ω} (hsub : A ⊆ ((B ∪ C) ∪ D) ∪ E) :
    P.real A ≤ P.real B + P.real C + P.real D + P.real E := by
  linarith [measureReal_subset_add₃ P hsub, measureReal_union_le (μ := P) B C]

/-- **Rootzén's regenerative uniform maximum approximation**: in a regenerative cycle
system `(S, W, Y)` for `X` under `P` with integrable cycle length `μ = ∫ ω, (W 1 ω : ℝ) ∂P` and
negligible initial cycle `P.real {ω | max_{1 ≤ j ≤ n + 1} Y j ω < Y 0 ω} → 0`,
`sup_{x ∈ ℝ} |prefixMaxProb X P n x - ((cdf (P.map (Y 1)) x) ^ μ⁻¹) ^ n| → 0` as `n → ∞`. -/
theorem tendsto_sSup_prefixMaxProb_sub_cdf_pow_of_regenerative {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hreg : IsRegenerativeCycleSystem X P S W Y)
    (hint : Integrable (fun ω ↦ (W 1 ω : ℝ)) P)
    (hzero : Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.Icc 1 (n + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) (fun j ↦ Y j ω) < Y 0 ω}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦
        |prefixMaxProb X P n x - ((cdf (P.map (Y 1)) x) ^ (∫ ω, (W 1 ω : ℝ) ∂P)⁻¹) ^ n|))
      atTop (𝓝 0) := by
  obtain ⟨hW_meas, hY_meas, hpath_ae, hcyc_indep, hcyc_ident⟩ :=
    isRegenerativeCycleSystem_iff.mp hreg
  let μ : ℝ := ∫ ω, (W 1 ω : ℝ) ∂P
  have hμ_pos : 0 < μ := hreg.integral_cycleLen_pos hint
  let _ : IsProbabilityMeasure (P.map (Y 1)) :=
    ⟨by rw [Measure.map_apply (hY_meas 1) MeasurableSet.univ]; simp⟩
  let FY : ℝ → ℝ := cdf (P.map (Y 1))
  let G : ℝ → ℝ := fun x ↦ (FY x) ^ μ⁻¹
  have hGc : IsCdf G := (isCdf_cdf _).rpow (inv_pos.mpr hμ_pos)
  have hbdd (n : ℕ) : BddAbove (range fun x : ℝ ↦ |prefixMaxProb X P n x - (G x) ^ n|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
    exact abs_le.mpr
      ⟨by linarith [prefixMaxProb_nonneg X P n x,
            pow_le_one₀ (n := n) (hGc.nonneg x) (hGc.le_one x)],
       by linarith [prefixMaxProb_le_one X P n x, pow_nonneg (hGc.nonneg x) n]⟩
  have hY_indep : iIndepFun Y P := hcyc_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hY_ident (k : ℕ) : IdentDistrib (Y (k + 1)) (Y 1) P P := (hcyc_ident k).comp measurable_snd
  have hIcc_prob (k : ℕ) (x : ℝ) :
      P.real {ω | ∀ j ∈ Finset.Icc 1 k, Y j ω ≤ x} = (FY x) ^ k := by
    rw [Measure.real, show {ω | ∀ j ∈ Finset.Icc 1 k, Y j ω ≤ x} =
      ⋂ j ∈ Finset.Icc 1 k, Y j ⁻¹' Iic x by ext ω; simp,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY_indep _ (fun _ _ ↦ measurableSet_Iic),
      ENNReal.toReal_prod]
    have hfac (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : (P (Y j ⁻¹' Iic x)).toReal = FY x := by
      have hj_id : IdentDistrib (Y j) (Y 1) P P := by
        simpa [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1] using hY_ident (j - 1)
      change (P (Y j ⁻¹' Iic x)).toReal = cdf (P.map (Y 1)) x
      rw [← Measure.map_apply (hY_meas j) measurableSet_Iic, hj_id.map_eq, cdf_eq_real]; rfl
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Icc]; simp
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ (W (i + 1) ω : ℝ)
  have hξ_indep : iIndepFun ξ P :=
    (hcyc_indep.precomp Nat.succ_injective).comp (fun _ p ↦ (p.1 : ℝ))
      (fun _ ↦ (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp measurable_fst)
  have hξ_ident (i : ℕ) : IdentDistrib (ξ i) (ξ 0) P P :=
    (hcyc_ident i).comp ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp measurable_fst)
  let Tw (k : ℕ) (ω : Ω) : ℕ := W 0 ω + ∑ i ∈ Finset.range k, W (i + 1) ω
  have hslln_ae : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ (Tw k ω : ℝ) / (k : ℝ)) atTop (𝓝 μ) := by
    filter_upwards [strong_law_ae ξ hint (fun _ _ hij ↦ hξ_indep.indepFun hij) hξ_ident] with ω hω
    have h0 : Tendsto (fun k : ℕ ↦ (W 0 ω : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have havg : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, (W (i + 1) ω : ℝ)) / (k : ℝ))
        atTop (𝓝 μ) := by simpa [ξ, μ, div_eq_inv_mul] using hω
    simpa [Tw, Nat.cast_add, Nat.cast_sum, add_div] using h0.add havg
  have hTw_meas (k : ℕ) : Measurable (fun ω ↦ (Tw k ω : ℝ) / (k : ℝ)) :=
    ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp ((hW_meas 0).add
      (Finset.measurable_sum (Finset.range k) fun i _ ↦ hW_meas (i + 1)))).div_const _
  have hslln_prob (η : ℝ) (hη : 0 < η) :
      Tendsto (fun k : ℕ ↦ P.real {ω | η ≤ |(Tw k ω : ℝ) / (k : ℝ) - μ|}) atTop (𝓝 0) := by
    have hinm := tendstoInMeasure_of_tendsto_ae (fun k ↦ (hTw_meas k).aestronglyMeasurable) hslln_ae
    exact (tendstoInMeasure_iff_measureReal_dist.mp hinm η hη).congr fun _ ↦ by simp [Real.dist_eq]
  let Good : Set Ω := {ω | 0 < S 0 ω ∧ StrictMono (fun k ↦ S k ω) ∧
    (∀ k : ℕ, W k ω = regenCycleLen S k ω) ∧ (∀ k : ℕ, Y k ω = regenCycleMax X S k ω)}
  have hGoodc : P.real Goodᶜ = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mpr (ae_iff.mp hpath_ae)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : 2 * δ ≤ ε / 4 := by linarith [min_le_right (1 / 4) (ε / 8)]
  let k₁ : ℕ → ℕ := fun n ↦ ⌊(1 - δ) * (n : ℝ) / μ⌋₊
  let k₂ : ℕ → ℕ := fun n ↦ ⌈(1 + δ) * (n : ℝ) / μ⌉₊
  have hk₁_atTop : Tendsto k₁ atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (by linarith : 0 < 1 - δ)).atTop_div_const hμ_pos)
  have hk₂_atTop : Tendsto k₂ atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (by linarith : 0 < 1 + δ)).atTop_div_const hμ_pos)
  have hprob_hi : Tendsto (fun n : ℕ ↦ P.real {ω | n < Tw (k₁ n) ω}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      ((hslln_prob (μ * δ / 2) (by positivity)).comp hk₁_atTop)
    filter_upwards [eventually_ge_atTop (⌈4 * μ / (1 - δ)⌉₊ + 1)] with n hn
    dsimp only [Function.comp_apply]
    refine measureReal_mono (fun ω (hω : n < Tw (k₁ n) ω) ↦ ?_) (measure_ne_top P _)
    have hnR : 4 * μ / (1 - δ) < (n : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have harg_gt4 : 4 < (1 - δ) * (n : ℝ) / μ :=
      (lt_div_iff₀ hμ_pos).mpr (by linarith [(div_lt_iff₀ (by linarith : 0 < 1 - δ)).mp hnR])
    have hk₁_pos : 0 < (k₁ n : ℝ) := by
      have : 1 ≤ k₁ n := Nat.le_floor (by linarith)
      exact_mod_cast (show 0 < k₁ n by omega)
    have hk₁_le : (k₁ n : ℝ) ≤ (1 - δ) * (n : ℝ) / μ := Nat.floor_le (by linarith)
    have hn_lt : (n : ℝ) < (Tw (k₁ n) ω : ℝ) := by exact_mod_cast hω
    have hquot : μ / (1 - δ) < (Tw (k₁ n) ω : ℝ) / (k₁ n : ℝ) := by
      rw [div_lt_div_iff₀ (by linarith) hk₁_pos]; nlinarith [(le_div_iff₀ hμ_pos).mp hk₁_le]
    have hgap : μ * δ / 2 ≤ μ / (1 - δ) - μ := by
      rw [show μ / (1 - δ) - μ = μ * δ / (1 - δ) by field_simp [(by linarith : (1 - δ) ≠ 0)]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    change μ * δ / 2 ≤ |(Tw (k₁ n) ω : ℝ) / (k₁ n : ℝ) - μ|
    exact le_trans (by linarith) (le_abs_self _)
  have hprob_lo : Tendsto (fun n : ℕ ↦ P.real {ω | Tw (k₂ n) ω < n}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      ((hslln_prob (μ * δ / 4) (by positivity)).comp hk₂_atTop)
    filter_upwards [eventually_ge_atTop (⌈4 * μ / δ⌉₊ + 1)] with n hn
    dsimp only [Function.comp_apply]
    refine measureReal_mono (fun ω (hω : Tw (k₂ n) ω < n) ↦ ?_) (measure_ne_top P _)
    have hnR : 4 * μ / δ < (n : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hδn : 4 * μ < δ * (n : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp hnR]
    have hn_pos : (0 : ℝ) < n := by nlinarith
    have hk₂_ge : (1 + δ) * (n : ℝ) / μ ≤ (k₂ n : ℝ) := Nat.le_ceil _
    have hk₂_pos : 0 < (k₂ n : ℝ) := lt_of_lt_of_le (by positivity) hk₂_ge
    have hTw_lt : (Tw (k₂ n) ω : ℝ) < (n : ℝ) := by exact_mod_cast hω
    have hquot : (Tw (k₂ n) ω : ℝ) / (k₂ n : ℝ) < μ / (1 + δ) := by
      rw [div_lt_div_iff₀ hk₂_pos (by linarith)]; nlinarith [(div_le_iff₀ hμ_pos).mp hk₂_ge]
    have hgap : μ * δ / 4 ≤ μ - μ / (1 + δ) := by
      rw [show μ - μ / (1 + δ) = μ * δ / (1 + δ) by field_simp [(by linarith : (1 + δ) ≠ 0)]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    change μ * δ / 4 ≤ |(Tw (k₂ n) ω : ℝ) / (k₂ n : ℝ) - μ|
    exact le_trans (by linarith) (neg_le_abs _)
  have hk₂_pred_atTop : Tendsto (fun n : ℕ ↦ k₂ n - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hk₂_atTop (b + 1)
      exact ⟨N, fun n hn ↦ Nat.le_sub_one_of_lt (Nat.lt_of_succ_le (hN n hn))⟩
  filter_upwards [eventually_ge_atTop (⌈4 * μ / δ⌉₊ + 1),
    hprob_hi.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
    hprob_lo.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
    (hzero.comp hk₂_pred_atTop).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))]
    with n hn_big hhi_small hlo_small hz_small
  dsimp only [Function.comp_apply] at hz_small
  have hnR_gt : 4 * μ / δ < (n : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_big)
  have hδn_gt4 : 4 < δ * ((n : ℝ) / μ) := by
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hμ_pos).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hnR_gt])
  have hnμ_gt16 : 16 < (n : ℝ) / μ := by nlinarith
  have hk₂_ge1 : 1 ≤ k₂ n := by
    have h1 : (1 : ℝ) ≤ (k₂ n : ℝ) :=
      (show (1 : ℝ) ≤ (1 + δ) * (n : ℝ) / μ by rw [mul_div_assoc]; nlinarith).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hk₁_pos : 0 < (k₁ n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by
      rw [mul_div_assoc]; nlinarith)))
  have h1δ_nn : 0 ≤ (1 - δ) * (n : ℝ) / μ := by rw [mul_div_assoc]; nlinarith
  have hk₁_le_nμ : (k₁ n : ℝ) ≤ (n : ℝ) / μ :=
    (Nat.floor_le h1δ_nn).trans (by rw [mul_div_assoc]; nlinarith)
  have hnμ_le_k₂ : (n : ℝ) / μ ≤ (k₂ n : ℝ) :=
    (show (n : ℝ) / μ ≤ (1 + δ) * (n : ℝ) / μ by rw [mul_div_assoc]; nlinarith).trans
      (Nat.le_ceil _)
  have hGn_eq (x : ℝ) : (G x) ^ n = (FY x) ^ ((n : ℝ) / μ) := by
    dsimp [G]; rw [← rpow_natCast _ n, ← rpow_mul (cdf_nonneg _ x), inv_mul_eq_div]
  have hk₁_pow_diff (x : ℝ) : (FY x) ^ (k₁ n) - (G x) ^ n ≤ ε / 2 := by
    rw [← rpow_natCast (FY x) (k₁ n), hGn_eq x]
    refine (rpow_sub_rpow_le_div (cdf_nonneg _ x) (cdf_le_one _ x) hk₁_pos hk₁_le_nμ).trans ?_
    have hraw : (1 - δ) * (n : ℝ) / μ - 1 < (k₁ n : ℝ) :=
      Nat.sub_one_lt_floor ((1 - δ) * (n : ℝ) / μ)
    rw [mul_div_assoc] at hraw
    have hquot : ((n : ℝ) / μ - (k₁ n : ℝ)) / (k₁ n : ℝ) ≤ 4 * δ := by
      rw [div_le_iff₀ hk₁_pos]; nlinarith
    linarith
  have hk₂_pow_diff (x : ℝ) : (G x) ^ n - (FY x) ^ (k₂ n) ≤ ε / 4 := by
    rw [← rpow_natCast (FY x) (k₂ n), hGn_eq x]
    refine (rpow_sub_rpow_le_div (cdf_nonneg _ x) (cdf_le_one _ x) (by linarith) hnμ_le_k₂).trans ?_
    have hpos_arg : 0 ≤ (1 + δ) * (n : ℝ) / μ := by rw [mul_div_assoc]; nlinarith
    have hraw : (k₂ n : ℝ) < (1 + δ) * (n : ℝ) / μ + 1 := Nat.ceil_lt_add_one hpos_arg
    rw [mul_div_assoc] at hraw
    have hquot : ((k₂ n : ℝ) - (n : ℝ) / μ) / ((n : ℝ) / μ) ≤ 2 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans (le_csSup (hbdd n) ⟨0, rfl⟩))]
  refine (csSup_le (range_nonempty _) ?_).trans_lt (by linarith : 3 * ε / 4 < ε)
  rintro _ ⟨x, rfl⟩
  have hupper : prefixMaxProb X P n x - (G x) ^ n ≤ 3 * ε / 4 := by
    have hsub : {ω | ∀ i < n, X i ω ≤ x} ⊆
        ({ω | ∀ j ∈ Finset.Icc 1 (k₁ n), Y j ω ≤ x} ∪ {ω | n < Tw (k₁ n) ω}) ∪ Goodᶜ := by
      intro ω hω
      by_cases hG : ω ∈ Good
      · obtain ⟨h0, hsm, hW, hY⟩ := hG
        by_cases hTw : n < Tw (k₁ n) ω
        · exact Or.inl (Or.inr hTw)
        · refine Or.inl (Or.inl fun j hj ↦ ?_)
          have hSk : S (k₁ n) ω ≤ n := by
            rw [regen_sum_cycleLen_eq hsm hW (k₁ n)]; exact not_lt.mp hTw
          exact (regen_prefix_max_iff_cycles h0 hsm hY (k₁ n) x).mp
            (fun i hi ↦ hω i (hi.trans_le hSk)) j (Finset.mem_Icc.mp hj).2
      · exact Or.inr hG
    have hprob_le : prefixMaxProb X P n x ≤
        (FY x) ^ (k₁ n) + P.real {ω | n < Tw (k₁ n) ω} + P.real Goodᶜ := by
      have h := measureReal_subset_add₃ P hsub
      rwa [← prefixMaxProb_def, hIcc_prob (k₁ n) x] at h
    linarith [hk₁_pow_diff x, hGoodc, show P.real {ω | n < Tw (k₁ n) ω} < ε / 4 from hhi_small]
  have hlower : (G x) ^ n - prefixMaxProb X P n x ≤ 3 * ε / 4 := by
    let InitBad : Set Ω := {ω | (Finset.Icc 1 (k₂ n - 1 + 1)).sup'
      (Finset.nonempty_Icc.mpr (Nat.succ_pos _)) (fun j ↦ Y j ω) < Y 0 ω}
    have hk₂_eq : k₂ n - 1 + 1 = k₂ n := Nat.sub_add_cancel hk₂_ge1
    have hsub : {ω | ∀ j ∈ Finset.Icc 1 (k₂ n), Y j ω ≤ x} ⊆
        (({ω | ∀ i < n, X i ω ≤ x} ∪ InitBad) ∪ {ω | Tw (k₂ n) ω < n}) ∪ Goodᶜ := by
      intro ω hω
      by_cases hG : ω ∈ Good
      · obtain ⟨h0, hsm, hW, hY⟩ := hG
        by_cases hTw : Tw (k₂ n) ω < n
        · exact Or.inl (Or.inr hTw)
        · by_cases hIB : ω ∈ InitBad
          · exact Or.inl (Or.inl (Or.inr hIB))
          · refine Or.inl (Or.inl (Or.inl fun i hi ↦ ?_))
            have hSk : n ≤ S (k₂ n) ω := by
              rw [regen_sum_cycleLen_eq hsm hW (k₂ n)]; exact not_lt.mp hTw
            have hY0_le : Y 0 ω ≤ x :=
              (not_lt.mp hIB).trans ((Finset.sup'_le_iff _ _).mpr fun j hj ↦ hω j (hk₂_eq ▸ hj))
            exact (regen_prefix_max_iff_cycles h0 hsm hY (k₂ n) x).mpr
              (fun j hj ↦ by cases j with
                | zero => exact hY0_le
                | succ m => exact hω (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hj⟩))
              i (hi.trans_le hSk)
      · exact Or.inr hG
    have hprob_ge : (FY x) ^ (k₂ n) ≤
        prefixMaxProb X P n x + P.real InitBad + P.real {ω | Tw (k₂ n) ω < n} + P.real Goodᶜ := by
      have h := measureReal_subset_add₄ P hsub
      rwa [hIcc_prob (k₂ n) x, ← prefixMaxProb_def] at h
    linarith [hk₂_pow_diff x, hGoodc, show P.real {ω | Tw (k₂ n) ω < n} < ε / 4 from hlo_small,
      show P.real InitBad < ε / 4 from hz_small]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- **Rootzén's regenerative phantom distribution theorem**: in a regenerative cycle
system `(S, W, Y)` for `X` under `P` with integrable cycle length `μ = ∫ ω, (W 1 ω : ℝ) ∂P` and
negligible initial cycle, `x ↦ (cdf (P.map (Y 1)) x) ^ μ⁻¹` is a phantom distribution function
for `X`. -/
theorem hasPhantomCdf_of_regenerative {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hreg : IsRegenerativeCycleSystem X P S W Y)
    (hint : Integrable (fun ω ↦ (W 1 ω : ℝ)) P)
    (hzero : Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.Icc 1 (n + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) (fun j ↦ Y j ω) < Y 0 ω}) atTop (𝓝 0)) :
    HasPhantomCdf X P (fun x ↦ (cdf (P.map (Y 1)) x) ^ (∫ ω, (W 1 ω : ℝ) ∂P)⁻¹) := by
  let _ : IsProbabilityMeasure (P.map (Y 1)) := ⟨by
    rw [Measure.map_apply ((isRegenerativeCycleSystem_iff.mp hreg).2.1 1) MeasurableSet.univ]
    simp⟩
  exact hasPhantomCdf_iff_tendsto_sSup_abs_sub.mpr
    ⟨(isCdf_cdf _).rpow (inv_pos.mpr (hreg.integral_cycleLen_pos hint)),
     tendsto_sSup_prefixMaxProb_sub_cdf_pow_of_regenerative hreg hint hzero⟩

/-- **Continuous phantom distribution criterion for regenerative processes**: in a
regenerative cycle system `(S, W, Y)` for `X` under `P` with integrable cycle length `W 1` and
negligible initial cycle, `X` admits a continuous phantom distribution function if and only if
`cdf (P.map (Y 1))` is O'Brien regular. -/
theorem exists_continuous_hasPhantomCdf_iff_of_regenerative {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hreg : IsRegenerativeCycleSystem X P S W Y)
    (hint : Integrable (fun ω ↦ (W 1 ω : ℝ)) P)
    (hzero : Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.Icc 1 (n + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) (fun j ↦ Y j ω) < Y 0 ω}) atTop (𝓝 0)) :
    (∃ G : ℝ → ℝ, Continuous G ∧ HasPhantomCdf X P G) ↔
      IsOBrienRegular (cdf (P.map (Y 1))) := by
  let _ : IsProbabilityMeasure (P.map (Y 1)) := ⟨by
    rw [Measure.map_apply ((isRegenerativeCycleSystem_iff.mp hreg).2.1 1) MeasurableSet.univ]
    simp⟩
  have hph := hasPhantomCdf_of_regenerative hreg hint hzero
  rw [exists_continuous_hasPhantomCdf_iff_exists_isOBrienRegular,
    ← isOBrienRegular_rpow_iff (isCdf_cdf (P.map (Y 1)))
      (inv_pos.mpr (hreg.integral_cycleLen_pos hint))]
  exact ⟨fun ⟨H, hHreg, hHph⟩ ↦ (hHph.isOBrienRegular_and_isStrictlyTailEquivalent hHreg hph).1,
    fun hGreg ↦ ⟨_, hGreg, hph⟩⟩

end RegenerativePhantom

/-! ### 3. Positive and Negative Witnesses on Nontrivial Carriers -/

section Witnesses

/-- **Positive witness**: the i.i.d. rate-`1` exponential coordinate sequence on `ℕ → ℝ` under
`Measure.infinitePi (fun _ ↦ expMeasure 1)` admits the continuous phantom distribution function
`cdf (expMeasure 1)`. -/
theorem hasPhantomCdf_iid_expMeasure :
    Continuous (cdf (expMeasure 1)) ∧
      HasPhantomCdf (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) (cdf (expMeasure 1)) := by
  let μ : Measure ℝ := expMeasure 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hlaw (i : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hext : HasExtremalIndex (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) P μ 1 :=
    hasExtremalIndex_one_of_iIndepFun (iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ) hlaw
  exact ⟨Measure.continuous_cdf_of_noAtoms μ, by
    simpa only [rpow_one] using hasPhantomCdf_rpow_of_hasExtremalIndex
      (isOBrienRegular_cdf_expMeasure one_pos) ⟨zero_lt_one, le_rfl⟩ hext⟩

/-- **Negative witness**: the constant sequence `X n ω = ω 0` on `ℕ → ℝ` under
`Measure.infinitePi (fun _ ↦ expMeasure 1)` does not admit `cdf (expMeasure 1)` as a phantom
distribution function. -/
theorem not_hasPhantomCdf_const_expMeasure :
    ¬ HasPhantomCdf (fun (_ : ℕ) (ω : ℕ → ℝ) ↦ ω 0)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) (cdf (expMeasure 1)) := by
  let μ : Measure ℝ := expMeasure 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) μ P :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  intro hph
  exact one_ne_zero (eq_of_hasExtremalIndex_of_noAtoms
    (hasExtremalIndex_of_hasPhantomCdf_rpow (fun _ ↦ hlaw0) ⟨zero_lt_one, le_rfl⟩
      (by simpa only [rpow_one] using hph))
    (hasExtremalIndex_zero_const hlaw0))

/-- **Negative witness**: for any non-degenerate Bernoulli law `Ber((1 : ℝ), 0, p)` (`0 < p < 1`),
the constant sequence `X n ω = ω` on `(ℝ, Ber((1 : ℝ), 0, p))` does not admit any O'Brien-regular
phantom distribution function. -/
theorem not_exists_isOBrienRegular_hasPhantomCdf_const_bernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ ∃ G : ℝ → ℝ, IsOBrienRegular G ∧
        HasPhantomCdf (fun (_ : ℕ) (ω : ℝ) ↦ ω) Ber((1 : ℝ), 0, p) G := by
  let P : Measure ℝ := Ber((1 : ℝ), 0, p)
  rintro ⟨G, hGreg, hph⟩
  obtain ⟨hGc, _, _⟩ := isOBrienRegular_iff.mp hGreg
  obtain ⟨_, hph_lim⟩ := hasPhantomCdf_iff.mp hph
  have hlaw (_ : ℕ) : HasLaw (fun ω : ℝ ↦ ω) P P := ⟨aemeasurable_id, Measure.map_id⟩
  have hprob_x (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : P.real (Iic x) = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p measurableSet_Iic
      (by simp [not_le.mpr hx1]) (by simp [hx0])
  have hGx_lt1 : G (1 / 2) < 1 := hGc.coe_lt_cdfRightEndpoint_iff.mp <| by
    rw [cdfRightEndpoint_eq_of_hasPhantomCdf hlaw hph, (isCdf_cdf P).coe_lt_cdfRightEndpoint_iff,
      cdf_eq_real, hprob_x (1 / 2) (by norm_num) (by norm_num)]
    linarith
  have hp_const : ∀ᶠ n : ℕ in atTop,
      prefixMaxProb (fun (_ : ℕ) (ω : ℝ) ↦ ω) P n (1 / 2) = 1 - (p : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hset : {ω : ℝ | ∀ i < n, ω ≤ (1 / 2 : ℝ)} = Iic (1 / 2) := by
      ext ω; simp only [mem_ofPred_eq, mem_Iic]; exact ⟨fun h ↦ h 0 hn, fun h _ _ ↦ h⟩
    rw [prefixMaxProb_def, hset, hprob_x (1 / 2) (by norm_num) (by norm_num)]
  have hlim_q : Tendsto (fun n : ℕ ↦
      prefixMaxProb (fun (_ : ℕ) (ω : ℝ) ↦ ω) P n (1 / 2) - (G (1 / 2)) ^ n)
      atTop (𝓝 (1 - (p : ℝ))) := by
    have h := (tendsto_const_nhds (x := 1 - (p : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hGc.nonneg (1 / 2)) hGx_lt1)
    rw [sub_zero] at h
    exact h.congr' (hp_const.mono fun n hn ↦ by dsimp only; rw [hn])
  linarith [tendsto_nhds_unique hlim_q (hph_lim fun _ ↦ 1 / 2)]

end Witnesses

end ProbabilityTheory

end
