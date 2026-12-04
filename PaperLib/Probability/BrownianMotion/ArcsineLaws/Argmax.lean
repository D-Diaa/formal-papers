module

public import PaperLib.Probability.BrownianMotion.ArcsineLaws.Basic
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Data.NNRat.Encodable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Arcsine.Cdf

/-!
# Running Maximum Law and Lévy's Third Arcsine Law for Brownian Motion

This module establishes two classical distributional identities for standard one-dimensional
Brownian motion (`ProbabilityTheory.IsBrownianReal`):

1. **Running-maximum law (`ProbabilityTheory.IsBrownianReal.hasLaw_processRunningMax`)**: for every
   standard real Brownian motion `W` with measurable coordinates (without requiring an explicit
   filtration or everywhere-continuous sample paths) and every `0 < θ`, the running maximum
   `processRunningMax W θ` has the half-normal law `foldedNormalMeasure 0 (√θ)`.
2. **Lévy's third arcsine law (`ProbabilityTheory.IsBrownianReal.hasLaw_brownianArgmax`)**: the
   rightmost maximizer `M^*_1 = brownianArgmax W 1` on `[0, 1]` has the standard arcsine law
   `TauCeti.Probability.arcsineMeasure`, with cumulative distribution function
   `P.real {M^*_1 ≤ t} = (2 / π) * arcsin (√t)` for `t ∈ [0, 1]`, and for every `0 < θ`,
   `brownianArgmax W θ` has rescaled law `arcsineMeasure.map (θ * ·)`.

To prove the third arcsine law on canonical Wiener space (`gluedWienerProcess`,
`stdWienerInfinitePi`), fix `t ∈ (0, 1)` and decompose the global maximum relative to `W_t` into
the past surplus `X = sup_{u ∈ [0, t]} (W_u - W_t)` and the future surplus
`Y = sup_{v ∈ [0, 1 - t]} (W_{t + v} - W_t)`. The future process `v ↦ W_{t + v} - W_t` is a
Brownian motion independent of `(W_u)_{u ≤ t}`, so `X` and `Y` are independent and `Y` has law
`foldedNormalMeasure 0 √(1 - t)`. For `X`, the continuous time-reversed glued process
`R_u = W_{t - u} + W_{max(u, t)} - 2 W_t` is a centered Gaussian process with covariance
`Cov(R_u, R_v) = min(u, v)`, hence a standard Brownian motion whose running maximum on `[0, t]`
equals `X`, giving `X ~ foldedNormalMeasure 0 √t`. Since `{Y < X} ⊆ {M^*_1 ≤ t} ⊆ {Y ≤ X}` and
`P {X = Y} = 0`, we obtain `P.real {M^*_1 ≤ t} = P.real {Y ≤ X} = (2 / π) * arcsin (√t)`.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.hasLaw_processRunningMax`: half-normal law of
  `processRunningMax W θ` for arbitrary `IsBrownianReal W P` and `0 < θ`.
* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianArgmax`: Lévy's third arcsine law on `[0, 1]`.
* `ProbabilityTheory.IsBrownianReal.measureReal_brownianArgmax_le`: exact cumulative distribution
  function `P.real {brownianArgmax W 1 ≤ t} = 2 / π * arcsin (√t)` for `t ∈ [0, 1]`.
* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianArgmax_of_pos`: rescaled arcsine law for
  `brownianArgmax W θ` at any positive horizon `0 < θ`.
* `ProbabilityTheory.exists_gluedWiener_argmax_arcsine_witness`: domain-authentic Wiener-space
  non-vacuity witness exhibiting the running-maximum law, the arcsine law for the argmax, median
  `1 / 2`, and expectation `1 / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Running Maximum Law for Arbitrary `IsBrownianReal` -/

section RunningMaxLaw

private lemma exists_nnrat_btwn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ) ∧ (q : ℝ) < b := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  exact ⟨⟨q, by exact_mod_cast ha.trans hqa.le⟩, hqa, hqb⟩

private def ratRunningMax (T : ℝ≥0) (f : ℚ≥0 → ℝ) : ℝ :=
  (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ENNReal.ofReal (f q.1)).toReal

private lemma measurable_ratRunningMax (T : ℝ≥0) : Measurable (ratRunningMax T) :=
  (Measurable.iSup fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T} ↦
    (measurable_pi_apply q.1).ennreal_ofReal).ennreal_toReal

private lemma ratRunningMax_eq_sSup_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (T : ℝ≥0)
    (hnonneg : 0 ≤ sSup (g '' Icc 0 T)) :
    ratRunningMax T (fun q : ℚ≥0 ↦ g (q : ℝ≥0)) = sSup (g '' Icc 0 T) := by
  set M : ℝ := sSup (g '' Icc 0 T)
  have hK : IsCompact (g '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hg.continuousOn
  have hne : (g '' Icc 0 T).Nonempty := (nonempty_Icc.mpr zero_le).image g
  have hsup_le : (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ENNReal.ofReal (g (q.1 : ℝ≥0))) ≤
      ENNReal.ofReal M :=
    iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
      (le_csSup hK.bddAbove ⟨(q.1 : ℝ≥0), ⟨zero_le, q.2⟩, rfl⟩)
  have hsup_ne_top : (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ENNReal.ofReal (g (q.1 : ℝ≥0))) ≠ ⊤ :=
    (hsup_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm ?_ ?_
  · calc ratRunningMax T (fun q : ℚ≥0 ↦ g (q : ℝ≥0))
        ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
      _ = M := ENNReal.toReal_ofReal hnonneg
  · obtain ⟨t₀, ht₀, hgt₀⟩ := hK.sSup_mem hne
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
    · subst hT0
      have ht₀0 : t₀ = 0 := le_antisymm ht₀.2 zero_le
      have hq0 : ENNReal.ofReal M ≤
          ⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ (0 : ℝ≥0)}, ENNReal.ofReal (g (q.1 : ℝ≥0)) := by
        refine le_iSup_of_le ⟨0, by simp⟩ ?_
        simp [M, ← hgt₀, ht₀0]
      calc M = (ENNReal.ofReal M).toReal := (ENNReal.toReal_ofReal hnonneg).symm
        _ ≤ ratRunningMax 0 (fun q : ℚ≥0 ↦ g (q : ℝ≥0)) := ENNReal.toReal_mono hsup_ne_top hq0
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hopen : IsOpen (g ⁻¹' Ioi (M - ε)) := isOpen_Ioi.preimage hg
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t₀
        (by simp only [mem_preimage, mem_Ioi, hgt₀]; linarith)
      have hT_pos' : (0 : ℝ) < T := NNReal.coe_pos.mpr hT_pos
      have hlo : max (0 : ℝ) ((t₀ : ℝ) - δ) < min (T : ℝ) ((t₀ : ℝ) + δ) :=
        lt_min (max_lt hT_pos' (by linarith [NNReal.coe_le_coe.mpr ht₀.2]))
          (max_lt (by linarith [t₀.coe_nonneg]) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn (le_max_left 0 ((t₀ : ℝ) - δ)) hlo
      have hq_le : (q : ℝ≥0) ≤ T := NNReal.coe_le_coe.mp (hq2.le.trans (min_le_left _ _))
      have hdist : dist (q : ℝ≥0) t₀ < δ := by
        rw [NNReal.dist_eq, abs_lt]
        have hq_coe : ((q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
        rw [hq_coe]
        constructor <;> linarith [le_max_right (0 : ℝ) ((t₀ : ℝ) - δ),
          min_le_right (T : ℝ) ((t₀ : ℝ) + δ)]
      have hgq : M - ε < g (q : ℝ≥0) := hball hdist
      have hle_sup : ENNReal.ofReal (M - ε) ≤
          ⨆ r : {r : ℚ≥0 // (r : ℝ≥0) ≤ T}, ENNReal.ofReal (g (r.1 : ℝ≥0)) :=
        (ENNReal.ofReal_le_ofReal hgq.le).trans
          (le_iSup (fun r : {r : ℚ≥0 // (r : ℝ≥0) ≤ T} ↦ ENNReal.ofReal (g (r.1 : ℝ≥0)))
            ⟨q, hq_le⟩)
      have htoReal : (ENNReal.ofReal (M - ε)).toReal ≤
          ratRunningMax T (fun q : ℚ≥0 ↦ g (q : ℝ≥0)) :=
        ENNReal.toReal_mono hsup_ne_top hle_sup
      have hmax : M - ε ≤ (ENNReal.ofReal (M - ε)).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
      linarith

/-- **Half-normal law of the Brownian running maximum**: for any standard real Brownian motion `W`
with measurable coordinates and any positive horizon `0 < θ`, `processRunningMax W θ` has law
`foldedNormalMeasure 0 (√θ)`. -/
theorem IsBrownianReal.hasLaw_processRunningMax
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    HasLaw (processRunningMax W θ) (foldedNormalMeasure 0 (Real.sqrt (θ : ℝ))) P := by
  have hid_rat := (hW.toIsPreBrownianReal.identDistrib_eval_rat
    isPreBrownianReal_gluedWienerProcess hmeas measurable_gluedWienerProcess).comp
    (measurable_ratRunningMax θ)
  have h1 : (ratRunningMax θ ∘ fun ω (q : ℚ≥0) ↦ W q ω) =ᵐ[P] processRunningMax W θ := by
    filter_upwards [hW.cont, hW.eval_zero_ae_eq_zero] with ω hω h0
    have hnonneg : 0 ≤ sSup ((W · ω) '' Icc 0 θ) :=
      h0 ▸ le_processRunningMax_of_mem_Icc hω ⟨le_rfl, zero_le⟩
    exact ratRunningMax_eq_sSup_of_continuous hω θ hnonneg
  have h2 : (ratRunningMax θ ∘ fun ω (q : ℚ≥0) ↦ gluedWienerProcess q ω) =ᵐ[stdWienerInfinitePi]
      processRunningMax gluedWienerProcess θ :=
    Eventually.of_forall fun ω ↦ ratRunningMax_eq_sSup_of_continuous
      (continuous_gluedWienerProcess ω) θ
      (gluedWienerProcess_zero ω ▸
        le_processRunningMax_of_mem_Icc (continuous_gluedWienerProcess ω) ⟨le_rfl, zero_le⟩)
  have hid : IdentDistrib (processRunningMax W θ) (processRunningMax gluedWienerProcess θ)
      P stdWienerInfinitePi :=
    (IdentDistrib.of_ae_eq hid_rat.aemeasurable_fst h1).symm.trans
      (hid_rat.trans (IdentDistrib.of_ae_eq hid_rat.aemeasurable_snd h2))
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hglued := hfilt.hasLaw_processRunningMax_foldedNormalMeasure
    continuous_gluedWienerProcess gluedWienerProcess_zero hθ
  exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hglued.map_eq⟩

end RunningMaxLaw

/-! ### 2. Time-Reversed Glued Brownian Motion and Lévy's Third Arcsine Law -/

section ArgmaxHelpers

private def reversedGlued {Ω : Type*} (t₀ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  W (t₀ - u) ω + W (max u t₀) ω - 2 * W t₀ ω

private lemma isBrownianReal_reversedGlued {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (t₀ : ℝ≥0) :
    IsBrownianReal (reversedGlued t₀ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hgp : IsGaussianProcess (reversedGlued t₀ W) P := by
    refine hW.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess fun u ↦ ?_
    refine ⟨{t₀ - u, max u t₀, t₀},
      { toFun x := x ⟨t₀ - u, by simp⟩ + x ⟨max u t₀, by simp⟩ - 2 * x ⟨t₀, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    simp [reversedGlued]
  have hmean : ∀ u : ℝ≥0, P[reversedGlued t₀ W u] = 0 := fun u ↦ by
    have h1 := hW.toIsPreBrownianReal.integrable_eval (t₀ - u)
    have h2 := hW.toIsPreBrownianReal.integrable_eval (max u t₀)
    have h3 := hW.toIsPreBrownianReal.integrable_eval t₀
    have hadd : Integrable (fun ω ↦ W (t₀ - u) ω + W (max u t₀) ω) P := h1.add h2
    have hmul : Integrable (fun ω ↦ 2 * W t₀ ω) P := h3.const_mul 2
    change ∫ ω, (W (t₀ - u) ω + W (max u t₀) ω - 2 * W t₀ ω) ∂P = 0
    rw [integral_sub hadd hmul, integral_add h1 h2, integral_const_mul,
      hW.toIsPreBrownianReal.integral_eval, hW.toIsPreBrownianReal.integral_eval,
      hW.toIsPreBrownianReal.integral_eval]
    ring
  have hcov : ∀ u v : ℝ≥0, u ≤ v → cov[reversedGlued t₀ W u, reversedGlued t₀ W v; P] = u := by
    intro u v huv
    let a₁ : ℝ≥0 := t₀ - u
    let b₁ : ℝ≥0 := max u t₀
    let a₂ : ℝ≥0 := t₀ - v
    let b₂ : ℝ≥0 := max v t₀
    have hm : ∀ s : ℝ≥0, MemLp (W s) 2 P := fun s ↦
      (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    have ha₁_le : a₁ ≤ t₀ := tsub_le_self
    have ha₂_le : a₂ ≤ t₀ := tsub_le_self
    have hb₁_ge : t₀ ≤ b₁ := le_max_right u t₀
    have hb₂_ge : t₀ ≤ b₂ := le_max_right v t₀
    have ha₂_le_a₁ : a₂ ≤ a₁ := tsub_le_tsub_left huv t₀
    have hb₁_le_b₂ : b₁ ≤ b₂ := max_le_max_right t₀ huv
    have hsub_l : reversedGlued t₀ W u = (W a₁ + W b₁) - fun ω ↦ 2 * W t₀ ω := rfl
    have hsub_r : reversedGlued t₀ W v = (W a₂ + W b₂) - fun ω ↦ 2 * W t₀ ω := rfl
    rw [hsub_l, hsub_r,
      covariance_sub_left ((hm a₁).add (hm b₁)) ((hm t₀).const_mul 2)
        (((hm a₂).add (hm b₂)).sub ((hm t₀).const_mul 2)),
      covariance_sub_right ((hm a₁).add (hm b₁)) ((hm a₂).add (hm b₂)) ((hm t₀).const_mul 2),
      covariance_sub_right ((hm t₀).const_mul 2) ((hm a₂).add (hm b₂)) ((hm t₀).const_mul 2),
      covariance_add_left (hm a₁) (hm b₁) ((hm a₂).add (hm b₂)),
      covariance_add_right (hm a₁) (hm a₂) (hm b₂),
      covariance_add_right (hm b₁) (hm a₂) (hm b₂),
      covariance_add_left (hm a₁) (hm b₁) ((hm t₀).const_mul 2),
      covariance_add_right ((hm t₀).const_mul 2) (hm a₂) (hm b₂),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_left,
      covariance_const_mul_left, covariance_const_mul_right]
    simp_rw [hW.toIsPreBrownianReal.covariance_eval]
    rw [min_eq_right ha₂_le_a₁, min_eq_left (ha₁_le.trans hb₂_ge),
      min_eq_right (ha₂_le.trans hb₁_ge), min_eq_left hb₁_le_b₂,
      min_eq_left ha₁_le, min_eq_right hb₁_ge,
      min_eq_right ha₂_le, min_eq_left hb₂_ge, min_self]
    have hba : ((b₁ : ℝ≥0) : ℝ) - ((a₁ : ℝ≥0) : ℝ) = (u : ℝ) := by
      rcases le_or_gt u t₀ with hut | htu
      · simp only [b₁, a₁, max_eq_right hut, NNReal.coe_sub hut]; ring
      · simp only [b₁, a₁, max_eq_left htu.le, tsub_eq_zero_of_le htu.le, NNReal.coe_zero,
          sub_zero]
    linarith
  refine ⟨hgp.isPreBrownianReal_of_covariance hmean hcov, ?_⟩
  filter_upwards [hW.cont] with ω hω
  exact ((hω.comp (continuous_const.sub continuous_id)).add
    (hω.comp (continuous_id.max continuous_const))).sub continuous_const

private lemma processRunningMax_reversedGlued_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ} (ht0 : 0 ≤ t) :
    processRunningMax (reversedGlued t.toNNReal W) t.toNNReal ω =
      sSup ((fun s : ℝ ↦ W s.toNNReal ω - W t.toNNReal ω) '' Icc 0 t) := by
  let t₀ : ℝ≥0 := t.toNNReal
  have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht0
  rw [processRunningMax_def]
  congr 1
  ext y
  simp only [mem_image, mem_Icc, reversedGlued]
  constructor
  · rintro ⟨u, ⟨_, hut⟩, rfl⟩
    refine ⟨((t₀ - u : ℝ≥0) : ℝ), ⟨(t₀ - u).coe_nonneg,
      ht₀_coe ▸ NNReal.coe_le_coe.mpr tsub_le_self⟩, ?_⟩
    rw [Real.toNNReal_coe, max_eq_right hut]
    ring
  · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
    have hs_le : s.toNNReal ≤ t₀ := NNReal.coe_le_coe.mp
      (by rw [ht₀_coe, Real.coe_toNNReal s hs0]; exact hst)
    refine ⟨t₀ - s.toNNReal, ⟨zero_le, tsub_le_self⟩, ?_⟩
    rw [tsub_tsub_cancel_of_le hs_le, max_eq_right tsub_le_self]
    ring

private lemma argmax_le_between_of_continuous {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let t₀ : ℝ≥0 := t.toNNReal
    let s₀ : ℝ≥0 := (1 - t).toNNReal
    let X : ℝ := processRunningMax (reversedGlued t₀ W) t₀ ω
    let Y : ℝ := processRunningMax (fun u ω' ↦ W (t₀ + u) ω' - W t₀ ω') s₀ ω
    (Y < X → brownianArgmax W 1 ω ≤ t) ∧ (brownianArgmax W 1 ω ≤ t → Y ≤ X) := by
  intro t₀ s₀ X Y
  have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht.1.le
  have hs₀_coe : (s₀ : ℝ) = 1 - t := Real.coe_toNNReal (1 - t) (sub_nonneg.mpr ht.2.le)
  have ht₀_add_s₀ : t₀ + s₀ = 1 := NNReal.eq (by simp [ht₀_coe, hs₀_coe])
  have hcont_r : Continuous (fun s : ℝ ↦ W s.toNNReal ω) := hcont.comp continuous_real_toNNReal
  set M_all : ℝ := sSup ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) (1 : ℝ≥0))
  set M_left : ℝ := sSup ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) t)
  set M_right : ℝ := sSup ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc t (1 : ℝ≥0))
  have hK_all : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) (1 : ℝ≥0)) :=
    isCompact_Icc.image hcont_r
  have hne_all : ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) (1 : ℝ≥0)).Nonempty :=
    (nonempty_Icc.mpr (by simp)).image _
  have hK_left : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) t) :=
    isCompact_Icc.image hcont_r
  have hne_left : ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) t).Nonempty :=
    (nonempty_Icc.mpr ht.1.le).image _
  have hK_right : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc t (1 : ℝ≥0)) :=
    isCompact_Icc.image hcont_r
  have hne_right : ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc t (1 : ℝ≥0)).Nonempty :=
    (nonempty_Icc.mpr (by simpa using ht.2.le)).image _
  have hX_eq : X = M_left - W t₀ ω := by
    have hX_sSup : X = sSup ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc (0 : ℝ) t) :=
      processRunningMax_reversedGlued_eq ht.1.le
    have hK_X : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc (0 : ℝ) t) :=
      isCompact_Icc.image (hcont_r.sub continuous_const)
    have hne_X : ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc (0 : ℝ) t).Nonempty :=
      (nonempty_Icc.mpr ht.1.le).image _
    rw [hX_sSup]
    refine le_antisymm ?_ ?_
    · refine csSup_le hne_X ?_
      rintro _ ⟨s, hs, rfl⟩
      linarith [le_csSup hK_left.bddAbove ⟨s, hs, rfl⟩]
    · have hle : M_left ≤ sSup ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc (0 : ℝ) t) + W t₀ ω :=
        csSup_le hne_left fun _ ⟨s, hs, hr⟩ ↦ hr ▸ by
          linarith [le_csSup hK_X.bddAbove ⟨s, hs, rfl⟩]
      linarith
  have hY_eq : Y = M_right - W t₀ ω := by
    have himg : (fun u : ℝ≥0 ↦ W (t₀ + u) ω - W t₀ ω) '' Icc 0 s₀ =
        (fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc t (1 : ℝ≥0) := by
      ext y
      simp only [mem_image, mem_Icc]
      constructor
      · rintro ⟨u, ⟨_, hu⟩, rfl⟩
        refine ⟨((t₀ + u : ℝ≥0) : ℝ), ⟨by rw [NNReal.coe_add, ht₀_coe]; linarith [u.coe_nonneg],
          NNReal.coe_le_coe.mpr (ht₀_add_s₀ ▸ add_le_add le_rfl hu)⟩, ?_⟩
        rw [Real.toNNReal_coe]
      · rintro ⟨s, ⟨hst, hs1⟩, rfl⟩
        have ht₀_le : t₀ ≤ s.toNNReal := NNReal.coe_le_coe.mp
          (by rw [ht₀_coe, Real.coe_toNNReal s (ht.1.le.trans hst)]; exact hst)
        have hs_le1 : s.toNNReal ≤ 1 := NNReal.coe_le_coe.mp
          (by rw [Real.coe_toNNReal s (ht.1.le.trans hst)]; exact hs1)
        refine ⟨s.toNNReal - t₀, ⟨zero_le, tsub_le_iff_left.mpr (ht₀_add_s₀.symm ▸ hs_le1)⟩, ?_⟩
        rw [add_tsub_cancel_of_le ht₀_le]
    have hY_sSup : Y = sSup ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc t (1 : ℝ≥0)) := by
      rw [show Y = sSup ((fun u : ℝ≥0 ↦ W (t₀ + u) ω - W t₀ ω) '' Icc 0 s₀) from rfl, himg]
    have hK_Y : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc t (1 : ℝ≥0)) :=
      isCompact_Icc.image (hcont_r.sub continuous_const)
    have hne_Y : ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc t (1 : ℝ≥0)).Nonempty :=
      (nonempty_Icc.mpr (by simpa using ht.2.le)).image _
    rw [hY_sSup]
    refine le_antisymm ?_ ?_
    · refine csSup_le hne_Y ?_
      rintro _ ⟨s, hs, rfl⟩
      linarith [le_csSup hK_right.bddAbove ⟨s, hs, rfl⟩]
    · have hle : M_right ≤
          sSup ((fun s : ℝ ↦ W s.toNNReal ω - W t₀ ω) '' Icc t (1 : ℝ≥0)) + W t₀ ω :=
        csSup_le hne_right fun _ ⟨s, hs, hr⟩ ↦ hr ▸ by
          linarith [le_csSup hK_Y.bddAbove ⟨s, hs, rfl⟩]
      linarith
  have hM_all : M_all = max M_left M_right := by
    have ht1 : t ≤ (1 : ℝ≥0) := by simpa using ht.2.le
    refine le_antisymm ?_ (max_le
      (csSup_le_csSup hK_all.bddAbove hne_left (image_mono (Icc_subset_Icc_right ht1)))
      (csSup_le_csSup hK_all.bddAbove hne_right (image_mono (Icc_subset_Icc_left ht.1.le))))
    refine csSup_le hne_all fun _ ⟨s, hs, hr⟩ ↦ hr ▸ ?_
    rcases le_or_gt s t with hst | hts
    · exact (le_csSup hK_left.bddAbove ⟨s, ⟨hs.1, hst⟩, rfl⟩).trans (le_max_left _ _)
    · exact (le_csSup hK_right.bddAbove ⟨s, ⟨hts.le, hs.2⟩, rfl⟩).trans (le_max_right _ _)
  have hge_iff : t ≤ brownianArgmax W 1 ω ↔ X ≤ Y := by
    rw [le_brownianArgmax_iff hcont ⟨ht.1.le, by simpa using ht.2.le⟩]
    change M_right = M_all ↔ X ≤ Y
    rw [hM_all, eq_comm, max_eq_right_iff, hX_eq, hY_eq]
    constructor <;> intro h <;> linarith
  refine ⟨fun hlt ↦ le_of_lt (not_le.mp fun hge ↦ not_le_of_gt hlt (hge_iff.mp hge)), fun hle ↦ ?_⟩
  rcases hle.eq_or_lt with heq | hlt
  · have hmax_at : ∀ s ∈ Icc (0 : ℝ) (1 : ℝ≥0), W s.toNNReal ω ≤ W t₀ ω := by
      simpa only [heq] using brownianArgmax_attains_max hcont 1
    have hM_left_le : M_left ≤ W t₀ ω :=
      csSup_le hne_left fun _ ⟨s, hs, hr⟩ ↦
        hr ▸ hmax_at s ⟨hs.1, hs.2.trans (by simpa using ht.2.le)⟩
    have hM_right_le : M_right ≤ W t₀ ω :=
      csSup_le hne_right fun _ ⟨s, hs, hr⟩ ↦ hr ▸ hmax_at s ⟨ht.1.le.trans hs.1, hs.2⟩
    have hM_left_ge : W t₀ ω ≤ M_left := le_csSup hK_left.bddAbove ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩
    have hM_right_ge : W t₀ ω ≤ M_right :=
      le_csSup hK_right.bddAbove ⟨t, ⟨le_rfl, by simpa using ht.2.le⟩, rfl⟩
    linarith
  · exact le_of_lt (not_le.mp fun hxy ↦ not_le_of_gt hlt (hge_iff.mpr hxy))

private lemma measureReal_brownianArgmax_gluedWienerProcess_le_of_mem_Ioo
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    stdWienerInfinitePi.real {ω | brownianArgmax gluedWienerProcess 1 ω ≤ t} =
      2 / Real.pi * Real.arcsin (Real.sqrt t) := by
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  let t₀ : ℝ≥0 := t.toNNReal
  let s₀ : ℝ≥0 := (1 - t).toNNReal
  have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht.1.le
  have hs₀_coe : (s₀ : ℝ) = 1 - t := Real.coe_toNNReal (1 - t) (sub_nonneg.mpr ht.2.le)
  have ht₀_pos : 0 < t₀ := NNReal.coe_pos.mp (ht₀_coe.symm ▸ ht.1)
  have hs₀_pos : 0 < s₀ := NNReal.coe_pos.mp (hs₀_coe.symm ▸ sub_pos.mpr ht.2)
  let R := reversedGlued t₀ W
  let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun u ω ↦ W (t₀ + u) ω - W t₀ ω
  let X : (ℕ → C(unitInterval, ℝ)) → ℝ := processRunningMax R t₀
  let Y : (ℕ → C(unitInterval, ℝ)) → ℝ := processRunningMax B s₀
  have hR_bm : IsBrownianReal R P :=
    isBrownianReal_reversedGlued isBrownianReal_gluedWienerProcess t₀
  have hR_meas : ∀ u, Measurable (R u) := fun u ↦
    ((measurable_gluedWienerProcess (t₀ - u)).add (measurable_gluedWienerProcess (max u t₀))).sub
      ((measurable_gluedWienerProcess t₀).const_mul 2)
  have hX_law : HasLaw X (foldedNormalMeasure 0 (Real.sqrt t)) P := by
    simpa only [ht₀_coe] using hR_bm.hasLaw_processRunningMax hR_meas ht₀_pos
  have hB_bm : IsBrownianReal B P := isBrownianReal_gluedWienerProcess.shift t₀
  have hB_meas : ∀ u, Measurable (B u) := fun u ↦
    (measurable_gluedWienerProcess (t₀ + u)).sub (measurable_gluedWienerProcess t₀)
  have hY_law : HasLaw Y (foldedNormalMeasure 0 (Real.sqrt (1 - t))) P := by
    simpa only [hs₀_coe] using hB_bm.hasLaw_processRunningMax hB_meas hs₀_pos
  have hXY_indep : IndepFun X Y P := by
    have hshift := (isPreBrownianReal_gluedWienerProcess.indepFun_shift t₀).symm
    let φX : (Set.Iic t₀ → ℝ) → ℝ := fun f ↦
      (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ t₀}, ENNReal.ofReal (f ⟨q.1, q.2⟩ - f ⟨t₀, le_rfl⟩)).toReal
    let φY : (ℝ≥0 → ℝ) → ℝ := fun f ↦
      (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ s₀}, ENNReal.ofReal (f (q.1 : ℝ≥0))).toReal
    have hφX_meas : Measurable φX :=
      (Measurable.iSup fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ t₀} ↦
        ((measurable_pi_apply (⟨q.1, q.2⟩ : Set.Iic t₀)).sub
          (measurable_pi_apply (⟨t₀, le_rfl⟩ : Set.Iic t₀))).ennreal_ofReal).ennreal_toReal
    have hφY_meas : Measurable φY :=
      (Measurable.iSup fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ s₀} ↦
        (measurable_pi_apply (q.1 : ℝ≥0)).ennreal_ofReal).ennreal_toReal
    have hcomp := hshift.comp hφX_meas hφY_meas
    have hX_eq : (φX ∘ fun ω (u : Set.Iic t₀) ↦ W u ω) = X := by
      ext ω
      have hg_cont : Continuous (fun u : ℝ≥0 ↦ W u ω - W t₀ ω) :=
        (continuous_gluedWienerProcess ω).sub continuous_const
      have hK : IsCompact ((fun u : ℝ≥0 ↦ W u ω - W t₀ ω) '' Icc 0 t₀) :=
        isCompact_Icc.image_of_continuousOn hg_cont.continuousOn
      have hnonneg : 0 ≤ sSup ((fun u : ℝ≥0 ↦ W u ω - W t₀ ω) '' Icc 0 t₀) := by
        have h0 : W t₀ ω - W t₀ ω = 0 := sub_self _
        exact h0 ▸ le_csSup hK.bddAbove ⟨t₀, ⟨zero_le, le_rfl⟩, rfl⟩
      have hrat := ratRunningMax_eq_sSup_of_continuous hg_cont t₀ hnonneg
      have himg_eq : (fun u : ℝ≥0 ↦ W u ω - W t₀ ω) '' Icc 0 t₀ =
          (fun u : ℝ≥0 ↦ R u ω) '' Icc 0 t₀ := by
        ext y
        simp only [mem_image, mem_Icc, R, reversedGlued]
        constructor
        · rintro ⟨u, ⟨_, hut⟩, rfl⟩
          refine ⟨t₀ - u, ⟨zero_le, tsub_le_self⟩, ?_⟩
          rw [tsub_tsub_cancel_of_le hut, max_eq_right tsub_le_self]
          ring
        · rintro ⟨u, ⟨_, hut⟩, rfl⟩
          refine ⟨t₀ - u, ⟨zero_le, tsub_le_self⟩, ?_⟩
          rw [max_eq_right hut]
          ring
      change ratRunningMax t₀ (fun q : ℚ≥0 ↦ W (q : ℝ≥0) ω - W t₀ ω) =
        sSup ((fun u : ℝ≥0 ↦ R u ω) '' Icc 0 t₀)
      rw [hrat, himg_eq]
    have hY_eq : (φY ∘ fun ω u ↦ W (t₀ + u) ω - W t₀ ω) = Y := by
      ext ω
      have hB_cont : Continuous (B · ω) :=
        ((continuous_gluedWienerProcess ω).comp (continuous_const.add continuous_id)).sub
          continuous_const
      have hB0 : B 0 ω = 0 := by simp [B]
      have hnonneg : 0 ≤ sSup ((B · ω) '' Icc 0 s₀) :=
        hB0 ▸ le_processRunningMax_of_mem_Icc hB_cont ⟨le_rfl, zero_le⟩
      exact ratRunningMax_eq_sSup_of_continuous hB_cont s₀ hnonneg
    rwa [hX_eq, hY_eq] at hcomp
  have hXY_ne : ∀ᵐ ω ∂P, X ω ≠ Y ω :=
    ae_iff.mpr (by simpa only [not_not] using
      measure_eq_zero_of_indepFun_foldedNormalMeasure ht.1 ht.2 hXY_indep hX_law hY_law)
  have hae_set : {ω | brownianArgmax W 1 ω ≤ t} =ᵐ[P] {ω | Y ω ≤ X ω} := by
    filter_upwards [hXY_ne] with ω hxy
    obtain ⟨h1, h2⟩ := argmax_le_between_of_continuous (continuous_gluedWienerProcess ω) ht
    exact ⟨h2, fun hle ↦ h1 (lt_of_le_of_ne hle hxy.symm)⟩
  rw [measureReal_congr hae_set]
  exact measureReal_le_of_indepFun_foldedNormalMeasure ht.1 ht.2 hXY_indep hX_law hY_law

private lemma hasLaw_arcsineMeasure_of_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ} (hG_meas : Measurable G)
    (hG_Icc : ∀ ω, G ω ∈ Icc (0 : ℝ) 1)
    (hG_cdf : ∀ t ∈ Ioo (0 : ℝ) 1,
      P.real {ω | G ω ≤ t} = 2 / Real.pi * Real.arcsin (Real.sqrt t)) :
    HasLaw G arcsineMeasure P := by
  refine ⟨hG_meas.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map G) :=
    ⟨by rw [Measure.map_apply hG_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (P.map G).real (Iic t) = arcsineMeasure.real (Iic t)
  rw [Measure.real, Measure.map_apply hG_meas measurableSet_Iic, ← Measure.real, ← cdf_eq_real]
  change P.real {ω | G ω ≤ t} = cdf arcsineMeasure t
  rcases lt_or_ge t 0 with ht_neg | ht_nonneg
  · have hempty : {ω | G ω ≤ t} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦
      not_le_of_gt ht_neg ((hG_Icc ω).1.trans hω)
    rw [hempty, measureReal_empty, cdf_arcsineMeasure_of_nonpos ht_neg.le]
  · rcases le_or_gt 1 t with ht_ge1 | ht_lt1
    · have huniv : {ω | G ω ≤ t} = univ := eq_univ_of_forall fun ω ↦ (hG_Icc ω).2.trans ht_ge1
      rw [huniv, probReal_univ, cdf_arcsineMeasure_of_one_le ht_ge1]
    · rcases ht_nonneg.eq_or_lt with rfl | ht_pos
      · rw [cdf_arcsineMeasure_of_nonpos le_rfl]
        refine le_antisymm ?_ measureReal_nonneg
        have hseq_lim : Tendsto (fun n : ℕ ↦ 2 / Real.pi * Real.arcsin (Real.sqrt ((n : ℝ) + 2)⁻¹))
            atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hcont_f : Continuous (fun x : ℝ ↦ 2 / Real.pi * Real.arcsin (Real.sqrt x)) := by
            fun_prop
          simpa [Function.comp_def] using (hcont_f.tendsto 0).comp hinv
        refine ge_of_tendsto hseq_lim (Eventually.of_forall fun n ↦ ?_)
        have hε_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hε_lt1 : ((n : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg' (α := ℝ) n])
        rw [← hG_cdf _ ⟨hε_pos, hε_lt1⟩]
        exact measureReal_mono (fun ω hω ↦ hω.trans hε_pos.le)
      · rw [hG_cdf t ⟨ht_pos, ht_lt1⟩, cdf_arcsineMeasure_eq t]

private lemma hasLaw_brownianArgmax_gluedWienerProcess :
    HasLaw (brownianArgmax gluedWienerProcess 1) arcsineMeasure stdWienerInfinitePi :=
  hasLaw_arcsineMeasure_of_Ioo
    (measurable_brownianArgmax measurable_gluedWienerProcess continuous_gluedWienerProcess 1)
    (fun ω ↦ by simpa using brownianArgmax_mem_Icc (continuous_gluedWienerProcess ω) 1)
    (fun _ ht ↦ measureReal_brownianArgmax_gluedWienerProcess_le_of_mem_Ioo ht)

end ArgmaxHelpers

/-! ### 3. Main Theorems and Wiener-Space Witness -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Lévy's third arcsine law**: for any standard real Brownian motion `W` with measurable
coordinates, the rightmost maximizer `brownianArgmax W 1` on `[0, 1]` has the standard arcsine law
`TauCeti.Probability.arcsineMeasure`. -/
theorem IsBrownianReal.hasLaw_brownianArgmax (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) :
    HasLaw (brownianArgmax W 1) arcsineMeasure P := by
  have hid := hW.identDistrib_brownianArgmax isBrownianReal_gluedWienerProcess
    hmeas measurable_gluedWienerProcess 1
  exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hasLaw_brownianArgmax_gluedWienerProcess.map_eq⟩

/-- **Cumulative distribution function of the Brownian argmax**: for any standard real Brownian
motion `W` with measurable coordinates and every `t ∈ [0, 1]`,
`P.real {ω | brownianArgmax W 1 ω ≤ t} = 2 / π * arcsin (√t)`. -/
theorem IsBrownianReal.measureReal_brownianArgmax_le (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | brownianArgmax W 1 ω ≤ t} = 2 / Real.pi * Real.arcsin (Real.sqrt t) := by
  have hlaw := hW.hasLaw_brownianArgmax hmeas
  have hmap : P.real {ω | brownianArgmax W 1 ω ≤ t} = arcsineMeasure.real (Iic t) := by
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
    rfl
  rw [hmap, ← cdf_eq_real]
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [cdf_arcsineMeasure_of_nonpos]
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [cdf_arcsineMeasure_of_one_le le_rfl, Real.sqrt_one, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    · exact cdf_arcsineMeasure_eq t

/-- **Rescaled Lévy third arcsine law**: for any standard real Brownian motion `W` with measurable
coordinates and any positive horizon `0 < θ`, the rightmost maximizer `brownianArgmax W θ` on
`[0, θ]` has law `arcsineMeasure.map (θ * ·)`. -/
theorem IsBrownianReal.hasLaw_brownianArgmax_of_pos (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    HasLaw (brownianArgmax W θ) (arcsineMeasure.map ((θ : ℝ) * ·)) P := by
  have hlaw1 := hW.hasLaw_brownianArgmax hmeas
  have hid := hW.identDistrib_brownianArgmax_mul hmeas hθ
  refine ⟨hid.aemeasurable_fst, hid.map_eq.trans ?_⟩
  rw [← hlaw1.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (θ : ℝ)).aemeasurable
      hlaw1.aemeasurable]
  rfl

/-- **Domain-authentic Wiener-space witness for the running-maximum law and Lévy's third arcsine
law**: on the nontrivial Wiener sequence space `ℕ → C(unitInterval, ℝ)` under
`stdWienerInfinitePi`, `processRunningMax gluedWienerProcess 1` has half-normal law
`foldedNormalMeasure 0 1`, while `brownianArgmax gluedWienerProcess 1` has law `arcsineMeasure`,
median probability `P.real {M^*_1 ≤ 1 / 2} = 1 / 2`, and expectation `1 / 2`. -/
theorem exists_gluedWiener_argmax_arcsine_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      HasLaw (processRunningMax gluedWienerProcess 1) (foldedNormalMeasure 0 1)
        stdWienerInfinitePi ∧
      HasLaw (brownianArgmax gluedWienerProcess 1) arcsineMeasure stdWienerInfinitePi ∧
      stdWienerInfinitePi.real {ω | brownianArgmax gluedWienerProcess 1 ω ≤ (1 / 2 : ℝ)} =
        1 / 2 ∧
      (∫ ω, brownianArgmax gluedWienerProcess 1 ω ∂stdWienerInfinitePi) = 1 / 2 := by
  have hmax : HasLaw (processRunningMax gluedWienerProcess 1) (foldedNormalMeasure 0 1)
      stdWienerInfinitePi := by
    simpa using isBrownianReal_gluedWienerProcess.hasLaw_processRunningMax
      measurable_gluedWienerProcess (zero_lt_one : (0 : ℝ≥0) < 1)
  have hlaw := isBrownianReal_gluedWienerProcess.hasLaw_brownianArgmax
    measurable_gluedWienerProcess
  refine ⟨inferInstance, hmax, hlaw, ?_, ?_⟩
  · rw [isBrownianReal_gluedWienerProcess.measureReal_brownianArgmax_le
      measurable_gluedWienerProcess ⟨by norm_num, by norm_num⟩]
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [h2]
      rw [Real.sq_sqrt zero_le_two]
    have harcsin : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
      rw [← Real.sin_pi_div_four,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hsqrt, harcsin]
    field_simp [Real.pi_ne_zero]
    norm_num
  · rw [hlaw.integral_eq, integral_id_arcsineMeasure]

end MainTheorems

end ProbabilityTheory
