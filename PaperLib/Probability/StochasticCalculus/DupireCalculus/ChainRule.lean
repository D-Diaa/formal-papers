module

public import PaperLib.Probability.StochasticCalculus.DupireCalculus.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Functional Finite-Variation Chain Rule for Non-Anticipative Functionals

This module establishes the localized functional change-of-variables formula (finite-variation
chain rule) for non-anticipative functionals in Dupire calculus:

1. **Piecewise-constant càdlàg step approximations (`stepPath`)**:
   built inductively via `vertPerturb` along finite partitions, preserving `IsCadlagIcc`,
   telescoping into horizontal (right-derivative FTC) and vertical (1D Fréchet FTC) increments,
   and converging uniformly in `d_∞` along vanishing-mesh partitions when the path is continuous
   on `[s, t]`.
2. **Localized finite-variation chain rule**:
   * `ProbabilityTheory.functional_chainRule_of_isCadlagIcc_of_boundedVariationOn`: for
     `F, DF, VF` continuous in `d_∞`, `HasHorizDerivOn T F DF`, `HasVertDerivOn T F VF`, and a
     càdlàg path `x` on `[0, T]` that is continuous and of bounded variation on `[s, t] ⊆ [0, T]`,
     `F t (stopPath t x) - F s (stopPath s x) = ∫ r in s..t, DF r (stopPath r x) +
       ∫ᵛ r in Ioc s t, VF r (stopPath r x) ∂[id; hBV.vectorMeasureIcc hst]`.
   * `ProbabilityTheory.functional_chainRule_of_boundedVariationOn`: specialization to globally
     continuous paths `ContinuousOn x (Icc 0 T)`.
   * `ProbabilityTheory.functional_chainRule_pathConcat`: explicit concatenation specialization
     where the past `η` on `[0, s]` is merely continuous while the future `z` on `[s, T]` is
     continuous and of bounded variation.
3. **Nontriviality and sharpness witnesses**:
   explicit positive witness (`F t x = t • x t` over any `[Nontrivial E]`) and negative sharpness
   witness for `norm_horizDeriv_le` at a terminal jump.

## Main declarations

* `ProbabilityTheory.functional_chainRule_of_isCadlagIcc_of_boundedVariationOn`
* `ProbabilityTheory.functional_chainRule_of_boundedVariationOn`
* `ProbabilityTheory.functional_chainRule_pathConcat`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace Metric
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Compact-Image Uniform Continuity and Step-Path Approximations -/

section Helpers

private lemma exists_pos_forall_dist_lt_of_isCompact {M H : Type*}
    [MetricSpace M] [MetricSpace H] {f : M → H} (hf : Continuous f)
    {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ q : M, dist q p < δ → dist (f q) (f p) < ε := by
  let c : M → Set M := fun p ↦ f ⁻¹' Metric.ball (f p) (ε / 2)
  have hc₁ : ∀ p, IsOpen (c p) := fun p ↦ Metric.isOpen_ball.preimage hf
  have hc₂ : K ⊆ ⋃ p, c p := fun p _ ↦ mem_iUnion.mpr ⟨p, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hc₁ hc₂
  refine ⟨δ, hδ, fun p hp q hqp ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := hleb p hp
  have hp_in : f p ∈ Metric.ball (f p₀) (ε / 2) := hp₀ (Metric.mem_ball_self hδ)
  have hq_in : f q ∈ Metric.ball (f p₀) (ε / 2) := hp₀ hqp
  rw [Metric.mem_ball] at hp_in hq_in
  exact (dist_triangle_right (f q) (f p) (f p₀)).trans_lt (by linarith)

private lemma supDistIcc_stopPath_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {x : ℝ → E} (hx : IsCadlagIcc T x) (hxc : ContinuousOn x (Icc s t)) :
    ContinuousOn
      (fun r ↦ if hr : r ∈ Icc s t then
        StoppedPath.mk ⟨r, ⟨hs.trans hr.1, hr.2.trans ht⟩⟩ x hx
      else
        StoppedPath.mk ⟨s, ⟨hs, hst.trans ht⟩⟩ x hx) (Icc s t) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hxc) (ε / 3) (by positivity)
  refine ⟨min δ (ε / 3), lt_min hδ (by positivity), fun r' hr' hrr' ↦ ?_⟩
  simp only [hr, hr', ↓reduceDIte, StoppedPath.dist_mk, stoppedPathDist_def]
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  have hsup : supDistIcc T (stopPath r' x) (stopPath r x) ≤ ε / 3 := by
    refine (supDistIcc_le_iff hT (hx.stopPath r') (hx.stopPath r)).mpr fun u hu ↦ ?_
    rcases le_or_gt u s with hus | hsu
    · rw [stopPath_eq_of_ge (hus.trans hr'.1), stopPath_eq_of_ge (hus.trans hr.1),
        sub_self, norm_zero]
      positivity
    · have hm1 : min u r' ∈ Icc s t := ⟨le_min hsu.le hr'.1, (min_le_right _ _).trans hr'.2⟩
      have hm2 : min u r ∈ Icc s t := ⟨le_min hsu.le hr.1, (min_le_right _ _).trans hr.2⟩
      have hdist_min : dist (min u r') (min u r) < δ := by
        rw [Real.dist_eq] at hrr' ⊢
        have hle : |min u r' - min u r| ≤ |r' - r| := by
          rcases le_total r' r with h1 | h1
          · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_left u h1)),
              abs_of_nonpos (sub_nonpos.mpr h1), neg_sub, neg_sub]
            rcases le_total u r' with h2 | h2
            · simp only [min_eq_left h2, min_eq_left (h2.trans h1), sub_self]
              exact sub_nonneg.mpr h1
            · rw [min_eq_right h2]; exact sub_le_sub_right (min_le_right u r) r'
          · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left u h1)),
              abs_of_nonneg (sub_nonneg.mpr h1)]
            rcases le_total u r with h2 | h2
            · simp only [min_eq_left h2, min_eq_left (h2.trans h1), sub_self]
              exact sub_nonneg.mpr h1
            · rw [min_eq_right h2]; exact sub_le_sub_right (min_le_right u r') r
        exact hle.trans_lt (hrr'.trans_le (min_le_left _ _))
      have hle := (hcont (min u r') hm1 (min u r) hm2 hdist_min).le
      simpa [stopPath_apply, dist_eq_norm] using hle
  have hdt : |r' - r| < ε / 3 := by
    simpa [Real.dist_eq] using hrr'.trans_le (min_le_right _ _)
  linarith

private def stepPath {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) (τ : ℕ → ℝ) : ℕ → ℝ → E
  | 0 => stopPath (τ 0) x
  | i + 1 => vertPerturb (τ (i + 1)) (x (τ (i + 1)) - x (τ i)) (stepPath x τ i)

private lemma stepPath_isCadlagIcc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {x : ℝ → E} (hx : IsCadlagIcc T x) (τ : ℕ → ℝ) :
    ∀ i, IsCadlagIcc T (stepPath x τ i)
  | 0 => hx.stopPath (τ 0)
  | i + 1 => (stepPath_isCadlagIcc hx τ i).vertPerturb (τ (i + 1)) (x (τ (i + 1)) - x (τ i))

private lemma stepPath_eq_of_le {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) {τ : ℕ → ℝ} (hτ : Monotone τ) :
    ∀ i {r : ℝ}, τ i ≤ r → stepPath x τ i r = x (τ i)
  | 0, r, hr => by simp [stepPath, min_eq_right hr]
  | i + 1, r, hr => by
      simp only [stepPath, vertPerturb_eq_right hr]
      rw [stepPath_eq_of_le x hτ i (hτ (Nat.le_succ i)), add_sub_cancel]

private lemma stopPath_stepPath {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) {τ : ℕ → ℝ} (hτ : Monotone τ) (i : ℕ) {u : ℝ} (hu : τ i ≤ u) :
    stopPath u (stepPath x τ i) = stepPath x τ i := by
  ext s
  rcases le_or_gt s (τ i) with hsi | his
  · rw [stopPath_eq_of_ge (hsi.trans hu)]
  · rw [stopPath_apply, stepPath_eq_of_le x hτ i (le_min his.le hu),
      stepPath_eq_of_le x hτ i his.le]

private lemma stepPath_mem_interval {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) {τ : ℕ → ℝ} (hτ : StrictMono τ) (i : ℕ) {w : ℝ} :
    (w ≤ τ 0 ∧ stepPath x τ i w = x w) ∨
      (∃ j < i, w ∈ Ico (τ j) (τ (j + 1)) ∧ stepPath x τ i w = x (τ j)) ∨
      (τ i ≤ w ∧ stepPath x τ i w = x (τ i)) := by
  induction i generalizing w with
  | zero =>
    rcases le_or_gt w (τ 0) with hw | hw
    · exact Or.inl ⟨hw, stopPath_eq_of_ge hw x⟩
    · exact Or.inr (Or.inr ⟨hw.le, stopPath_eq_of_le hw.le x⟩)
  | succ i ih =>
    rcases lt_or_ge w (τ (i + 1)) with hw | hw
    · simp only [stepPath, vertPerturb_eq_left hw]
      rcases ih with ⟨h0, heq⟩ | ⟨j, hj, hmem, heq⟩ | ⟨hi, heq⟩
      · exact Or.inl ⟨h0, heq⟩
      · exact Or.inr (Or.inl ⟨j, hj.trans i.lt_succ_self, hmem, heq⟩)
      · exact Or.inr (Or.inl ⟨i, i.lt_succ_self, ⟨hi, hw⟩, heq⟩)
    · exact Or.inr (Or.inr ⟨hw, stepPath_eq_of_le x hτ.monotone (i + 1) hw⟩)

private lemma continuous_stoppedPath_vertPerturb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T b : ℝ} (hb : b ∈ Icc 0 T) {y : ℝ → E} (hy : IsCadlagIcc T y)
    (Δ : E) :
    Continuous (fun θ : ℝ ↦
      StoppedPath.mk ⟨b, hb⟩ (vertPerturb b (θ • Δ) y) (hy.vertPerturb b (θ • Δ))) := by
  have hT : 0 ≤ T := hb.1.trans hb.2
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (‖Δ‖ + 1), div_pos hε (by positivity), fun θ' hθ' ↦ ?_⟩
  rw [StoppedPath.dist_mk, stoppedPathDist_same_time]
  have hsup : supDistIcc T (stopPath b (vertPerturb b (θ' • Δ) y))
      (stopPath b (vertPerturb b (θ • Δ) y)) ≤ |θ' - θ| * ‖Δ‖ := by
    refine (supDistIcc_le_iff hT ((hy.vertPerturb b (θ' • Δ)).stopPath b)
      ((hy.vertPerturb b (θ • Δ)).stopPath b)).mpr fun u _ ↦ ?_
    rw [stopPath_vertPerturb_of_ge le_rfl, stopPath_vertPerturb_of_ge le_rfl]
    simp only [vertPerturb_apply]
    rcases lt_or_ge u b with hub | hbu
    · simp only [not_le.mpr hub, ↓reduceIte, sub_self, norm_zero]
      positivity
    · simp only [hbu, ↓reduceIte, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, le_rfl]
  have h2 : |θ' - θ| < ε / (‖Δ‖ + 1) := by simpa [Real.dist_eq] using hθ'
  have hlt : |θ' - θ| * ‖Δ‖ < ε := by
    have h1 : |θ' - θ| * ‖Δ‖ ≤ |θ' - θ| * (‖Δ‖ + 1) := by gcongr; linarith
    have h3 : |θ' - θ| * (‖Δ‖ + 1) < (ε / (‖Δ‖ + 1)) * (‖Δ‖ + 1) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h3
    exact h1.trans_lt h3
  exact hsup.trans_lt hlt

end Helpers

/-! ### 2. Localized Finite-Variation Chain Rule -/

section ChainRule

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma integral_horiz_step {T a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hab : a ≤ b) {F DF : ℝ → (ℝ → E) → G}
    (hDF : HasHorizDerivOn T F DF) (hFc : IsStoppedContinuous T F)
    (hDFc : IsStoppedContinuous T DF) {y : ℝ → E} (hy : IsCadlagIcc T y)
    (hstop : ∀ u ≥ a, stopPath u y = y) :
    ∫ u in a..b, DF u y = F b y - F a y := by
  have hmap : ContinuousOn (fun u ↦ if hu : u ∈ Icc a b then
      StoppedPath.mk ⟨u, ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩⟩ y hy
    else StoppedPath.mk ⟨a, ha⟩ y hy) (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε, hε, fun u' hu' huu' ↦ ?_⟩
    simp only [hu, hu', ↓reduceDIte, StoppedPath.dist_mk, stoppedPathDist_def]
    have hsup : supDistIcc T (stopPath u' y) (stopPath u y) = 0 := by
      rw [hstop u' hu'.1, hstop u hu.1, supDistIcc_self]
    rw [hsup, zero_add]
    simpa [Real.dist_eq] using huu'
  have hF_cont : ContinuousOn (fun u ↦ F u y) (Icc a b) := by
    have h1 := hFc.continuous_toStoppedPath.comp_continuousOn hmap
    refine h1.congr fun u hu ↦ ?_
    simp only [Function.comp_def, hu, ↓reduceDIte, hFc.isNonAnticipative.toStoppedPath_mk]
  have hDF_cont : ContinuousOn (fun u ↦ DF u y) (Icc a b) := by
    have h1 := hDFc.continuous_toStoppedPath.comp_continuousOn hmap
    refine h1.congr fun u hu ↦ ?_
    simp only [Function.comp_def, hu, ↓reduceDIte, hDFc.isNonAnticipative.toStoppedPath_mk]
  have hderiv : ∀ u ∈ Ioo a b, HasDerivWithinAt (fun r ↦ F r y) (DF u y) (Ioi u) u := by
    intro u hu
    have huT : u ∈ Ico 0 T := ⟨ha.1.trans hu.1.le, hu.2.trans_le hb.2⟩
    have hd := hDF.2 u huT y hy
    rw [hstop u hu.1.le] at hd
    exact hd
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hF_cont hderiv
    (hDF_cont.intervalIntegrable_of_Icc hab)

omit [CompleteSpace E] in
private lemma integral_vert_step {T b : ℝ} (hb : b ∈ Icc 0 T)
    {F : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}
    (hVF : HasVertDerivOn T F VF) (hVFc : IsStoppedContinuous T VF)
    {y : ℝ → E} (hy : IsCadlagIcc T y) (hstop : stopPath b y = y) (Δ : E) :
    ∫ θ in (0 : ℝ)..1, VF b (vertPerturb b (θ • Δ) y) Δ =
      F b (vertPerturb b Δ y) - F b y := by
  have hpath := continuous_stoppedPath_vertPerturb hb hy Δ
  have hcont : Continuous (fun θ : ℝ ↦ VF b (vertPerturb b (θ • Δ) y) Δ) := by
    have h1 := (ContinuousLinearMap.apply ℝ G Δ).continuous.comp
      (hVFc.continuous_toStoppedPath.comp hpath)
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      hVFc.isNonAnticipative.toStoppedPath_mk] using h1
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ F b (vertPerturb b (r • Δ) y))
        (VF b (vertPerturb b (θ • Δ) y) Δ) θ := by
    intro θ _
    have hfd := hVF.hasFDerivAt_vertPerturb hb hy (θ • Δ)
    have hline : HasDerivAt (fun r : ℝ ↦ r • Δ) Δ θ := by
      simpa using (hasDerivAt_id θ).smul_const Δ
    exact hfd.comp_hasDerivAt θ hline
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  simpa only [one_smul, zero_smul, vertPerturb_zero, hstop] using hftc

/-- **Localized functional finite-variation chain rule** for a càdlàg path `x` on `[0, T]` that is
continuous and of bounded variation on `[s, t] ⊆ [0, T]`. -/
theorem functional_chainRule_of_isCadlagIcc_of_boundedVariationOn
    {T s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {F DF : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}
    (hDF : HasHorizDerivOn T F DF) (hVF : HasVertDerivOn T F VF)
    (hFc : IsStoppedContinuous T F) (hDFc : IsStoppedContinuous T DF)
    (hVFc : IsStoppedContinuous T VF)
    {x : ℝ → E} (hx : IsCadlagIcc T x) (hxc : ContinuousOn x (Icc s t))
    (hBV : BoundedVariationOn x (Icc s t)) :
    F t (stopPath t x) - F s (stopPath s x) =
      (∫ r in s..t, DF r (stopPath r x)) +
        ∫ᵛ r in Ioc s t, VF r (stopPath r x)
          ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] G); hBV.vectorMeasureIcc hst] := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  let μ : VectorMeasure ℝ E := hBV.vectorMeasureIcc hst
  let B : (E →L[ℝ] G) →L[ℝ] E →L[ℝ] G := ContinuousLinearMap.id ℝ (E →L[ℝ] G)
  let τ : ℕ → ℕ → ℝ := fun k i ↦ s + (i : ℝ) * (t - s) / (k + 1 : ℝ)
  have hτ_mono : ∀ k, Monotone (τ k) := fun k i j hij ↦ by
    simp only [τ]
    gcongr
  have hτ_strict : ∀ k, StrictMono (τ k) := fun k i j hij ↦ by
    simp only [τ, mul_div_assoc]
    have hpos : 0 < (t - s) / (k + 1 : ℝ) := div_pos (sub_pos.mpr hst_lt) (by positivity)
    gcongr
  have hτ_zero : ∀ k, τ k 0 = s := fun k ↦ by simp [τ]
  have hτ_end : ∀ k, τ k (k + 1) = t := fun k ↦ by
    simp only [τ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hτ_mem : ∀ k i, i ≤ k + 1 → τ k i ∈ Icc s t := fun k i hi ↦
    ⟨by rw [← hτ_zero k]; exact hτ_mono k (Nat.zero_le i),
     by rw [← hτ_end k]; exact hτ_mono k hi⟩
  have hτ_memT : ∀ k i, i ≤ k + 1 → τ k i ∈ Icc 0 T := fun k i hi ↦
    ⟨hs.trans (hτ_mem k i hi).1, (hτ_mem k i hi).2.trans ht⟩
  have hτ_diff : ∀ k i, τ k (i + 1) - τ k i = (t - s) / (k + 1 : ℝ) := fun k i ↦ by
    simp only [τ, Nat.cast_add, Nat.cast_one]
    ring
  let δ : ℕ → ℝ := fun k ↦ (t - s) / (k + 1 : ℝ)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos (sub_pos.mpr hst_lt) (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let γ : ℝ → StoppedPath T E := fun r ↦
    if hr : r ∈ Icc s t then
      StoppedPath.mk ⟨r, ⟨hs.trans hr.1, hr.2.trans ht⟩⟩ x hx
    else
      StoppedPath.mk ⟨s, ⟨hs, hst.trans ht⟩⟩ x hx
  have hγ_cont : ContinuousOn γ (Icc s t) := supDistIcc_stopPath_continuousOn hs hst ht hx hxc
  have hK : IsCompact (γ '' Icc s t) := isCompact_Icc.image_of_continuousOn hγ_cont
  have hγ_mem : ∀ r ∈ Icc s t, γ r ∈ γ '' Icc s t := fun r hr ↦ mem_image_of_mem γ hr
  have hDF_cont : ContinuousOn (fun r ↦ DF r (stopPath r x)) (Icc s t) := by
    have h1 := hDFc.continuous_toStoppedPath.comp_continuousOn hγ_cont
    refine h1.congr fun r hr ↦ ?_
    simp only [Function.comp_def, γ, hr, ↓reduceDIte, hDFc.isNonAnticipative.toStoppedPath_mk,
      ← hDFc.isNonAnticipative.eq_stopPath ⟨hs.trans hr.1, hr.2.trans ht⟩ hx]
  have hVF_cont : ContinuousOn (fun r ↦ VF r (stopPath r x)) (Icc s t) := by
    have h1 := hVFc.continuous_toStoppedPath.comp_continuousOn hγ_cont
    refine h1.congr fun r hr ↦ ?_
    simp only [Function.comp_def, γ, hr, ↓reduceDIte, hVFc.isNonAnticipative.toStoppedPath_mk,
      ← hVFc.isNonAnticipative.eq_stopPath ⟨hs.trans hr.1, hr.2.trans ht⟩ hx]
  have hRS : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1),
      VF (τ k (i + 1)) (stopPath (τ k (i + 1)) x) (x (τ k (i + 1)) - x (τ k i)))
      atTop (𝓝 (∫ᵛ r in Ioc s t, VF r (stopPath r x) ∂[B; μ])) := by
    have htag := MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc (μ := μ) (B := B)
      (n := fun k ↦ k + 1) (τ := τ) (ξ := fun k i ↦ τ k (i + 1))
      hVF_cont hτ_mono hτ_zero hτ_end (fun k i _ ↦ ⟨hτ_mono k i.le_succ, le_rfl⟩)
      (fun k i _ ↦ (hτ_diff k i).le) hδ_tend
    refine htag.congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    have hmem1 := hτ_mem k i hi'.le
    have hmem2 := hτ_mem k (i + 1) hi'
    have hc1 : ContinuousWithinAt x (Icc (τ k i) t) (τ k i) :=
      (hxc _ hmem1).mono (Icc_subset_Icc hmem1.1 le_rfl)
    have hc2 : ContinuousWithinAt x (Icc (τ k (i + 1)) t) (τ k (i + 1)) :=
      (hxc _ hmem2).mono (Icc_subset_Icc hmem2.1 le_rfl)
    have hμ := hBV.vectorMeasureIcc_Ioc hst hc1 hc2 hmem1 hmem2 (hτ_mono k i.le_succ)
    change B (VF (τ k (i + 1)) (stopPath (τ k (i + 1)) x)) (μ (Ioc (τ k i) (τ k (i + 1)))) = _
    rw [hμ]
    rfl
  have htelescope : ∀ k,
      F t (stepPath x (τ k) (k + 1)) - F s (stopPath s x) =
        (∑ i ∈ Finset.range (k + 1),
          ∫ u in τ k i..τ k (i + 1), DF u (stepPath x (τ k) i)) +
        (∑ i ∈ Finset.range (k + 1),
          ∫ θ in (0 : ℝ)..1,
            VF (τ k (i + 1))
              (vertPerturb (τ k (i + 1)) (θ • (x (τ k (i + 1)) - x (τ k i)))
                (stepPath x (τ k) i))
              (x (τ k (i + 1)) - x (τ k i))) := by
    intro k
    have hsum : ∑ i ∈ Finset.range (k + 1),
        (F (τ k (i + 1)) (stepPath x (τ k) (i + 1)) - F (τ k i) (stepPath x (τ k) i)) =
        F t (stepPath x (τ k) (k + 1)) - F s (stopPath s x) := by
      rw [Finset.sum_range_sub (fun i ↦ F (τ k i) (stepPath x (τ k) i)), hτ_end k, hτ_zero k]
      simp only [stepPath, hτ_zero k]
    rw [← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    have hmem_a := hτ_memT k i hi'.le
    have hmem_b := hτ_memT k (i + 1) hi'
    have hcad := stepPath_isCadlagIcc hx (τ k) i
    have hhoriz := integral_horiz_step hmem_a hmem_b (hτ_mono k i.le_succ) hDF hFc hDFc hcad
      (fun u hu ↦ stopPath_stepPath x (hτ_mono k) i hu)
    have hvert := integral_vert_step hmem_b hVF hVFc hcad
      (stopPath_stepPath x (hτ_mono k) i (hτ_mono k i.le_succ)) (x (τ k (i + 1)) - x (τ k i))
    rw [hhoriz, hvert]
    simp only [stepPath]
    abel
  have hmod_step : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ i ≤ k + 1, ∀ r ∈ Icc s t,
      r ≤ τ k (i + 1) → supDistIcc T (stopPath r (stepPath x (τ k) i)) (stopPath r x) ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hxc) ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_tend η hη
    refine ⟨N, fun k hk i hi r hr hri ↦ ?_⟩
    have hδk : δ k < η := by
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h1
      exact h1
    refine (supDistIcc_le_iff hT ((stepPath_isCadlagIcc hx (τ k) i).stopPath r)
      (hx.stopPath r)).mpr fun u _ ↦ ?_
    rw [stopPath_apply, stopPath_apply]
    set w := min u r
    rcases stepPath_mem_interval x (hτ_strict k) i (w := w) with
      ⟨_, heq⟩ | ⟨j, hj, hwj, heq⟩ | ⟨hwi, heq⟩
    · rw [heq, sub_self, norm_zero]; exact hε.le
    · have hj_mem : τ k j ∈ Icc s t := hτ_mem k j (hj.le.trans hi)
      have hw_mem : w ∈ Icc s t := ⟨hj_mem.1.trans hwj.1,
        hwj.2.le.trans (hτ_mem k (j + 1) (hj.trans_le hi)).2⟩
      have hdist_w : dist (τ k j) w < η := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwj.1), neg_sub]
        have : w - τ k j < τ k (j + 1) - τ k j := sub_lt_sub_right hwj.2 _
        rw [hτ_diff k j] at this
        exact this.trans hδk
      simpa only [heq, dist_eq_norm] using (hunif _ hj_mem _ hw_mem hdist_w).le
    · have hi_mem : τ k i ∈ Icc s t := hτ_mem k i hi
      rcases eq_or_lt_of_le hi with rfl | hik
      · have hwt : w ≤ t := (min_le_right u r).trans hr.2
        have htw : t ≤ w := (hτ_end k) ▸ hwi
        have heq_t : w = t := le_antisymm hwt htw
        rw [heq, heq_t, hτ_end k, sub_self, norm_zero]
        exact hε.le
      · have hwt : w ≤ τ k (i + 1) := (min_le_right u r).trans hri
        have hw_mem : w ∈ Icc s t := ⟨hi_mem.1.trans hwi, hwt.trans (hτ_mem k (i + 1) hik).2⟩
        have hdist_w : dist (τ k i) w < η := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwi), neg_sub]
          have : w - τ k i ≤ τ k (i + 1) - τ k i := sub_le_sub_right hwt _
          rw [hτ_diff k i] at this
          exact this.trans_lt hδk
        simpa only [heq, dist_eq_norm] using (hunif _ hi_mem _ hw_mem hdist_w).le
  have h_end_tend : Tendsto (fun k ↦ F t (stepPath x (τ k) (k + 1))) atTop
      (𝓝 (F t (stopPath t x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball⟩ := hFc.2 t ⟨hs.trans hst, ht⟩ (stopPath t x) (hx.stopPath t) ε hε
    obtain ⟨N, hN⟩ := hmod_step (δ₁ / 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsup := hN k hk (k + 1) le_rfl t (right_mem_Icc.mpr hst)
      ((hτ_end k).ge.trans (hτ_mono k (Nat.le_succ (k + 1))))
    have hdist : stoppedPathDist T t (stopPath t x) t (stepPath x (τ k) (k + 1)) < δ₁ := by
      rw [stoppedPathDist_comm, stoppedPathDist_same_time, stopPath_stopPath, min_self]
      exact hsup.trans_lt (half_lt_self hδ₁)
    rw [dist_eq_norm, norm_sub_rev]
    exact hball t ⟨hs.trans hst, ht⟩ _ (stepPath_isCadlagIcc hx (τ k) (k + 1)) hdist
  have h_horiz_tend : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1),
      ∫ u in τ k i..τ k (i + 1), DF u (stepPath x (τ k) i)) atTop
      (𝓝 (∫ r in s..t, DF r (stopPath r x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε₀ : ℝ := ε / (2 * (t - s))
    have hε₀ : 0 < ε₀ := div_pos hε (mul_pos two_pos (sub_pos.mpr hst_lt))
    obtain ⟨δ₁, hδ₁, hosc⟩ := exists_pos_forall_dist_lt_of_isCompact
      hDFc.continuous_toStoppedPath hK hε₀
    obtain ⟨N, hN⟩ := hmod_step (δ₁ / 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsplit : ∫ r in s..t, DF r (stopPath r x) =
        ∑ i ∈ Finset.range (k + 1), ∫ u in τ k i..τ k (i + 1), DF u (stopPath u x) := by
      rw [← hτ_zero k, ← hτ_end k]
      symm
      refine intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦ ?_
      have hi' : i < k + 1 := hi
      exact (hDF_cont.mono (Icc_subset_Icc (hτ_mem k i hi'.le).1
        (hτ_mem k (i + 1) hi').2)).intervalIntegrable_of_Icc (hτ_mono k i.le_succ)
    rw [dist_eq_norm, hsplit, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        ‖(∫ u in τ k i..τ k (i + 1), DF u (stepPath x (τ k) i)) -
          ∫ u in τ k i..τ k (i + 1), DF u (stopPath u x)‖ ≤ ε₀ * (τ k (i + 1) - τ k i) := by
      intro i hi
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      have hsub_mem : Icc (τ k i) (τ k (i + 1)) ⊆ Icc s t :=
        Icc_subset_Icc (hτ_mem k i hi'.le).1 (hτ_mem k (i + 1) hi').2
      have hint1 : IntervalIntegrable (fun u ↦ DF u (stepPath x (τ k) i)) volume
          (τ k i) (τ k (i + 1)) := by
        have hmap : ContinuousOn (fun u ↦ if hu : u ∈ Icc (τ k i) (τ k (i + 1)) then
            StoppedPath.mk ⟨u, ⟨hs.trans (hsub_mem hu).1, (hsub_mem hu).2.trans ht⟩⟩
              (stepPath x (τ k) i) (stepPath_isCadlagIcc hx (τ k) i)
          else StoppedPath.mk ⟨τ k i, hτ_memT k i hi'.le⟩ (stepPath x (τ k) i)
              (stepPath_isCadlagIcc hx (τ k) i)) (Icc (τ k i) (τ k (i + 1))) := by
          rw [Metric.continuousOn_iff]
          intro u hu ε₁ hε₁
          refine ⟨ε₁, hε₁, fun u' hu' huu' ↦ ?_⟩
          simp only [hu, hu', ↓reduceDIte, StoppedPath.dist_mk, stoppedPathDist_def]
          rw [stopPath_stepPath x (hτ_mono k) i hu'.1, stopPath_stepPath x (hτ_mono k) i hu.1,
            supDistIcc_self, zero_add]
          simpa [Real.dist_eq] using huu'
        have h1 := hDFc.continuous_toStoppedPath.comp_continuousOn hmap
        have hcont : ContinuousOn (fun u ↦ DF u (stepPath x (τ k) i))
            (Icc (τ k i) (τ k (i + 1))) := by
          refine h1.congr fun u hu ↦ ?_
          simp only [Function.comp_def, hu, ↓reduceDIte, hDFc.isNonAnticipative.toStoppedPath_mk]
        exact hcont.intervalIntegrable_of_Icc (hτ_mono k i.le_succ)
      have hint2 : IntervalIntegrable (fun u ↦ DF u (stopPath u x)) volume
          (τ k i) (τ k (i + 1)) :=
        (hDF_cont.mono hsub_mem).intervalIntegrable_of_Icc (hτ_mono k i.le_succ)
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hle : ‖∫ u in τ k i..τ k (i + 1),
          (DF u (stepPath x (τ k) i) - DF u (stopPath u x))‖ ≤
          ε₀ * |τ k (i + 1) - τ k i| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        rw [uIoc_of_le (hτ_mono k i.le_succ)] at hu
        have hu_st : u ∈ Icc s t := hsub_mem ⟨hu.1.le, hu.2⟩
        have huT : u ∈ Icc 0 T := ⟨hs.trans hu_st.1, hu_st.2.trans ht⟩
        have hsup := hN k hk i hi'.le u hu_st hu.2
        have hdist_p : dist
            (StoppedPath.mk ⟨u, huT⟩ (stepPath x (τ k) i) (stepPath_isCadlagIcc hx (τ k) i))
            (γ u) < δ₁ := by
          simp only [γ, hu_st, ↓reduceDIte, StoppedPath.dist_mk, stoppedPathDist_same_time]
          exact hsup.trans_lt (half_lt_self hδ₁)
        have hlt := hosc (γ u) (hγ_mem u hu_st) _ hdist_p
        simpa only [γ, hu_st, ↓reduceDIte, hDFc.isNonAnticipative.toStoppedPath_mk, dist_eq_norm,
          ← hDFc.isNonAnticipative.eq_stopPath huT hx] using hlt.le
      rwa [abs_of_nonneg (sub_nonneg.mpr (hτ_mono k i.le_succ))] at hle
    calc ‖∑ i ∈ Finset.range (k + 1),
            ((∫ u in τ k i..τ k (i + 1), DF u (stepPath x (τ k) i)) -
              ∫ u in τ k i..τ k (i + 1), DF u (stopPath u x))‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            ‖(∫ u in τ k i..τ k (i + 1), DF u (stepPath x (τ k) i)) -
              ∫ u in τ k i..τ k (i + 1), DF u (stopPath u x)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), ε₀ * (τ k (i + 1) - τ k i) := Finset.sum_le_sum hterm
      _ = ε₀ * ∑ i ∈ Finset.range (k + 1), (τ k (i + 1) - τ k i) := (Finset.mul_sum _ _ _).symm
      _ = ε₀ * (t - s) := by
          rw [Finset.sum_range_sub (τ k), hτ_end k, hτ_zero k]
      _ = ε / 2 := by simp [ε₀]; field_simp [(sub_pos.mpr hst_lt).ne']
      _ < ε := half_lt_self hε
  have h_vert_tend : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1),
      ∫ θ in (0 : ℝ)..1,
        VF (τ k (i + 1))
          (vertPerturb (τ k (i + 1)) (θ • (x (τ k (i + 1)) - x (τ k i))) (stepPath x (τ k) i))
          (x (τ k (i + 1)) - x (τ k i)))
      atTop (𝓝 (∫ᵛ r in Ioc s t, VF r (stopPath r x) ∂[B; μ])) := by
    let V : ℝ := (eVariationOn x (Icc s t)).toReal
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    have hsum_var : ∀ k, (∑ i ∈ Finset.range (k + 1), ‖x (τ k (i + 1)) - x (τ k i)‖) ≤ V := by
      intro k
      have hed := eVariationOn.sum_le_of_monotoneOn_Iic (f := x) (s := Icc s t) (n := k + 1)
        (u := τ k) ((hτ_mono k).monotoneOn _) (fun i hi ↦ hτ_mem k i hi)
      have hed' : ∀ i, ENNReal.ofReal ‖x (τ k (i + 1)) - x (τ k i)‖ =
          edist (x (τ k (i + 1))) (x (τ k i)) := fun i ↦ by rw [edist_dist, dist_eq_norm]
      have h1 : (∑ i ∈ Finset.range (k + 1), ENNReal.ofReal ‖x (τ k (i + 1)) - x (τ k i)‖) ≤
          eVariationOn x (Icc s t) := by
        simpa only [hed'] using hed
      have h2 := ENNReal.toReal_mono hBV h1
      rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
        Finset.sum_congr rfl (fun _ _ ↦ ENNReal.toReal_ofReal (norm_nonneg _))] at h2
    have hdiff_tend : Tendsto (fun k ↦ (∑ i ∈ Finset.range (k + 1),
        ∫ θ in (0 : ℝ)..1,
          VF (τ k (i + 1))
            (vertPerturb (τ k (i + 1)) (θ • (x (τ k (i + 1)) - x (τ k i))) (stepPath x (τ k) i))
            (x (τ k (i + 1)) - x (τ k i))) -
        (∑ i ∈ Finset.range (k + 1),
          VF (τ k (i + 1)) (stopPath (τ k (i + 1)) x) (x (τ k (i + 1)) - x (τ k i))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let ε₀ : ℝ := ε / (2 * (V + 1))
      have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
      obtain ⟨δ₁, hδ₁, hosc⟩ := exists_pos_forall_dist_lt_of_isCompact
        hVFc.continuous_toStoppedPath hK hε₀
      obtain ⟨N₁, hN₁⟩ := hmod_step (δ₁ / 2) (by positivity)
      obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hxc) (δ₁ / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hδ_tend η hη
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hδk : δ k < η := by
        have h1 := hN₂ k ((le_max_right N₁ N₂).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h1
        exact h1
      rw [dist_zero_right, ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          ‖(∫ θ in (0 : ℝ)..1,
              VF (τ k (i + 1))
                (vertPerturb (τ k (i + 1)) (θ • (x (τ k (i + 1)) - x (τ k i)))
                  (stepPath x (τ k) i))
                (x (τ k (i + 1)) - x (τ k i))) -
            VF (τ k (i + 1)) (stopPath (τ k (i + 1)) x) (x (τ k (i + 1)) - x (τ k i))‖ ≤
            ε₀ * ‖x (τ k (i + 1)) - x (τ k i)‖ := by
        intro i hi
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        let b := τ k (i + 1)
        let Δ := x (τ k (i + 1)) - x (τ k i)
        have hb_st : b ∈ Icc s t := hτ_mem k (i + 1) hi'
        have hbT : b ∈ Icc 0 T := ⟨hs.trans hb_st.1, hb_st.2.trans ht⟩
        have hcad := stepPath_isCadlagIcc hx (τ k) i
        have hconst : VF b (stopPath b x) Δ = ∫ _ in (0 : ℝ)..1, VF b (stopPath b x) Δ := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
        have hint1 :
            IntervalIntegrable (fun θ ↦ VF b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)) Δ)
              volume 0 1 := by
          have hpath := continuous_stoppedPath_vertPerturb hbT hcad Δ
          have hcont :
              Continuous (fun θ : ℝ ↦ VF b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)) Δ) := by
            have h1 := (ContinuousLinearMap.apply ℝ G Δ).continuous.comp
              (hVFc.continuous_toStoppedPath.comp hpath)
            simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
              hVFc.isNonAnticipative.toStoppedPath_mk] using h1
          exact hcont.intervalIntegrable 0 1
        rw [hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
        have hle : ‖∫ θ in (0 : ℝ)..1,
            (VF b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)) Δ - VF b (stopPath b x) Δ)‖ ≤
            (ε₀ * ‖Δ‖) * |(1 : ℝ) - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [uIoc_of_le zero_le_one] at hθ
          have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
          have hstep_sup := hN₁ k ((le_max_left N₁ N₂).trans hk) i hi'.le b hb_st le_rfl
          have hΔ_le : ‖Δ‖ ≤ δ₁ / 2 := by
            have hmem1 := hτ_mem k (i + 1) hi'
            have hmem2 := hτ_mem k i hi'.le
            have hdist_b : dist (τ k (i + 1)) (τ k i) < η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k i.le_succ)), hτ_diff k i]
              exact hδk
            simpa [Δ, dist_eq_norm] using (hunif _ hmem1 _ hmem2 hdist_b).le
          have hvert_sup : supDistIcc T (stopPath b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)))
              (stopPath b x) ≤ δ₁ / 2 := by
            refine (supDistIcc_le_iff hT ((hcad.vertPerturb b (θ • Δ)).stopPath b)
              (hx.stopPath b)).mpr fun u hu ↦ ?_
            rw [stopPath_vertPerturb_of_ge le_rfl]
            rcases lt_or_ge u b with hub | hbu
            · have heq_u : vertPerturb b (θ • Δ) (stepPath x (τ k) i) u =
                  stopPath b (stepPath x (τ k) i) u := by
                rw [vertPerturb_eq_left hub, stopPath_eq_of_ge hub.le]
              rw [heq_u]
              exact (norm_sub_le_supDistIcc (hcad.stopPath b) (hx.stopPath b) hu).trans hstep_sup
            · rw [vertPerturb_eq_right hbu, stopPath_eq_of_le hbu,
                stepPath_eq_of_le x (hτ_mono k) i (hτ_mono k i.le_succ)]
              have heq_sub : x (τ k i) + θ • (x b - x (τ k i)) - x b = (1 - θ) • (-Δ) := by
                simp only [Δ, b]; module
              rw [heq_sub, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hθ_mem.2)]
              calc (1 - θ) * ‖Δ‖ ≤ 1 * ‖Δ‖ := by gcongr; linarith [hθ_mem.1]
                _ = ‖Δ‖ := one_mul _
                _ ≤ δ₁ / 2 := hΔ_le
          have hdist_p : dist
              (StoppedPath.mk ⟨b, hbT⟩ (vertPerturb b (θ • Δ) (stepPath x (τ k) i))
                (hcad.vertPerturb b (θ • Δ)))
              (γ b) < δ₁ := by
            simp only [γ, hb_st, ↓reduceDIte, StoppedPath.dist_mk, stoppedPathDist_same_time]
            exact hvert_sup.trans_lt (half_lt_self hδ₁)
          have hlt := hosc (γ b) (hγ_mem b hb_st) _ hdist_p
          have hop : ‖VF b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)) -
              VF b (stopPath b x)‖ ≤ ε₀ := by
            simpa only [γ, hb_st, ↓reduceDIte, hVFc.isNonAnticipative.toStoppedPath_mk,
              dist_eq_norm, ← hVFc.isNonAnticipative.eq_stopPath hbT hx] using hlt.le
          have hmap : VF b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)) Δ - VF b (stopPath b x) Δ =
              (VF b (vertPerturb b (θ • Δ) (stepPath x (τ k) i)) - VF b (stopPath b x)) Δ := rfl
          rw [hmap]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
        simpa only [sub_zero, abs_one, mul_one] using hle
      calc ‖∑ i ∈ Finset.range (k + 1), _‖
          ≤ ∑ i ∈ Finset.range (k + 1), _ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), ε₀ * ‖x (τ k (i + 1)) - x (τ k i)‖ :=
            Finset.sum_le_sum hterm
        _ = ε₀ * ∑ i ∈ Finset.range (k + 1), ‖x (τ k (i + 1)) - x (τ k i)‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ε₀ * V := mul_le_mul_of_nonneg_left (hsum_var k) hε₀.le
        _ ≤ ε₀ * (V + 1) := by gcongr; linarith
        _ = ε / 2 := by simp [ε₀]; field_simp [(show 0 < V + 1 by positivity).ne']
        _ < ε := half_lt_self hε
    rw [← zero_add (∫ᵛ r in Ioc s t, VF r (stopPath r x) ∂[B; μ])]
    exact (hdiff_tend.add hRS).congr fun k ↦ sub_add_cancel _ _
  have hRHS := h_horiz_tend.add h_vert_tend
  have hLHS : Tendsto (fun k ↦ F t (stepPath x (τ k) (k + 1)) - F s (stopPath s x)) atTop
      (𝓝 (F t (stopPath t x) - F s (stopPath s x))) :=
    h_end_tend.sub tendsto_const_nhds
  exact tendsto_nhds_unique (hLHS.congr fun k ↦ htelescope k) hRHS

/-- **Functional finite-variation chain rule** for a continuous path of bounded variation on
`[s, t] ⊆ [0, T]`. -/
theorem functional_chainRule_of_boundedVariationOn
    {T s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {F DF : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}
    (hDF : HasHorizDerivOn T F DF) (hVF : HasVertDerivOn T F VF)
    (hFc : IsStoppedContinuous T F) (hDFc : IsStoppedContinuous T DF)
    (hVFc : IsStoppedContinuous T VF)
    {x : ℝ → E} (hxc : ContinuousOn x (Icc 0 T)) (hBV : BoundedVariationOn x (Icc s t)) :
    F t (stopPath t x) - F s (stopPath s x) =
      (∫ r in s..t, DF r (stopPath r x)) +
        ∫ᵛ r in Ioc s t, VF r (stopPath r x)
          ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] G); hBV.vectorMeasureIcc hst] :=
  functional_chainRule_of_isCadlagIcc_of_boundedVariationOn hs hst ht hDF hVF hFc hDFc hVFc
    (ContinuousOn.isCadlagIcc hxc) (hxc.mono (Icc_subset_Icc hs ht)) hBV

/-- **Localized functional finite-variation chain rule for path concatenations** `η ⊕_s z`:
`η` need only be continuous on `[0, s]`, while `z` is continuous and of bounded variation on
`[s, T]` with `η s = z s`. -/
theorem functional_chainRule_pathConcat
    {T s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {F DF : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}
    (hDF : HasHorizDerivOn T F DF) (hVF : HasVertDerivOn T F VF)
    (hFc : IsStoppedContinuous T F) (hDFc : IsStoppedContinuous T DF)
    (hVFc : IsStoppedContinuous T VF)
    {η z : ℝ → E} (hη : ContinuousOn η (Icc 0 s)) (hz : ContinuousOn z (Icc s T))
    (hmatch : η s = z s) (hBV : BoundedVariationOn z (Icc s T)) :
    let x := pathConcat s η z
    let hBVx : BoundedVariationOn x (Icc s t) :=
      (hBV.mono (Icc_subset_Icc le_rfl ht)).congr fun r hr ↦ by
        rcases lt_or_eq_of_le hr.1 with hsr | hrs
        · exact (pathConcat_eq_right hsr η z).symm
        · dsimp only [x]
          rw [← hrs, pathConcat_eq_left le_rfl, hmatch]
    F t (stopPath t x) - F s (stopPath s x) =
      (∫ r in s..t, DF r (stopPath r x)) +
        ∫ᵛ r in Ioc s t, VF r (stopPath r x)
          ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] G); hBVx.vectorMeasureIcc hst] := by
  intro x hBVx
  have hxc : ContinuousOn x (Icc 0 T) := ContinuousOn.pathConcat hη hz hmatch
  exact functional_chainRule_of_boundedVariationOn hs hst ht hDF hVF hFc hDFc hVFc hxc hBVx

end ChainRule

/-! ### 3. Nontriviality and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `F t x = t • x t` satisfies all hypotheses of
`functional_chainRule_of_boundedVariationOn` on `[0, 1]` with `DF t x = x t` and
`VF t x = t • id`, giving nontrivial equality `e = e` for any `e ≠ 0` along `x r = r • e`. -/
theorem exists_nontrivial_functional_chainRule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (F DF : ℝ → (ℝ → E) → E) (VF : ℝ → (ℝ → E) → E →L[ℝ] E) (x : ℝ → E)
      (hBV : BoundedVariationOn x (Icc 0 1)),
      ContinuousOn x (Icc 0 1) ∧
        IsNonAnticipative 1 F ∧ HasHorizDerivOn 1 F DF ∧ HasVertDerivOn 1 F VF ∧
        IsStoppedContinuous 1 F ∧ IsStoppedContinuous 1 DF ∧ IsStoppedContinuous 1 VF ∧
        F 1 (stopPath 1 x) - F 0 (stopPath 0 x) ≠ 0 ∧
        F 1 (stopPath 1 x) - F 0 (stopPath 0 x) =
          (∫ r in (0 : ℝ)..1, DF r (stopPath r x)) +
            ∫ᵛ r in Ioc (0 : ℝ) 1, VF r (stopPath r x)
              ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] E); hBV.vectorMeasureIcc zero_le_one] := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let F : ℝ → (ℝ → E) → E := fun t y ↦ t • y t
  let DF : ℝ → (ℝ → E) → E := fun t y ↦ y t
  let VF : ℝ → (ℝ → E) → E →L[ℝ] E := fun t _ ↦ t • ContinuousLinearMap.id ℝ E
  let x : ℝ → E := fun r ↦ r • e
  have hxc : ContinuousOn x (Icc 0 1) := (continuous_id.smul continuous_const).continuousOn
  have hBV : BoundedVariationOn x (Icc 0 1) := by
    have hlip : LipschitzWith ‖e‖₊ x := LipschitzWith.of_dist_le_mul fun r r' ↦ by
      simp only [x, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm]
      rw [mul_comm]
    have hid : BoundedVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
      (monotone_id.monotoneOn _).boundedVariationOn fun r hr ↦ by
        simp only [id_eq]
        exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    exact hlip.comp_boundedVariationOn hid
  have hF : IsNonAnticipative 1 F := fun t ht y z _ _ heq ↦ by
    simp only [F, heq ⟨ht.1, le_rfl⟩]
  have hDF_na : IsNonAnticipative 1 DF := fun t ht y z _ _ heq ↦ by
    simp only [DF, heq ⟨ht.1, le_rfl⟩]
  have hVF_na : IsNonAnticipative 1 VF := fun _ _ _ _ _ _ _ ↦ rfl
  have hDF : HasHorizDerivOn 1 F DF := ⟨hDF_na, fun t _ y _ ↦ by
    have heq : (fun u ↦ F u (stopPath t y)) =ᶠ[𝓝[>] t] fun u ↦ u • y t := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have htu : t ≤ u := le_of_lt hu
      simp [F, min_eq_right htu]
    have hd : HasDerivAt (fun u : ℝ ↦ u • y t) (y t) t := by
      simpa using (hasDerivAt_id t).smul_const (y t)
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp [F])⟩
  have hVF : HasVertDerivOn 1 F VF := ⟨hVF_na, fun t _ y _ ↦ by
    have heq : (fun v : E ↦ F t (vertPerturb t v y)) = fun v ↦ t • (y t + v) := by
      ext v; simp [F]
    rw [hasVertDerivAt_iff, heq]
    exact ((hasFDerivAt_id (0 : E)).const_add (y t)).const_smul t⟩
  have hFc : IsStoppedContinuous 1 F := ⟨hF, fun t ht y hy ε hε ↦ by
    let M : ℝ := ‖y t‖ + 1
    refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (by positivity), fun t' ht' y' hy' hdist ↦ ?_⟩
    have h1 : |t - t'| < min 1 (ε / (M + 1)) :=
      (abs_sub_le_stoppedPathDist 1 t y t' y').trans_lt hdist
    have h2 : supDistIcc 1 (stopPath t y) (stopPath t' y') < min 1 (ε / (M + 1)) :=
      (supDistIcc_stopPath_le_stoppedPathDist 1 t y t' y').trans_lt hdist
    have hyt : ‖y t - y' t'‖ < min 1 (ε / (M + 1)) := by
      have hm := norm_sub_le_supDistIcc (hy.stopPath t) (hy'.stopPath t')
        (right_mem_Icc.mpr zero_le_one)
      simp only [stopPath_apply, min_eq_right ht.2, min_eq_right ht'.2] at hm
      exact hm.trans_lt h2
    have hy'n : ‖y' t'‖ ≤ M := by
      have h1' : ‖y' t'‖ ≤ ‖y t‖ + ‖y t - y' t'‖ := norm_le_insert _ _
      linarith [hyt.trans_le (min_le_left _ _)]
    have hdiff : t • y t - t' • y' t' = (t - t') • y' t' + t • (y t - y' t') := by module
    rw [hdiff]
    have hle : ‖(t - t') • y' t' + t • (y t - y' t')‖ ≤ |t - t'| * ‖y' t'‖ + |t| * ‖y t - y' t'‖ :=
      (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
    have hε' : |t - t'| < ε / (M + 1) := h1.trans_le (min_le_right _ _)
    have hε'' : ‖y t - y' t'‖ < ε / (M + 1) := hyt.trans_le (min_le_right _ _)
    have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    calc ‖(t - t') • y' t' + t • (y t - y' t')‖
        ≤ |t - t'| * ‖y' t'‖ + |t| * ‖y t - y' t'‖ := hle
      _ ≤ |t - t'| * M + 1 * ‖y t - y' t'‖ := by gcongr
      _ < (ε / (M + 1)) * M + 1 * (ε / (M + 1)) := by gcongr
      _ = ε := by field_simp [(show 0 < M + 1 by positivity).ne']⟩
  have hDFc : IsStoppedContinuous 1 DF := ⟨hDF_na, fun t ht y hy ε hε ↦ by
    refine ⟨ε, hε, fun t' ht' y' hy' hdist ↦ ?_⟩
    have hm := norm_sub_le_supDistIcc (hy.stopPath t) (hy'.stopPath t')
      (right_mem_Icc.mpr zero_le_one)
    simp only [stopPath_apply, min_eq_right ht.2, min_eq_right ht'.2] at hm
    exact (hm.trans (supDistIcc_stopPath_le_stoppedPathDist 1 t y t' y')).trans_lt hdist⟩
  have hVFc : IsStoppedContinuous 1 VF := ⟨hVF_na, fun t ht y hy ε hε ↦ by
    refine ⟨ε, hε, fun t' ht' y' hy' hdist ↦ ?_⟩
    have h1 := (abs_sub_le_stoppedPathDist 1 t y t' y').trans_lt hdist
    have heq : VF t y - VF t' y' = (t - t') • ContinuousLinearMap.id ℝ E := by
      ext v; simp [VF, sub_smul]
    rw [heq, norm_smul, Real.norm_eq_abs]
    have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc |t - t'| * ‖ContinuousLinearMap.id ℝ E‖ ≤ |t - t'| * 1 := by gcongr
      _ = |t - t'| := mul_one _
      _ < ε := h1⟩
  refine ⟨F, DF, VF, x, hBV, hxc, hF, hDF, hVF, hFc, hDFc, hVFc, ?_, ?_⟩
  · simp [F, x, he]
  · exact functional_chainRule_of_boundedVariationOn le_rfl zero_le_one le_rfl
      hDF hVF hFc hDFc hVFc hxc hBV

/-- Negative sharpness witness for `IsStoppedLipschitzWith.norm_horizDeriv_le`: when `x` jumps at
the terminal time `T = 1`, `F = 0` is `0`-Lipschitz in `d_∞`, `HasHorizDerivOn 1 F DF` holds,
and `DF` is left-continuous in `d_∞`, yet `‖DF 1 x‖ > 0` because `x` is not left-continuous at `1`.
-/
theorem exists_norm_horizDeriv_gt_of_jump_at_terminal :
    ∃ (F DF : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ),
      IsStoppedLipschitzWith 1 0 F ∧ HasHorizDerivOn 1 F DF ∧ IsLeftStoppedContinuous 1 DF ∧
        IsCadlagIcc 1 x ∧ ‖DF 1 x‖ > 0 := by
  classical
  let F : ℝ → (ℝ → ℝ) → ℝ := fun _ _ ↦ 0
  let DF : ℝ → (ℝ → ℝ) → ℝ := fun t y ↦
    if t = 1 ∧ (∀ s ∈ Ico (1 / 2 : ℝ) 1, ‖y s‖ ≤ 1 / 2) ∧ 3 / 2 ≤ ‖y 1‖ then 2 else 0
  let x : ℝ → ℝ := fun r ↦ if r < 1 then 0 else 2
  have hF : IsStoppedLipschitzWith 1 0 F :=
    ⟨IsNonAnticipative.const 1 0, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp [F]⟩
  have hDF_na : IsNonAnticipative 1 DF := by
    intro t ht y z _ _ heq
    by_cases ht1 : t = 1
    · subst ht1
      have h1 : y 1 = z 1 := heq ⟨zero_le_one, le_rfl⟩
      have hs : ∀ s ∈ Ico (1 / 2 : ℝ) 1, y s = z s := fun s hs ↦
        heq ⟨by linarith [hs.1], hs.2.le⟩
      simp only [DF, h1]
      refine if_congr (and_congr_right fun _ ↦ and_congr_left fun _ ↦
        forall₂_congr fun s hsm ↦ ?_) rfl rfl
      rw [hs s hsm]
    · simp [DF, ht1]
  have hDF : HasHorizDerivOn 1 F DF := ⟨hDF_na, fun t ht y _ ↦ by
    have hne : ¬(t = 1 ∧ (∀ s ∈ Ico (1 / 2 : ℝ) 1, ‖y s‖ ≤ 1 / 2) ∧ 3 / 2 ≤ ‖y 1‖) :=
      fun h ↦ ht.2.ne h.1
    change HasDerivWithinAt (fun _ ↦ (0 : ℝ)) (if _ then (2 : ℝ) else 0) (Ioi t) t
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact hasDerivWithinAt_const t (Ioi t) (0 : ℝ)⟩
  have hDFc : IsLeftStoppedContinuous 1 DF := by
    refine ⟨hDF_na, fun t ht y hy ε hε ↦ ?_⟩
    by_cases hcond : t = 1 ∧ (∀ s ∈ Ico (1 / 2 : ℝ) 1, ‖y s‖ ≤ 1 / 2) ∧ 3 / 2 ≤ ‖y 1‖
    · refine ⟨1 / 2, by norm_num, fun t' ht' y' hy' ht't hdist ↦ ?_⟩
      exfalso
      rcases hcond with ⟨rfl, hleft, hright⟩
      let u : ℝ := max (1 / 2) t'
      have hu_ico : u ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_left _ _, max_lt (by norm_num) ht't⟩
      have hu_icc : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu_ico.1], hu_ico.2.le⟩
      have htu : t' ≤ u := le_max_right _ _
      have hsup : supDistIcc 1 (stopPath 1 y) (stopPath t' y') < 1 / 2 :=
        (supDistIcc_stopPath_le_stoppedPathDist 1 1 y t' y').trans_lt hdist
      have h_u : ‖y u - y' t'‖ < 1 / 2 := by
        have hm := norm_sub_le_supDistIcc (hy.stopPath 1) (hy'.stopPath t') hu_icc
        simpa only [stopPath_apply, min_eq_left hu_icc.2, min_eq_right htu] using hm.trans_lt hsup
      have h_1 : ‖y 1 - y' t'‖ < 1 / 2 := by
        have hm := norm_sub_le_supDistIcc (hy.stopPath 1) (hy'.stopPath t')
          (right_mem_Icc.mpr zero_le_one)
        simpa only [stopPath_apply, min_self, min_eq_right ht'.2] using hm.trans_lt hsup
      have htri : ‖y 1‖ ≤ ‖y 1 - y' t'‖ + ‖y' t' - y u‖ + ‖y u‖ := by
        have ha1 := norm_sub_le_norm_sub_add_norm_sub (y 1) (y' t') 0
        have ha2 := norm_sub_le_norm_sub_add_norm_sub (y' t') (y u) 0
        simp only [sub_zero] at ha1 ha2
        linarith
      rw [norm_sub_rev (y' t')] at htri
      linarith [hleft u hu_ico]
    · refine ⟨1, one_pos, fun t' _ y' _ ht't _ ↦ ?_⟩
      have ht'1 : t' ≠ 1 := (ht't.trans_le ht.2).ne
      have hcond' : ¬(t' = 1 ∧ (∀ s ∈ Ico (1 / 2 : ℝ) 1, ‖y' s‖ ≤ 1 / 2) ∧ 3 / 2 ≤ ‖y' 1‖) :=
        fun h ↦ ht'1 h.1
      change ‖(if _ then (2 : ℝ) else 0) - (if _ then (2 : ℝ) else 0)‖ < ε
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond')]
      simpa using hε
  have hx : IsCadlagIcc 1 x := by
    constructor
    · intro a
      rcases lt_or_ge a.1 1 with ha | ha
      · have hopen : IsOpen {u : Icc (0 : ℝ) 1 | u.1 < 1} :=
          isOpen_Iio.preimage continuous_subtype_val
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
          (by simp [x, ha])
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ha)] with u hu
        simp [x, hu]
      · have h1 : a = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (le_antisymm a.2.2 ha)
        subst h1
        have hemp : Ioi (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) = ∅ := by
          ext u; simp only [mem_Ioi, mem_empty_iff_false, iff_false, not_lt]; exact u.2.2
        rw [ContinuousWithinAt, hemp, nhdsWithin_empty]
        exact tendsto_bot
    · intro a
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu1 : u.1 < 1 := (Subtype.coe_lt_coe.mpr hu).trans_le a.2.2
      simp [x, hu1]
  refine ⟨F, DF, x, hF, hDF, hDFc, hx, ?_⟩
  have hval : DF 1 x = 2 := by
    change (if _ then (2 : ℝ) else 0) = 2
    rw [ite_eq_left_iff]
    intro hneg
    exfalso
    exact hneg ⟨rfl, fun s hs ↦ by simp [x, hs.2], by norm_num [x]⟩
  rw [hval]
  norm_num

end Witnesses

end ProbabilityTheory
