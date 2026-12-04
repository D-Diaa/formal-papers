module

public import PaperLib.Analysis.ODE.PerturbedInclusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Kushner–Clark Perturbed Differential Inclusions

Continuous-time differential-inclusion tracking and Lyapunov convergence for discrete stochastic
iterations with Kushner–Clark tail-window noise on finite-dimensional real normed spaces:

1. **Finite-horizon differential-inclusion shadowing**
   (`ODE.exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark`): shadowing of noisy
   perturbed iterations $z_{k+1} = z_k - \eta_k (d_k + \zeta_k)$ with $d_k \in H_{\delta_k}(z_k)$
   and `ProbabilityTheory.IsKushnerClarkNoise η ζ` by exact solutions of $\dot{\gamma} \in
   -H(\gamma)$.
2. **Asymptotic Lyapunov convergence** (`ODE.tendsto_infDist_zero_of_kushnerClark_inclusion`):
   convergence $\mathrm{dist}(z_k, A) \to 0$ in the presence of a domain-restricted Lyapunov
   function with finitely many critical values on `A ∩ K`.

## Main declarations

- `ODE.exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark`: finite-horizon
  differential-inclusion shadowing under Kushner–Clark tail-window noise.
- `ODE.tendsto_infDist_zero_of_kushnerClark_inclusion`: asymptotic convergence to an invariant
  attractor `A` under a domain-restricted Lyapunov function.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## Private Helpers for Kushner–Clark Windows and Finite-Band Descent -/

section Helpers

private lemma not_summable_shift' {η : ℕ → ℝ} (hdiv : ¬ Summable η) (k₀ : ℕ) :
    ¬ Summable (fun j ↦ η (k₀ + j)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff k₀).not.mpr hdiv

private lemma stepClock_add' (η : ℕ → ℝ) (k₀ k : ℕ) :
    stepClock (fun j ↦ η (k₀ + j)) k = stepClock η (k₀ + k) - stepClock η k₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stepClock_succ, ih, show k₀ + (k + 1) = (k₀ + k) + 1 by omega, stepClock_succ]; ring

private lemma interpolatedPath_shift_index' {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℕ → E) (k₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    interpolatedPath (fun j ↦ η (k₀ + j)) (fun j ↦ z (k₀ + j)) t =
      interpolatedPath η z (stepClock η k₀ + t) := by
  have hη' : ∀ j, 0 < η (k₀ + j) := fun j ↦ hη (k₀ + j)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [interpolatedPath_stepClock hη]
  · obtain ⟨hle, hlt⟩ := stepClockIndex_spec hη' (not_summable_shift' hdiv k₀) ht_pos
    set j := stepClockIndex (fun i ↦ η (k₀ + i)) t
    have hmem : stepClock η k₀ + t ∈
        Set.Icc (stepClock η (k₀ + j)) (stepClock η (k₀ + j + 1)) := by
      have h1 := stepClock_add' η k₀ j
      have h2 := stepClock_add' η k₀ (j + 1)
      rw [show k₀ + (j + 1) = k₀ + j + 1 by omega] at h2
      exact ⟨by linarith, by linarith⟩
    rw [interpolatedPath_eq_on_Icc hη' _ ⟨hle, hlt.le⟩, interpolatedPath_eq_on_Icc hη _ hmem,
      stepClock_add' η k₀ j, show k₀ + (j + 1) = k₀ + j + 1 by omega]
    congr 2; ring

private lemma mem_Icc_stepClock_stepClockIndex' {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hdiv : ¬ Summable η) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Set.Icc (stepClock η (stepClockIndex η t)) (stepClock η (stepClockIndex η t + 1)) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [stepClock_succ, (hη 0).le]
  · exact ⟨(stepClockIndex_spec hη hdiv hpos).1, (stepClockIndex_spec hη hdiv hpos).2.le⟩

private lemma tendsto_of_dist_tendsto_zero' {E : Type*} [PseudoMetricSpace E] {a b : ℕ → E} {L : E}
    (hb : Tendsto b atTop (𝓝 L)) (hdiff : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hb hdiff ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
  linarith [dist_triangle (a n) (b n) L, hN₁ n ((le_max_left _ _).trans hn)]

private lemma continuousOn_tendsto_comp' {E : Type*} [TopologicalSpace E]
    {X : Set E} {Ψ : E → ℝ} {u : ℕ → E} {x : E}
    (hΨ : ContinuousOn Ψ X) (hx : x ∈ X) (huX : ∀ n, u n ∈ X) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 (Ψ x)) :=
  (hΨ x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall huX))

private lemma mem_cthickening_of_exists_dist_le' {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {x y : E} {r : ℝ} (hy : y ∈ S) (hxy : dist x y ≤ r) :
    x ∈ Metric.cthickening r S :=
  Metric.mem_cthickening_iff.mpr <| (Metric.infEDist_le_edist_of_mem hy).trans <| by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy

private lemma infDist_le_of_mem_closure_thickening' {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {z : E} {ε : ℝ} (hε : 0 ≤ ε) (hz : z ∈ closure (Metric.thickening ε S)) :
    Metric.infDist z S ≤ ε := by
  have hsub : closure (Metric.thickening ε S) ⊆ Metric.cthickening ε S :=
    closure_minimal (Metric.thickening_subset_cthickening ε S) Metric.isClosed_cthickening
  rw [Metric.infDist]
  exact ENNReal.toReal_le_of_le_ofReal hε (Metric.mem_cthickening_iff.mp (hsub hz))

private lemma tendsto_norm_smul_zero_of_isKushnerClarkNoise {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {η : ℕ → ℝ} {ζ : ℕ → E}
    (hη_zero : Tendsto η atTop (𝓝 0)) (hζ : IsKushnerClarkNoise η ζ) :
    Tendsto (fun k ↦ ‖η k • ζ k‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hη_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := (isKushnerClarkNoise_iff.mp hζ) 1 zero_lt_one ε hε
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hle : stepClock η (k + 1) ≤ stepClock η k + 1 := by
    rw [stepClock_succ]; linarith [hN₁ k ((le_max_left _ _).trans hk)]
  have hlt := hN₂ k ((le_max_right _ _).trans hk) (k + 1) (Nat.le_succ k) hle
  rw [Finset.sum_Ico_succ_top (le_refl k), Finset.Ico_self, Finset.sum_empty, zero_add] at hlt
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hlt

private lemma isKushnerClarkNoise_add {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {ζ₁ ζ₂ : ℕ → E}
    (h₁ : IsKushnerClarkNoise η ζ₁) (h₂ : IsKushnerClarkNoise η ζ₂) :
    IsKushnerClarkNoise η (fun k ↦ ζ₁ k + ζ₂ k) := by
  rw [isKushnerClarkNoise_iff]
  intro T hT ε hε
  obtain ⟨N₁, hN₁⟩ := (isKushnerClarkNoise_iff.mp h₁) T hT (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (isKushnerClarkNoise_iff.mp h₂) T hT (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn m hnm hmT ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Ico n m, η k • (ζ₁ k + ζ₂ k) =
      (∑ k ∈ Finset.Ico n m, η k • ζ₁ k) + ∑ k ∈ Finset.Ico n m, η k • ζ₂ k := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hsum]
  linarith [norm_add_le (∑ k ∈ Finset.Ico n m, η k • ζ₁ k) (∑ k ∈ Finset.Ico n m, η k • ζ₂ k),
    hN₁ n ((le_max_left _ _).trans hn) m hnm hmT,
    hN₂ n ((le_max_right _ _).trans hn) m hnm hmT]

private lemma isKushnerClarkNoise_of_summable_mul_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {η : ℕ → ℝ} {b : ℕ → E}
    (hη_pos : ∀ k, 0 < η k) (hb : Summable (fun k ↦ η k * ‖b k‖)) :
    IsKushnerClarkNoise η b := by
  have hsum : Summable (fun k ↦ η k • b k) :=
    hb.of_norm_bounded fun k ↦ by rw [norm_smul, Real.norm_of_nonneg (hη_pos k).le]
  exact isKushnerClarkNoise_of_tendsto hsum.hasSum.tendsto_sum_nat

private lemma inner_eq_zero_of_mem_normalCone_of_hasDerivAt_Icc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} {γ : ℝ → H} {v n : H}
    {T t : ℝ} (ht0 : 0 < t) (htT : t < T) (hS : ∀ s ∈ Set.Icc (0 : ℝ) T, γ s ∈ S)
    (hγ : HasDerivAt γ v t) (hn : ∀ y ∈ S, ⟪n, y - γ t⟫_ℝ ≤ 0) : ⟪n, v⟫_ℝ = 0 := by
  have hright : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
    have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
          have hc : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
            ((continuous_const (X := ℝ) (y := t)).add continuous_id).continuousAt
          simpa using hc.tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_gt (by linarith)
    exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]
  have hleft : Tendsto (fun h : ℝ ↦ (-h)⁻¹ • (γ (t - h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
    have h2 : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] 0) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun h : ℝ ↦ t - h) (𝓝 0) (𝓝 t) := by
          have hc : ContinuousAt (fun h : ℝ ↦ t - h) 0 :=
            ((continuous_const (X := ℝ) (y := t)).sub continuous_id).continuousAt
          simpa using hc.tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_lt (by linarith)
    exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, sub_sub_cancel_left]
  have hle : ⟪n, v⟫_ℝ ≤ 0 := by
    refine le_of_tendsto ((Continuous.inner (continuous_const (y := n)) continuous_id).continuousAt
      |>.tendsto.comp hright) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr htT)] with h ⟨hh0, hhT⟩
    dsimp only [Function.comp_apply, id_eq]; rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh0.le)
      (hn _ (hS _ ⟨by linarith, by linarith⟩))
  have hge : 0 ≤ ⟪n, v⟫_ℝ := by
    refine ge_of_tendsto ((Continuous.inner (continuous_const (y := n)) continuous_id).continuousAt
      |>.tendsto.comp hleft) ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with h ⟨hh0, hht⟩
    dsimp only [Function.comp_apply, id_eq]; rw [inner_smul_right, inv_neg]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hh0.le))
      (hn _ (hS _ ⟨by linarith, by linarith [htT.le]⟩))
  exact le_antisymm hle hge

private lemma eventually_not_of_finite_band_descent {L : Finset ℝ} {u : ℕ → ℝ}
    {P_bad P_good : ℕ → Prop} {c_min σ σ_δ r ρ : ℝ}
    (hbdd : ∀ n, c_min ≤ u n) (hσδ : 0 < σ_δ) (hr : 0 < r)
    (h8r : 8 * r ≤ σ) (hgap : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → 4 * r ≤ |a - b|)
    (h2ρ_r : 2 * ρ < r / 4) (hup : ∀ n, u (n + 1) ≤ u n + 2 * ρ)
    (hbad : ∀ n, P_bad n → u (n + 1) ≤ u n - σ / 2)
    (hnot_good : ∀ n, ¬ P_good n → u (n + 1) ≤ u n - σ_δ / 2)
    (hgood : ∀ n, P_good n → ∃ v ∈ L, |u n - v| < r / 4) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ P_bad n := by
  classical
  have hinv_low : ∀ v ∈ L, ∀ n, u n ≤ v - 2 * r → u (n + 1) ≤ v - 2 * r := fun v hv n hun ↦ by
    by_cases hg : P_good n
    · obtain ⟨w, hwL, hwu⟩ := hgood n hg
      have hw_lt : w < v := by linarith [(abs_lt.mp hwu).1]
      have h4r := hgap v hv w hwL (ne_of_gt hw_lt)
      rw [abs_of_pos (sub_pos.mpr hw_lt)] at h4r
      linarith [(abs_lt.mp hwu).2, hup n]
    · linarith [hnot_good n hg]
  have hinv_high : ∀ v ∈ L, ∀ n, u n ≤ v + r → u (n + 1) ≤ v + r := fun v hv n hun ↦ by
    by_cases hg : P_good n
    · obtain ⟨w, hwL, hwu⟩ := hgood n hg
      have hw_le : w ≤ v := by
        by_contra hgt; push Not at hgt
        have h4r := hgap w hwL v hv (ne_of_gt hgt)
        rw [abs_of_pos (sub_pos.mpr hgt)] at h4r
        linarith [(abs_lt.mp hwu).1]
      linarith [(abs_lt.mp hwu).2, hup n]
    · linarith [hnot_good n hg]
  let S : ℕ → Finset ℝ := fun n ↦ L.filter (fun v ↦ v - 2 * r < u n)
  have hS_anti : ∀ n, S (n + 1) ⊆ S n := fun n v hv ↦ by
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, not_le.mp fun hle ↦ not_lt_of_ge (hinv_low v hv.1 n hle) hv.2⟩
  obtain ⟨_, hN₀⟩ := WellFounded.has_min wellFounded_lt (Set.range fun n ↦ (S n).card)
    ⟨(S 0).card, 0, rfl⟩
  obtain ⟨N₀, hN₀_eq⟩ := hN₀.1
  have hN₀_stab : ∀ n ≥ N₀, S n = S N₀ := fun n hn ↦ by
    have hsub : S n ⊆ S N₀ := by
      induction n, hn using Nat.le_induction with
      | base => exact Finset.Subset.rfl
      | succ k _ ih => exact (hS_anti k).trans ih
    exact Finset.eq_of_subset_of_card_le hsub (not_lt.mp fun hlt ↦
      hN₀.2 (S n).card ⟨n, rfl⟩ (hN₀_eq ▸ hlt)).ge
  have hdrop_contrad : (∀ k : ℕ, ¬ P_good (N₀ + k)) → False := fun hng_all ↦ by
    have hdrop_all : ∀ k : ℕ, u (N₀ + k) ≤ u N₀ - (k : ℝ) * (σ_δ / 2) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have := hnot_good (N₀ + k) (hng_all k)
        rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, Nat.cast_add, Nat.cast_one]; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((u N₀ - c_min) / (σ_δ / 2))
    have hmul := (div_lt_iff₀ (half_pos hσδ)).mp hk
    linarith [hdrop_all k, hbdd (N₀ + k)]
  by_cases hS0 : (S N₀).Nonempty
  · set vstar := (S N₀).max' hS0
    have hvstar_S0 : vstar ∈ S N₀ := Finset.max'_mem (S N₀) hS0
    have hvstar_L : vstar ∈ L := (Finset.mem_filter.mp hvstar_S0).1
    have hreach : ∃ N₁ ≥ N₀, u N₁ ≤ vstar + r := by
      by_contra hno; push Not at hno
      refine hdrop_contrad fun k hg ↦ ?_
      obtain ⟨w, hwL, hwu⟩ := hgood (N₀ + k) hg
      have hw_gt : vstar < w := by
        linarith [(abs_lt.mp hwu).2, hno (N₀ + k) (Nat.le_add_right N₀ k)]
      have hw_notS : w ∉ S (N₀ + k) := fun hm ↦
        not_le_of_gt hw_gt (Finset.le_max' (S N₀) w (hN₀_stab _ (Nat.le_add_right N₀ k) ▸ hm))
      have hw_le : u (N₀ + k) ≤ w - 2 * r :=
        not_lt.mp fun hlt ↦ hw_notS (Finset.mem_filter.mpr ⟨hwL, hlt⟩)
      linarith [(abs_lt.mp hwu).1]
    obtain ⟨N₁, hN₁_ge, hN₁_le⟩ := hreach
    have hstay : ∀ n ≥ N₁, u n ≤ vstar + r := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => exact hN₁_le
      | succ k _ ih => exact hinv_high vstar hvstar_L k ih
    refine ⟨N₁, fun n hn hbn ↦ ?_⟩
    have hun1 : u (n + 1) ≤ vstar - 2 * r := by linarith [hstay n hn, hbad n hbn]
    have hmem1 : vstar ∈ S (n + 1) :=
      (hN₀_stab (n + 1) (hN₁_ge.trans (hn.trans (Nat.le_succ n)))).symm ▸ hvstar_S0
    exact not_lt_of_ge hun1 (Finset.mem_filter.mp hmem1).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hS0
    exact False.elim <| hdrop_contrad fun k hg ↦ by
      obtain ⟨w, hwL, hwu⟩ := hgood (N₀ + k) hg
      have hw_notS : w ∉ S (N₀ + k) := by
        rw [hN₀_stab (N₀ + k) (Nat.le_add_right N₀ k), hS0]; simp
      have hw_le : u (N₀ + k) ≤ w - 2 * r :=
        not_lt.mp fun hlt ↦ hw_notS (Finset.mem_filter.mpr ⟨hwL, hlt⟩)
      linarith [(abs_lt.mp hwu).1]

end Helpers

/-! ## Discrete Differential Inclusions with Kushner–Clark Tail-Window Noise -/

section KushnerClarkTracking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark_compact
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hz : ∀ k, z k ∈ K) (hη_pos : ∀ k, 0 < η k)
    (hη_zero : Tendsto η atTop (𝓝 0)) (hη_div : ¬ Summable η)
    (hstep : ∀ k, z (k + 1) = z k - η k • (d k + ζ k))
    (hd : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k))
    (hδ_zero : Tendsto δ atTop (𝓝 0)) (hζ : IsKushnerClarkNoise η ζ) :
    ∀ᶠ k₀ in atTop, ∃ γ : ℝ → E, IsDiffInclusionSolOn H T γ ∧
      (∀ t ∈ Set.Icc 0 T, γ t ∈ K) ∧
      ∀ t ∈ Set.Icc 0 T,
        dist (interpolatedPath (fun j ↦ η (k₀ + j)) (fun j ↦ z (k₀ + j)) t) (γ t) ≤ ε := by
  classical
  by_contra hno
  rw [Filter.not_eventually] at hno
  obtain ⟨φ, hφ_mono, hbad⟩ := Filter.extraction_of_frequently_atTop hno
  obtain ⟨ρ₀, hρ₀, M₀, hM₀, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  let M : ℝ≥0 := ⟨M₀ + ρ₀, by positivity⟩
  have hd_ev : ∀ᶠ k in atTop, ‖d k‖ ≤ M := by
    filter_upwards [hδ_zero.eventually (Metric.ball_mem_nhds 0 hρ₀)] with k hk
    have hδ_le : δ k ≤ ρ₀ := by
      have hlt := Metric.mem_ball.mp hk; rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le
    obtain ⟨y, hy, w, hw, hdw⟩ := hd k
    have hwM : ‖w‖ ≤ M₀ := hM_nhds (z k) (hz k) y (hy.trans hδ_le) w hw
    have hsub : ‖d k - w‖ ≤ ρ₀ := by rw [← dist_eq_norm]; exact hdw.trans hδ_le
    change ‖d k‖ ≤ M₀ + ρ₀; linarith [norm_sub_norm_le (d k) w]
  obtain ⟨N_d, hN_d⟩ := eventually_atTop.mp hd_ev
  obtain ⟨N_η, hN_η⟩ := eventually_atTop.mp (hη_zero.eventually (gt_mem_nhds zero_lt_one))
  let r_n : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < r_n n := fun n ↦ by positivity
  have hN_kc : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ p ≥ n,
      stepClock η p ≤ stepClock η n + (T + 2) →
      ‖∑ i ∈ Finset.Ico n p, η i • ζ i‖ < r_n m :=
    fun m ↦ (isKushnerClarkNoise_iff.mp hζ) (T + 2) (by positivity) (r_n m) (hr_pos m)
  choose N_kc hN_kc using hN_kc
  let N_cut : ℕ → ℕ := Nat.rec (max (max N_d N_η) (N_kc 0))
    fun m prev ↦ max (prev + 1) (N_kc (m + 1))
  have hN_cut_mono : StrictMono N_cut :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_cut_ge : ∀ m, N_kc m ≤ N_cut m := fun m ↦ by
    cases m with
    | zero => exact le_max_right _ _
    | succ m => exact le_max_right _ _
  have hN_cut_base : max N_d N_η ≤ N_cut 0 := le_max_left _ _
  have hφ_ge : ∀ m, N_cut m ≤ φ (N_cut m) := fun m ↦ hφ_mono.id_le _
  let k₀ : ℕ → ℕ := fun m ↦ φ (N_cut m)
  have hk₀_base : ∀ m, max N_d N_η ≤ k₀ m := fun m ↦
    (hN_cut_base.trans (hN_cut_mono.monotone (Nat.zero_le m))).trans (hφ_ge m)
  let η' : ℕ → ℕ → ℝ := fun m j ↦ η (k₀ m + j)
  let z' : ℕ → ℕ → E := fun m j ↦ z (k₀ m + j)
  let d' : ℕ → ℕ → E := fun m j ↦ d (k₀ m + j)
  let ζ' : ℕ → ℕ → E := fun m j ↦ ζ (k₀ m + j)
  have hη'_pos : ∀ m j, 0 < η' m j := fun m j ↦ hη_pos _
  have hη'_div : ∀ m, ¬ Summable (η' m) := fun m ↦ not_summable_shift' hη_div (k₀ m)
  have hη'_le1 : ∀ m j, η' m j ≤ 1 := fun m j ↦
    (hN_η _ ((le_max_right _ _).trans ((hk₀_base m).trans (Nat.le_add_right _ _)))).le
  have hd'_norm : ∀ m j, ‖d' m j‖ ≤ M := fun m j ↦
    hN_d _ ((le_max_left _ _).trans ((hk₀_base m).trans (Nat.le_add_right _ _)))
  have hstep' : ∀ m j, z' m (j + 1) = z' m j - η' m j • (d' m j + ζ' m j) := fun m j ↦ by
    dsimp only [z', η', d', ζ']
    rw [show k₀ m + (j + 1) = (k₀ m + j) + 1 by omega]; exact hstep _
  have hJ_ex : ∀ m : ℕ, ∃ J : ℕ, T + 1 < stepClock (η' m) J := fun m ↦
    (((tendsto_stepClock_atTop_iff_not_summable fun j ↦ (hη'_pos m j).le).mpr
      (hη'_div m)).eventually_gt_atTop (T + 1)).exists
  let J : ℕ → ℕ := fun m ↦ Nat.find (hJ_ex m)
  have hJ_gt : ∀ m, T + 1 < stepClock (η' m) (J m) := fun m ↦ Nat.find_spec (hJ_ex m)
  have hJ_pos : ∀ m, 0 < J m := fun m ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have := hJ_gt m; rw [h0, stepClock_zero] at this; linarith
  have hJ_le : ∀ m, stepClock (η' m) (J m) ≤ T + 2 := fun m ↦ by
    have hprev : stepClock (η' m) (J m - 1) ≤ T + 1 :=
      not_lt.mp (Nat.find_min (hJ_ex m) (Nat.sub_lt (hJ_pos m) zero_lt_one))
    have hsucc : stepClock (η' m) (J m) =
        stepClock (η' m) (J m - 1) + η' m (J m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hJ_pos m), stepClock_succ]
    linarith [hη'_le1 m (J m - 1)]
  have hW_bound : ∀ m j, j ≤ J m →
      ‖∑ i ∈ Finset.range j, η' m i • ζ' m i‖ < r_n m := fun m j hj ↦ by
    have hsum_eq : ∑ i ∈ Finset.range j, η' m i • ζ' m i =
        ∑ i ∈ Finset.Ico (k₀ m) (k₀ m + j), η i • ζ i := by
      rw [Finset.sum_Ico_eq_sum_range]; simp [η', ζ']
    rw [hsum_eq]
    have hclk : stepClock η (k₀ m + j) ≤ stepClock η (k₀ m) + (T + 2) := by
      have := stepClock_add' η (k₀ m) j
      have hmono := (stepClock_strictMono (hη'_pos m)).monotone hj
      linarith [hJ_le m]
    exact hN_kc m (k₀ m) ((hN_cut_ge m).trans (hφ_ge m)) (k₀ m + j)
      (Nat.le_add_right _ _) hclk
  let Y : ℕ → ℕ → E := fun m j ↦
    z' m (min j (J m)) + ∑ i ∈ Finset.range (min j (J m)), η' m i • ζ' m i
  let dY : ℕ → ℕ → E := fun m j ↦ if j < J m then d' m j else 0
  have hY_step : ∀ m j, Y m (j + 1) = Y m j - η' m j • dY m j := fun m j ↦ by
    dsimp only [Y, dY]; split_ifs with hlt
    · have h1 : min (j + 1) (J m) = j + 1 := min_eq_left hlt
      have h2 : min j (J m) = j := min_eq_left hlt.le
      rw [h1, h2, hstep' m j, Finset.sum_range_succ, smul_add]; abel
    · have hge : J m ≤ j := not_lt.mp hlt
      rw [min_eq_right (hge.trans (Nat.le_succ j)), min_eq_right hge, smul_zero, sub_zero]
  have hdY_norm : ∀ m j, ‖dY m j‖ ≤ M := fun m j ↦ by
    dsimp only [dY]; split_ifs
    · exact hd'_norm m j
    · simp
  have hY_lip : ∀ m, LipschitzOnWith M (interpolatedPath (η' m) (Y m)) (Set.Ici 0) :=
    fun m ↦ lipschitzOnWith_interpolatedPath_Ici (hη'_pos m) (hη'_div m) (hY_step m) (hdY_norm m)
  have hY_mem : ∀ m, ∀ t ≥ (0 : ℝ),
      interpolatedPath (η' m) (Y m) t ∈ Metric.cthickening ((M : ℝ) + 1) K := fun m t ht ↦ by
    set j := stepClockIndex (η' m) t
    have hcell := mem_Icc_stepClock_stepClockIndex' (hη'_pos m) (hη'_div m) ht
    have h1 : dist (interpolatedPath (η' m) (Y m) t) (Y m j) ≤ (M : ℝ) := by
      rw [dist_eq_norm]
      refine (norm_interpolatedPath_sub_le (hη'_pos m) (Y m) hcell).trans ?_
      rw [hY_step m j, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (hη'_pos m j).le]
      calc η' m j * ‖dY m j‖ ≤ 1 * (M : ℝ) :=
            mul_le_mul (hη'_le1 m j) (hdY_norm m j) (norm_nonneg _) zero_le_one
        _ = M := one_mul _
    have h2 : dist (Y m j) (z' m (min j (J m))) ≤ 1 := by
      rw [dist_eq_norm, show Y m j - z' m (min j (J m)) =
        ∑ i ∈ Finset.range (min j (J m)), η' m i • ζ' m i by dsimp [Y]; abel]
      have hle : r_n m ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact (hW_bound m _ (min_le_right _ _)).le.trans hle
    have h3 : dist (interpolatedPath (η' m) (Y m) t) (z' m (min j (J m))) ≤ (M : ℝ) + 1 :=
      (dist_triangle _ _ _).trans (add_le_add h1 h2)
    exact mem_cthickening_of_exists_dist_le' (hz _) h3
  obtain ⟨ψ, γ_lim, hψ_mono, _, hγ_lip, hunifY⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK.cthickening hY_mem hY_lip
  have hZY_close : ∀ m, ∀ t ∈ Set.Icc 0 T,
      dist (interpolatedPath (η' m) (Y m) t) (interpolatedPath (η' m) (z' m) t) ≤ r_n m := by
    intro m t ht
    set j := stepClockIndex (η' m) t
    have hcell := mem_Icc_stepClock_stepClockIndex' (hη'_pos m) (hη'_div m) ht.1
    have hj_lt : j < J m := (stepClock_strictMono (hη'_pos m)).lt_iff_lt.mp
      (hcell.1.trans_lt (ht.2.trans_lt (by linarith [hJ_gt m])))
    have hmin1 : min j (J m) = j := min_eq_left hj_lt.le
    have hmin2 : min (j + 1) (J m) = j + 1 := min_eq_left hj_lt
    rw [dist_eq_norm, ← interpolatedPath_sub]
    let θ : ℝ := (t - stepClock (η' m) j) / η' m j
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hcell.1) (hη'_pos m j).le
    have hθ1 : θ ≤ 1 :=
      (div_le_one (hη'_pos m j)).mpr (by linarith [hcell.2, stepClock_succ (η' m) j])
    rw [interpolatedPath_eq_on_Icc (hη'_pos m) _ hcell]
    have hcomb : (Y m j - z' m j) + θ • ((Y m (j + 1) - z' m (j + 1)) - (Y m j - z' m j)) =
        (1 - θ) • (Y m j - z' m j) + θ • (Y m (j + 1) - z' m (j + 1)) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    have hb0 : ‖Y m j - z' m j‖ ≤ r_n m := by
      dsimp only [Y]; rw [hmin1, add_sub_cancel_left]; exact (hW_bound m j hj_lt.le).le
    have hb1 : ‖Y m (j + 1) - z' m (j + 1)‖ ≤ r_n m := by
      dsimp only [Y]; rw [hmin2, add_sub_cancel_left]; exact (hW_bound m (j + 1) hj_lt).le
    calc ‖(1 - θ) • (Y m j - z' m j) + θ • (Y m (j + 1) - z' m (j + 1))‖
        ≤ ‖(1 - θ) • (Y m j - z' m j)‖ + ‖θ • (Y m (j + 1) - z' m (j + 1))‖ := norm_add_le _ _
      _ = (1 - θ) * ‖Y m j - z' m j‖ + θ * ‖Y m (j + 1) - z' m (j + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
            Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * r_n m + θ * r_n m :=
          add_le_add (mul_le_mul_of_nonneg_left hb0 (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left hb1 hθ0)
      _ = r_n m := by ring
  have hr_lim : Tendsto (fun m ↦ r_n (ψ m)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
  have hunifZ : TendstoUniformlyOn (fun m ↦ interpolatedPath (η' (ψ m)) (z' (ψ m))) γ_lim
      atTop (Set.Icc 0 T) := by
    have hunifY_T := Metric.tendstoUniformlyOn_iff.mp (hunifY T hT.le)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε' hε'
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunifY_T (ε' / 2) (half_pos hε'))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hr_lim.eventually (gt_mem_nhds (half_pos hε')))
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun m hm t ht ↦ ?_⟩
    have h1 := hN₁ m ((le_max_left _ _).trans hm) t ht
    have h2 := hZY_close (ψ m) t ht
    have h3 := hN₂ m ((le_max_right _ _).trans hm)
    linarith [dist_triangle (γ_lim t) (interpolatedPath (η' (ψ m)) (Y (ψ m)) t)
      (interpolatedPath (η' (ψ m)) (z' (ψ m)) t)]
  have hsmul_lim := tendsto_norm_smul_zero_of_isKushnerClarkNoise hη_zero hζ
  have hk₀_tend : Tendsto (fun m ↦ k₀ (ψ m)) atTop atTop :=
    hφ_mono.tendsto_atTop.comp (hN_cut_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hlim_mem : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := fun t ht ↦ by
    have hidx_tend : Tendsto (fun m ↦ k₀ (ψ m) + stepClockIndex (η' (ψ m)) t) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_add_right _ _) hk₀_tend
    have hcell_diff : Tendsto (fun m ↦ dist
        (z' (ψ m) (stepClockIndex (η' (ψ m)) t))
        (interpolatedPath (η' (ψ m)) (z' (ψ m)) t)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε' hε'
      have hη_ev : ∀ᶠ m in atTop, (M : ℝ) * η' (ψ m) (stepClockIndex (η' (ψ m)) t) < ε' / 2 := by
        have h1 : Tendsto (fun m ↦ (M : ℝ) * η (k₀ (ψ m) + stepClockIndex (η' (ψ m)) t))
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (M : ℝ))).mul (hη_zero.comp hidx_tend)
        exact h1.eventually (gt_mem_nhds (half_pos hε'))
      have hζ_ev : ∀ᶠ m in atTop,
          ‖η' (ψ m) (stepClockIndex (η' (ψ m)) t) • ζ' (ψ m) (stepClockIndex (η' (ψ m)) t)‖ <
            ε' / 2 := by
        have h1 : Tendsto (fun m ↦ ‖η (k₀ (ψ m) + stepClockIndex (η' (ψ m)) t) •
            ζ (k₀ (ψ m) + stepClockIndex (η' (ψ m)) t)‖) atTop (𝓝 0) :=
          hsmul_lim.comp hidx_tend
        exact h1.eventually (gt_mem_nhds (half_pos hε'))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hη_ev
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hζ_ev
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      set n := ψ m
      set j := stepClockIndex (η' n) t
      have hcell := mem_Icc_stepClock_stepClockIndex' (hη'_pos n) (hη'_div n) ht.1
      have hdist : dist (interpolatedPath (η' n) (z' n) t) (z' n j) < ε' := by
        rw [dist_eq_norm]
        refine (norm_interpolatedPath_sub_le (hη'_pos n) (z' n) hcell).trans_lt ?_
        rw [hstep' n j, sub_sub_cancel_left, norm_neg, smul_add]
        have htr : ‖η' n j • d' n j + η' n j • ζ' n j‖ ≤
            (M : ℝ) * η' n j + ‖η' n j • ζ' n j‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_smul, Real.norm_of_nonneg (hη'_pos n j).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hd'_norm n j) (hη'_pos n j).le
        linarith [hN₁ m ((le_max_left _ _).trans hm), hN₂ m ((le_max_right _ _).trans hm)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact hdist
    exact hK.isClosed.mem_of_tendsto
      (tendsto_of_dist_tendsto_zero' (hunifZ.tendsto_at ht) hcell_diff)
      (Eventually.of_forall fun m ↦ hz _)
  have hγ_lip_Icc : LipschitzOnWith M γ_lim (Set.Icc 0 T) :=
    hγ_lip.mono fun _ ht ↦ ht.1
  obtain ⟨v, hv_int, hrep, hae_v⟩ :=
    lipschitzOnWith_isAbsolutelyContinuousOn hT.le hγ_lip_Icc
  have hae_neT : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht
  have hsol_lim : IsDiffInclusionSolOn H T γ_lim := by
    refine ⟨v, hv_int, hrep, ?_⟩
    filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, hae_neT] with t ⟨hdt, _⟩ htmem htT
    rw [(hH.isClosed_apply (γ_lim t)).mem_iff_infDist_zero (hH.nonempty (γ_lim t))]
    refine le_antisymm (le_of_forall_pos_le_add fun ε' hε' ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    obtain ⟨ρ, hρ, hsub_enl⟩ := hH.exists_enlargement_subset_thickening (γ_lim t) (half_pos hε')
    have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T - t :=
      Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htT))
    have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < (ρ / 4) / ((M : ℝ) + 1) :=
      Ioo_mem_nhdsGT (by positivity)
    have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (v t) < ε' / 2 :=
      ((HasDerivAt.tendsto_slope_zero_right hdt).eventually
        (Metric.ball_mem_nhds (v t) (half_pos hε'))).mono fun _ hh ↦ Metric.mem_ball.mp hh
    obtain ⟨h, ⟨hh_pos, hhT⟩, ⟨_, hhρ⟩, hh_slope⟩ := (h1.and (h2.and h3)).exists
    have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [htmem.1], by linarith⟩
    have hlim_q : Tendsto (fun m ↦ -(((t + h) - t)⁻¹ •
        (interpolatedPath (η' (ψ m)) (Y (ψ m)) (t + h) -
          interpolatedPath (η' (ψ m)) (Y (ψ m)) t))) atTop
        (𝓝 (-(h⁻¹ • (γ_lim (t + h) - γ_lim t)))) := by
      rw [add_sub_cancel_left]
      exact ((((hunifY T hT.le).tendsto_at hth_mem).sub
        ((hunifY T hT.le).tendsto_at htmem)).const_smul h⁻¹).neg
    have hcl_mem : -(h⁻¹ • (γ_lim (t + h) - γ_lim t)) ∈
        closure (Metric.thickening (ε' / 2) (H (γ_lim t))) := by
      refine isClosed_closure.mem_of_tendsto hlim_q ?_
      have hev_unif : ∀ᶠ m in atTop, ∀ s ∈ Set.Icc 0 T,
          dist (γ_lim s) (interpolatedPath (η' (ψ m)) (Y (ψ m)) s) < ρ / 4 :=
        Metric.tendstoUniformlyOn_iff.mp (hunifY T hT.le) (ρ / 4) (by positivity)
      have hev_δ : ∀ᶠ m in atTop, ∀ k, δ (k₀ (ψ m) + k) < ρ / 8 := by
        obtain ⟨Kδ, hKδ⟩ := eventually_atTop.mp
          (hδ_zero.eventually (gt_mem_nhds (show (0 : ℝ) < ρ / 8 by positivity)))
        obtain ⟨Mδ, hMδ⟩ := eventually_atTop.mp (hk₀_tend.eventually_ge_atTop Kδ)
        refine eventually_atTop.mpr ⟨Mδ, fun m hm k ↦ ?_⟩
        exact hKδ (k₀ (ψ m) + k) ((hMδ m hm).trans (Nat.le_add_right _ _))
      have hev_r : ∀ᶠ m in atTop, r_n (ψ m) < ρ / 8 :=
        hr_lim.eventually (gt_mem_nhds (by positivity))
      have hev_η : ∀ᶠ m in atTop, ∀ k, (M : ℝ) * η' (ψ m) k < ρ / 4 := by
        obtain ⟨Kη, hKη⟩ := eventually_atTop.mp
          (hη_zero.eventually (gt_mem_nhds (show 0 < (ρ / 4) / ((M : ℝ) + 1) by positivity)))
        obtain ⟨Mη, hMη⟩ := eventually_atTop.mp (hk₀_tend.eventually_ge_atTop Kη)
        refine eventually_atTop.mpr ⟨Mη, fun m hm k ↦ ?_⟩
        have hlt := hKη (k₀ (ψ m) + k) ((hMη m hm).trans (Nat.le_add_right _ _))
        have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        calc (M : ℝ) * η' (ψ m) k ≤ ((M : ℝ) + 1) * η (k₀ (ψ m) + k) :=
              mul_le_mul_of_nonneg_right (by linarith) (hη_pos _).le
          _ < ((M : ℝ) + 1) * ((ρ / 4) / ((M : ℝ) + 1)) := mul_lt_mul_of_pos_left hlt hpos
          _ = ρ / 4 := by field_simp [hpos.ne']
      have hC : Convex ℝ (Metric.thickening (ε' / 2) (H (γ_lim t))) :=
        (hH.convex (γ_lim t)).thickening (ε' / 2)
      filter_upwards [hev_unif, hev_δ, hev_r, hev_η] with m hm_unif hm_δ hm_r hm_η
      refine subset_closure (neg_smul_sub_interpolatedPath_mem_of_convex
        (hη'_pos (ψ m)) (hη'_div (ψ m)) (hY_step (ψ m)) hC htmem.1
        (lt_add_of_pos_right t hh_pos) ?_)
      intro k _ hpos_w
      set n := ψ m
      set s : ℝ := max t (stepClock (η' n) k)
      have hs_mem_Icc : s ∈ Set.Icc 0 T :=
        ⟨htmem.1.trans (le_max_left _ _), hpos_w.le.trans ((min_le_left _ _).trans hth_mem.2)⟩
      have hs_cell : s ∈ Set.Icc (stepClock (η' n) k) (stepClock (η' n) (k + 1)) :=
        ⟨le_max_right _ _, hpos_w.le.trans (min_le_right _ _)⟩
      have hk_lt_J : k < J n := (stepClock_strictMono (hη'_pos n)).lt_iff_lt.mp
        ((le_max_right t (stepClock (η' n) k)).trans_lt
          (hs_mem_Icc.2.trans_lt (by linarith [hJ_gt n])))
      have hdY_eq : dY n k = d' n k := ite_eq_left_iff.mpr fun h ↦ absurd hk_lt_J h
      have hYk_eq : Y n k = z' n k + ∑ i ∈ Finset.range k, η' n i • ζ' n i := by
        dsimp only [Y]; rw [min_eq_left hk_lt_J.le]
      have hdist_Yk_s : dist (Y n k) (interpolatedPath (η' n) (Y n) s) < ρ / 4 := by
        rw [dist_comm, dist_eq_norm]
        have h1 : ‖interpolatedPath (η' n) (Y n) s - Y n k‖ ≤ (M : ℝ) * η' n k := by
          refine (norm_interpolatedPath_sub_le (hη'_pos n) (Y n) hs_cell).trans ?_
          rw [hY_step n k, hdY_eq, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (hη'_pos n k).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hd'_norm n k) (hη'_pos n k).le
        linarith [hm_η k]
      have hdist_s_lim : dist (interpolatedPath (η' n) (Y n) s) (γ_lim s) < ρ / 4 := by
        rw [dist_comm]; exact hm_unif s hs_mem_Icc
      have hst : dist s t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
        linarith [hpos_w.le.trans (min_le_left _ _)]
      have hdist_lim_t : dist (γ_lim s) (γ_lim t) < ρ / 4 := by
        have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip_Icc) s hs_mem_Icc t htmem
        have h2 : (M : ℝ) * dist s t < ρ / 4 := calc
          (M : ℝ) * dist s t ≤ ((M : ℝ) + 1) * dist s t :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ ≤ ((M : ℝ) + 1) * h := mul_le_mul_of_nonneg_left hst hpos.le
          _ < ((M : ℝ) + 1) * ((ρ / 4) / ((M : ℝ) + 1)) := mul_lt_mul_of_pos_left hhρ hpos
          _ = ρ / 4 := by field_simp [hpos.ne']
        exact h1.trans_lt h2
      have hdist_zk_Yk : dist (z' n k) (Y n k) < ρ / 8 := by
        rw [dist_comm, dist_eq_norm, hYk_eq, add_sub_cancel_left]
        exact (hW_bound n k hk_lt_J.le).trans hm_r
      obtain ⟨y, hy, w, hw, hdw⟩ := hd (k₀ n + k)
      change dist y (z' n k) ≤ δ (k₀ n + k) at hy
      have hδ_kk : δ (k₀ n + k) < ρ / 8 := hm_δ k
      rw [hdY_eq]
      refine hsub_enl ⟨y, ?_, w, hw, ?_⟩
      · linarith [dist_triangle y (z' n k) (γ_lim t), dist_triangle (z' n k) (Y n k) (γ_lim t),
          dist_triangle (Y n k) (interpolatedPath (η' n) (Y n) s) (γ_lim t),
          dist_triangle (interpolatedPath (η' n) (Y n) s) (γ_lim s) (γ_lim t)]
      · change dist (d' n k) w ≤ δ (k₀ n + k) at hdw
        linarith
    have hinf1 := infDist_le_of_mem_closure_thickening' (half_pos hε').le hcl_mem
    have hinf2 : Metric.infDist (-v t) (H (γ_lim t)) ≤
        Metric.infDist (-(h⁻¹ • (γ_lim (t + h) - γ_lim t))) (H (γ_lim t)) +
          dist (-v t) (-(h⁻¹ • (γ_lim (t + h) - γ_lim t))) := Metric.infDist_le_infDist_add_dist
    rw [dist_neg_neg, dist_comm] at hinf2
    linarith
  obtain ⟨M_fin, hM_fin⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunifZ ε hε)
  refine hbad (N_cut (ψ M_fin)) ⟨γ_lim, hsol_lim, hlim_mem, fun t ht ↦ ?_⟩
  rw [dist_comm]
  exact (hM_fin M_fin le_rfl t ht).le

/-- **Finite-horizon differential-inclusion shadowing with Kushner–Clark tail-window noise**:
for a Marchaud map `H` on a finite-dimensional real normed space `E`, compact `K ⊆ X`, `T > 0`,
and `ε > 0`, every bounded discrete trajectory `z (k + 1) = z k - η k • (d k + ζ k)` in `K` with
`0 < η k`, `η k → 0`, `¬ Summable η`, `d k ∈ setValuedEnlargement H (δ k) (z k)` (`δ k → 0`), and
`ProbabilityTheory.IsKushnerClarkNoise η ζ` is eventually shadowed on `[0, T]` within `ε` by an
exact finite-horizon differential inclusion solution `γ` taking values in `X`. -/
theorem exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark
    {H : E → Set E} (hH : IsMarchaudMap H) {X K : Set E}
    (hK : IsCompact K) (hKX : K ⊆ X) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hz : ∀ k, z k ∈ K) (hη_pos : ∀ k, 0 < η k)
    (hη_zero : Tendsto η atTop (𝓝 0)) (hη_div : ¬ Summable η)
    (hstep : ∀ k, z (k + 1) = z k - η k • (d k + ζ k))
    (hd : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k))
    (hδ_zero : Tendsto δ atTop (𝓝 0)) (hζ : IsKushnerClarkNoise η ζ) :
    ∀ᶠ k₀ in atTop, ∃ γ : ℝ → E, IsDiffInclusionSolOn H T γ ∧
      (∀ t ∈ Set.Icc 0 T, γ t ∈ X) ∧
      ∀ t ∈ Set.Icc 0 T,
        dist (interpolatedPath (fun j ↦ η (k₀ + j)) (fun j ↦ z (k₀ + j)) t) (γ t) ≤ ε :=
  (exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark_compact hH hK hT hε hz hη_pos
    hη_zero hη_div hstep hd hδ_zero hζ).mono fun _ ⟨γ, hsol, hmemK, hclose⟩ ↦
      ⟨γ, hsol, fun t ht ↦ hKX (hmemK t ht), hclose⟩

/-- **Asymptotic convergence of noisy discrete inclusions with Kushner–Clark tail-window noise**:
under the hypotheses of `ODE.exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark`, if `Ψ` is
a Lyapunov function for `H` on `X` relative to a nonempty closed set `A` and
`(Ψ '' (A ∩ K)).Finite`, then `Metric.infDist (z k) A → 0`. -/
theorem tendsto_infDist_zero_of_kushnerClark_inclusion
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K : Set E} {Ψ : E → ℝ}
    (hK : IsCompact K) (hKX : K ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hAne : A.Nonempty) (hfin : (Ψ '' (A ∩ K)).Finite)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hz : ∀ k, z k ∈ K) (hη_pos : ∀ k, 0 < η k)
    (hη_zero : Tendsto η atTop (𝓝 0)) (hη_div : ¬ Summable η)
    (hstep : ∀ k, z (k + 1) = z k - η k • (d k + ζ k))
    (hd : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k))
    (hδ_zero : Tendsto δ atTop (𝓝 0)) (hζ : IsKushnerClarkNoise η ζ) :
    Tendsto (fun k ↦ Metric.infDist (z k) A) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨σ, hσ, hdrop_eps⟩ :=
    exists_pos_lyapunov_drop_on_compact hH hK hKX hΨ hAne (show 0 < ε / 4 by positivity)
  let L : Finset ℝ := hfin.toFinset
  have hmem_L : ∀ v, v ∈ L ↔ v ∈ Ψ '' (A ∩ K) := fun _ ↦ hfin.mem_toFinset
  let gaps : Finset ℝ := ((L ×ˢ L).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ |p.1 - p.2|)
  let gap : ℝ := if hg : gaps.Nonempty then gaps.min' hg else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with hg
    · rw [Finset.lt_min'_iff]; intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  have hgap_le : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → gap ≤ |a - b| := fun a ha b hb hab ↦ by
    have hmem : |a - b| ∈ gaps := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    simpa only [gap, dite_eq_left (show gaps.Nonempty from ⟨|a - b|, hmem⟩)] using
      Finset.min'_le gaps _ hmem
  let r : ℝ := min (σ / 8) (gap / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h8r : 8 * r ≤ σ := by linarith [min_le_left (σ / 8) (gap / 4)]
  have h4r_gap : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → 4 * r ≤ |a - b| := fun a ha b hb hab ↦ by
    linarith [min_le_right (σ / 8) (gap / 4), hgap_le a ha b hb hab]
  have hΨ_unif : UniformContinuousOn Ψ K :=
    hK.uniformContinuousOn_of_continuous (hΨ.2.1.mono hKX)
  have hδA_ex : ∃ δ_A > (0 : ℝ), δ_A ≤ ε / 2 ∧
      ∀ x ∈ K, Metric.infDist x A < δ_A → ∃ v ∈ L, |Ψ x - v| < r / 4 := by
    by_contra hno; push Not at hno
    choose xs hxs_K hxs_dist hxs_far using fun n : ℕ ↦
      hno (min (ε / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hε) (by positivity))
        (min_le_left _ _)
    obtain ⟨x, hxK, φ, hφ_mono, hx_lim⟩ := hK.tendsto_subseq hxs_K
    have hinf_zero : Metric.infDist x A = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto
        ((Metric.continuous_infDist_pt A).continuousAt.tendsto.comp hx_lim)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun n ↦ (hxs_dist (φ n)).le.trans (min_le_right _ _)))
        Metric.infDist_nonneg
    have hΨx_L : Ψ x ∈ L :=
      (hmem_L _).mpr ⟨x, ⟨(hΨ.1.mem_iff_infDist_zero hAne).mpr hinf_zero, hxK⟩, rfl⟩
    have hΨ_lim := continuousOn_tendsto_comp' hΨ.2.1 (hKX hxK) (fun n ↦ hKX (hxs_K (φ n))) hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΨ_lim (r / 4) (by positivity)
    have hlt := hN N le_rfl; rw [Real.dist_eq] at hlt
    linarith [hxs_far (φ N) (Ψ x) hΨx_L]
  obtain ⟨δ_A, hδA_pos, _, hδA_val⟩ := hδA_ex
  obtain ⟨σ_δ, hσδ, hdrop_delta⟩ :=
    exists_pos_lyapunov_drop_on_compact hH hK hKX hΨ hAne (half_pos hδA_pos)
  let ρ : ℝ := min (r / 16) (min (σ / 8) (σ_δ / 8))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2ρ_r : 2 * ρ < r / 4 := by linarith [min_le_left (r / 16) (min (σ / 8) (σ_δ / 8))]
  have h2ρ_σ : 2 * ρ ≤ σ / 4 := by
    linarith [(min_le_right (r / 16) _).trans (min_le_left (σ / 8) (σ_δ / 8))]
  have h2ρ_σδ : 2 * ρ ≤ σ_δ / 4 := by
    linarith [(min_le_right (r / 16) _).trans (min_le_right (σ / 8) (σ_δ / 8))]
  obtain ⟨η_Ψ, hηΨ_pos, hηΨ⟩ := Metric.uniformContinuousOn_iff.mp hΨ_unif ρ hρ_pos
  obtain ⟨ρ₀, hρ₀, M₀, hM₀, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  let M : ℝ := M₀ + ρ₀ + 1
  have hM_pos : 0 < M := by positivity
  let η_track : ℝ := min (η_Ψ / 2) (min (ε / 8) (δ_A / 4))
  have hη_track : 0 < η_track := lt_min (half_pos hηΨ_pos) (lt_min (by positivity) (by positivity))
  have happrox_ev := exists_stepsize_approx_diffInclusionSolOn_of_kushnerClark_compact hH hK
    (T := 3) (by norm_num) (half_pos hη_track) hz hη_pos hη_zero hη_div hstep hd hδ_zero hζ
  have hd_ev : ∀ᶠ k in atTop, ‖d k‖ ≤ M := by
    filter_upwards [hδ_zero.eventually (Metric.ball_mem_nhds 0 hρ₀)] with k hk
    have hδ_le : δ k ≤ ρ₀ := by
      have hlt := Metric.mem_ball.mp hk; rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le
    obtain ⟨y, hy, w, hw, hdw⟩ := hd k
    have hwM : ‖w‖ ≤ M₀ := hM_nhds (z k) (hz k) y (hy.trans hδ_le) w hw
    have hsub : ‖d k - w‖ ≤ ρ₀ := by rw [← dist_eq_norm]; exact hdw.trans hδ_le
    dsimp only [M]; linarith [norm_sub_norm_le (d k) w]
  have hsmul_ev : ∀ᶠ k in atTop, ‖η k • ζ k‖ < η_track / 4 :=
    (tendsto_norm_smul_zero_of_isKushnerClarkNoise hη_zero hζ).eventually
      (gt_mem_nhds (by positivity))
  have hη_ev : ∀ᶠ k in atTop, η k ≤ min (1 / 2) (η_track / (4 * M)) :=
    (hη_zero.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))).mono
      fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (happrox_ev.and (hd_ev.and (hsmul_ev.and hη_ev)))
  let z' : ℕ → E := fun k ↦ z (N₀ + k)
  let d' : ℕ → E := fun k ↦ d (N₀ + k)
  let ζ' : ℕ → E := fun k ↦ ζ (N₀ + k)
  let η' : ℕ → ℝ := fun k ↦ η (N₀ + k)
  have hη'_pos : ∀ k, 0 < η' k := fun k ↦ hη_pos (N₀ + k)
  have hη'_div : ¬ Summable η' := not_summable_shift' hη_div N₀
  have hz'_K : ∀ k, z' k ∈ K := fun k ↦ hz (N₀ + k)
  have hstep' : ∀ k, z' (k + 1) = z' k - η' k • (d' k + ζ' k) := fun k ↦ by
    dsimp only [z', d', ζ', η']; rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]; exact hstep _
  have hnode_close : ∀ t ≥ (0 : ℝ),
      dist (interpolatedPath η' z' t) (z' (stepClockIndex η' t)) < η_track / 2 := fun t ht ↦ by
    set k := stepClockIndex η' t
    have hcell := mem_Icc_stepClock_stepClockIndex' hη'_pos hη'_div ht
    have hk_spec := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    rw [dist_eq_norm]
    refine (norm_interpolatedPath_sub_le hη'_pos z' hcell).trans_lt ?_
    rw [hstep' k, sub_sub_cancel_left, norm_neg, smul_add]
    have h1 : ‖η' k • d' k‖ ≤ η_track / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (hη'_pos k).le]
      calc η' k * ‖d' k‖ ≤ (η_track / (4 * M)) * M :=
            mul_le_mul (hk_spec.2.2.2.trans (min_le_right _ _)) hk_spec.2.1
              (norm_nonneg _) (by positivity)
        _ = η_track / 4 := by field_simp [hM_pos.ne']
    linarith [norm_add_le (η' k • d' k) (η' k • ζ' k), hk_spec.2.2.1]
  have hc_min_ex : ∃ c_min : ℝ, ∀ x ∈ K, c_min ≤ Ψ x := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMinOn hKne (hΨ.2.1.mono hKX)
      exact ⟨Ψ x₀, fun x hx ↦ hx₀ hx⟩
    · exact ⟨0, fun x hx ↦ False.elim (hKne ⟨x, hx⟩)⟩
  obtain ⟨c_min, hc_min⟩ := hc_min_ex
  let idx : ℝ → ℕ := stepClockIndex η'
  have hwindow : ∀ t ≥ (0 : ℝ),
      (Ψ (z' (idx (t + 2))) ≤ Ψ (z' (idx t)) + 2 * ρ) ∧
      ((∃ s ∈ Set.Icc t (t + 1), ε / 2 < Metric.infDist (z' (idx s)) A) →
        Ψ (z' (idx (t + 2))) ≤ Ψ (z' (idx t)) - σ / 2) ∧
      (¬ Metric.infDist (z' (idx t)) A < δ_A →
        Ψ (z' (idx (t + 2))) ≤ Ψ (z' (idx t)) - σ_δ / 2) := fun t ht ↦ by
    set k₀ := idx t
    set τ := t - stepClock η' k₀
    have hcell_t := mem_Icc_stepClock_stepClockIndex' hη'_pos hη'_div ht
    have hτ_nn : 0 ≤ τ := sub_nonneg.mpr hcell_t.1
    have hτ_le : τ ≤ 1 / 2 := by
      have h1 : t - stepClock η' k₀ ≤ η' k₀ := by
        have := hcell_t.2; rw [stepClock_succ] at this; linarith
      exact h1.trans ((hN₀ (N₀ + k₀) (Nat.le_add_right N₀ k₀)).2.2.2.trans (min_le_left _ _))
    obtain ⟨γ, hγ_sol, hγ_K, hγ_close⟩ := (hN₀ (N₀ + k₀) (Nat.le_add_right N₀ k₀)).1
    have hclose_u : ∀ u ∈ Set.Icc (0 : ℝ) 2,
        dist (z' (idx (t + u))) (γ (τ + u)) < η_track := fun u hu ↦ by
      have hτu : τ + u ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hshift_eq : interpolatedPath (fun j ↦ η' (k₀ + j)) (fun j ↦ z' (k₀ + j)) (τ + u) =
          interpolatedPath η' z' (t + u) := by
        rw [interpolatedPath_shift_index' hη'_pos hη'_div z' k₀ hτu.1]
        congr 1; dsimp only [τ]; ring
      have h1 : dist (interpolatedPath (fun j ↦ η (N₀ + k₀ + j))
          (fun j ↦ z (N₀ + k₀ + j)) (τ + u)) (γ (τ + u)) ≤ η_track / 2 := hγ_close (τ + u) hτu
      have h1' : dist (interpolatedPath η' z' (t + u)) (γ (τ + u)) ≤ η_track / 2 := by
        rw [← hshift_eq]
        have hη_fn : (fun j ↦ η' (k₀ + j)) = (fun j ↦ η (N₀ + k₀ + j)) :=
          funext fun j ↦ by simp [η', Nat.add_assoc]
        have hz_fn : (fun j ↦ z' (k₀ + j)) = (fun j ↦ z (N₀ + k₀ + j)) :=
          funext fun j ↦ by simp [z', Nat.add_assoc]
        rw [hη_fn, hz_fn]
        exact h1
      have h2 := hnode_close (t + u) (by linarith [hu.1]); rw [dist_comm] at h2
      linarith [dist_triangle (z' (idx (t + u))) (interpolatedPath η' z' (t + u)) (γ (τ + u))]
    have hΨ_close : ∀ u ∈ Set.Icc (0 : ℝ) 2,
        |Ψ (z' (idx (t + u))) - Ψ (γ (τ + u))| < ρ := fun u hu ↦ by
      have hlt : dist (z' (idx (t + u))) (γ (τ + u)) < η_Ψ :=
        (hclose_u u hu).trans_le ((min_le_left _ _).trans (half_lt_self hηΨ_pos).le)
      have hτu : τ + u ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simpa only [Real.dist_eq] using hηΨ _ (hz'_K _) _ (hγ_K _ hτu) hlt
    have hΨ_0 := hΨ_close 0 ⟨le_rfl, by norm_num⟩
    have hΨ_2 := hΨ_close 2 ⟨by norm_num, le_rfl⟩
    rw [add_zero, add_zero] at hΨ_0
    have hanti : ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 3 → Ψ (γ s₂) ≤ Ψ (γ s₁) :=
      fun s₁ s₂ hs₁ h12 hs₂ ↦ hΨ.antitone hγ_sol (fun u hu ↦ hKX (hγ_K u hu)) hs₁ h12 hs₂
    refine ⟨?_, ?_, ?_⟩
    · have hγ_dec := hanti τ (τ + 2) hτ_nn (by linarith) (by linarith)
      linarith [(abs_lt.mp hΨ_0).1, (abs_lt.mp hΨ_2).2]
    · rintro ⟨s, hs, hinf_s⟩
      let u := s - t
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have hinf_γ : ε / 4 ≤ Metric.infDist (γ (τ + u)) A := by
        have htri := Metric.infDist_le_infDist_add_dist (x := z' (idx s)) (y := γ (τ + u)) (s := A)
        have hcl := hclose_u u ⟨hu.1, hu.2.trans (by norm_num)⟩; rw [add_sub_cancel] at hcl
        have hηε : η_track ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hshift_sol : IsDiffInclusionSolOn H 1 (fun w ↦ γ (w + (τ + u))) :=
        (hγ_sol.mono (by linarith [hu.1]) (by linarith [hu.2])).shift
          (by linarith [hu.1]) zero_le_one
      have hdrop := hdrop_eps (fun w ↦ γ (w + (τ + u))) hshift_sol
        (fun w hw ↦ hγ_K _ ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu.2]⟩)
        (by simpa using hinf_γ)
      simp only [zero_add] at hdrop
      have hdec1 := hanti τ (τ + u) hτ_nn (by linarith [hu.1]) (by linarith [hu.2])
      have hdec2 :=
        hanti (1 + (τ + u)) (τ + 2) (by linarith [hu.1]) (by linarith [hu.2]) (by linarith)
      linarith [(abs_lt.mp hΨ_0).1, (abs_lt.mp hΨ_2).2, h2ρ_σ]
    · intro hnotδ; push Not at hnotδ
      have hinf_γ : δ_A / 2 ≤ Metric.infDist (γ τ) A := by
        have htri := Metric.infDist_le_infDist_add_dist (x := z' (idx t)) (y := γ τ) (s := A)
        have hcl := hclose_u 0 ⟨le_rfl, by norm_num⟩; rw [add_zero, add_zero] at hcl
        have hηδ : η_track ≤ δ_A / 4 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hshift_sol : IsDiffInclusionSolOn H 1 (fun w ↦ γ (w + τ)) :=
        (hγ_sol.mono (by linarith) (by linarith)).shift hτ_nn zero_le_one
      have hdrop := hdrop_delta (fun w ↦ γ (w + τ)) hshift_sol
        (fun w hw ↦ hγ_K _ ⟨by linarith [hw.1], by linarith [hw.2]⟩) (by simpa using hinf_γ)
      simp only [zero_add] at hdrop
      have hdec2 := hanti (1 + τ) (τ + 2) (by linarith) (by linarith) (by linarith)
      linarith [(abs_lt.mp hΨ_0).1, (abs_lt.mp hΨ_2).2, h2ρ_σδ]
  have hparity : ∀ (off : ℝ), 0 ≤ off →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (2 * (n : ℝ) + off) (2 * (n : ℝ) + off + 1),
        Metric.infDist (z' (idx s)) A ≤ ε / 2 := fun off hoff ↦ by
    have hstep_eq : ∀ n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) + off = (2 * (n : ℝ) + off) + 2 := fun n ↦ by
      push_cast; ring
    obtain ⟨N, hN⟩ := eventually_not_of_finite_band_descent (L := L)
      (u := fun n ↦ Ψ (z' (idx (2 * (n : ℝ) + off))))
      (P_bad := fun n ↦ ∃ s ∈ Set.Icc (2 * (n : ℝ) + off) (2 * (n : ℝ) + off + 1),
        ε / 2 < Metric.infDist (z' (idx s)) A)
      (P_good := fun n ↦ Metric.infDist (z' (idx (2 * (n : ℝ) + off))) A < δ_A)
      (c_min := c_min) (σ := σ) (σ_δ := σ_δ) (r := r) (ρ := ρ)
      (fun n ↦ hc_min _ (hz'_K _)) hσδ hr h8r h4r_gap h2ρ_r
      (fun n ↦ by rw [hstep_eq n]; exact (hwindow _ (by positivity)).1)
      (fun n hbn ↦ by rw [hstep_eq n]; exact (hwindow _ (by positivity)).2.1 hbn)
      (fun n hng ↦ by rw [hstep_eq n]; exact (hwindow _ (by positivity)).2.2 hng)
      (fun n hg ↦ hδA_val _ (hz'_K _) hg)
    exact ⟨N, fun n hn s hs ↦ not_lt.mp fun hgt ↦ hN n hn ⟨s, hs, hgt⟩⟩
  obtain ⟨N_even, hN_even⟩ := hparity 0 le_rfl
  obtain ⟨N_odd, hN_odd⟩ := hparity 1 zero_le_one
  let T_cut : ℝ := 2 * (max N_even N_odd : ℝ) + 1
  have hT_cut_nn : 0 ≤ T_cut := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (((tendsto_stepClock_atTop_iff_not_summable fun k ↦ (hη'_pos k).le).mpr
      hη'_div).eventually_ge_atTop T_cut)
  refine ⟨N₀ + K₀, fun k hk ↦ ?_⟩
  let j := k - N₀
  have hkj : N₀ + j = k := Nat.add_sub_of_le ((Nat.le_add_right N₀ K₀).trans hk)
  have ht_ge : T_cut ≤ stepClock η' j := hK₀ j (by omega)
  have hidx_eq : idx (stepClock η' j) = j :=
    stepClockIndex_eq_of_mem_Ico hη'_pos ⟨le_rfl, stepClock_strictMono hη'_pos (Nat.lt_succ_self j)⟩
  have hzj : z' (idx (stepClock η' j)) = z k := by rw [hidx_eq]; dsimp only [z']; rw [hkj]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, ← hzj]
  let m : ℕ := Nat.floor (stepClock η' j)
  have hm_le : (m : ℝ) ≤ stepClock η' j := Nat.floor_le (hT_cut_nn.trans ht_ge)
  have hm_lt : stepClock η' j < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_ge : 2 * max N_even N_odd + 1 ≤ m := Nat.le_floor (by push_cast; exact ht_ge)
  have hle_eps : Metric.infDist (z' (idx (stepClock η' j))) A ≤ ε / 2 := by
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq_ge : N_even ≤ q := by omega
      have hm_eq : (m : ℝ) = 2 * (q : ℝ) + 0 := by rw [hq]; push_cast; ring
      exact hN_even q hq_ge (stepClock η' j) ⟨by linarith, by linarith⟩
    · have hq_ge : N_odd ≤ q := by omega
      have hm_eq : (m : ℝ) = 2 * (q : ℝ) + 1 := by rw [hq]; push_cast; ring
      exact hN_odd q hq_ge (stepClock η' j) ⟨by linarith, by linarith⟩
  exact hle_eps.trans_lt (half_lt_self hε)

end KushnerClarkTracking

end ODE
