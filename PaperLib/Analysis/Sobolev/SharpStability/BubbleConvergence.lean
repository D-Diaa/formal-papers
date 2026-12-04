module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import PaperLib.Analysis.Sobolev.SharpStability.ConcentrationMeasure

import PaperLib.Analysis.Sobolev.SharpStability.ReverseHolderAtomic
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lions Concentration-Compactness and Qualitative Bubble Convergence in `D^{1,p}_0`

This module combines the functional-analytic and local compactness infrastructure of
`D1p0Compactness` with the Lévy concentration normalization and Lions measure inequalities of
`ConcentrationMeasure` to establish Lions's (1985) qualitative bubble convergence theorem for
minimizing sequences of the sharp Sobolev inequality in `D^{1,p}_0(E)` over a finite-dimensional
real inner product space `E` with an additive Haar measure `μ` (and its specialization to
`EuclideanSpace ℝ (Fin n)` with `volume`):

Assuming the sharp Sobolev inequality `‖u‖_{p*} ≤ S ‖∇ u‖_p` (`0 < S`) on `D^{1,p}_0(E)`, every
minimizing sequence with `‖u_k‖_{p*} = 1` and `‖∇ u_k‖_p → S⁻¹` admits a subsequence,
translations `y_k ∈ E`, and dilations `r_k > 0` such that the normalized sequence converges
strongly in `D^{1,p}_0(E)` to an extremal `U` with `‖U‖_{p*} = 1` and `‖∇ U‖_p = S⁻¹`
(`TauCeti.D1p0.exists_subseq_translate_dilate_tendsto_extremal`,
`TauCeti.exists_subseq_translate_dilate_tendsto_extremal_euclideanSpace`).

## Main declarations

* `TauCeti.D1p0.exists_subseq_translate_dilate_tendsto_extremal`: Lions's qualitative bubble
  convergence theorem in `D^{1,p}_0(E)` for any finite-dimensional real inner product space `E`
  and additive Haar measure `μ`.
* `TauCeti.exists_subseq_translate_dilate_tendsto_extremal_euclideanSpace`: Euclidean
  specialization on `EuclideanSpace ℝ (Fin n)` with `sobolevConjugate n p`.
* `TauCeti.sobolevConjugate_ennreal_inv_add_finrank_inv_eq`: critical Sobolev exponent identity in
  `ℝ≥0∞` on `EuclideanSpace ℝ (Fin n)`.
* `TauCeti.bubbleConvergence_concentration_witness`: concrete `[Nontrivial]` non-vacuity witness
  on `EuclideanSpace ℝ (Fin 3)` (`p = 2`, `p* = 6`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient NNReal Pointwise

namespace TauCeti

/-! ### Main qualitative bubble convergence theorems -/

/-- Strict concavity `t < t^θ` for `0 < t < 1` and `θ < 1` forces `m₀ = 1` whenever
`m₀ + ∑_i a_i + ν_inf = 1`, `m₀^θ + ∑_i a_i^θ + ν_inf^θ ≤ 1`, `0 ≤ ν_inf < 1`, and `0 ≤ a_i ≤ 1/2`.
-/
private theorem first_eq_one_of_strict_concave_mass {ι : Type*} {θ m₀ ν_inf : ℝ} {a : ι → ℝ}
    (hθ : θ < 1) (hm₀_nn : 0 ≤ m₀) (hν_nn : 0 ≤ ν_inf) (hν_lt : ν_inf < 1)
    (ha_nn : ∀ i, 0 ≤ a i) (ha_le_half : ∀ i, a i ≤ 1 / 2)
    (hsum_a : Summable a) (hsum_θ : Summable (fun i ↦ a i ^ θ))
    (hmass : m₀ + (∑' i, a i) + ν_inf = 1)
    (hrpow : m₀ ^ θ + (∑' i, a i ^ θ) + ν_inf ^ θ ≤ 1) :
    m₀ = 1 := by
  have htsum_nn : 0 ≤ ∑' i, a i := tsum_nonneg ha_nn
  have hm₀_le1 : m₀ ≤ 1 := by linarith
  have hm₀_le : m₀ ≤ m₀ ^ θ := Real.self_le_rpow_of_le_one hm₀_nn hm₀_le1 hθ.le
  have hν_le : ν_inf ≤ ν_inf ^ θ := Real.self_le_rpow_of_le_one hν_nn hν_lt.le hθ.le
  have ha_le (i : ι) : a i ≤ a i ^ θ :=
    Real.self_le_rpow_of_le_one (ha_nn i) (by linarith [ha_le_half i]) hθ.le
  have htsum_le : (∑' i, a i) ≤ ∑' i, a i ^ θ := hsum_a.tsum_le_tsum ha_le hsum_θ
  have hν_eq : ν_inf = ν_inf ^ θ := by linarith
  have hν_zero : ν_inf = 0 := by
    by_contra hne
    have hpos : 0 < ν_inf := lt_of_le_of_ne hν_nn (Ne.symm hne)
    have hstrict : ν_inf < ν_inf ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hpos hν_lt hθ
    linarith
  have hall_zero : ∀ i, a i = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm hne)
    have hlt1 : a i < 1 := by linarith [ha_le_half i]
    have hstrict : a i < a i ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 hθ
    have hdiff : Summable (fun j ↦ a j ^ θ - a j) := hsum_θ.sub hsum_a
    have hle_diff := hdiff.le_tsum i fun j _ ↦ sub_nonneg.mpr (ha_le j)
    have htsum_sub := hsum_θ.tsum_sub hsum_a
    linarith
  have htsum_zero : (∑' i, a i) = 0 := by rw [funext hall_zero, tsum_zero]
  linarith

section MainTheorem

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

omit [mu.IsAddHaarMeasure] in
/-- Given a sequence of non-negative integrable functions `g : ℕ → E → ℝ` whose integrals against
every `f_c : C_c(E, ℝ)` converge to `∫ f_c ∂ν` and satisfy `1/4 ≤ ∫_{B(0,1)} g_k` and
`∫_{B(z,1)} g_k ≤ 1/2` for all `k` and `z`, the finite limit measure `ν` satisfies
`1/4 ≤ (ν univ).toReal` and `(ν {x₀}).toReal ≤ 1/2` for every `x₀ : E`. -/
private theorem vague_limit_ball_bounds
    {g : ℕ → E → ℝ} (hg_nn : ∀ k x, 0 ≤ g k x) (hg_int : ∀ k, Integrable (g k) mu)
    {ν : Measure E} [IsFiniteMeasure ν]
    (hvague : ∀ f_c : C_c(E, ℝ),
      Tendsto (fun k ↦ ∫ x, f_c x * g k x ∂mu) atTop (𝓝 (∫ x, f_c x ∂ν)))
    (hball0 : ∀ k, (1 / 4 : ℝ) ≤ ∫ x in ball (0 : E) 1, g k x ∂mu)
    (hballz : ∀ k z, ∫ x in ball z 1, g k x ∂mu ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ (ν univ).toReal ∧ ∀ x₀ : E, (ν {x₀}).toReal ≤ 1 / 2 := by
  constructor
  · obtain ⟨f_cut, hfK, hfc, _, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : E) 1) isOpen_univ (subset_univ _)
    let f_c : C_c(E, ℝ) := ⟨f_cut, hfc⟩
    have hfc_nn (x : E) : 0 ≤ f_c x := (hfr x).1
    have hfc_le1 (x : E) : f_c x ≤ 1 := (hfr x).2
    have hk_ge (k : ℕ) : (1 / 4 : ℝ) ≤ ∫ x, f_c x * g k x ∂mu := by
      refine (hball0 k).trans ?_
      have hfc_int : Integrable (fun x ↦ f_c x * g k x) mu :=
        (hg_int k).mono' (f_c.continuous.aestronglyMeasurable.mul (hg_int k).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfc_nn x), abs_of_nonneg (hg_nn k x)]
            exact mul_le_of_le_one_left (hg_nn k x) (hfc_le1 x))
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono ((hg_int k).indicator measurableSet_ball) hfc_int fun x ↦ ?_
      by_cases hx : x ∈ ball (0 : E) 1
      · have h1x : f_c x = 1 := hfK (ball_subset_closedBall hx)
        rw [Set.indicator_of_mem hx, h1x, one_mul]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (hfc_nn x) (hg_nn k x)
    have hlim_ge : (1 / 4 : ℝ) ≤ ∫ x, f_c x ∂ν :=
      ge_of_tendsto (hvague f_c) (Eventually.of_forall hk_ge)
    have hfc_le_ν : ∫ x, f_c x ∂ν ≤ (ν univ).toReal := by
      calc ∫ x, f_c x ∂ν ≤ ∫ _ : E, (1 : ℝ) ∂ν :=
              integral_mono f_c.integrable (integrable_const 1) fun x ↦ hfc_le1 x
        _ = (ν univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    exact hlim_ge.trans hfc_le_ν
  · intro x₀
    obtain ⟨f_cut, hfK, hfc, hfU, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := x₀)) isOpen_ball (singleton_subset_iff.mpr (mem_ball_self one_pos))
    let f_c : C_c(E, ℝ) := ⟨f_cut, hfc⟩
    have hfc_nn (x : E) : 0 ≤ f_c x := (hfr x).1
    have hfc_le1 (x : E) : f_c x ≤ 1 := (hfr x).2
    have hind : Integrable (({x₀} : Set E).indicator fun _ : E ↦ (1 : ℝ)) ν :=
      (integrable_const 1).indicator (measurableSet_singleton x₀)
    have h1 : (ν {x₀}).toReal ≤ ∫ x, f_c x ∂ν := by
      calc (ν {x₀}).toReal = ∫ x, ({x₀} : Set E).indicator (fun _ : E ↦ (1 : ℝ)) x ∂ν := by
              rw [integral_indicator_const _ (measurableSet_singleton x₀), smul_eq_mul,
                mul_one, measureReal_def]
        _ ≤ ∫ x, f_c x ∂ν := integral_mono hind f_c.integrable fun x ↦ by
              by_cases hx : x = x₀
              · subst hx; have h1x : f_c x = 1 := hfK rfl; rw [Set.indicator_of_mem rfl, h1x]
              · rw [Set.indicator_of_notMem hx]; exact hfc_nn x
    have hk_le (k : ℕ) : ∫ x, f_c x * g k x ∂mu ≤ 1 / 2 := by
      refine le_trans ?_ (hballz k x₀)
      have hfc_int : Integrable (fun x ↦ f_c x * g k x) mu :=
        (hg_int k).mono' (f_c.continuous.aestronglyMeasurable.mul (hg_int k).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfc_nn x), abs_of_nonneg (hg_nn k x)]
            exact mul_le_of_le_one_left (hg_nn k x) (hfc_le1 x))
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono hfc_int ((hg_int k).indicator measurableSet_ball) fun x ↦ ?_
      by_cases hx : x ∈ ball x₀ 1
      · rw [Set.indicator_of_mem hx]
        exact mul_le_of_le_one_left (hg_nn k x) (hfc_le1 x)
      · have h0 : f_c x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfU hm)
        rw [Set.indicator_of_notMem hx, h0, zero_mul]
    exact h1.trans (le_of_tendsto (hvague f_c) (Eventually.of_forall hk_le))

/-- Given a normalized subsequence `v : ℕ → D1p0 mu ⊤ p` converging weakly to `U` and locally in
`L^p` to `sobolevEmbeddingL hexp U`, together with the excess measure `ν' ≤ ν` whose diffuse part
vanishes and total mass equals `∑' x : ν'.positiveSingletons, (ν' {x}).toReal`, the weak limit `U`
satisfies `‖sobolevEmbeddingL hexp U‖ = 1`, `‖U‖ = S⁻¹`, and `v → U` strongly in `D^{1,p}_0(E)`. -/
private theorem extremal_of_excess_atomic {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 < S)
    (hSob : ∀ u : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u‖ ≤ S * ‖u‖)
    {v : ℕ → D1p0 mu ⊤ p} {U : D1p0 mu ⊤ p}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (D1p0 mu ⊤ p) (v k))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 mu ⊤ p) U)))
    (hv_loc : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp U : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0))
    (hv_pstar : ∀ k, ‖D1p0.sobolevEmbeddingL hexp (v k)‖ = 1)
    (hv_min : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 (S⁻¹)))
    (hv_ball0 : ∀ k, (1 / 4 : ℝ) ≤ ∫ x in ball (0 : E) 1,
      |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu)
    (hv_ballz : ∀ k z, ∫ x in ball z 1,
      |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu ≤ 1 / 2)
    {ν μ ν_f ν' : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν_f] [IsFiniteMeasure ν']
    (hν_univ_real_le : (ν univ).toReal ≤ 1)
    (hμ_univ_le : (μ univ).toReal ≤ S ^ (-p.toReal))
    (hv_ν_vague : ∀ f_c : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, f_c x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu)
      atTop (𝓝 (∫ x, f_c x ∂ν)))
    (hv_μ_vague : ∀ f_c : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, f_c x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu)
      atTop (𝓝 (∫ x, f_c x ∂μ)))
    (hνf_univ_eq : (ν_f univ).toReal = ‖D1p0.sobolevEmbeddingL hexp U‖ ^ pstar.toReal)
    (hν'_add : ν' + ν_f = ν)
    (hν'_le_ν : ν' ≤ ν)
    (hν'_diff_zero : ν'.diffusePart = 0)
    (hν'_tsum_eq : (∑' x : ν'.positiveSingletons, (ν' {(x : E)}).toReal) =
      (ν' univ).toReal) :
    ‖D1p0.sobolevEmbeddingL hexp U‖ = 1 ∧ ‖U‖ = S⁻¹ ∧ Tendsto v atTop (𝓝 U) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hexp_props := sobolev_exp_props (E := E) hp hpstar hexp
  obtain ⟨-, hp_top, hpstar0, -, hn_pos, hp_real, hp_lt_pstar_real, -⟩ := hexp_props
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn_pos
  set p₀ : ℝ := p.toReal
  set q₀ : ℝ := pstar.toReal
  set θ : ℝ := p₀ / q₀
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp_real
  have hq₀_pos : 0 < q₀ := hp₀_pos.trans hp_lt_pstar_real
  have hθ_lt_one : θ < 1 := (div_lt_one hq₀_pos).mpr hp_lt_pstar_real
  -- Step 6: Apply Inequalities (II), (III), and (IV)!
  have hatom : ∀ x : E, (ν' {x}).toReal ^ θ ≤ S ^ p₀ * (μ {x}).toReal :=
    singleton_rpow_le_of_sharpSobolev_local hp hpstar hexp hS hSob hv_loc hν'_le_ν
      hv_ν_vague hv_μ_vague
  obtain ⟨hsum_atom_θ, hineq_III⟩ :=
    norm_rpow_add_tsum_atoms_le_measure_univ hp hp_top hS hv_weak hv_μ_vague hatom
  have hineq_IV :=
    escape_infinity_rpow_le hp hpstar hexp hS hSob hv_pstar hv_min hv_loc hν_univ_real_le
      hμ_univ_le hv_ν_vague hv_μ_vague
  -- Step 7: Combine mass conservation + strict concavity + Lévy concentration bounds!
  set m₀ : ℝ := ‖D1p0.sobolevEmbeddingL hexp U‖ ^ q₀
  set ν_inf : ℝ := 1 - (ν univ).toReal
  have hmass_sum : m₀ + (∑' x : ν'.positiveSingletons, (ν' {(x : E)}).toReal) + ν_inf = 1 := by
    rw [hν'_tsum_eq]
    have hadd : ((ν' + ν_f) univ).toReal = (ν univ).toReal :=
      congrArg (fun σ : Measure E ↦ (σ univ).toReal) hν'_add
    rw [add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hνf_univ_eq] at hadd
    dsimp only [m₀, ν_inf] at hadd ⊢
    linarith
  have hU_sob : S ^ (-p₀) * m₀ ^ θ ≤ ‖U‖ ^ p₀ := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hSob U) hp₀_pos.le
    rw [Real.mul_rpow hS.le (norm_nonneg _)] at h1
    have hm₀_θ : m₀ ^ θ = ‖D1p0.sobolevEmbeddingL hexp U‖ ^ p₀ := by
      dsimp only [m₀, θ]
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq₀_pos.ne']
    rw [hm₀_θ]
    calc S ^ (-p₀) * ‖D1p0.sobolevEmbeddingL hexp U‖ ^ p₀
        ≤ S ^ (-p₀) * (S ^ p₀ * ‖U‖ ^ p₀) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hS.le _)
      _ = ‖U‖ ^ p₀ := by
          rw [← mul_assoc, ← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero, one_mul]
  have hν_inf_bound : S ^ (-p₀) * ν_inf ^ θ ≤ S ^ (-p₀) - (μ univ).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hineq_IV (Real.rpow_nonneg hS.le (-p₀))
    rwa [← mul_assoc, ← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero, one_mul] at h1
  have hsum_θ_only : Summable (fun x : ν'.positiveSingletons ↦ (ν' {(x : E)}).toReal ^ θ) := by
    refine (hsum_atom_θ.mul_left (S ^ p₀)).congr fun x ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add hS, add_neg_cancel, Real.rpow_zero, one_mul]
  have hsum_rpow_le_one :
      m₀ ^ θ + (∑' x : ν'.positiveSingletons, (ν' {(x : E)}).toReal ^ θ) + ν_inf ^ θ ≤ 1 := by
    have hS_inv_pos : 0 < S ^ (-p₀) := Real.rpow_pos_of_pos hS _
    have htsum_factor : (∑' x : ν'.positiveSingletons,
        S ^ (-p₀) * (ν' {(x : E)}).toReal ^ θ) =
        S ^ (-p₀) * ∑' x : ν'.positiveSingletons, (ν' {(x : E)}).toReal ^ θ := tsum_mul_left
    have hcomb : S ^ (-p₀) * (m₀ ^ θ +
        (∑' x : ν'.positiveSingletons, (ν' {(x : E)}).toReal ^ θ) + ν_inf ^ θ) ≤ S ^ (-p₀) := by
      calc S ^ (-p₀) * (m₀ ^ θ +
            (∑' x : ν'.positiveSingletons, (ν' {(x : E)}).toReal ^ θ) + ν_inf ^ θ)
          = S ^ (-p₀) * m₀ ^ θ +
              (∑' x : ν'.positiveSingletons, S ^ (-p₀) * (ν' {(x : E)}).toReal ^ θ) +
              S ^ (-p₀) * ν_inf ^ θ := by rw [htsum_factor]; ring
        _ ≤ ‖U‖ ^ p₀ +
              (∑' x : ν'.positiveSingletons, S ^ (-p₀) * (ν' {(x : E)}).toReal ^ θ) +
              S ^ (-p₀) * ν_inf ^ θ := by linarith [hU_sob]
        _ ≤ (μ univ).toReal + (S ^ (-p₀) - (μ univ).toReal) := add_le_add hineq_III hν_inf_bound
        _ = S ^ (-p₀) := by ring
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hcomb) hS_inv_pos
  have hsum_a : Summable (fun x : ν'.positiveSingletons ↦ (ν' {(x : E)}).toReal) :=
    ENNReal.summable_toReal (by
      have h : (∑' x : ν'.positiveSingletons, ν' {(x : E)}) ≤ ν' univ := by
        have hadd := Measure.atomicPart_add_diffusePart ν'
        rw [hν'_diff_zero, add_zero, Measure.atomicPart_eq_sum_dirac] at hadd
        conv_rhs => rw [← hadd]
        rw [Measure.sum_apply _ MeasurableSet.univ]
        simp
      exact (h.trans_lt (measure_lt_top ν' _)).ne)
  have hg_int (k : ℕ) :
      Integrable (fun x ↦ |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀) mu := by
    let f_k : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
    have hm : MemLp f_k pstar mu := by
      have h : MemLp f_k pstar (mu.restrict (⊤ : Opens E)) :=
        Lp.memLp (D1p0.sobolevEmbeddingL hexp (v k))
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    simpa only [f_k, Real.norm_eq_abs] using hm.integrable_norm_rpow hpstar0 hpstar
  obtain ⟨hν_ge_quarter, hν_singleton_le_half⟩ := vague_limit_ball_bounds
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hg_int hv_ν_vague hv_ball0 hv_ballz
  have hm₀_eq_one : m₀ = 1 :=
    first_eq_one_of_strict_concave_mass hθ_lt_one (Real.rpow_nonneg (norm_nonneg _) _)
      (sub_nonneg.mpr hν_univ_real_le) (by linarith [hν_ge_quarter])
      (fun (x : ν'.positiveSingletons) ↦ ENNReal.toReal_nonneg)
      (fun (x : ν'.positiveSingletons) ↦
        (ENNReal.toReal_mono (measure_ne_top ν _) (hν'_le_ν _)).trans
          (hν_singleton_le_half (x : E)))
      hsum_a hsum_θ_only hmass_sum hsum_rpow_le_one
  have hU_pstar_one : ‖D1p0.sobolevEmbeddingL hexp U‖ = 1 := by
    have h1 := congrArg (· ^ (1 / q₀)) hm₀_eq_one
    dsimp only [m₀] at h1
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq₀_pos.ne',
      Real.rpow_one, Real.one_rpow] at h1
  have hU_norm_le : ‖U‖ ≤ S⁻¹ := norm_le_of_tendsto_toWeakSpace hv_weak hv_min
  have hU_norm_ge : S⁻¹ ≤ ‖U‖ := by
    have h1 := hSob U
    rw [hU_pstar_one] at h1
    exact (inv_le_iff_one_le_mul₀' hS).mpr h1
  have hU_norm_eq : ‖U‖ = S⁻¹ := le_antisymm hU_norm_le hU_norm_ge
  have : UniformConvexSpace (D1p0 mu ⊤ p) := D1p0.uniformConvexSpace hp hp_top
  have hv_strong : Tendsto v atTop (𝓝 U) :=
    tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hv_weak (by rwa [hU_norm_eq])
  exact ⟨hU_pstar_one, hU_norm_eq, hv_strong⟩

/-- Given a normalized subsequence `v : ℕ → D1p0 mu ⊤ p` converging weakly to `U`, locally in
`L^p` and pointwise a.e. to `sobolevEmbeddingL hexp U`, with `‖sobolevEmbeddingL hexp (v k)‖ = 1`,
`‖v k‖ → S⁻¹`, Lévy concentration bounds `1/4 ≤ ∫_{B(0,1)} |v_k|^{p*}` and
`∫_{B(z,1)} |v_k|^{p*} ≤ 1/2`, and vague limits `ν`, `μ`, `μ_tilde`, the weak limit `U` satisfies
`‖sobolevEmbeddingL hexp U‖ = 1`, `‖U‖ = S⁻¹`, and `v → U` strongly in `D^{1,p}_0(E)`. -/
private theorem extremal_of_normalized_vague_limits {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 < S)
    (hSob : ∀ u : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u‖ ≤ S * ‖u‖)
    {v : ℕ → D1p0 mu ⊤ p} {U : D1p0 mu ⊤ p}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (D1p0 mu ⊤ p) (v k))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 mu ⊤ p) U)))
    (hv_loc : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp U : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0))
    (hv_ae : ∀ᵐ x ∂mu,
      Tendsto (fun k ↦ (D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x)
        atTop (𝓝 ((D1p0.sobolevEmbeddingL hexp U : E → ℝ) x)))
    (hv_pstar : ∀ k, ‖D1p0.sobolevEmbeddingL hexp (v k)‖ = 1)
    (hv_min : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 (S⁻¹)))
    (hv_ball0 : ∀ k, (1 / 4 : ℝ) ≤ ∫ x in ball (0 : E) 1,
      |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu)
    (hv_ballz : ∀ k z, ∫ x in ball z 1,
      |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu ≤ 1 / 2)
    {ν μ μ_tilde : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure μ_tilde]
    (hν_univ_real_le : (ν univ).toReal ≤ 1)
    (hμ_univ_le : (μ univ).toReal ≤ S ^ (-p.toReal))
    (hv_ν_vague : ∀ f_c : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, f_c x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu)
      atTop (𝓝 (∫ x, f_c x ∂ν)))
    (hv_μ_vague : ∀ f_c : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, f_c x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu)
      atTop (𝓝 (∫ x, f_c x ∂μ)))
    (hv_μt_vague : ∀ f_c : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, f_c x *
        ‖((v k - U : D1p0 mu ⊤ p) : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu)
      atTop (𝓝 (∫ x, f_c x ∂μ_tilde))) :
    ‖D1p0.sobolevEmbeddingL hexp U‖ = 1 ∧ ‖U‖ = S⁻¹ ∧ Tendsto v atTop (𝓝 U) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, -, _, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  set p₀ : ℝ := p.toReal
  set q₀ : ℝ := pstar.toReal
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp_real
  have hq₀_pos : 0 < q₀ := hp₀_pos.trans hp_lt_pstar_real
  -- Step 4: Construct `ν_f := |f₀|^{q₀} dmu`, prove `ν_f ≤ ν` via weighted Brezis--Lieb,
  -- and set `ν' := ν - ν_f`.
  let f₀ : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp U)
  have hf₀_mem : MemLp f₀ pstar mu := by
    have h : MemLp f₀ pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  have hf₀_int : Integrable (fun x ↦ |f₀ x| ^ q₀) mu := by
    simpa only [Real.norm_eq_abs] using hf₀_mem.integrable_norm_rpow hpstar0 hpstar
  let ν_f : Measure E := mu.withDensity fun x ↦ ENNReal.ofReal (|f₀ x| ^ q₀)
  have hνf_univ_eq : (ν_f univ).toReal = ‖D1p0.sobolevEmbeddingL hexp U‖ ^ q₀ := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (D1p0.sobolevEmbeddingL hexp U)
    have h1' : ∫ x, |f₀ x| ^ q₀ ∂mu = ‖D1p0.sobolevEmbeddingL hexp U‖ ^ q₀ := by
      have h2 : ∫ x, ‖f₀ x‖ ^ q₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖f₀ x‖ ^ q₀ ∂mu := by
        rw [Opens.coe_top, Measure.restrict_univ]
      simpa only [Real.norm_eq_abs] using h2.symm.trans h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₀_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), h1']
  have : IsFiniteMeasure ν_f := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₀_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_lt_top⟩
  have hBL : ∀ f_c : C_c(E, ℝ),
      Tendsto (fun k ↦ ∫ x, f_c x *
        |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x - f₀ x| ^ q₀ ∂mu)
        atTop (𝓝 (∫ x, f_c x ∂ν - ∫ x, f_c x ∂ν_f)) := by
    intro f_c
    obtain ⟨B, hB⟩ := f_c.continuous.norm.bddAbove_range_of_hasCompactSupport
      f_c.hasCompactSupport.norm
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, rfl⟩)
    have hfc_bound (x : E) : |f_c x| ≤ B := by
      have h1 : ‖(f_c : E → ℝ) x‖ ≤ B := hB ⟨x, rfl⟩
      rwa [Real.norm_eq_abs] at h1
    have hpstar_ofReal : ENNReal.ofReal q₀ = pstar := ENNReal.ofReal_toReal hpstar
    have hfk_mem (k : ℕ) : MemLp (D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ)
        (ENNReal.ofReal q₀) mu := by
      rw [hpstar_ofReal]
      let f_k : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
      have h : MemLp f_k pstar (mu.restrict (⊤ : Opens E)) :=
        Lp.memLp (D1p0.sobolevEmbeddingL hexp (v k))
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hfk_int_eq (k : ℕ) :
        ∫ x, |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu ≤ 1 := by
      let f_k : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar
        (D1p0.sobolevEmbeddingL hexp (v k))
      have h2 : ∫ x, ‖f_k x‖ ^ q₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖f_k x‖ ^ q₀ ∂mu := by
        rw [Opens.coe_top, Measure.restrict_univ]
      have h3 : ∫ x, ‖f_k x‖ ^ q₀ ∂mu = ‖D1p0.sobolevEmbeddingL hexp (v k)‖ ^ q₀ :=
        h2.symm.trans h1
      rw [hv_pstar k, Real.one_rpow] at h3
      exact (by simpa only [f_k, Real.norm_eq_abs] using h3 : _ = (1 : ℝ)).le
    have hf₀_mem' : MemLp f₀ (ENNReal.ofReal q₀) mu := by rwa [hpstar_ofReal]
    have hq₀_ge_one : 1 ≤ q₀ := (hp_real.trans hp_lt_pstar_real).le
    have hfc_meas : AEStronglyMeasurable (f_c : E → ℝ) mu := f_c.continuous.aestronglyMeasurable
    have hbl_diff := tendsto_integral_mul_abs_rpow_sub_brezisLieb hq₀_ge_one hB0 hfk_mem
      hfk_int_eq hf₀_mem' hv_ae hfc_meas hfc_bound
    have hνf_int : ∫ x, f_c x * |f₀ x| ^ q₀ ∂mu = ∫ x, f_c x ∂ν_f := by
      have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (|f₀ x| ^ q₀)) mu :=
        hf₀_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have hlt_top : ∀ᵐ x ∂mu, ENNReal.ofReal (|f₀ x| ^ q₀) < ⊤ :=
        Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul₀ haemeas hlt_top]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul, mul_comm]
    rw [hνf_int] at hbl_diff
    have hsub := (hv_ν_vague f_c).sub hbl_diff
    exact hsub.congr fun k ↦ by ring
  have hνf_le_ν : ν_f ≤ ν := by
    refine measure_le_of_forall_integral_compactlySupported_le fun f_c hf_c_nonneg ↦ ?_
    have hnonneg : ∀ k, 0 ≤ ∫ x, f_c x *
        |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x - f₀ x| ^ q₀ ∂mu := fun k ↦
      integral_nonneg fun x ↦ mul_nonneg (hf_c_nonneg x) (Real.rpow_nonneg (abs_nonneg _) _)
    have hge0 := ge_of_tendsto (hBL f_c) (Eventually.of_forall hnonneg)
    linarith
  let ν' : Measure E := ν - ν_f
  have hν'_add : ν' + ν_f = ν := Measure.sub_add_cancel_of_le hνf_le_ν
  have hν'_le_ν : ν' ≤ ν := by
    rw [← hν'_add]
    exact Measure.le_add_right le_rfl
  have : IsFiniteMeasure ν' := ⟨(hν'_le_ν univ).trans_lt (measure_lt_top ν _)⟩
  have hν'_int (f_c : C_c(E, ℝ)) : ∫ x, f_c x ∂ν' = ∫ x, f_c x ∂ν - ∫ x, f_c x ∂ν_f := by
    have h1 : ∫ x, f_c x ∂(ν' + ν_f) = ∫ x, f_c x ∂ν' + ∫ x, f_c x ∂ν_f :=
      integral_add_measure f_c.integrable f_c.integrable
    rw [hν'_add] at h1
    linarith
  -- Step 5: Verify Inequality (I) for `ν'` and `μ_tilde`:
  have hRH_ν' : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, |ψ x| ^ q₀ ∂ν') ^ (1 / q₀) ≤ S * (∫ x, |ψ x| ^ p₀ ∂μ_tilde) ^ (1 / p₀) := by
    intro ψ hψ hψ_cpt
    let w_seq : ℕ → D1p0 mu ⊤ p := fun k ↦ v k - U
    have hk_ineq (k : ℕ) :=
      D1p0.cutoff_sharpSobolev_le hp hpstar hexp hS.le hSob hψ hψ_cpt (w_seq k)
    let φ_q : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ x| ^ q₀, hψ.continuous.abs.rpow_const fun _ ↦ Or.inr hq₀_pos.le⟩,
        hψ_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ q₀) (by simp [Real.zero_rpow hq₀_pos.ne'])⟩
    let φ_p : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ x| ^ p₀, hψ.continuous.abs.rpow_const fun _ ↦ Or.inr hp₀_pos.le⟩,
        hψ_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ p₀) (by simp [Real.zero_rpow hp₀_pos.ne'])⟩
    have hw_sub_ae (k : ℕ) : (D1p0.sobolevEmbeddingL hexp (w_seq k) : E → ℝ) =ᵐ[mu]
        (D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) - f₀ := by
      let fw : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (w_seq k))
      let fv : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
      have hsub : fw =ᵐ[mu.restrict (⊤ : Opens E)] fv - f₀ := by
        dsimp only [fw, fv, w_seq, f₀]; rw [map_sub]; exact Lp.coeFn_sub _ _
      rwa [Opens.coe_top, Measure.restrict_univ] at hsub
    have hLHS_tend : Tendsto
        (fun k ↦ (∫ x, |ψ x| ^ q₀ *
          |(D1p0.sobolevEmbeddingL hexp (w_seq k) : E → ℝ) x| ^ q₀ ∂mu) ^ (1 / q₀))
        atTop (𝓝 ((∫ x, φ_q x ∂ν') ^ (1 / q₀))) := by
      have hint_congr (k : ℕ) :
          ∫ x, |ψ x| ^ q₀ * |(D1p0.sobolevEmbeddingL hexp (w_seq k) : E → ℝ) x| ^ q₀ ∂mu =
            ∫ x, φ_q x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x - f₀ x| ^ q₀ ∂mu :=
        integral_congr_ae ((hw_sub_ae k).mono fun x hx ↦ by
          dsimp only [φ_q, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]
          rw [hx, Pi.sub_apply])
      simp_rw [hint_congr]
      rw [hν'_int φ_q]
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q₀)).continuousAt.tendsto).comp
        (hBL φ_q)
    have hRHS1_tend :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p₀)).continuousAt.tendsto).comp
        (hv_μt_vague φ_p)
    have hw_meas (k : ℕ) : AEStronglyMeasurable
        (D1p0.sobolevEmbeddingL hexp (w_seq k) : E → ℝ) mu := by
      let fw : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (w_seq k))
      have h : AEStronglyMeasurable fw (mu.restrict (⊤ : Opens E)) :=
        Lp.aestronglyMeasurable (D1p0.sobolevEmbeddingL hexp (w_seq k))
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hw_loc : Tendsto
        (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (w_seq k) : E → ℝ) - 0) p
          (mu.restrict (tsupport ψ))) atTop (𝓝 0) := by
      refine (hv_loc (tsupport ψ) hψ_cpt).congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [(hw_sub_ae k).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at hx ⊢
      exact hx.symm
    have hRHS2_tend : Tendsto
        (fun k ↦ (eLpNorm (fun x ↦
          (D1p0.sobolevEmbeddingL hexp (w_seq k) : E → ℝ) x • ∇ ψ x) p mu).toReal)
        atTop (𝓝 0) := by
      have hf0_zero : (fun x : E ↦ (0 : E → ℝ) x • ∇ ψ x) = 0 := by ext x; simp
      have hf0_grad : MemLp (fun x : E ↦ (0 : E → ℝ) x • ∇ ψ x) p mu := by
        rw [hf0_zero]; exact MemLp.zero
      have ht := tendsto_eLpNorm_smul_gradient_toReal hw_meas aestronglyMeasurable_zero
        hψ hψ_cpt hf0_grad hw_loc
      simpa [hf0_zero] using ht
    have hlim : (∫ x, φ_q x ∂ν') ^ (1 / q₀) ≤
        S * ((∫ x, φ_p x ∂μ_tilde) ^ (1 / p₀) + 0) :=
      le_of_tendsto_of_tendsto hLHS_tend
        ((hRHS1_tend.add hRHS2_tend).const_mul S) (Eventually.of_forall hk_ineq)
    rw [add_zero] at hlim
    exact hlim
  obtain ⟨hν'_diff_zero, hν'_tsum_eq⟩ :=
    excess_measure_diffusePart_eq_zero_of_contDiff_reverseHolder hp₀_pos hp_lt_pstar_real hS.le
      hRH_ν'
  exact extremal_of_excess_atomic hp hpstar hexp hS hSob hv_weak hv_loc hv_pstar hv_min
    hv_ball0 hv_ballz hν_univ_real_le hμ_univ_le hv_ν_vague hv_μ_vague hνf_univ_eq hν'_add
    hν'_le_ν hν'_diff_zero hν'_tsum_eq

/-- **Lions's qualitative bubble convergence theorem in `D^{1,p}_0(E)`**:
let `E` be a finite-dimensional real inner product space with additive Haar measure `mu`,
`1 < p < ∞`, `pstar ≠ ⊤`, and `pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`. Assume the sharp Sobolev
inequality `‖D1p0.sobolevEmbeddingL hexp u‖ ≤ S * ‖u‖` holds for all `u ∈ D1p0 mu ⊤ p` with
constant `S > 0`.

For every minimizing sequence `u : ℕ → D1p0 mu ⊤ p` satisfying
`‖D1p0.sobolevEmbeddingL hexp (u k)‖ = 1` for all `k` and `‖u k‖ → S⁻¹`, there exist a strictly
increasing subsequence `φ : ℕ → ℕ`, dilation factors `r : ℕ → ℝ` (`hr : ∀ k, 0 < r k`),
translation vectors `y : ℕ → E`, and an extremal `U : D1p0 mu ⊤ p` such that:
* `‖D1p0.sobolevEmbeddingL hexp U‖ = 1`,
* `‖U‖ = S⁻¹` (so `‖D1p0.sobolevEmbeddingL hexp U‖ = S * ‖U‖`), and
* `D1p0.dilate mu p (r k) (hr k) (D1p0.translate mu p (y k) (u (φ k))) → U` strongly in
  `D^{1,p}_0(E)` as `k → ∞`. -/
theorem D1p0.exists_subseq_translate_dilate_tendsto_extremal {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 < S)
    (hSob : ∀ u : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u‖ ≤ S * ‖u‖)
    {u : ℕ → D1p0 mu ⊤ p}
    (hu_norm : ∀ k, ‖D1p0.sobolevEmbeddingL hexp (u k)‖ = 1)
    (hu_min : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 (S⁻¹))) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (y : ℕ → E) (U : D1p0 mu ⊤ p),
      StrictMono φ ∧
      ‖D1p0.sobolevEmbeddingL hexp U‖ = 1 ∧
      ‖U‖ = S⁻¹ ∧
      Tendsto (fun k ↦ D1p0.dilate mu p (r k) (hr k) (D1p0.translate mu p (y k) (u (φ k))))
        atTop (𝓝 U) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, hp_top, hpstar0, -, hn_pos, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn_pos
  set p₀ : ℝ := p.toReal
  set q₀ : ℝ := pstar.toReal
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp_real
  -- Step 1: Normalize each `u k` via `D1p0.exists_translate_dilate_concentration_normalized`.
  have hnorm_k (k : ℕ) :=
    D1p0.exists_translate_dilate_concentration_normalized hp hpstar hexp (hu_norm k)
  choose r₀ hr₀ y₀ hv₀_spec using hnorm_k
  let v₁ : ℕ → D1p0 mu ⊤ p := fun k ↦
    D1p0.dilate mu p (r₀ k) (hr₀ k) (D1p0.translate mu p (y₀ k) (u k))
  have hv₁_pstar (k : ℕ) : ‖D1p0.sobolevEmbeddingL hexp (v₁ k)‖ = 1 := (hv₀_spec k).1
  have hv₁_norm_eq (k : ℕ) : ‖v₁ k‖ = ‖u k‖ := (hv₀_spec k).2.1
  have hv₁_ball0 (k : ℕ) :
      (1 / 4 : ℝ) ≤ ∫ x in ball (0 : E) 1,
        |(D1p0.sobolevEmbeddingL hexp (v₁ k) : E → ℝ) x| ^ q₀ ∂mu := (hv₀_spec k).2.2.1
  have hv₁_ballz (k : ℕ) (z : E) :
      ∫ x in ball z 1, |(D1p0.sobolevEmbeddingL hexp (v₁ k) : E → ℝ) x| ^ q₀ ∂mu ≤ 1 / 2 :=
    (hv₀_spec k).2.2.2 z
  have hv₁_min : Tendsto (fun k ↦ ‖v₁ k‖) atTop (𝓝 (S⁻¹)) := by
    simpa only [hv₁_norm_eq] using hu_min
  -- Step 2: Extract a weakly convergent subsequence + local `L^p` + a.e. convergence.
  have hv₁_bdd : IsBounded (range v₁) := by
    obtain ⟨M₀, hM₀⟩ := hv₁_min.isBoundedUnder_le
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hM₀
    refine isBounded_iff_forall_norm_le.mpr ?_
    let B_fin : ℝ := (Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₁)⟩
      fun j ↦ ‖v₁ j‖
    refine ⟨max M₀ B_fin, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : N₁ ≤ k
    · exact (hN₁ k hk).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ ‖v₁ j‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨U, φ₁, hφ₁, hweak₁⟩ := D1p0.exists_subseq_tendsto_toWeakSpace hp hp_top hv₁_bdd
  obtain ⟨hloc₁, φ₂, hφ₂, hae₂⟩ :=
    D1p0.exists_subseq_local_lp_and_ae_tendsto hp hpstar hexp hweak₁
  let ψ₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ₂ : StrictMono ψ₂ := hφ₁.comp hφ₂
  -- Step 3: Extract vague limits `ν`, `μ`, and `μ_tilde` along further subsequences!
  obtain ⟨M_grad, hM_grad⟩ :=
    (hv₁_min.comp hψ₂.tendsto_atTop).isBoundedUnder_le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hM_grad
  let ψ₃ : ℕ → ℕ := fun k ↦ ψ₂ (k + N₀)
  have hψ₃ : StrictMono ψ₃ := hψ₂.comp (strictMono_id.add_const N₀)
  have hv₃_bound (k : ℕ) : ‖v₁ (ψ₃ k)‖ ≤ M_grad := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  have hM_grad_pos : 0 ≤ M_grad := (norm_nonneg _).trans (hv₃_bound 0)
  let σ_ν : ℕ → Measure E := fun k ↦
    mu.withDensity fun x ↦ ENNReal.ofReal
      (|(D1p0.sobolevEmbeddingL hexp (v₁ (ψ₃ k)) : E → ℝ) x| ^ q₀)
  let σ_μ : ℕ → Measure E := fun k ↦
    mu.withDensity fun x ↦ ENNReal.ofReal
      (‖(v₁ (ψ₃ k) : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀)
  let σ_μt : ℕ → Measure E := fun k ↦
    mu.withDensity fun x ↦ ENNReal.ofReal
      (‖((v₁ (ψ₃ k) - U : D1p0 mu ⊤ p) : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀)
  have hσ_ν_mass (k : ℕ) : σ_ν k univ ≤ (1 : ℝ≥0) := by
    let f_k : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v₁ (ψ₃ k)))
    have hm : MemLp f_k pstar mu := by
      have h : MemLp f_k pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hint : Integrable (fun x ↦ |f_k x| ^ q₀) mu := by
      simpa only [Real.norm_eq_abs] using hm.integrable_norm_rpow hpstar0 hpstar
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar
      (D1p0.sobolevEmbeddingL hexp (v₁ (ψ₃ k)))
    have h1' : ∫ x, |f_k x| ^ q₀ ∂mu = 1 := by
      have h2 : ∫ x, ‖f_k x‖ ^ q₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖f_k x‖ ^ q₀ ∂mu := by
        rw [Opens.coe_top, Measure.restrict_univ]
      have h3 : ∫ x, ‖f_k x‖ ^ q₀ ∂mu =
          ‖D1p0.sobolevEmbeddingL hexp (v₁ (ψ₃ k))‖ ^ q₀ := h2.symm.trans h1
      rw [hv₁_pstar (ψ₃ k), Real.one_rpow] at h3
      simpa only [Real.norm_eq_abs] using h3
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), h1']
    simp
  let C_μ : ℝ≥0 := ⟨M_grad ^ p₀, Real.rpow_nonneg hM_grad_pos _⟩
  have hσ_μ_mass (k : ℕ) : σ_μ k univ ≤ (C_μ : ℝ≥0∞) := by
    let g_k : E → E := ⇑(v₁ (ψ₃ k) : Lp E p (mu.restrict (⊤ : Opens E)))
    have hm : MemLp g_k p mu := by
      have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hint : Integrable (fun x ↦ ‖g_k x‖ ^ p₀) mu := hm.integrable_norm_rpow hp0 hp_top
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
      (v₁ (ψ₃ k) : Lp E p (mu.restrict (⊤ : Opens E)))
    have h1' : ∫ x, ‖g_k x‖ ^ p₀ ∂mu = ‖v₁ (ψ₃ k)‖ ^ p₀ := by
      rw [← Submodule.norm_coe]
      have h2 : ∫ x, ‖g_k x‖ ^ p₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖g_k x‖ ^ p₀ ∂mu := by
        rw [Opens.coe_top, Measure.restrict_univ]
      exact h2.symm.trans h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), h1',
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hv₃_bound k) hp₀_pos.le)
  let C_μt : ℝ≥0 := ⟨(M_grad + ‖U‖) ^ p₀, Real.rpow_nonneg (by positivity) _⟩
  have hσ_μt_mass (k : ℕ) : σ_μt k univ ≤ (C_μt : ℝ≥0∞) := by
    let g_k : E → E := ⇑((v₁ (ψ₃ k) - U : D1p0 mu ⊤ p) : Lp E p (mu.restrict (⊤ : Opens E)))
    have hm : MemLp g_k p mu := by
      have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hint : Integrable (fun x ↦ ‖g_k x‖ ^ p₀) mu := hm.integrable_norm_rpow hp0 hp_top
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
      ((v₁ (ψ₃ k) - U : D1p0 mu ⊤ p) : Lp E p (mu.restrict (⊤ : Opens E)))
    have h1' : ∫ x, ‖g_k x‖ ^ p₀ ∂mu = ‖v₁ (ψ₃ k) - U‖ ^ p₀ := by
      rw [← Submodule.norm_coe]
      have h2 : ∫ x, ‖g_k x‖ ^ p₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖g_k x‖ ^ p₀ ∂mu := by
        rw [Opens.coe_top, Measure.restrict_univ]
      exact h2.symm.trans h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), h1',
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp₀_pos.le)
    exact (norm_sub_le _ _).trans (add_le_add_left (hv₃_bound k) _)
  obtain ⟨ν, τ₁, hν_fin, hν_univ_le, hτ₁, hν_lim₁⟩ :=
    exists_subseq_vague_limit_of_mass_le σ_ν 1 hσ_ν_mass
  obtain ⟨μ, τ₂, hμ_fin, _, hτ₂, hμ_lim₂⟩ :=
    exists_subseq_vague_limit_of_mass_le (σ_μ ∘ τ₁) C_μ (fun k ↦ hσ_μ_mass (τ₁ k))
  obtain ⟨μ_tilde, τ₃, hμt_fin, _, hτ₃, hμt_lim₃⟩ :=
    exists_subseq_vague_limit_of_mass_le (σ_μt ∘ τ₁ ∘ τ₂) C_μt
      (fun k ↦ hσ_μt_mass (τ₁ (τ₂ k)))
  have : IsFiniteMeasure ν := hν_fin
  have : IsFiniteMeasure μ := hμ_fin
  have : IsFiniteMeasure μ_tilde := hμt_fin
  let τ : ℕ → ℕ := τ₁ ∘ τ₂ ∘ τ₃
  have hτ : StrictMono τ := hτ₁.comp (hτ₂.comp hτ₃)
  let φ : ℕ → ℕ := ψ₃ ∘ τ
  have hφ : StrictMono φ := hψ₃.comp hτ
  let v : ℕ → D1p0 mu ⊤ p := fun k ↦ v₁ (φ k)
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (D1p0 mu ⊤ p) (v k))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 mu ⊤ p) U)) :=
    hweak₁.comp ((hφ₂.comp ((strictMono_id.add_const N₀).comp hτ)).tendsto_atTop)
  have hv_loc : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp U : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0) :=
    fun K hK ↦ (hloc₁ K hK).comp
      ((hφ₂.comp ((strictMono_id.add_const N₀).comp hτ)).tendsto_atTop)
  have hv_ae : ∀ᵐ x ∂mu,
      Tendsto (fun k ↦ (D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x)
        atTop (𝓝 ((D1p0.sobolevEmbeddingL hexp U : E → ℝ) x)) :=
    hae₂.mono fun x hx ↦ hx.comp (((strictMono_id.add_const N₀).comp hτ).tendsto_atTop)
  have hv_pstar (k : ℕ) : ‖D1p0.sobolevEmbeddingL hexp (v k)‖ = 1 := hv₁_pstar (φ k)
  have hv_min : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 (S⁻¹)) := hv₁_min.comp hφ.tendsto_atTop
  have hv_ball0 (k : ℕ) :
      (1 / 4 : ℝ) ≤ ∫ x in ball (0 : E) 1,
        |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu := hv₁_ball0 (φ k)
  have hv_ballz (k : ℕ) (z : E) :
      ∫ x in ball z 1, |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu ≤ 1 / 2 :=
    hv₁_ballz (φ k) z
  have hv_ν_vague (f_c : C_c(E, ℝ)) :
      Tendsto (fun k ↦ ∫ x, f_c x *
        |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu)
        atTop (𝓝 (∫ x, f_c x ∂ν)) := by
    refine ((hν_lim₁ f_c).comp (hτ₂.comp hτ₃).tendsto_atTop).congr fun k ↦ ?_
    let f_k : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
    have hm : MemLp f_k pstar mu := by
      have h : MemLp f_k pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hint : Integrable (fun x ↦ |f_k x| ^ q₀) mu := by
      simpa only [Real.norm_eq_abs] using hm.integrable_norm_rpow hpstar0 hpstar
    have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (|f_k x| ^ q₀)) mu :=
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlt_top : ∀ᵐ x ∂mu, ENNReal.ofReal (|f_k x| ^ q₀) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    change ∫ x, f_c x ∂(mu.withDensity fun x ↦ ENNReal.ofReal (|f_k x| ^ q₀)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ haemeas hlt_top]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul, mul_comm]
  have hv_μ_vague (f_c : C_c(E, ℝ)) :
      Tendsto (fun k ↦ ∫ x, f_c x *
        ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu)
        atTop (𝓝 (∫ x, f_c x ∂μ)) := by
    refine ((hμ_lim₂ f_c).comp hτ₃.tendsto_atTop).congr fun k ↦ ?_
    let g_k : E → E := ⇑(v k : Lp E p (mu.restrict (⊤ : Opens E)))
    have hm : MemLp g_k p mu := by
      have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hint : Integrable (fun x ↦ ‖g_k x‖ ^ p₀) mu := hm.integrable_norm_rpow hp0 hp_top
    have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖g_k x‖ ^ p₀)) mu :=
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlt_top : ∀ᵐ x ∂mu, ENNReal.ofReal (‖g_k x‖ ^ p₀) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    change ∫ x, f_c x ∂(mu.withDensity fun x ↦ ENNReal.ofReal (‖g_k x‖ ^ p₀)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ haemeas hlt_top]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul, mul_comm]
  have hv_μt_vague (f_c : C_c(E, ℝ)) :
      Tendsto (fun k ↦ ∫ x, f_c x *
        ‖((v k - U : D1p0 mu ⊤ p) : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu)
        atTop (𝓝 (∫ x, f_c x ∂μ_tilde)) := by
    refine (hμt_lim₃ f_c).congr fun k ↦ ?_
    let g_k : E → E := ⇑((v k - U : D1p0 mu ⊤ p) : Lp E p (mu.restrict (⊤ : Opens E)))
    have hm : MemLp g_k p mu := by
      have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hint : Integrable (fun x ↦ ‖g_k x‖ ^ p₀) mu := hm.integrable_norm_rpow hp0 hp_top
    have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖g_k x‖ ^ p₀)) mu :=
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlt_top : ∀ᵐ x ∂mu, ENNReal.ofReal (‖g_k x‖ ^ p₀) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    change ∫ x, f_c x ∂(mu.withDensity fun x ↦ ENNReal.ofReal (‖g_k x‖ ^ p₀)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ haemeas hlt_top]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul, mul_comm]
  have hμ_univ_le : (μ univ).toReal ≤ S ^ (-p₀) := by
    have hball_le (m : ℕ) : (μ (closedBall (0 : E) (m : ℝ))).toReal ≤ S ^ (-p₀) := by
      obtain ⟨f_cut, hfK, hfc, _, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (isCompact_closedBall (0 : E) (m : ℝ)) isOpen_univ (subset_univ _)
      let f_c : C_c(E, ℝ) := ⟨f_cut, hfc⟩
      have hind : Integrable ((closedBall (0 : E) (m : ℝ)).indicator fun _ : E ↦ (1 : ℝ)) μ :=
        (integrable_const 1).indicator isClosed_closedBall.measurableSet
      have hfc_nn (x : E) : 0 ≤ f_c x := (hfr x).1
      have hfc_le1 (x : E) : f_c x ≤ 1 := (hfr x).2
      have h1 : (μ (closedBall (0 : E) (m : ℝ))).toReal ≤ ∫ x, f_c x ∂μ := by
        calc (μ (closedBall (0 : E) (m : ℝ))).toReal
            = ∫ x, (closedBall (0 : E) (m : ℝ)).indicator (fun _ : E ↦ (1 : ℝ)) x ∂μ := by
                rw [integral_indicator_const _ isClosed_closedBall.measurableSet, smul_eq_mul,
                  mul_one, measureReal_def]
          _ ≤ ∫ x, f_c x ∂μ := integral_mono hind f_c.integrable fun x ↦ by
                by_cases hx : x ∈ closedBall (0 : E) (m : ℝ)
                · have h1x : f_c x = 1 := hfK hx
                  rw [Set.indicator_of_mem hx, h1x]
                · rw [Set.indicator_of_notMem hx]; exact hfc_nn x
      have hk_le (k : ℕ) : ∫ x, f_c x *
          ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu ≤ ‖v k‖ ^ p₀ := by
        let g_k : E → E := ⇑(v k : Lp E p (mu.restrict (⊤ : Opens E)))
        have hm : MemLp g_k p mu := by
          have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
          rwa [Opens.coe_top, Measure.restrict_univ] at h
        have hint : Integrable (fun x ↦ ‖g_k x‖ ^ p₀) mu := hm.integrable_norm_rpow hp0 hp_top
        have hf_int : Integrable (fun x ↦ f_c x * ‖g_k x‖ ^ p₀) mu :=
          hint.mono' (f_c.continuous.aestronglyMeasurable.mul hint.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfc_nn x),
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hfc_le1 x))
        have hnorm_eq : ∫ x, ‖g_k x‖ ^ p₀ ∂mu = ‖v k‖ ^ p₀ := by
          rw [← Submodule.norm_coe]
          have h := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
            (v k : Lp E p (mu.restrict (⊤ : Opens E)))
          have h2 : ∫ x, ‖g_k x‖ ^ p₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖g_k x‖ ^ p₀ ∂mu := by
            rw [Opens.coe_top, Measure.restrict_univ]
          exact h2.symm.trans h
        rw [← hnorm_eq]
        exact integral_mono hf_int hint fun x ↦
          mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hfc_le1 x)
      have hv_p₀ : Tendsto (fun k ↦ ‖v k‖ ^ p₀) atTop (𝓝 (S ^ (-p₀))) := by
        have h := ((Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto).comp hv_min
        rwa [Function.comp_def, Real.inv_rpow hS.le, ← Real.rpow_neg hS.le] at h
      exact h1.trans (le_of_tendsto_of_tendsto (hv_μ_vague f_c) hv_p₀ (Eventually.of_forall hk_le))
    have hUnion : (⋃ m : ℕ, closedBall (0 : E) (m : ℝ)) = univ := by
      ext x; simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
      exact exists_nat_ge ‖x‖
    have hmono : Monotone (fun m : ℕ ↦ closedBall (0 : E) (m : ℝ)) :=
      fun a b hab ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hab)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hUnion] at ht
    exact le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht)
      (Eventually.of_forall hball_le)
  have hν_univ_real_le : (ν univ).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hν_univ_le
    simpa using h
  obtain ⟨hU_pstar_one, hU_norm_eq, hv_strong⟩ :=
    extremal_of_normalized_vague_limits hp hpstar hexp hS hSob hv_weak hv_loc hv_ae hv_pstar
      hv_min hv_ball0 hv_ballz hν_univ_real_le hμ_univ_le hv_ν_vague hv_μ_vague hv_μt_vague
  exact ⟨φ, fun k ↦ r₀ (φ k), fun k ↦ hr₀ (φ k), fun k ↦ y₀ (φ k), U,
    hφ, hU_pstar_one, hU_norm_eq, hv_strong⟩

end MainTheorem

/-- Critical Sobolev exponent relation on `EuclideanSpace ℝ (Fin n)` (`1 < p < n`):
`(ENNReal.ofReal (sobolevConjugate n p))⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ =
  (ENNReal.ofReal p)⁻¹`. -/
theorem sobolevConjugate_ennreal_inv_add_finrank_inv_eq {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hid := one_div_sobolevConjugate_add_one_div hp0 hpn
  rw [finrank_euclideanSpace_fin,
    show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
    ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [one_div] at hid
  rw [hid]

/-- **Euclidean specialization of Lions's qualitative bubble convergence theorem**:
for `1 < p < n` on `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`, critical exponent
`sobolevConjugate n p = n p / (n - p)`, and sharp Sobolev hypothesis
`∀ u, ‖sobolevEmbeddingL u‖ ≤ S * ‖u‖` (`S > 0`), every minimizing sequence in
`D^{1,p}_0(ℝⁿ)` with `‖u_k‖_{p*} = 1` and `‖u_k‖ → S⁻¹` admits a subsequence, dilations
`r_k > 0`, and translations `y_k ∈ ℝⁿ` converging strongly in `D^{1,p}_0(ℝⁿ)` to an extremal `U`
with `‖U‖_{p*} = 1` and `‖U‖ = S⁻¹`. -/
theorem exists_subseq_translate_dilate_tendsto_extremal_euclideanSpace
    {n : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hpn : p < n)
    {S : ℝ} (hS : 0 < S)
    (hSob : ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      ‖D1p0.sobolevEmbeddingL (sobolevConjugate_ennreal_inv_add_finrank_inv_eq hp hpn) u‖ ≤
        S * ‖u‖)
    {u : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_norm : ∀ k,
      ‖D1p0.sobolevEmbeddingL (sobolevConjugate_ennreal_inv_add_finrank_inv_eq hp hpn) (u k)‖ = 1)
    (hu_min : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 (S⁻¹))) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
      (y : ℕ → EuclideanSpace ℝ (Fin n))
      (U : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      StrictMono φ ∧
      ‖D1p0.sobolevEmbeddingL (sobolevConjugate_ennreal_inv_add_finrank_inv_eq hp hpn) U‖ = 1 ∧
      ‖U‖ = S⁻¹ ∧
      Tendsto (fun k ↦ D1p0.dilate volume (ENNReal.ofReal p) (r k) (hr k)
        (D1p0.translate volume (ENNReal.ofReal p) (y k) (u (φ k)))) atTop (𝓝 U) :=
  D1p0.exists_subseq_translate_dilate_tendsto_extremal
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
    (sobolevConjugate_ennreal_inv_add_finrank_inv_eq hp hpn) hS hSob hu_norm hu_min

/-! ### Concrete `[Nontrivial]` non-vacuity witness -/

/-- Critical Sobolev exponent relation `6⁻¹ + (finrank ℝ ℝ³)⁻¹ = 2⁻¹` for `p = 2`, `p* = 6` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem bubbleConvergence_witness_exp_eq :
    (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have h := sobolevConjugate_ennreal_inv_add_finrank_inv_eq (n := 3) (p := 2)
    (by norm_num) (by norm_num)
  have h6 : ENNReal.ofReal (sobolevConjugate 3 2) = 6 := by norm_num [sobolevConjugate_def]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rwa [h6, h2] at h

/-- Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2`, `p* = 6`):
constructs a nonzero smooth compactly supported test function in `D^{1,2}_0(ℝ³)` and verifies that
its `L^6` Sobolev embedding is nonzero, hence admits a unit-`L^6` concentration-normalized
rescaling via `D1p0.exists_translate_dilate_concentration_normalized`. -/
theorem bubbleConvergence_concentration_witness :
    ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2,
      u ≠ 0 ∧ ‖D1p0.sobolevEmbeddingL bubbleConvergence_witness_exp_eq u‖ = 1 := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv bubbleConvergence_witness_exp_eq)
  obtain ⟨_, -, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin 3))
  obtain ⟨ψ, hψ_smooth, -, hψ_one, hψ_supp, -, -⟩ :=
    hcut 0 zero_le_one (by norm_num : (1 : ℝ) < 2)
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (subset_tsupport ψ |>.trans hψ_supp)
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨ψ, hψ_smooth, hψ_cpt, subset_univ _⟩
  let u₀ : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 :=
    D1p0.ofTestFunctionₗ volume ⊤ 2 φ
  have hu₀_emb_pos : 0 < ‖D1p0.sobolevEmbeddingL bubbleConvergence_witness_exp_eq u₀‖ := by
    rw [norm_pos_iff]; intro h0
    let f_u₀ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      ⇑(D1p0.sobolevEmbeddingL bubbleConvergence_witness_exp_eq u₀)
    have hae : f_u₀ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))] 0 := by
      dsimp only [f_u₀]; rw [h0]; exact Lp.coeFn_zero _ _ _
    have hφ_ae : f_u₀ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))] ψ := by
      dsimp only [f_u₀, u₀]
      rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ (by norm_num) bubbleConvergence_witness_exp_eq]
      exact testFunctionLp_apply_ae 6 φ
    have hψ_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), ψ x = 0 := by
      have h : (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))] 0 := hφ_ae.symm.trans hae
      rw [Opens.coe_top, Measure.restrict_univ] at h
      exact h
    have hball_pos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      measure_ball_pos volume 0 one_pos
    obtain ⟨x, hx_ball, hx0⟩ : ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x = 0 := by
      by_contra hnone; push Not at hnone
      have hnull : volume {x | ψ x ≠ 0} = 0 := by rwa [ae_iff] at hψ_ae
      exact hball_pos.ne' (measure_mono_null (fun x hx ↦ hnone x hx) hnull)
    have hx1 : ψ x = 1 := hψ_one (ball_subset_closedBall hx_ball)
    linarith
  let u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 :=
    (‖D1p0.sobolevEmbeddingL bubbleConvergence_witness_exp_eq u₀‖)⁻¹ • u₀
  have hu_norm : ‖D1p0.sobolevEmbeddingL bubbleConvergence_witness_exp_eq u‖ = 1 := by
    simp only [u, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu₀_emb_pos), inv_mul_cancel₀ hu₀_emb_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hu_norm; norm_num at hu_norm
  exact ⟨u, hu_ne, hu_norm⟩

end TauCeti
