/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Liquid.PRadialBanachMeasures.QuasiBanachSpaces
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.DiscreteQuotient

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.Pointwise

/-!
# `ℓ^p` Sequence Spaces, Non-Local Convexity, and Profinite Radon `p`-Measure Spaces

Develops `ℓ^p(S, 𝕜)` (`PaperLib.Condensed.Liquid.lpSeqSpace`) as a complete `p`-normed quasi-Banach
space for `0 < p ≤ 1`, failure of local convexity on `ℓ^p(ℕ, ℝ)` for `0 < p < 1` via unboundedness
of the convex hull of the unit `p`-ball, finite and profinite `p`-bounded real Radon measures
`ℳ_p(S)` (`PaperLib.Condensed.Liquid.ProfinitePRadonMeasure`) and `ℳ_{<q}(S)`
(`PaperLib.Condensed.Liquid.ProfiniteLtPRadonMeasure`), Hölder / log-convexity interpolation, and
strict inclusions `ℓ^p ⊊ ℓ^q` and `ℳ_p(2^ℕ) ⊊ ℳ_q(2^ℕ)`, under standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.Liquid.lpSeqSpace`, `PaperLib.Condensed.Liquid.lpSeqInclusion`:
  `ℓ^p(S, 𝕜)` sequence spaces and canonical linear inclusions `ℓ^p ↪ ℓ^q` for `0 < p ≤ q`.
* `PaperLib.Condensed.Liquid.FinitePRadonMeasure`,
  `PaperLib.Condensed.Liquid.FinitePRadonMeasure.dirac`,
  `PaperLib.Condensed.Liquid.FinitePRadonMeasure.castExponent`,
  `PaperLib.Condensed.Liquid.FinitePRadonMeasure.pVariation`: finitely supported signed
  `p`-measures and their `p`-variation.
* `PaperLib.Condensed.Liquid.ProfinitePRadonMeasure`,
  `PaperLib.Condensed.Liquid.ProfinitePRadonMeasure.totalPVariation`,
  `PaperLib.Condensed.Liquid.ProfinitePRadonMeasure.dirac`,
  `PaperLib.Condensed.Liquid.ProfinitePRadonMeasure.castExponent`: profinite `p`-bounded real
  Radon measures over `DiscreteQuotient S`.
* `PaperLib.Condensed.Liquid.ProfiniteLtPRadonMeasure`,
  `PaperLib.Condensed.Liquid.ProfiniteLtPRadonMeasure.ofPLiquid`,
  `PaperLib.Condensed.Liquid.ProfiniteLtPRadonMeasure.toPLiquid`: `< q`-bounded profinite real
  Radon measures `ℳ_{<q}(S) ⊆ ℳ_q(S)`.

## Main results

* `PaperLib.Condensed.Liquid.isPNormedQuasiBanach_lp`,
  `PaperLib.Condensed.Liquid.lpSeqInclusion_norm_le`,
  `PaperLib.Condensed.Liquid.lp_inclusion_continuous`: completeness, contractivity, and
  continuity of `ℓ^p(S, 𝕜)` inclusions for `0 < p ≤ q ≤ 1`.
* `PaperLib.Condensed.Liquid.lp_convexHull_unitBall_unbounded`,
  `PaperLib.Condensed.Liquid.not_locallyConvexSpace_lp`: failure of local convexity on
  `ℓ^p(ℕ, ℝ)` for `0 < p < 1`.
* `PaperLib.Condensed.Liquid.finset_rpow_holder_interpolation`,
  `PaperLib.Condensed.Liquid.lp_holder_interpolation`,
  `PaperLib.Condensed.Liquid.finitePRadonMeasure_holder_interpolation`,
  `PaperLib.Condensed.Liquid.profinitePRadonMeasure_holder_interpolation`: Hölder /
  log-convexity interpolation inequalities.
* `PaperLib.Condensed.Liquid.isPNormedQuasiBanach_finitePMassMeasure`,
  `PaperLib.Condensed.Liquid.isPNormedQuasiBanach_profinitePRadonMeasure`: complete `p`-normed
  quasi-Banach structures on finite and profinite `p`-measures.
* `PaperLib.Condensed.Liquid.profinitePRadonMeasure_castExponent_injective`,
  `PaperLib.Condensed.Liquid.profinitePRadonMeasure_castExponent_norm_le`,
  `PaperLib.Condensed.Liquid.profinitePRadonMeasure_toLtLiquid_factor`,
  `PaperLib.Condensed.Liquid.exists_profinitePRadonMeasure_cantor_not_mem_range`,
  `PaperLib.Condensed.Liquid.pConvexSeq_lp_strictInclusion_interpolation`: injective factorings,
  strict inclusions on `ℓ^p` and `ℳ_p(2^ℕ)`, and synthesis.

## References

* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2nd ed., 2016),
  Springer International Publishing, ISBN 3-319-31557-9.
* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019),
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.
-/

public section

open Filter Finset Function Set
open PaperLib.Condensed.NuclearLiquidSolid (IsPNormedQuasiBanach summable_of_summable_norm_rpow)
open Real (rpow_nonneg rpow_pos_of_pos rpow_le_rpow rpow_lt_rpow rpow_le_rpow_iff
  rpow_lt_rpow_iff mul_rpow rpow_mul zero_rpow rpow_one rpow_eq_zero)
open scoped Topology

namespace PaperLib

namespace Condensed.Liquid

universe u v w

private lemma rpow_div_cancel' {a p r : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hr : 0 < r) :
    (a ^ (r / p)) ^ (p / r) = a := by
  rw [← rpow_mul ha, show r / p * (p / r) = 1 by field_simp [hp.ne', hr.ne'], rpow_one]

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_rpow hp₀.ne']
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (mem_insert_self a t))
      (sum_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)) hp₀.le hp₁).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

private lemma rpow_add_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₀ : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
  ((rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b])
    hp₀.le).trans_eq (mul_rpow zero_le_two (ha.trans (le_max_left a b)))).trans
    (mul_le_mul_of_nonneg_left (by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [rpow_nonneg ha p]
      · rw [max_eq_left h]; linarith [rpow_nonneg hb p]) (rpow_nonneg zero_le_two p))

private lemma sum_rpow_le_sum_rpow_div {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i ^ p) ^ (q / p) := by
  have hq₀ := hp₀.trans_le hpq
  have hnn : 0 ≤ ∑ i ∈ s, f i ^ q := sum_nonneg fun i hi ↦ rpow_nonneg (hf i hi) q
  have hsub := rpow_sum_le_sum_rpow s (fun i ↦ f i ^ q) (fun i hi ↦ rpow_nonneg (hf i hi) q)
    (div_pos hp₀ hq₀) ((div_le_one hq₀).mpr hpq)
  rw [show ∑ i ∈ s, (f i ^ q) ^ (p / q) = ∑ i ∈ s, f i ^ p from sum_congr rfl fun i hi ↦ by
    rw [← rpow_mul (hf i hi), mul_div_cancel₀ p hq₀.ne']] at hsub
  exact (rpow_div_cancel' hnn hq₀ hp₀) ▸ rpow_le_rpow (rpow_nonneg hnn _) hsub (div_pos hq₀ hp₀).le

/-! ### Section 1: Sequence Spaces `ℓ^p(S, 𝕜)`, Non-Local Convexity, and Hölder Interpolation -/

section SequenceSpaces

/-- Sequence space `ℓ^p(S, 𝕜)` for real exponent `p` via Mathlib's `lp`. -/
abbrev lpSeqSpace (𝕜 : Type u) (S : Type v) [RCLike 𝕜] (p : ℝ) : Type (max u v) :=
  lp (fun _ : S ↦ 𝕜) (ENNReal.ofReal p)

/-- Canonical linear inclusion `ℓ^p(S, 𝕜) →ₗ[𝕜] ℓ^q(S, 𝕜)` for `0 < p ≤ q`. -/
@[expose] noncomputable def lpSeqInclusion (𝕜 : Type u) (S : Type v) [RCLike 𝕜] {p q : ℝ}
    (_hp₀ : 0 < p) (hpq : p ≤ q) : lpSeqSpace 𝕜 S p →ₗ[𝕜] lpSeqSpace 𝕜 S q :=
  lp.linearMapOfLE 𝕜 (fun _ : S ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq)

/-- Coordinate evaluation of `lpSeqInclusion`. -/
@[simp] theorem lpSeqInclusion_apply (𝕜 : Type u) (S : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (x : lpSeqSpace 𝕜 S p) (i : S) :
    lpSeqInclusion 𝕜 S hp₀ hpq x i = x i := rfl

private lemma lp_norm_rpow_eq_tsum {𝕜 : Type u} {S : Type v} [RCLike 𝕜] {p : ℝ} (hp₀ : 0 < p)
    (x : lpSeqSpace 𝕜 S p) : ‖x‖ ^ p = ∑' i : S, ‖x i‖ ^ p := by
  simpa [ENNReal.toReal_ofReal hp₀.le] using lp.norm_rpow_eq_tsum
    (show (0 : ℝ) < (ENNReal.ofReal p).toReal by simpa [ENNReal.toReal_ofReal hp₀.le] using hp₀) x

private lemma lp_summable_rpow {𝕜 : Type u} {S : Type v} [RCLike 𝕜] {p : ℝ} (hp₀ : 0 < p)
    (x : lpSeqSpace 𝕜 S p) : Summable (fun i : S ↦ ‖x i‖ ^ p) := by
  simpa [ENNReal.toReal_ofReal hp₀.le] using (lp.memℓp x).summable
    (show (0 : ℝ) < (ENNReal.ofReal p).toReal by simpa [ENNReal.toReal_ofReal hp₀.le] using hp₀)

private lemma lp_sum_rpow_le_norm_rpow {𝕜 : Type u} {S : Type v} [RCLike 𝕜] {p : ℝ} (hp₀ : 0 < p)
    (x : lpSeqSpace 𝕜 S p) (s : Finset S) : ∑ i ∈ s, ‖x i‖ ^ p ≤ ‖x‖ ^ p := by
  simpa [ENNReal.toReal_ofReal hp₀.le] using lp.sum_rpow_le_norm_rpow
    (show (0 : ℝ) < (ENNReal.ofReal p).toReal by simpa [ENNReal.toReal_ofReal hp₀.le] using hp₀) x s

private lemma lp_add_rpow_le {𝕜 : Type u} {S : Type v} [RCLike 𝕜] {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (x y : lpSeqSpace 𝕜 S p) : ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := by
  rw [lp_norm_rpow_eq_tsum hp₀, lp_norm_rpow_eq_tsum hp₀, lp_norm_rpow_eq_tsum hp₀,
    ← (lp_summable_rpow hp₀ x).tsum_add (lp_summable_rpow hp₀ y)]
  exact (lp_summable_rpow hp₀ (x + y)).tsum_le_tsum (fun i ↦
    (rpow_le_rpow (norm_nonneg _) (norm_add_le (x i) (y i)) hp₀.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp₀.le hp₁))
    ((lp_summable_rpow hp₀ x).add (lp_summable_rpow hp₀ y))

private lemma lp_cauchySeq_converges {𝕜 : Type u} {S : Type v} [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (F : ℕ → lpSeqSpace 𝕜 S p)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖F m - F n‖ ^ p < ε) :
    ∃ l : lpSeqSpace 𝕜 S p, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖F n - l‖ ^ p < ε := by
  have hpr : (0 : ℝ) < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp₀.le] using hp₀
  -- Step 1: Extract pointwise coordinate limits from the `p`-Cauchy property.
  choose f hf_lim using fun i : S ↦ cauchySeq_tendsto_of_complete
    ((Metric.cauchySeq_iff (u := fun n ↦ F n i)).mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hF (ε ^ p) (rpow_pos_of_pos hε p)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      exact (rpow_lt_rpow_iff (norm_nonneg _) hε.le hp₀).mp
        ((((lp_summable_rpow hp₀ (F m - F n)).le_tsum i fun _ _ ↦
          rpow_nonneg (norm_nonneg _) p).trans_eq
          (lp_norm_rpow_eq_tsum hp₀ _).symm).trans_lt (hN m hm n hn)))
  -- Step 2: Show the coordinatewise limit lies in `ℓ^p(S, 𝕜)` via uniform tail bounds.
  obtain ⟨N₀, hN₀⟩ := hF 1 zero_lt_one
  have hf_mem : Memℓp f (ENNReal.ofReal p) := memℓp_gen' (C := ‖F N₀‖ ^ p + 1) fun s ↦ by
    have hc : Continuous (fun g : S → 𝕜 ↦ ∑ i ∈ s, ‖g i‖ ^ (ENNReal.ofReal p).toReal) :=
      continuous_finsetSum s fun i _ ↦ (continuous_apply i).norm.rpow_const fun _ ↦ Or.inr hpr.le
    refine le_of_tendsto (hc.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hf_lim))
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    simp only [ENNReal.toReal_ofReal hp₀.le]
    have hbdd : ‖F n‖ ^ p ≤ ‖F N₀‖ ^ p + 1 := by
      rw [show F n = F N₀ + (F n - F N₀) by abel]
      linarith [lp_add_rpow_le hp₀ hp₁ (F N₀) (F n - F N₀), hN₀ n hn N₀ le_rfl]
    exact (lp_sum_rpow_le_norm_rpow hp₀ (F n) s).trans hbdd
  -- Step 3: Pass finite subsums to the limit to establish convergence in `‖·‖ ^ p`.
  refine ⟨⟨f, hf_mem⟩, fun ε hε ↦ ?_⟩; obtain ⟨N, hN⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [lp_norm_rpow_eq_tsum hp₀]
  refine (Real.tsum_le_of_sum_le (fun _ ↦ rpow_nonneg (norm_nonneg _) p) fun s ↦ ?_).trans_lt
    (half_lt_self hε)
  have hc : Continuous (fun g : S → 𝕜 ↦ ∑ i ∈ s, ‖F n i - g i‖ ^ p) :=
    continuous_finsetSum s fun i _ ↦
      (continuous_const.sub (continuous_apply i)).norm.rpow_const fun _ ↦ Or.inr hp₀.le
  refine le_of_tendsto (hc.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hf_lim))
    (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  exact (lp_sum_rpow_le_norm_rpow hp₀ (F n - F k) s).trans (hN n hn k hk).le

/-- Completeness and `p`-subadditivity of `ℓ^p(S, 𝕜)` for every `0 < p ≤ 1`. -/
theorem isPNormedQuasiBanach_lp (𝕜 : Type u) (S : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) : IsPNormedQuasiBanach 𝕜 (lpSeqSpace 𝕜 S p) p where
  hp_pos := hp₀
  hp_le := hp₁
  norm_nonneg' := lp.norm_nonneg'
  eq_zero_of_norm_eq_zero' x hx := by
    have hts : ∑' i : S, ‖x i‖ ^ p = 0 := by rw [← lp_norm_rpow_eq_tsum hp₀, hx, zero_rpow hp₀.ne']
    ext i; exact norm_eq_zero.mp ((rpow_eq_zero (norm_nonneg _) hp₀.ne').mp (le_antisymm
      (((lp_summable_rpow hp₀ x).le_tsum i fun _ _ ↦ rpow_nonneg (norm_nonneg _) p).trans_eq hts)
      (rpow_nonneg (norm_nonneg _) p)))
  norm_smul' c x := (Real.rpow_left_inj (lp.norm_nonneg' _)
    (mul_nonneg (norm_nonneg c) (lp.norm_nonneg' x)) hp₀.ne').mp (by
      rw [lp_norm_rpow_eq_tsum hp₀, mul_rpow (norm_nonneg c) (lp.norm_nonneg' x),
        lp_norm_rpow_eq_tsum hp₀, ← tsum_mul_left]
      exact tsum_congr fun i ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul,
          mul_rpow (norm_nonneg c) (norm_nonneg _)])
  norm_add_rpow_le' := lp_add_rpow_le hp₀ hp₁
  cauchySeq_converges' := lp_cauchySeq_converges hp₀ hp₁

/-- Contractivity of `ℓ^p(S, 𝕜) ↪ ℓ^q(S, 𝕜)` for `0 < p ≤ q`. -/
theorem lpSeqInclusion_norm_le (𝕜 : Type u) (S : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (x : lpSeqSpace 𝕜 S p) :
    ‖lpSeqInclusion 𝕜 S hp₀ hpq x‖ ≤ ‖x‖ := by
  have hq₀ := hp₀.trans_le hpq
  have hts : ∑' i : S, ‖x i‖ ^ q ≤ (‖x‖ ^ p) ^ (q / p) :=
    Real.tsum_le_of_sum_le (fun _ ↦ rpow_nonneg (norm_nonneg _) q) fun s ↦
      (sum_rpow_le_sum_rpow_div s (fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) hp₀ hpq).trans
        (rpow_le_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) p)
          (lp_sum_rpow_le_norm_rpow hp₀ x s) (div_pos hq₀ hp₀).le)
  rw [← rpow_mul (lp.norm_nonneg' x), mul_div_cancel₀ q hp₀.ne'] at hts
  exact (rpow_le_rpow_iff (lp.norm_nonneg' _) (lp.norm_nonneg' x) hq₀).mp
    ((lp_norm_rpow_eq_tsum hq₀ (lpSeqInclusion 𝕜 S hp₀ hpq x)).trans_le hts)

/-- Continuity and contractivity of `ℓ^p(S, 𝕜) ↪ ℓ^q(S, 𝕜)` for `0 < p ≤ q ≤ 1`. -/
theorem lp_inclusion_continuous (𝕜 : Type u) (S : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (hq₁ : q ≤ 1) :
    @Continuous (lpSeqSpace 𝕜 S p) (lpSeqSpace 𝕜 S q)
      (isPNormedQuasiBanach_lp 𝕜 S hp₀ (hpq.trans hq₁)).pTop
      (isPNormedQuasiBanach_lp 𝕜 S (hp₀.trans_le hpq) hq₁).pTop (lpSeqInclusion 𝕜 S hp₀ hpq) :=
  (IsPNormedQuasiBanach.continuous_linearMap_iff_bounded
    (isPNormedQuasiBanach_lp 𝕜 S hp₀ (hpq.trans hq₁))
    (isPNormedQuasiBanach_lp 𝕜 S (hp₀.trans_le hpq) hq₁) (lpSeqInclusion 𝕜 S hp₀ hpq)).mpr
    ⟨1, zero_le_one, fun x ↦ by rw [one_mul]; exact lpSeqInclusion_norm_le 𝕜 S hp₀ hpq x⟩

private lemma lp_convexHull_ball_unbounded {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ y ∈ convexHull ℝ {x : lpSeqSpace ℝ ℕ p | ‖x‖ ^ p < r}, M < ‖y‖ ^ p := by
  let c : ℝ := (r / 2) ^ (1 / p); have hc : 0 < c := rpow_pos_of_pos (half_pos hr) _
  have hc_pow : c ^ p = r / 2 := by
    dsimp [c]; rw [one_div]; exact Real.rpow_inv_rpow (half_pos hr).le hp₀.ne'
  let x : ℕ → lpSeqSpace ℝ ℕ p := fun n ↦ lp.single (ENNReal.ofReal p) n c
  obtain ⟨N, hN_gt, hN_ge1⟩ := ((tendsto_atTop.mp
    (((tendsto_rpow_atTop (sub_pos.mpr hp₁)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (half_pos hr)) (M + 1)).and (eventually_ge_atTop 1)).exists
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  let y : lpSeqSpace ℝ ℕ p := ∑ n ∈ range N, ((1 : ℝ) / N) • x n
  have hy_val : ‖y‖ ^ p = (N : ℝ) ^ (1 - p) * (r / 2) := by
    rw [show y = ∑ n ∈ range N, lp.single (ENNReal.ofReal p) n ((1 / (N : ℝ)) * c) from
      sum_congr rfl fun _ _ ↦ by dsimp [x]; rw [← lp.single_smul, smul_eq_mul]]
    have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := ENNReal.ofReal p)
      (show (0 : ℝ) < (ENNReal.ofReal p).toReal by simpa [ENNReal.toReal_ofReal hp₀.le] using hp₀)
      (fun _ ↦ (1 / (N : ℝ)) * c) (range N)
    simp only [ENNReal.toReal_ofReal hp₀.le] at hnorm
    rw [hnorm, sum_const, card_range, nsmul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) hc.le), mul_rpow (by positivity) hc.le, hc_pow,
      one_div, Real.inv_rpow hN_pos.le, Real.rpow_sub hN_pos, rpow_one, div_eq_mul_inv]; ring
  refine ⟨y, mem_convexHull_iff.mpr fun t hBt ht_conv ↦ ht_conv.sum_mem (fun _ _ ↦ by positivity)
    (by simp [sum_const, card_range, hN_pos.ne']) fun n _ ↦ hBt (by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) n c‖ ^ p < r
      rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_pos.mpr hp₀) n c,
        Real.norm_of_nonneg hc.le, hc_pow]; exact half_lt_self hr),
    hy_val ▸ (lt_add_one M).trans_le hN_gt⟩

/-- Quantitative failure of local convexity on `ℓ^p(ℕ, ℝ)` (`0 < p < 1`). -/
theorem lp_convexHull_unitBall_unbounded {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (M : ℝ) :
    ∃ y ∈ convexHull ℝ {x : lpSeqSpace ℝ ℕ p | ‖x‖ ≤ 1}, M < ‖y‖ := by
  obtain ⟨y, hy_hull, hy_gt⟩ := lp_convexHull_ball_unbounded hp₀ hp₁ zero_lt_one ((max M 0) ^ p)
  exact ⟨y, convexHull_mono (fun x hx ↦ (rpow_le_rpow_iff (lp.norm_nonneg' x) zero_le_one hp₀).mp
    (by rw [Real.one_rpow]; exact hx.le)) hy_hull,
    (le_max_left M 0).trans_lt
      ((rpow_lt_rpow_iff (le_max_right M 0) (lp.norm_nonneg' y) hp₀).mp hy_gt)⟩

/-- For `0 < p < 1`, the `p`-Banach sequence space `ℓ^p(ℕ, ℝ)` is not locally convex. -/
theorem not_locallyConvexSpace_lp {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ¬ @LocallyConvexSpace ℝ (lpSeqSpace ℝ ℕ p) _ _ _ _
      (isPNormedQuasiBanach_lp ℝ ℕ hp₀ hp₁.le).pTop := by
  let hlp := isPNormedQuasiBanach_lp ℝ ℕ hp₀ hp₁.le; let _ := hlp.pMetricSpace
  intro hLC; rw [locallyConvexSpace_iff_exists_convex_subset] at hLC
  obtain ⟨S, hS_nhds, hS_conv, hSU⟩ := hLC 0 _ (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hS_nhds
  obtain ⟨y, hy_hull, hy_gt⟩ := lp_convexHull_ball_unbounded hp₀ hp₁ hr 1
  have hy_U : y ∈ Metric.ball (0 : lpSeqSpace ℝ ℕ p) 1 := hSU (convexHull_min
    (fun x hx ↦ hrS (by rw [Metric.mem_ball, hlp.pMetricSpace_dist, sub_zero]; exact hx))
    hS_conv hy_hull)
  rw [Metric.mem_ball, hlp.pMetricSpace_dist, sub_zero] at hy_U; linarith

/-- Finite-sum Hölder / log-convexity interpolation inequality for `0 < p ≤ q ≤ r`. -/
theorem finset_rpow_holder_interpolation {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q r θ : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hinv : 1 / q = θ / p + (1 - θ) / r) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤
      ((∑ i ∈ s, f i ^ p) ^ (1 / p)) ^ θ * ((∑ i ∈ s, f i ^ r) ^ (1 / r)) ^ (1 - θ) := by
  have hq₀ := hp₀.trans_le hpq; have hr₀ := hq₀.trans_le hqr
  by_cases hθ0 : θ = 0
  · subst hθ0; obtain rfl : q = r := inv_inj.mp (by simpa [one_div] using hinv); simp
  · by_cases hθ1 : θ = 1
    · subst hθ1; obtain rfl : q = p := inv_inj.mp (by simpa [one_div] using hinv); simp
    · have hθp : 0 < θ := lt_of_le_of_ne hθ₀ (Ne.symm hθ0)
      have h1θp : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ₁ hθ1)
      set u : ℝ := p / (q * θ) with hu; set v : ℝ := r / (q * (1 - θ)) with hv
      have hui : 1 / u = q * θ / p := by rw [hu, one_div_div]
      have hvi : 1 / v = q * (1 - θ) / r := by rw [hv, one_div_div]
      have hcs : 1 / u + 1 / v = 1 := by
        rw [hui, hvi, show q * θ / p + q * (1 - θ) / r = q * (θ / p + (1 - θ) / r) by ring,
          ← hinv, mul_one_div_cancel hq₀.ne']
      have hu_pos : 0 < u := div_pos hp₀ (mul_pos hq₀ hθp)
      have hv_pos : 0 < v := div_pos hr₀ (mul_pos hq₀ h1θp)
      have hu_gt : 1 < u := (div_lt_one hu_pos).mp (by linarith [one_div_pos.mpr hv_pos])
      have hhold := Real.inner_le_Lp_mul_Lq (p := u) (q := v) s (fun i ↦ f i ^ (q * θ))
        (fun i ↦ f i ^ (q * (1 - θ)))
        (Real.holderConjugate_iff.mpr ⟨hu_gt, by simpa [one_div] using hcs⟩)
      have hsp : ∀ {a b : ℝ}, 0 < a → ∑ i ∈ s, |f i ^ a| ^ (b / a) = ∑ i ∈ s, f i ^ b :=
        fun {a b} ha ↦ sum_congr rfl fun i hi ↦ by
          rw [abs_of_nonneg (rpow_nonneg (hf i hi) _), ← rpow_mul (hf i hi),
            mul_div_cancel₀ b ha.ne']
      rw [show ∑ i ∈ s, f i ^ (q * θ) * f i ^ (q * (1 - θ)) = ∑ i ∈ s, f i ^ q from
          sum_congr rfl fun i hi ↦ by
            rw [← Real.rpow_add' (hf i hi) (by ring_nf; exact hq₀.ne')]; congr 1; ring,
        hu, hsp (mul_pos hq₀ hθp), hv, hsp (mul_pos hq₀ h1θp), ← hu, ← hv] at hhold
      have hnn : ∀ t : ℝ, 0 ≤ ∑ i ∈ s, f i ^ t := fun t ↦
        sum_nonneg fun i hi ↦ rpow_nonneg (hf i hi) t
      have hpow := rpow_le_rpow (hnn q) hhold (one_div_nonneg.mpr hq₀.le)
      rw [mul_rpow (rpow_nonneg (hnn p) _) (rpow_nonneg (hnn r) _),
        ← rpow_mul (hnn p), ← rpow_mul (hnn r)] at hpow
      rw [← rpow_mul (hnn p), ← rpow_mul (hnn r)]; convert hpow using 2 <;> congr 1
      · rw [hui]; field_simp [hq₀.ne', hp₀.ne']
      · rw [hvi]; field_simp [hq₀.ne', hr₀.ne']

/-- Log-convexity / Hölder interpolation on `ℓ^p(S, 𝕜)`: `‖x‖_q ≤ ‖x‖_p ^ θ * ‖x‖_r ^ (1 - θ)`. -/
theorem lp_holder_interpolation (𝕜 : Type u) (S : Type v) [RCLike 𝕜] {p q r θ : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) (_hr₁ : r ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hinv : 1 / q = θ / p + (1 - θ) / r)
    (x : lpSeqSpace 𝕜 S p) :
    ‖lpSeqInclusion 𝕜 S hp₀ hpq x‖ ≤
      ‖x‖ ^ θ * ‖lpSeqInclusion 𝕜 S hp₀ (hpq.trans hqr) x‖ ^ (1 - θ) := by
  have hq₀ := hp₀.trans_le hpq; have hr₀ := hq₀.trans_le hqr
  let xq := lpSeqInclusion 𝕜 S hp₀ hpq x; let xr := lpSeqInclusion 𝕜 S hp₀ (hpq.trans hqr) x
  have hne : ∀ {t : ℝ}, 0 < t → ∀ (z : lpSeqSpace 𝕜 S t),
      ‖z‖ = (∑' i : S, ‖z i‖ ^ t) ^ (1 / t) := fun ht₀ z ↦ by
    rw [← lp_norm_rpow_eq_tsum ht₀ z, one_div, Real.rpow_rpow_inv (lp.norm_nonneg' z) ht₀.ne']
  have hts : ∑' i : S, ‖x i‖ ^ q ≤ (‖x‖ ^ θ * ‖xr‖ ^ (1 - θ)) ^ q :=
    Real.tsum_le_of_sum_le (fun _ ↦ rpow_nonneg (norm_nonneg _) q) fun s ↦ by
      have hnn : ∀ t : ℝ, 0 ≤ ∑ i ∈ s, ‖x i‖ ^ t := fun t ↦
        sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) t
      have hxp : (∑ i ∈ s, ‖x i‖ ^ p) ^ (1 / p) ≤ ‖x‖ :=
        (rpow_le_rpow (hnn p) (lp_sum_rpow_le_norm_rpow hp₀ x s)
          (one_div_nonneg.mpr hp₀.le)).trans_eq
          (by rw [one_div, Real.rpow_rpow_inv (lp.norm_nonneg' x) hp₀.ne'])
      have hxr : (∑ i ∈ s, ‖x i‖ ^ r) ^ (1 / r) ≤ ‖xr‖ :=
        (rpow_le_rpow (hnn r) (by simpa [xr] using lp_sum_rpow_le_norm_rpow hr₀ xr s)
          (one_div_nonneg.mpr hr₀.le)).trans_eq
          (by rw [one_div, Real.rpow_rpow_inv (lp.norm_nonneg' xr) hr₀.ne'])
      have hp := rpow_le_rpow (rpow_nonneg (hnn q) _)
        ((finset_rpow_holder_interpolation s (fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) hp₀ hpq hqr
          hθ₀ hθ₁ hinv).trans (mul_le_mul
            (rpow_le_rpow (rpow_nonneg (hnn p) _) hxp hθ₀)
            (rpow_le_rpow (rpow_nonneg (hnn r) _) hxr (sub_nonneg.mpr hθ₁))
            (rpow_nonneg (rpow_nonneg (hnn r) _) _) (rpow_nonneg (lp.norm_nonneg' x) θ))) hq₀.le
      rwa [one_div, Real.rpow_inv_rpow (hnn q) hq₀.ne'] at hp
  change ‖xq‖ ≤ ‖x‖ ^ θ * ‖xr‖ ^ (1 - θ)
  rw [hne hq₀ xq, one_div]; simp only [xq, lpSeqInclusion_apply]
  have hp := rpow_le_rpow (tsum_nonneg fun _ ↦ rpow_nonneg (norm_nonneg _) q) hts
    (one_div_nonneg.mpr hq₀.le)
  rw [one_div] at hp
  rwa [Real.rpow_rpow_inv (mul_nonneg (rpow_nonneg (lp.norm_nonneg' x) θ)
    (rpow_nonneg (lp.norm_nonneg' xr) (1 - θ))) hq₀.ne'] at hp

private lemma exists_mem_lpSeqSpace_not_mem_range (𝕜 : Type u) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p < q) :
    ∃ y : lpSeqSpace 𝕜 ℕ q, ∀ x : lpSeqSpace 𝕜 ℕ p,
      (lpSeqInclusion 𝕜 ℕ hp₀ hpq.le x : ℕ → 𝕜) ≠ y := by
  have hq₀ := hp₀.trans hpq; let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / p))
  have ha : ∀ n : ℕ, 0 < a n := fun _ ↦ rpow_pos_of_pos (by positivity) _
  have hsq : Summable (fun n : ℕ ↦ ‖(a n : 𝕜)‖ ^ q) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr
      ((one_lt_div hp₀).mpr hpq))).congr fun n ↦ by
        rw [RCLike.norm_ofReal, abs_of_pos (ha n)]; dsimp [a]
        rw [← rpow_mul (by positivity), Nat.cast_add, Nat.cast_one,
          show -(1 / p) * q = -(q / p) by ring, Real.rpow_neg (by positivity), one_div]
  refine ⟨⟨fun n ↦ (a n : 𝕜),
    memℓp_gen (by simpa [ENNReal.toReal_ofReal hq₀.le] using hsq)⟩, fun x hx ↦
    Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using (lp_summable_rpow hp₀ x).congr fun n ↦ by
        rw [show x n = (a n : 𝕜) from congrFun hx n, RCLike.norm_ofReal, abs_of_pos (ha n)]
        dsimp [a]; rw [← rpow_mul (by positivity),
          show -(1 / p) * p = (-1 : ℝ) by field_simp [hp₀.ne'], Real.rpow_neg_one]))⟩

end SequenceSpaces

/-! ### Section 2: Profinite `p`-Bounded Real Radon Measures `ℳ_p(S)` and `ℳ_{<q}(S)` -/

section ProfiniteRadonMeasures

/-- Finitely-supported real signed `p`-measure on an index type `I` (canonical `I →₀ ℝ`). -/
abbrev FinitePRadonMeasure (I : Type u) (_p : ℝ) : Type u := I →₀ ℝ

namespace FinitePRadonMeasure

variable {I J : Type u} {p q : ℝ}

/-- Dirac point mass at `i : I`. -/
noncomputable def dirac (i : I) : FinitePRadonMeasure I p := Finsupp.single i 1

/-- Coordinate evaluation of a Dirac point mass. -/
@[simp] theorem dirac_apply [DecidableEq I] (i j : I) :
    (dirac (p := p) i) j = if i = j then 1 else 0 :=
  Finsupp.single_apply

/-- Exponent-change map on finitely supported real signed measures. -/
def castExponent (I : Type u) (q p : ℝ) (μ : FinitePRadonMeasure I p) :
    FinitePRadonMeasure I q := μ

/-- Coordinate evaluation of `FinitePRadonMeasure.castExponent`. -/
@[simp] theorem castExponent_apply (I : Type u) (q p : ℝ) (μ : FinitePRadonMeasure I p)
    (i : I) : castExponent I q p μ i = μ i := by rfl

/-- Total `p`-variation `∑ i ∈ μ.support, |μ i| ^ p`. -/
noncomputable def pVariation (p : ℝ) (μ : I →₀ ℝ) : ℝ := ∑ i ∈ μ.support, |μ i| ^ p

/-- Definitional unfolding of `pVariation`. -/
theorem pVariation_def (p : ℝ) (μ : I →₀ ℝ) :
    pVariation p μ = ∑ i ∈ μ.support, |μ i| ^ p := by rfl

/-- Nonnegativity of `pVariation`. -/
theorem pVariation_nonneg (p : ℝ) (μ : I →₀ ℝ) : 0 ≤ pVariation p μ :=
  sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) p

private lemma pVariation_eq_sum_of_subset (hp₀ : 0 < p) (μ : I →₀ ℝ) {s : Finset I}
    (hs : μ.support ⊆ s) : pVariation p μ = ∑ i ∈ s, |μ i| ^ p :=
  (pVariation_def p μ).trans (sum_subset hs fun _ _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, abs_zero, zero_rpow hp₀.ne'])

/-- Total `p`-variation of the zero measure is `0`. -/
@[simp] theorem pVariation_zero (p : ℝ) : pVariation p (0 : I →₀ ℝ) = 0 := by
  rw [pVariation_def]; simp

/-- Negation invariance of `pVariation`. -/
@[simp] theorem pVariation_neg (p : ℝ) (μ : I →₀ ℝ) : pVariation p (-μ) = pVariation p μ := by
  rw [pVariation_def, pVariation_def, Finsupp.support_neg]; exact sum_congr rfl fun _ _ ↦ by simp

/-- Total `p`-variation of a Dirac mass is `1`. -/
@[simp] theorem pVariation_dirac (p : ℝ) (i : I) : pVariation p (dirac (p := p) i) = 1 := by
  rw [pVariation_def, dirac]; simp [Finsupp.support_single]

/-- Scaling law `pVariation p (c • μ) = |c| ^ p * pVariation p μ`. -/
theorem pVariation_smul (hp₀ : 0 < p) (c : ℝ) (μ : I →₀ ℝ) :
    pVariation p (c • μ) = |c| ^ p * pVariation p μ := by
  rw [pVariation_eq_sum_of_subset hp₀ (c • μ) Finsupp.support_smul, pVariation_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by
    rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Definiteness of `pVariation`: `pVariation p μ = 0 ↔ μ = 0` for `0 < p`. -/
theorem pVariation_eq_zero (hp₀ : 0 < p) {μ : I →₀ ℝ} : pVariation p μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ h ▸ pVariation_zero p⟩
  by_cases hi : i ∈ μ.support
  · exact abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hp₀.ne').mp (le_antisymm
      (h ▸ single_le_sum (fun _ _ ↦ rpow_nonneg (abs_nonneg _) p) hi)
      (rpow_nonneg (abs_nonneg _) p)))
  · exact Finsupp.notMem_support_iff.mp hi

/-- Pointwise bound `|μ i| ^ p ≤ pVariation p μ`. -/
theorem abs_rpow_le_pVariation (hp₀ : 0 < p) (μ : I →₀ ℝ) (i : I) :
    |μ i| ^ p ≤ pVariation p μ := by
  by_cases hi : i ∈ μ.support
  · exact single_le_sum (fun _ _ ↦ rpow_nonneg (abs_nonneg _) p) hi
  · rw [Finsupp.notMem_support_iff.mp hi, abs_zero, zero_rpow hp₀.ne']
    exact pVariation_nonneg p μ

private lemma pVariation_add_of_le (hp₀ : 0 < p) {C : ℝ}
    (hC : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ C * (a ^ p + b ^ p)) (μ ν : I →₀ ℝ) :
    pVariation p (μ + ν) ≤ C * (pVariation p μ + pVariation p ν) := by
  classical
  rw [pVariation_eq_sum_of_subset hp₀ (μ + ν) Finsupp.support_add,
    pVariation_eq_sum_of_subset hp₀ μ subset_union_left,
    pVariation_eq_sum_of_subset hp₀ ν subset_union_right, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun _ _ ↦ (rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp₀.le).trans
    (hC _ _ (abs_nonneg _) (abs_nonneg _))

/-- `p`-subadditivity of `pVariation` for `0 < p ≤ 1`. -/
theorem pVariation_add_le (hp₀ : 0 < p) (hp₁ : p ≤ 1) (μ ν : I →₀ ℝ) :
    pVariation p (μ + ν) ≤ pVariation p μ + pVariation p ν := by
  simpa using pVariation_add_of_le hp₀ (C := 1)
    (fun _ _ ha hb ↦ by simpa using Real.rpow_add_le_add_rpow ha hb hp₀.le hp₁) μ ν

/-- Quasi-subadditivity of `pVariation` for arbitrary `p > 0`. -/
theorem pVariation_add_le_two_rpow (hp₀ : 0 < p) (μ ν : I →₀ ℝ) :
    pVariation p (μ + ν) ≤ 2 ^ p * (pVariation p μ + pVariation p ν) :=
  pVariation_add_of_le hp₀ (fun _ _ ha hb ↦ rpow_add_le_two_rpow ha hb hp₀) μ ν

/-- Pushforward contractivity of `pVariation` under `Finsupp.mapDomain`. -/
theorem pVariation_mapDomain_le (hp₀ : 0 < p) (hp₁ : p ≤ 1) (f : I → J) (μ : I →₀ ℝ) :
    pVariation p (Finsupp.mapDomain f μ) ≤ pVariation p μ := by
  have hsum : ∀ (s : Finset I) (g : I → J →₀ ℝ),
      pVariation p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, pVariation p (g i) := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (pVariation_add_le hp₀ hp₁ _ _).trans (add_le_add le_rfl ih)
  rw [Finsupp.mapDomain, Finsupp.sum]
  refine (hsum μ.support fun i ↦ Finsupp.single (f i) (μ i)).trans_eq (sum_congr rfl fun i _ ↦ ?_)
  rw [show Finsupp.single (f i) (μ i) = μ i • dirac (p := p) (f i) by
      rw [dirac, Finsupp.smul_single, smul_eq_mul, mul_one],
    pVariation_smul hp₀, pVariation_dirac, mul_one]

/-- Monotonicity bound `pVariation q μ ≤ pVariation p μ ^ (q / p)` for `0 < p ≤ q`. -/
theorem pVariation_castExponent_le (hp₀ : 0 < p) (hpq : p ≤ q) (μ : I →₀ ℝ) :
    pVariation q μ ≤ pVariation p μ ^ (q / p) :=
  sum_rpow_le_sum_rpow_div μ.support (fun i ↦ |μ i|) (fun _ _ ↦ abs_nonneg _) hp₀ hpq

end FinitePRadonMeasure

/-- Finitely-supported real `p`-measures on a finite type `I` form a `p`-normed
quasi-Banach space. -/
theorem isPNormedQuasiBanach_finitePMassMeasure (I : Type u) [Finite I] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    @IsPNormedQuasiBanach ℝ (FinitePRadonMeasure I p) _ _ _
      ⟨fun μ ↦ (FinitePRadonMeasure.pVariation p μ) ^ (1 / p)⟩ p := by
  open FinitePRadonMeasure in
  let _ : Norm (FinitePRadonMeasure I p) := ⟨fun μ ↦ (pVariation p μ) ^ (1 / p)⟩
  let _ : Fintype I := Fintype.ofFinite I
  have hlp := isPNormedQuasiBanach_lp ℝ I hp₀ hp₁
  let e : (I →₀ ℝ) → lpSeqSpace ℝ I p :=
    fun μ ↦ ⟨(fun i ↦ μ i : PreLp (fun _ : I ↦ ℝ)), memℓp_gen (hasSum_fintype _).summable⟩
  have hrp : ∀ μ : I →₀ ℝ, ‖μ‖ ^ p = ‖e μ‖ ^ p := fun μ ↦ by
    rw [show ‖μ‖ ^ p = pVariation p μ from by
          change ((pVariation p μ) ^ (1 / p)) ^ p = pVariation p μ
          rw [one_div, Real.rpow_inv_rpow (pVariation_nonneg p μ) hp₀.ne'],
      lp_norm_rpow_eq_tsum hp₀ (e μ), tsum_fintype,
      pVariation_eq_sum_of_subset hp₀ μ (subset_univ _)]
    rfl
  have hne : ∀ μ : I →₀ ℝ, ‖μ‖ = ‖e μ‖ := fun μ ↦
    (Real.rpow_left_inj (rpow_nonneg (pVariation_nonneg p μ) _) (lp.norm_nonneg' _) hp₀.ne').mp
      (hrp μ)
  exact {
    hp_pos := hp₀
    hp_le := hp₁
    norm_nonneg' := fun μ ↦ rpow_nonneg (pVariation_nonneg p μ) _
    eq_zero_of_norm_eq_zero' := fun μ hμ ↦ Finsupp.ext fun i ↦
      congrArg (fun z : lpSeqSpace ℝ I p ↦ z i) (hlp.norm_eq_zero.mp (hne μ ▸ hμ))
    norm_smul' := fun c μ ↦ by
      rw [hne, hne, show e (c • μ) = c • e μ by ext i; rw [lp.coeFn_smul]; rfl]
      exact hlp.norm_smul c (e μ)
    norm_add_rpow_le' := fun μ ν ↦ by
      rw [hrp, hrp, hrp, show e (μ + ν) = e μ + e ν by ext i; rw [lp.coeFn_add]; rfl]
      exact hlp.norm_add_rpow_le (e μ) (e ν)
    cauchySeq_converges' := fun u hu ↦ by
      obtain ⟨l, hl⟩ := hlp.cauchySeq_converges' (fun n ↦ e (u n)) fun ε hε ↦
        let ⟨N, hN⟩ := hu ε hε; ⟨N, fun m hm n hn ↦ by
          rw [show e (u m) - e (u n) = e (u m - u n) by ext i; rw [lp.coeFn_sub]; rfl, ← hrp]
          exact hN m hm n hn⟩
      exact ⟨Finsupp.equivFunOnFinite.symm (l : I → ℝ), fun ε hε ↦
        let ⟨N, hN⟩ := hl ε hε; ⟨N, fun n hn ↦ by
          rw [hrp, show e (u n - Finsupp.equivFunOnFinite.symm (l : I → ℝ)) = e (u n) - l by
            ext i; rw [lp.coeFn_sub]; simp [e]]; exact hN n hn⟩⟩ }

/-- Log-convexity / Hölder interpolation on `FinitePRadonMeasure`. -/
theorem finitePRadonMeasure_holder_interpolation {I : Type u} {p q r θ : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hinv : 1 / q = θ / p + (1 - θ) / r) (μ : FinitePRadonMeasure I p) :
    (FinitePRadonMeasure.pVariation q (FinitePRadonMeasure.castExponent I q p μ)) ^ (1 / q) ≤
      ((FinitePRadonMeasure.pVariation p μ) ^ (1 / p)) ^ θ *
        ((FinitePRadonMeasure.pVariation r
          (FinitePRadonMeasure.castExponent I r p μ)) ^ (1 / r)) ^ (1 - θ) :=
  finset_rpow_holder_interpolation μ.support (fun i ↦ |μ i|) (fun _ _ ↦ abs_nonneg _)
    hp₀ hpq hqr hθ₀ hθ₁ hinv

/-- Profinite `p`-bounded real Radon measure on `S` over `DiscreteQuotient S`. -/
structure ProfinitePRadonMeasure (S : Type u) [TopologicalSpace S] (p : ℝ) where
  /-- The projected finite `p`-measure on each discrete quotient `Q : DiscreteQuotient S`. -/
  projMeasure : ∀ Q : DiscreteQuotient S, FinitePRadonMeasure Q p
  /-- Pushforward compatibility along quotient refinements `A ≤ B`. -/
  compat : ∀ {A B : DiscreteQuotient S} (h : A ≤ B),
    Finsupp.mapDomain (DiscreteQuotient.ofLE h) (projMeasure A) = projMeasure B
  /-- Uniform boundedness of quotient `p`-variations. -/
  bdd : BddAbove (Set.range fun Q : DiscreteQuotient S ↦
    FinitePRadonMeasure.pVariation p (projMeasure Q))

namespace ProfinitePRadonMeasure

open FinitePRadonMeasure

variable {S : Type u} [TopologicalSpace S] {p q : ℝ}

/-- Extensionality of profinite `p`-bounded real Radon measures across discrete quotients. -/
@[ext] theorem ext {μ ν : ProfinitePRadonMeasure S p}
    (h : ∀ Q : DiscreteQuotient S, μ.projMeasure Q = ν.projMeasure Q) : μ = ν := by
  cases μ; cases ν; congr; exact funext h

/-- Total `p`-variation `sSup (Set.range fun Q ↦ pVariation p (μ.projMeasure Q))`. -/
noncomputable def totalPVariation (μ : ProfinitePRadonMeasure S p) : ℝ :=
  sSup (Set.range fun Q : DiscreteQuotient S ↦ pVariation p (μ.projMeasure Q))

/-- Quotient `p`-variation is bounded above by `totalPVariation`. -/
theorem pVariation_projMeasure_le_totalPVariation (μ : ProfinitePRadonMeasure S p)
    (Q : DiscreteQuotient S) : pVariation p (μ.projMeasure Q) ≤ μ.totalPVariation :=
  le_csSup μ.bdd ⟨Q, rfl⟩

/-- Supremum characterization `μ.totalPVariation ≤ C ↔ ∀ Q, pVariation p (μ.projMeasure Q) ≤ C`. -/
theorem totalPVariation_le_iff (μ : ProfinitePRadonMeasure S p) {C : ℝ} :
    μ.totalPVariation ≤ C ↔ ∀ Q : DiscreteQuotient S, pVariation p (μ.projMeasure Q) ≤ C :=
  ⟨fun h Q ↦ (μ.pVariation_projMeasure_le_totalPVariation Q).trans h,
   fun h ↦ csSup_le ⟨_, ⟨⊤, rfl⟩⟩ (forall_mem_range.mpr h)⟩

/-- Nonnegativity of `totalPVariation`. -/
theorem totalPVariation_nonneg (μ : ProfinitePRadonMeasure S p) : 0 ≤ μ.totalPVariation :=
  (pVariation_nonneg p (μ.projMeasure ⊤)).trans (μ.pVariation_projMeasure_le_totalPVariation ⊤)

/-- Dirac point mass at `x : S`. -/
noncomputable def dirac (x : S) : ProfinitePRadonMeasure S p where
  projMeasure Q := FinitePRadonMeasure.dirac (Q.proj x)
  compat h := by
    rw [FinitePRadonMeasure.dirac, FinitePRadonMeasure.dirac, Finsupp.mapDomain_single,
      DiscreteQuotient.ofLE_proj]
  bdd := ⟨1, forall_mem_range.mpr fun _ ↦ by simp⟩

/-- Quotient projection of a Dirac point mass. -/
@[simp] theorem dirac_projMeasure (x : S) (Q : DiscreteQuotient S) :
    (dirac x : ProfinitePRadonMeasure S p).projMeasure Q = FinitePRadonMeasure.dirac (Q.proj x) :=
  by rfl

/-- Total `p`-variation of a Dirac point mass is `1`. -/
@[simp] theorem totalPVariation_dirac (x : S) :
    (dirac x : ProfinitePRadonMeasure S p).totalPVariation = 1 :=
  le_antisymm ((totalPVariation_le_iff _).mpr fun _ ↦ by simp)
    (by simpa using
      (dirac x : ProfinitePRadonMeasure S p).pVariation_projMeasure_le_totalPVariation ⊤)

/-- Exponent-change map `ℳ_p(S) → ℳ_q(S)` for `0 < p ≤ q`. -/
def castExponent (hp₀ : 0 < p) (hpq : p ≤ q) (μ : ProfinitePRadonMeasure S p) :
    ProfinitePRadonMeasure S q where
  projMeasure := μ.projMeasure
  compat := μ.compat
  bdd := ⟨μ.totalPVariation ^ (q / p), forall_mem_range.mpr fun Q ↦
    (pVariation_castExponent_le hp₀ hpq (μ.projMeasure Q)).trans
      (rpow_le_rpow (pVariation_nonneg p _) (μ.pVariation_projMeasure_le_totalPVariation Q)
        (div_pos (hp₀.trans_le hpq) hp₀).le)⟩

/-- Quotient projection of `castExponent` coincides with the original projection. -/
@[simp] theorem castExponent_projMeasure (hp₀ : 0 < p) (hpq : p ≤ q)
    (μ : ProfinitePRadonMeasure S p) (Q : DiscreteQuotient S) :
    (castExponent hp₀ hpq μ).projMeasure Q = μ.projMeasure Q := by rfl

/-- Monotonicity bound on `totalPVariation` under `castExponent`. -/
theorem totalPVariation_castExponent_le (hp₀ : 0 < p) (hpq : p ≤ q)
    (μ : ProfinitePRadonMeasure S p) :
    (castExponent hp₀ hpq μ).totalPVariation ≤ μ.totalPVariation ^ (q / p) :=
  (totalPVariation_le_iff _).mpr fun Q ↦
    (pVariation_castExponent_le hp₀ hpq (μ.projMeasure Q)).trans
      (rpow_le_rpow (pVariation_nonneg p _) (μ.pVariation_projMeasure_le_totalPVariation Q)
        (div_pos (hp₀.trans_le hpq) hp₀).le)

section Algebraic

variable [Fact (0 < p)]

noncomputable instance instAddCommGroup : AddCommGroup (ProfinitePRadonMeasure S p) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ Finsupp.mapDomain_zero, ⟨0, forall_mem_range.mpr fun _ ↦ by simp⟩⟩
  neg μ := ⟨fun Q ↦ -(μ.projMeasure Q),
    fun h ↦ by rw [← neg_one_smul ℝ, Finsupp.mapDomain_smul, μ.compat h, neg_one_smul],
    ⟨μ.totalPVariation, forall_mem_range.mpr fun Q ↦ by
      rw [pVariation_neg]; exact μ.pVariation_projMeasure_le_totalPVariation Q⟩⟩
  add μ ν := ⟨fun Q ↦ μ.projMeasure Q + ν.projMeasure Q,
    fun h ↦ by rw [Finsupp.mapDomain_add, μ.compat h, ν.compat h],
    ⟨2 ^ p * (μ.totalPVariation + ν.totalPVariation), forall_mem_range.mpr fun Q ↦
      (pVariation_add_le_two_rpow Fact.out _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (μ.pVariation_projMeasure_le_totalPVariation Q)
        (ν.pVariation_projMeasure_le_totalPVariation Q)) (by positivity))⟩⟩
  sub μ ν := ⟨fun Q ↦ μ.projMeasure Q - ν.projMeasure Q,
    fun h ↦ by
      rw [sub_eq_add_neg, Finsupp.mapDomain_add, ← neg_one_smul ℝ, Finsupp.mapDomain_smul,
        μ.compat h, ν.compat h, neg_one_smul, ← sub_eq_add_neg],
    ⟨2 ^ p * (μ.totalPVariation + ν.totalPVariation), forall_mem_range.mpr fun Q ↦ by
      rw [sub_eq_add_neg]
      exact (pVariation_add_le_two_rpow Fact.out _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (μ.pVariation_projMeasure_le_totalPVariation Q)
        (by rw [pVariation_neg]; exact ν.pVariation_projMeasure_le_totalPVariation Q))
        (by positivity))⟩⟩
  nsmul n μ := ⟨fun Q ↦ (n : ℝ) • μ.projMeasure Q,
    fun h ↦ by rw [Finsupp.mapDomain_smul, μ.compat h],
    ⟨|(n : ℝ)| ^ p * μ.totalPVariation, forall_mem_range.mpr fun Q ↦ by
      rw [pVariation_smul Fact.out]
      exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q)
        (rpow_nonneg (abs_nonneg _) p)⟩⟩
  zsmul z μ := ⟨fun Q ↦ (z : ℝ) • μ.projMeasure Q,
    fun h ↦ by rw [Finsupp.mapDomain_smul, μ.compat h],
    ⟨|(z : ℝ)| ^ p * μ.totalPVariation, forall_mem_range.mpr fun Q ↦ by
      rw [pVariation_smul Fact.out]
      exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q)
        (rpow_nonneg (abs_nonneg _) p)⟩⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul_zero μ := ext fun Q ↦ by
    change ((0 : ℕ) : ℝ) • μ.projMeasure Q = (0 : FinitePRadonMeasure Q p)
    rw [Nat.cast_zero, zero_smul]
  nsmul_succ n μ := ext fun _ ↦ by
    change ((n + 1 : ℕ) : ℝ) • μ.projMeasure _ = (n : ℝ) • μ.projMeasure _ + μ.projMeasure _
    push_cast; rw [add_smul, one_smul]
  zsmul_zero' μ := ext fun Q ↦ by
    change ((0 : ℤ) : ℝ) • μ.projMeasure Q = (0 : FinitePRadonMeasure Q p)
    rw [Int.cast_zero, zero_smul]
  zsmul_succ' n μ := ext fun _ ↦ by
    change ((n.succ : ℕ) : ℝ) • μ.projMeasure _ = (n : ℝ) • μ.projMeasure _ + μ.projMeasure _
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n μ := ext fun _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) • μ.projMeasure _ =
      -(((n.succ : ℕ) : ℝ) • μ.projMeasure _)
    rw [Int.negSucc_eq]; push_cast; rw [neg_smul]

noncomputable instance instModule : Module ℝ (ProfinitePRadonMeasure S p) where
  smul c μ := ⟨fun Q ↦ c • μ.projMeasure Q, fun h ↦ by rw [Finsupp.mapDomain_smul, μ.compat h],
    ⟨|c| ^ p * μ.totalPVariation, forall_mem_range.mpr fun Q ↦ by
      rw [pVariation_smul Fact.out]; exact mul_le_mul_of_nonneg_left
        (μ.pVariation_projMeasure_le_totalPVariation Q) (rpow_nonneg (abs_nonneg c) p)⟩⟩
  one_smul _ := ext fun _ ↦ one_smul ℝ _
  mul_smul c d _ := ext fun _ ↦ mul_smul c d _
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c _ _ := ext fun _ ↦ smul_add c _ _
  add_smul c d _ := ext fun _ ↦ add_smul c d _
  zero_smul μ := ext fun Q ↦ by
    change (0 : ℝ) • μ.projMeasure Q = (0 : FinitePRadonMeasure Q p)
    exact zero_smul ℝ _

/-- Projection of the zero measure vanishes on every quotient. -/
@[simp] theorem projMeasure_zero (Q : DiscreteQuotient S) :
    (0 : ProfinitePRadonMeasure S p).projMeasure Q = 0 := rfl

/-- Projection of `-μ` is `-(μ.projMeasure Q)`. -/
@[simp] theorem projMeasure_neg (μ : ProfinitePRadonMeasure S p) (Q : DiscreteQuotient S) :
    (-μ).projMeasure Q = -(μ.projMeasure Q) := rfl

/-- Projection of `μ + ν` is `μ.projMeasure Q + ν.projMeasure Q`. -/
@[simp] theorem projMeasure_add (μ ν : ProfinitePRadonMeasure S p) (Q : DiscreteQuotient S) :
    (μ + ν).projMeasure Q = μ.projMeasure Q + ν.projMeasure Q := rfl

/-- Projection of `μ - ν` is `μ.projMeasure Q - ν.projMeasure Q`. -/
@[simp] theorem projMeasure_sub (μ ν : ProfinitePRadonMeasure S p) (Q : DiscreteQuotient S) :
    (μ - ν).projMeasure Q = μ.projMeasure Q - ν.projMeasure Q := by
  rw [sub_eq_add_neg, projMeasure_add, projMeasure_neg, sub_eq_add_neg]

/-- Projection of `c • μ` is `c • μ.projMeasure Q`. -/
@[simp] theorem projMeasure_smul (c : ℝ) (μ : ProfinitePRadonMeasure S p)
    (Q : DiscreteQuotient S) : (c • μ).projMeasure Q = c • μ.projMeasure Q := rfl

/-- Total `p`-variation of the zero profinite measure is `0`. -/
@[simp] theorem totalPVariation_zero : (0 : ProfinitePRadonMeasure S p).totalPVariation = 0 :=
  le_antisymm ((totalPVariation_le_iff 0).mpr fun _ ↦ by simp) (totalPVariation_nonneg 0)

/-- Definiteness of `totalPVariation` on `ProfinitePRadonMeasure`. -/
@[simp] theorem totalPVariation_eq_zero {μ : ProfinitePRadonMeasure S p} :
    μ.totalPVariation = 0 ↔ μ = 0 :=
  ⟨fun h ↦ ext fun Q ↦ (pVariation_eq_zero (Fact.out : 0 < p)).mp (le_antisymm
    ((μ.pVariation_projMeasure_le_totalPVariation Q).trans_eq h) (pVariation_nonneg p _)),
   fun h ↦ h ▸ totalPVariation_zero⟩

/-- Scaling law `(c • μ).totalPVariation = |c| ^ p * μ.totalPVariation`. -/
@[simp] theorem totalPVariation_smul (c : ℝ) (μ : ProfinitePRadonMeasure S p) :
    (c • μ).totalPVariation = |c| ^ p * μ.totalPVariation := by
  have hp₀ : 0 < p := Fact.out
  by_cases hc : c = 0
  · subst hc; simp [zero_rpow hp₀.ne']
  · have hcp : 0 < |c| ^ p := rpow_pos_of_pos (abs_pos.mpr hc) p
    refine le_antisymm ((totalPVariation_le_iff _).mpr fun Q ↦ by
      rw [projMeasure_smul, pVariation_smul hp₀]
      exact mul_le_mul_of_nonneg_left (μ.pVariation_projMeasure_le_totalPVariation Q) hcp.le)
      ((le_div_iff₀' hcp).mp ((totalPVariation_le_iff _).mpr fun Q ↦ by
        rw [le_div_iff₀' hcp, ← pVariation_smul hp₀, ← projMeasure_smul]
        exact (c • μ).pVariation_projMeasure_le_totalPVariation Q))

/-- `p`-subadditivity of `totalPVariation` for `0 < p ≤ 1`. -/
theorem totalPVariation_add_le (hp₁ : p ≤ 1) (μ ν : ProfinitePRadonMeasure S p) :
    (μ + ν).totalPVariation ≤ μ.totalPVariation + ν.totalPVariation :=
  (totalPVariation_le_iff _).mpr fun Q ↦ by
    rw [projMeasure_add]
    exact (pVariation_add_le Fact.out hp₁ _ _).trans
      (add_le_add (μ.pVariation_projMeasure_le_totalPVariation Q)
        (ν.pVariation_projMeasure_le_totalPVariation Q))

end Algebraic

end ProfinitePRadonMeasure

section ProfiniteTheorems

open FinitePRadonMeasure (pVariation pVariation_def pVariation_nonneg pVariation_eq_zero
  pVariation_neg pVariation_add_le pVariation_mapDomain_le abs_rpow_le_pVariation)
open ProfinitePRadonMeasure

private lemma profinite_projMeasure_cauchy_limit {S : Type u} [TopologicalSpace S] [CompactSpace S]
    {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) (u : ℕ → ProfinitePRadonMeasure S p)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (u m - u n).totalPVariation < ε)
    (Q : DiscreteQuotient S) :
    ∃ ν : FinitePRadonMeasure Q p,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, pVariation p ((u n).projMeasure Q - ν) < ε := by
  have hp₀ : 0 < p := Fact.out
  let _ : Norm (FinitePRadonMeasure Q p) := ⟨fun τ ↦ (pVariation p τ) ^ (1 / p)⟩
  have hrQ : ∀ τ : FinitePRadonMeasure Q p, ‖τ‖ ^ p = pVariation p τ := fun τ ↦ by
    change ((pVariation p τ) ^ (1 / p)) ^ p = pVariation p τ
    rw [one_div, Real.rpow_inv_rpow (pVariation_nonneg p τ) hp₀.ne']
  obtain ⟨ν, hν⟩ := (isPNormedQuasiBanach_finitePMassMeasure Q hp₀ hp₁).cauchySeq_converges'
    (fun n ↦ (u n).projMeasure Q) fun ε hε ↦ let ⟨N, hN⟩ := hu ε hε
      ⟨N, fun m hm n hn ↦ by
        rw [hrQ, ← projMeasure_sub]
        exact ((u m - u n).pVariation_projMeasure_le_totalPVariation Q).trans_lt (hN m hm n hn)⟩
  exact ⟨ν, fun ε hε ↦ let ⟨N, hN⟩ := hν ε hε; ⟨N, fun n hn ↦ hrQ _ ▸ hN n hn⟩⟩

private lemma profinite_limit_compat {S : Type u} {p : ℝ} [TopologicalSpace S] [Fact (0 < p)]
    (hp₁ : p ≤ 1) (u : ℕ → ProfinitePRadonMeasure S p)
    (ν : ∀ Q : DiscreteQuotient S, FinitePRadonMeasure Q p)
    (hν_lim : ∀ Q : DiscreteQuotient S,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, pVariation p ((u n).projMeasure Q - ν Q) < ε)
    {A B : DiscreteQuotient S} (h : A ≤ B) :
    Finsupp.mapDomain (DiscreteQuotient.ofLE h) (ν A) = ν B := by
  have hp₀ : 0 < p := Fact.out
  refine sub_eq_zero.mp ((pVariation_eq_zero hp₀).mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ ?_) (pVariation_nonneg p _)))
  obtain ⟨N₁, hN₁⟩ := hν_lim A (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hν_lim B (ε / 2) (half_pos hε)
  let m := max N₁ N₂
  rw [zero_add, show Finsupp.mapDomain (DiscreteQuotient.ofLE h) (ν A) - ν B =
      Finsupp.mapDomain (DiscreteQuotient.ofLE h) (ν A - (u m).projMeasure A) +
        ((u m).projMeasure B - ν B) by
    conv_rhs => rw [sub_eq_add_neg (ν A), Finsupp.mapDomain_add, ← neg_one_smul ℝ,
      Finsupp.mapDomain_smul, (u m).compat h, neg_one_smul]
    abel]
  have h1 := (pVariation_mapDomain_le hp₀ hp₁ (DiscreteQuotient.ofLE h) _).trans_lt
    (by rw [← pVariation_neg, neg_sub]; exact hN₁ m (le_max_left _ _))
  exact (pVariation_add_le hp₀ hp₁ _ _).trans (by linarith [hN₂ m (le_max_right _ _)])

private lemma profinite_limit_bdd {S : Type u} {p : ℝ} [TopologicalSpace S] [Fact (0 < p)]
    (hp₁ : p ≤ 1) (u : ℕ → ProfinitePRadonMeasure S p)
    (ν : ∀ Q : DiscreteQuotient S, FinitePRadonMeasure Q p)
    (hν_lim : ∀ Q : DiscreteQuotient S,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, pVariation p ((u n).projMeasure Q - ν Q) < ε)
    {N₀ : ℕ} (hN₀ : ∀ m ≥ N₀, ∀ n ≥ N₀, (u m - u n).totalPVariation < 1) :
    BddAbove (Set.range fun Q : DiscreteQuotient S ↦ pVariation p (ν Q)) := by
  have hp₀ : 0 < p := Fact.out
  refine ⟨(u N₀).totalPVariation + 1, forall_mem_range.mpr fun Q ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hν_lim Q ε hε
  let m := max N₀ N₁
  rw [show ν Q = (ν Q - (u m).projMeasure Q) + ((u m - u N₀).projMeasure Q +
    (u N₀).projMeasure Q) by rw [projMeasure_sub]; abel]
  have hnm : pVariation p (ν Q - (u m).projMeasure Q) < ε := by
    rw [← pVariation_neg, neg_sub]; exact hN₁ m (le_max_right _ _)
  have hm0 := ((u m - u N₀).pVariation_projMeasure_le_totalPVariation Q).trans_lt
    (hN₀ m (le_max_left _ _) N₀ le_rfl)
  linarith [pVariation_add_le hp₀ hp₁ (ν Q - (u m).projMeasure Q)
    ((u m - u N₀).projMeasure Q + (u N₀).projMeasure Q),
    pVariation_add_le hp₀ hp₁ ((u m - u N₀).projMeasure Q) ((u N₀).projMeasure Q),
    (u N₀).pVariation_projMeasure_le_totalPVariation Q]

/-- Profinite `p`-bounded real Radon measures `ℳ_p(S)` on a compact space `S` form a `p`-normed
quasi-Banach space under `μ ↦ μ.totalPVariation ^ (1 / p)`. -/
theorem isPNormedQuasiBanach_profinitePRadonMeasure (S : Type u) [TopologicalSpace S]
    [CompactSpace S] {p : ℝ} [Fact (0 < p)] (hp₁ : p ≤ 1) :
    @IsPNormedQuasiBanach ℝ (ProfinitePRadonMeasure S p) _ _ _
      ⟨fun μ ↦ μ.totalPVariation ^ (1 / p)⟩ p := by
  have hp₀ : 0 < p := Fact.out
  let _ : Norm (ProfinitePRadonMeasure S p) := ⟨fun μ ↦ μ.totalPVariation ^ (1 / p)⟩
  have hrp : ∀ μ : ProfinitePRadonMeasure S p, ‖μ‖ ^ p = μ.totalPVariation := fun μ ↦ by
    change (μ.totalPVariation ^ (1 / p)) ^ p = μ.totalPVariation
    rw [one_div, Real.rpow_inv_rpow μ.totalPVariation_nonneg hp₀.ne']
  exact {
    hp_pos := hp₀
    hp_le := hp₁
    norm_nonneg' := fun μ ↦ rpow_nonneg μ.totalPVariation_nonneg _
    eq_zero_of_norm_eq_zero' := fun μ hμ ↦
      totalPVariation_eq_zero.mp (by rw [← hrp μ, hμ, zero_rpow hp₀.ne'])
    norm_smul' := fun c μ ↦ by
      change (c • μ).totalPVariation ^ (1 / p) = |c| * μ.totalPVariation ^ (1 / p)
      rw [totalPVariation_smul, mul_rpow (rpow_nonneg (abs_nonneg c) p)
        μ.totalPVariation_nonneg, one_div, Real.rpow_rpow_inv (abs_nonneg c) hp₀.ne']
    norm_add_rpow_le' := fun μ ν ↦ by
      rw [hrp, hrp, hrp]; exact totalPVariation_add_le hp₁ μ ν
    cauchySeq_converges' := fun u hu ↦ by
      have hu' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
          ∀ m ≥ N, ∀ n ≥ N, (u m - u n).totalPVariation < ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hu ε hε
        exact ⟨N, fun m hm n hn ↦ hrp (u m - u n) ▸ hN m hm n hn⟩
      -- Step 1: Take the coordinatewise finite-quotient limits `ν Q`.
      choose ν hν_lim using profinite_projMeasure_cauchy_limit hp₁ u hu'
      obtain ⟨N₀, hN₀⟩ := hu' 1 zero_lt_one
      -- Step 2: Assemble `μ := ⟨ν, compat, bdd⟩` as a `ProfinitePRadonMeasure`.
      let μ : ProfinitePRadonMeasure S p :=
        ⟨ν, profinite_limit_compat hp₁ u ν hν_lim, profinite_limit_bdd hp₁ u ν hν_lim hN₀⟩
      -- Step 3: Verify convergence in `totalPVariation`.
      refine ⟨μ, fun ε hε ↦ ?_⟩; obtain ⟨N, hN⟩ := hu' (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ hrp _ ▸ ((totalPVariation_le_iff _).mpr fun Q ↦
        le_of_forall_pos_le_add fun δ hδ ↦ ?_).trans_lt (half_lt_self hε)⟩
      obtain ⟨K, hK⟩ := hν_lim Q δ hδ; let m := max N K
      rw [show (u n - μ).projMeasure Q = (u n - u m).projMeasure Q + ((u m).projMeasure Q - ν Q)
        by simp only [projMeasure_sub]; abel]
      have hnm := ((u n - u m).pVariation_projMeasure_le_totalPVariation Q).trans_lt
        (hN n hn m (le_max_left _ _))
      linarith [pVariation_add_le hp₀ hp₁ ((u n - u m).projMeasure Q)
        ((u m).projMeasure Q - ν Q), hK m (le_max_right _ _)] }

/-- Log-convexity / Hölder interpolation on profinite `p`-bounded real Radon measures `ℳ_p(S)`. -/
theorem profinitePRadonMeasure_holder_interpolation {S : Type u} [TopologicalSpace S]
    {p q r θ : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hinv : 1 / q = θ / p + (1 - θ) / r) (μ : ProfinitePRadonMeasure S p) :
    (castExponent hp₀ hpq μ).totalPVariation ^ (1 / q) ≤ (μ.totalPVariation ^ (1 / p)) ^ θ *
      ((castExponent hp₀ (hpq.trans hqr) μ).totalPVariation ^ (1 / r)) ^ (1 - θ) := by
  have hq₀ := hp₀.trans_le hpq; have hr₀ := hq₀.trans_le hqr
  let μr := castExponent hp₀ (hpq.trans hqr) μ
  have htot : (castExponent hp₀ hpq μ).totalPVariation ≤
      ((μ.totalPVariation ^ (1 / p)) ^ θ * (μr.totalPVariation ^ (1 / r)) ^ (1 - θ)) ^ q :=
    (totalPVariation_le_iff _).mpr fun Q ↦ by
      have hp := rpow_le_rpow (rpow_nonneg (pVariation_nonneg q _) _)
        ((finitePRadonMeasure_holder_interpolation hp₀ hpq hqr hθ₀ hθ₁ hinv (μ.projMeasure Q)).trans
          (mul_le_mul (rpow_le_rpow (rpow_nonneg (pVariation_nonneg p _) _) (rpow_le_rpow
              (pVariation_nonneg p _) (μ.pVariation_projMeasure_le_totalPVariation Q)
              (one_div_nonneg.mpr hp₀.le)) hθ₀)
            (rpow_le_rpow (rpow_nonneg (pVariation_nonneg r _) _) (rpow_le_rpow
              (pVariation_nonneg r _) (μr.pVariation_projMeasure_le_totalPVariation Q)
              (one_div_nonneg.mpr hr₀.le)) (sub_nonneg.mpr hθ₁))
            (rpow_nonneg (rpow_nonneg (pVariation_nonneg r _) _) _)
            (rpow_nonneg (rpow_nonneg μ.totalPVariation_nonneg _) _))) hq₀.le
      rwa [one_div, Real.rpow_inv_rpow (pVariation_nonneg q _) hq₀.ne'] at hp
  have hp := rpow_le_rpow (totalPVariation_nonneg _) htot (one_div_nonneg.mpr hq₀.le)
  rw [one_div] at hp ⊢
  rwa [Real.rpow_rpow_inv (mul_nonneg (rpow_nonneg (rpow_nonneg μ.totalPVariation_nonneg _) _)
    (rpow_nonneg (rpow_nonneg μr.totalPVariation_nonneg _) _)) hq₀.ne'] at hp

/-- Injectivity of `ℳ_p(S) ↪ ℳ_q(S)` for `0 < p ≤ q`. -/
theorem profinitePRadonMeasure_castExponent_injective {S : Type u} [TopologicalSpace S]
    {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) : Injective (castExponent (S := S) hp₀ hpq) :=
  fun _ _ h ↦ ext fun Q ↦ by simpa using congrArg (fun τ ↦ τ.projMeasure Q) h

/-- Contractivity of `ℳ_p(S) ↪ ℳ_q(S)` in the `1`-homogeneous quasi-norms. -/
theorem profinitePRadonMeasure_castExponent_norm_le {S : Type u} [TopologicalSpace S]
    {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) (μ : ProfinitePRadonMeasure S p) :
    (castExponent hp₀ hpq μ).totalPVariation ^ (1 / q) ≤ μ.totalPVariation ^ (1 / p) := by
  have hq₀ := hp₀.trans_le hpq
  exact (rpow_le_rpow (totalPVariation_nonneg _) (totalPVariation_castExponent_le hp₀ hpq μ)
    (one_div_nonneg.mpr hq₀.le)).trans_eq
    (by rw [← rpow_mul μ.totalPVariation_nonneg]; congr 1; field_simp [hq₀.ne', hp₀.ne'])

/-- Subspace `ℳ_{<q}(S) ⊆ ℳ_q(S)` of profinite real Radon measures lifting to some `0 < p < q`. -/
abbrev ProfiniteLtPRadonMeasure (S : Type u) [TopologicalSpace S] (q : ℝ) : Type u :=
  {μ : ProfinitePRadonMeasure S q //
    ∃ (p : ℝ) (hp₀ : 0 < p) (hpq : p < q) (ν : ProfinitePRadonMeasure S p),
      castExponent hp₀ hpq.le ν = μ}

namespace ProfiniteLtPRadonMeasure

/-- Inclusion `ℳ_p(S) ↪ ℳ_{<q}(S)` for `0 < p < q`. -/
@[expose] def ofPLiquid {S : Type u} [TopologicalSpace S] {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q)
    (μ : ProfinitePRadonMeasure S p) : ProfiniteLtPRadonMeasure S q :=
  ⟨castExponent hp₀ hpq.le μ, p, hp₀, hpq, μ, rfl⟩

/-- Canonical inclusion `ℳ_{<q}(S) ↪ ℳ_q(S)`. -/
@[expose] def toPLiquid {S : Type u} [TopologicalSpace S] {q : ℝ}
    (μ : ProfiniteLtPRadonMeasure S q) : ProfinitePRadonMeasure S q := μ.1

/-- Round-trip projection of `ofPLiquid` via `toPLiquid`. -/
@[simp] theorem toPLiquid_ofPLiquid {S : Type u} [TopologicalSpace S] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p < q) (μ : ProfinitePRadonMeasure S p) :
    (ofPLiquid hp₀ hpq μ).toPLiquid = castExponent hp₀ hpq.le μ := rfl

/-- Quotient projection of `ofPLiquid` coincides with the original quotient projection. -/
theorem ofPLiquid_projMeasure {S : Type u} [TopologicalSpace S] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p < q) (μ : ProfinitePRadonMeasure S p) (Q : DiscreteQuotient S) :
    (ofPLiquid hp₀ hpq μ).toPLiquid.projMeasure Q = μ.projMeasure Q := by rfl

/-- Injectivity of `ProfiniteLtPRadonMeasure.toPLiquid`. -/
theorem toPLiquid_injective {S : Type u} [TopologicalSpace S] {q : ℝ} :
    Injective (toPLiquid (S := S) (q := q)) :=
  Subtype.val_injective

end ProfiniteLtPRadonMeasure

/-- Factoring and injectivity of `ℳ_p(S) ↪ ℳ_{<q}(S) ↪ ℳ_q(S)` for `0 < p < q`. -/
theorem profinitePRadonMeasure_toLtLiquid_factor {S : Type u} [TopologicalSpace S]
    {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q) :
    Injective (ProfiniteLtPRadonMeasure.ofPLiquid (S := S) hp₀ hpq) ∧
      Injective (ProfiniteLtPRadonMeasure.toPLiquid (S := S) (q := q)) ∧
      ∀ μ : ProfinitePRadonMeasure S p,
        (ProfiniteLtPRadonMeasure.ofPLiquid hp₀ hpq μ).toPLiquid = castExponent hp₀ hpq.le μ :=
  ⟨fun _ _ h ↦ profinitePRadonMeasure_castExponent_injective hp₀ hpq.le
    (congrArg ProfiniteLtPRadonMeasure.toPLiquid h),
    ProfiniteLtPRadonMeasure.toPLiquid_injective, fun _ ↦ rfl⟩

/-! #### Strictness of `ℳ_p(2^ℕ) ⊊ ℳ_q(2^ℕ)` on the Cantor Space -/

private def cantorAtom (n : ℕ) : ℕ → Bool := fun k ↦ decide (k = n)

private noncomputable def cantorPrefixLC (N : ℕ) : LocallyConstant (ℕ → Bool) (Fin N → Bool) :=
  ⟨fun ω i ↦ ω i.1, (IsLocallyConstant.iff_continuous _).mpr
    (continuous_pi fun i ↦ continuous_apply i.1)⟩

private lemma cantorPrefixQuotient_sep (N : ℕ) (k : Fin N) (n : ℕ) :
    (cantorPrefixLC N).discreteQuotient.proj (cantorAtom n) =
      (cantorPrefixLC N).discreteQuotient.proj (cantorAtom k.1) ↔ n = k.1 :=
  ⟨fun hproj ↦ by
    have hg : cantorPrefixLC N (cantorAtom n) = cantorPrefixLC N (cantorAtom k.1) := by
      rw [← congrFun (cantorPrefixLC N).lift_comp_proj,
        ← congrFun (cantorPrefixLC N).lift_comp_proj]
      exact congrArg (cantorPrefixLC N).lift hproj
    simpa [cantorPrefixLC, cantorAtom, eq_comm] using congrFun hg k, fun h ↦ h ▸ rfl⟩

private lemma continuous_projMeasure_eval {S : Type u} [TopologicalSpace S] [CompactSpace S]
    {q : ℝ} [Fact (0 < q)] (hq₁ : q ≤ 1) (Q : DiscreteQuotient S) (x : Q) :
    @Continuous (ProfinitePRadonMeasure S q) ℝ
      (@IsPNormedQuasiBanach.pTop ℝ (ProfinitePRadonMeasure S q) _ _ _
        ⟨fun τ ↦ τ.totalPVariation ^ (1 / q)⟩ q
        (isPNormedQuasiBanach_profinitePRadonMeasure S hq₁)) _
      (fun τ ↦ τ.projMeasure Q x) := by
  have hq₀ : 0 < q := Fact.out
  let _ : Norm (ProfinitePRadonMeasure S q) := ⟨fun τ ↦ τ.totalPVariation ^ (1 / q)⟩
  let hQ := isPNormedQuasiBanach_profinitePRadonMeasure S hq₁
  let _ := hQ.pMetricSpace
  refine Metric.continuous_iff.mpr fun τ ε hε ↦ ⟨ε ^ q, rpow_pos_of_pos hε q, fun σ hσ ↦ ?_⟩
  rw [Real.dist_eq]; rw [hQ.pMetricSpace_dist] at hσ
  change ((σ - τ).totalPVariation ^ (1 / q)) ^ q < ε ^ q at hσ
  rw [one_div, Real.rpow_inv_rpow (σ - τ).totalPVariation_nonneg hq₀.ne'] at hσ
  exact (rpow_lt_rpow_iff (abs_nonneg _) hε.le hq₀).mp (by
    simpa [projMeasure_sub] using ((abs_rpow_le_pVariation hq₀ ((σ - τ).projMeasure Q) x).trans
      ((σ - τ).pVariation_projMeasure_le_totalPVariation Q)).trans_lt hσ)

/-- Strict non-membership on Cantor profinite measures: `ℳ_p(2^ℕ) ⊊ ℳ_q(2^ℕ)`. -/
theorem exists_profinitePRadonMeasure_cantor_not_mem_range {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p < q) (hq₁ : q ≤ 1) :
    ∃ μ : ProfinitePRadonMeasure (ℕ → Bool) q,
      ∀ ν : ProfinitePRadonMeasure (ℕ → Bool) p, castExponent hp₀ hpq.le ν ≠ μ := by
  have hq₀ := hp₀.trans hpq; let _ : Fact (0 < q) := ⟨hq₀⟩
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ (1 / p))⁻¹
  let _ : Norm (ProfinitePRadonMeasure (ℕ → Bool) q) := ⟨fun τ ↦ τ.totalPVariation ^ (1 / q)⟩
  have hQ := isPNormedQuasiBanach_profinitePRadonMeasure (ℕ → Bool) hq₁
  let u : ℕ → ProfinitePRadonMeasure (ℕ → Bool) q := fun n ↦ a n • dirac (cantorAtom n)
  -- Step 1: Converge the atomic series `μ := ∑' n, a n • δ_{e_n}` in `ℳ_q(2^ℕ)`.
  obtain ⟨hsumm, _⟩ := summable_of_summable_norm_rpow hQ
    (((Real.summable_nat_rpow_inv.mpr ((one_lt_div hp₀).mpr hpq)).comp_injective
      Nat.succ_injective).congr fun n ↦ by
        change (((n + 1 : ℕ) : ℝ) ^ (q / p))⁻¹ = ((u n).totalPVariation ^ (1 / q)) ^ q
        rw [one_div, Real.rpow_inv_rpow (u n).totalPVariation_nonneg hq₀.ne',
          totalPVariation_smul, totalPVariation_dirac, mul_one,
          abs_of_nonneg (inv_nonneg.mpr (rpow_nonneg (by positivity) _)),
          Real.inv_rpow (rpow_nonneg (by positivity) _),
          ← rpow_mul (by positivity : (0 : ℝ) ≤ n + 1), one_div_mul_eq_div, Nat.cast_succ])
  let _ := hQ.pMetricSpace; let μ : ProfinitePRadonMeasure (ℕ → Bool) q := ∑' n : ℕ, u n
  -- Step 2: Deduce a harmonic lower bound on `ν.totalPVariation` for any lift `ν ∈ ℳ_p(2^ℕ)`.
  refine ⟨μ, fun ν hν ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp
    ((summable_of_sum_range_le (c := ν.totalPVariation) (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)
      (fun _ ↦ inv_nonneg.mpr (by positivity)) fun N ↦ ?_).congr
      fun k ↦ by rw [one_div, Nat.cast_succ]))⟩
  classical
  let QN : DiscreteQuotient (ℕ → Bool) := (cantorPrefixLC N).discreteQuotient
  have heval := continuous_projMeasure_eval hq₁ QN
  have hsep := cantorPrefixQuotient_sep N
  have hν_c : ∀ k : Fin N, ν.projMeasure QN (QN.proj (cantorAtom k.1)) = a k.1 := fun k ↦ by
    have hev : ∀ᶠ M : ℕ in atTop,
        (∑ n ∈ range M, u n).projMeasure QN (QN.proj (cantorAtom k.1)) = a k.1 := by
      filter_upwards [eventually_gt_atTop k.1] with M hM
      have hps : ∀ s : Finset ℕ, (∑ n ∈ s, u n).projMeasure QN (QN.proj (cantorAtom k.1)) =
          ∑ n ∈ s, (u n).projMeasure QN (QN.proj (cantorAtom k.1)) := fun s ↦ by
        induction s using cons_induction with
        | empty => simp
        | cons _ _ _ ih => rw [sum_cons, sum_cons, projMeasure_add, Finsupp.add_apply, ih]
      rw [hps, sum_congr rfl (fun n _ ↦ show (u n).projMeasure QN (QN.proj (cantorAtom k.1)) =
          if n = k.1 then a k.1 else 0 by
        rw [projMeasure_smul, Finsupp.smul_apply, smul_eq_mul, dirac_projMeasure,
          FinitePRadonMeasure.dirac]
        by_cases hnk : n = k.1
        · subst hnk; simp
        · rw [Finsupp.single_eq_of_ne (fun h ↦ hnk ((hsep k n).mp h.symm)), mul_zero]
          simp [hnk]), sum_ite_eq']
      simp [mem_range.mpr hM]
    exact (congrArg (fun τ ↦ τ.projMeasure QN (QN.proj (cantorAtom k.1))) hν).trans
      (tendsto_nhds_unique (((heval _).tendsto μ).comp hsumm.hasSum.tendsto_sum_nat)
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)))
  -- Step 3: Compare the first `N` atoms against `pVariation p (ν.projMeasure QN)`.
  refine le_trans ?_ (ν.pVariation_projMeasure_le_totalPVariation QN)
  rw [← Fin.sum_univ_eq_sum_range, pVariation_def, show ∑ k : Fin N, ((k.1 + 1 : ℝ))⁻¹ =
    ∑ x ∈ univ.image (fun k : Fin N ↦ QN.proj (cantorAtom k.1)), |(ν.projMeasure QN) x| ^ p by
      rw [sum_image (fun _ _ k₂ _ heq ↦ Fin.ext ((hsep k₂ _).mp heq))]
      exact sum_congr rfl fun k _ ↦ by
        rw [hν_c k, abs_of_nonneg (inv_nonneg.mpr (rpow_nonneg (by positivity) _)),
          Real.inv_rpow (rpow_nonneg (by positivity) _), one_div,
          Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ k.1 + 1) hp₀.ne']]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
    rcases mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Finsupp.mem_support_iff, hν_c k]
    exact inv_ne_zero (rpow_pos_of_pos (by positivity) _).ne')
    (fun _ _ _ ↦ rpow_nonneg (abs_nonneg _) p)

/-- Headline synthesis: completeness of `ℓ^p` and `ℳ_p(S)`, strict inclusions,
and interpolation. -/
theorem pConvexSeq_lp_strictInclusion_interpolation (S : Type u) [TopologicalSpace S]
    [CompactSpace S] {p q r θ : ℝ} [Fact (0 < p)]
    (hpq : p < q) (hqr : q ≤ r) (hr₁ : r ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hinv : 1 / q = θ / p + (1 - θ) / r) :
    IsPNormedQuasiBanach ℝ (lpSeqSpace ℝ ℕ p) p ∧
      @IsPNormedQuasiBanach ℝ (ProfinitePRadonMeasure S p) _ _ _
        ⟨fun μ ↦ μ.totalPVariation ^ (1 / p)⟩ p ∧
      (∀ x : lpSeqSpace ℝ ℕ p, ‖lpSeqInclusion ℝ ℕ Fact.out hpq.le x‖ ≤ ‖x‖) ∧
      (∃ y : lpSeqSpace ℝ ℕ q,
        ∀ x : lpSeqSpace ℝ ℕ p, (lpSeqInclusion ℝ ℕ Fact.out hpq.le x : ℕ → ℝ) ≠ y) ∧
      (Injective (ProfiniteLtPRadonMeasure.ofPLiquid (S := S) Fact.out hpq) ∧
        Injective (ProfiniteLtPRadonMeasure.toPLiquid (S := S) (q := q))) ∧
      (∃ μ : ProfinitePRadonMeasure (ℕ → Bool) q,
        ∀ ν : ProfinitePRadonMeasure (ℕ → Bool) p, castExponent Fact.out hpq.le ν ≠ μ) ∧
      (∀ x : lpSeqSpace ℝ ℕ p, ‖lpSeqInclusion ℝ ℕ Fact.out hpq.le x‖ ≤
        ‖x‖ ^ θ * ‖lpSeqInclusion ℝ ℕ Fact.out (hpq.le.trans hqr) x‖ ^ (1 - θ)) := by
  have hp₀ : 0 < p := Fact.out; have hq₁ : q ≤ 1 := hqr.trans hr₁
  have hfac := profinitePRadonMeasure_toLtLiquid_factor (S := S) hp₀ hpq
  exact ⟨isPNormedQuasiBanach_lp ℝ ℕ hp₀ (hpq.le.trans hq₁),
    isPNormedQuasiBanach_profinitePRadonMeasure S (hpq.le.trans hq₁),
    lpSeqInclusion_norm_le ℝ ℕ hp₀ hpq.le, exists_mem_lpSeqSpace_not_mem_range ℝ hp₀ hpq,
    ⟨hfac.1, hfac.2.1⟩, exists_profinitePRadonMeasure_cantor_not_mem_range hp₀ hpq hq₁,
    lp_holder_interpolation ℝ ℕ hp₀ hpq.le hqr hr₁ hθ₀ hθ₁ hinv⟩

/-! #### Private Non-Degenerate Positive and Strict Non-Membership Examples -/

-- Positive example in `ℓ^{1/2}(ℕ, ℝ)`: `x n = (1 / 4) ^ n` has exact norm `‖x‖ = 4`.
example :
    ∃ x : lpSeqSpace ℝ ℕ (1 / 2 : ℝ), (∀ n : ℕ, x n = (1 / 4 : ℝ) ^ n) ∧ x ≠ 0 ∧ ‖x‖ = 4 := by
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hterm : ∀ n : ℕ, ‖(1 / 4 : ℝ) ^ n‖ ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_natCast (1 / 4 : ℝ) n,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_comm,
      rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.rpow_natCast,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  let x : lpSeqSpace ℝ ℕ (1 / 2 : ℝ) :=
    ⟨(fun n ↦ (1 / 4 : ℝ) ^ n : PreLp (fun _ : ℕ ↦ ℝ)), memℓp_gen (by
      simpa [ENNReal.toReal_ofReal hp₀.le] using
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).congr fun n ↦ (hterm n).symm)⟩
  have hnh : ‖x‖ ^ (1 / 2 : ℝ) = 2 := by
    rw [lp_norm_rpow_eq_tsum hp₀ x,
      show (fun n : ℕ ↦ ‖x n‖ ^ (1 / 2 : ℝ)) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n from funext hterm,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  exact ⟨x, fun _ ↦ rfl, fun h0 ↦ by
    have := congrArg (fun z : lpSeqSpace ℝ ℕ (1 / 2 : ℝ) ↦ z 0) h0; simp [x] at this, by
      have h2 : (‖x‖ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by rw [hnh]
      rw [← rpow_mul (lp.norm_nonneg' x)] at h2; norm_num at h2; exact h2⟩

-- Strict non-membership example in `ℓ¹(ℕ, ℝ) \ ℓ^{1/2}(ℕ, ℝ)`: `y n = ((n + 1) ^ 2)⁻¹`.
example :
    ∃ y : lpSeqSpace ℝ ℕ 1, (∀ n : ℕ, y n = ((n + 1 : ℝ) ^ 2)⁻¹) ∧
      ∀ x : lpSeqSpace ℝ ℕ (1 / 2 : ℝ),
        (lpSeqInclusion ℝ ℕ (p := 1 / 2) (q := 1) (by norm_num) (by norm_num) x : ℕ → ℝ) ≠ y := by
  let y : lpSeqSpace ℝ ℕ 1 :=
    ⟨(fun n ↦ ((n + 1 : ℝ) ^ 2)⁻¹ : PreLp (fun _ : ℕ ↦ ℝ)), memℓp_gen (by
      simpa using ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        Nat.succ_injective).congr fun n ↦ by simp)⟩
  exact ⟨y, fun _ ↦ rfl, fun x hx ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp
    ((lp_summable_rpow (by norm_num) x).congr fun n ↦ by
      rw [show x n = ((n + 1 : ℝ) ^ 2)⁻¹ by simpa [lpSeqInclusion_apply, y] using congrFun hx n,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_two (n + 1 : ℝ), ← rpow_mul (by positivity : (0 : ℝ) ≤ n + 1)]
      norm_num [one_div, Nat.cast_succ]))⟩

-- Positive example in Cantor profinite `1/2`-measures `ℳ_{1/2}(2^ℕ)`.
example :
    let _ : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
    ∃ μ : ProfinitePRadonMeasure (ℕ → Bool) (1 / 2 : ℝ), μ ≠ 0 ∧ 0 < μ.totalPVariation := by
  let _ : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
  let x₀ : ℕ → Bool := fun _ ↦ false; let x₁ : ℕ → Bool := fun _ ↦ true
  let μ : ProfinitePRadonMeasure (ℕ → Bool) (1 / 2 : ℝ) := dirac x₀ - (1 / 4 : ℝ) • dirac x₁
  have hne : μ ≠ 0 := fun h0 ↦ by
    let g0 : LocallyConstant (ℕ → Bool) Bool :=
      ⟨fun ω ↦ ω 0, (IsLocallyConstant.iff_continuous _).mpr (continuous_apply 0)⟩
    let Q0 : DiscreteQuotient (ℕ → Bool) := g0.discreteQuotient
    have hsep : Q0.proj x₁ ≠ Q0.proj x₀ := fun heq ↦ by
      have hg : g0 x₁ = g0 x₀ := by
        rw [← congrFun g0.lift_comp_proj, ← congrFun g0.lift_comp_proj]; exact congrArg g0.lift heq
      simp [g0, x₀, x₁] at hg
    have hQ := congrArg (fun τ ↦ τ.projMeasure Q0 (Q0.proj x₀)) h0
    simp only [μ, projMeasure_sub, projMeasure_smul, projMeasure_zero, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, dirac_projMeasure,
      FinitePRadonMeasure.dirac] at hQ
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hsep.symm] at hQ
    norm_num at hQ
  exact ⟨μ, hne, lt_of_le_of_ne μ.totalPVariation_nonneg
    (Ne.symm fun h0 ↦ hne (totalPVariation_eq_zero.mp h0))⟩

-- Strict non-membership example in Cantor profinite measures `ℳ_1(2^ℕ) \ ℳ_{1/2}(2^ℕ)`.
example :
    ∃ μ : ProfinitePRadonMeasure (ℕ → Bool) 1,
      ∀ ν : ProfinitePRadonMeasure (ℕ → Bool) (1 / 2 : ℝ),
        castExponent (by norm_num) (by norm_num) ν ≠ μ :=
  exists_profinitePRadonMeasure_cantor_not_mem_range (by norm_num) (by norm_num) le_rfl

end ProfiniteTheorems

end ProfiniteRadonMeasures

end Condensed.Liquid

end PaperLib
