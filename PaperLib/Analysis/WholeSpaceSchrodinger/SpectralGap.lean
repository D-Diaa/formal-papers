/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WholeSpaceSchrodinger.PrincipalEigenfunction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.WholeSpaceSchrodinger.PrincipalEigenfunctionCriteria
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Derivative Bounds, Darboux Factorization, and Spectral Gap in 1D

Spectral gap and ground-state factorization theory for normalized positive principal eigenpairs
`(lam, φ)` of the one-dimensional whole-line Schrödinger operator `φ ↦ φ'' + q φ` on `ℝ`:

1. **Logarithmic derivative bound & eigenfunction regularity**:
   `IsPrincipalEigenpair1D.exists_abs_deriv_le_mul` proves that whenever `q ∈ C(ℝ, ℝ)` tends to
   `q_inf < lam` at `±∞`, the logarithmic derivative `φ' / φ` is uniformly bounded on `ℝ`. As
   corollaries we obtain `L²` integrability and positivity (`IsPrincipalEigenpair1D.sq_integrable`,
   `IsPrincipalEigenpair1D.integral_sq_pos`) as well as `L¹`, `L²`, and vanishing-at-infinity
   estimates for `φ'` (`IsPrincipalEigenpair1D.deriv_integrable`,
   `IsPrincipalEigenpair1D.deriv_sq_integrable`, `IsPrincipalEigenpair1D.deriv_tendsto_atTop`,
   `IsPrincipalEigenpair1D.deriv_tendsto_atBot`).
2. **One-dimensional `H¹` vanishing and Agmon inequality**:
   `tendsto_zero_of_sq_integrable_of_deriv_sq_integrable` proves that any differentiable `w` with
   `w, w' ∈ L²(ℝ)` vanishes at `±∞`, and `sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq`
   gives the pointwise Agmon bound `w(x)² ≤ 2 √(∫ w²) √(∫ w'²)`.
3. **Global Darboux / ground-state factorization**:
   `schrodinger_darboux_identity` establishes the exact identity
   `∫ (w'² - (q - lam) w²) = ∫ (w' - (φ'/φ) w)²` for every `w` with `w, w' ∈ L²(ℝ)`.
4. **Strict spectral gap on `φ^⊥` & Pöschl–Teller witness**:
   `exists_spectralGap_of_isPrincipalEigenpair1D` proves the coercive spectral gap
   `γ ∫ w² ≤ ∫ (w'² - (q - lam) w²)` for all `w` orthogonal to `φ` in `L²(ℝ)`, and
   `poschlTeller_exists_spectralGap` instantiates it on the exact Pöschl–Teller eigenpair.

## Main declarations

* `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.exists_abs_deriv_le_mul`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.sq_integrable`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.integral_sq_pos`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.deriv_integrable`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.deriv_sq_integrable`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.deriv_tendsto_atTop`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.deriv_tendsto_atBot`,
  `WholeSpaceSchrodinger.tendsto_zero_of_sq_integrable_of_deriv_sq_integrable`,
  `WholeSpaceSchrodinger.sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq`,
  `WholeSpaceSchrodinger.schrodinger_darboux_identity`,
  `WholeSpaceSchrodinger.exists_spectralGap_of_isPrincipalEigenpair1D`,
  `WholeSpaceSchrodinger.poschlTeller_exists_spectralGap`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace WholeSpaceSchrodinger

/-! ### Section 1: Elementary analysis helpers -/

private lemma exists_abs_le_of_continuous_tendsto {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 c)) (hbot : Tendsto f atBot (𝓝 c)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds c zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds c zero_lt_one))
  let R : ℝ := max (max R₁ (-R₂)) 1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-R) R))
  refine ⟨max (max M₀ (|c| + 1)) 1, zero_lt_one.trans_le (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have h1 := hM₀ x hx; rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left M₀ (|c| + 1)).trans (le_max_left _ 1))
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left _ 1)])
      rw [Real.dist_eq] at hb
      exact (by linarith [abs_sub_abs_le_abs_sub (f x) c] : |f x| ≤ |c| + 1).trans
        ((le_max_right M₀ (|c| + 1)).trans (le_max_left _ 1))
    · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hgt.le)
      rw [Real.dist_eq] at hb
      exact (by linarith [abs_sub_abs_le_abs_sub (f x) c] : |f x| ≤ |c| + 1).trans
        ((le_max_right M₀ (|c| + 1)).trans (le_max_left _ 1))

private lemma measurable_of_hasDerivAt {w w' : ℝ → ℝ} (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x) :
    Measurable w' := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : ℝ) ↦ ((n : ℝ) + 1) * (w (x + ((n : ℝ) + 1)⁻¹) - w x))
    (fun n ↦ (continuous_const.mul ((hw_cont.comp (continuous_id.add continuous_const)).sub
      hw_cont)).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp (hw' x)).comp hinv).congr fun n ↦ by
    simp only [Function.comp_def, smul_eq_mul, inv_inv]

private lemma integrable_mul_of_sq_integrable {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ((hf.add hg).div_const 2).mono' (hf_meas.mul hg_meas) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |f x * g x| ≤ (f x ^ 2 + g x ^ 2) / 2
  have h1 : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at h1
  linarith

private lemma integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ |f x * g x|) μ) :
    ∫ x, |f x * g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, g x ^ 2 ∂μ
  let C : ℝ := ∫ x, |f x * g x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x ↦ abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t ^ 2 * f x ^ 2 - 2 * t * |f x * g x| + g x ^ 2) ∂μ := by
      refine integral_nonneg fun x ↦ ?_
      have hsq : 0 ≤ (t * |f x| - |g x|) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, sq_abs, sq_abs] at hsq
      have hmid : 2 * (t * |f x|) * |g x| = 2 * t * |f x * g x| := by rw [abs_mul]; ring
      change 0 ≤ t ^ 2 * f x ^ 2 - 2 * t * |f x * g x| + g x ^ 2
      linarith
    have hint1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2) μ := hf.const_mul (t ^ 2)
    have hint2 : Integrable (fun x ↦ 2 * t * |f x * g x|) μ := hfg.const_mul (2 * t)
    have hint12 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * |f x * g x|) μ :=
      hint1.sub hint2
    rw [integral_add hint12 hg, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq_le : C ^ 2 ≤ A * B := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have hC0 : C = 0 := by
        by_contra hCne
        have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCne)
        have h1 := hquad ((B + 1) / (2 * C))
        rw [← hA0, mul_zero, zero_sub] at h1
        have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
        linarith
      rw [hC0, ← hA0]; norm_num
    · have h1 := hquad (C / A)
      have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [h2] at h1
      have h3 : C ^ 2 ≤ B * A := (div_le_iff₀ hApos).mp (by linarith)
      linarith
  calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-! ### Section 2: Bounded logarithmic derivative and eigenfunction regularity -/

private lemma right_tail_log_deriv_bound {q φ φ' : ℝ → ℝ} {lam M R₀ : ℝ}
    (hM : 0 < M) (hq_bdd : ∀ x : ℝ, |q x - lam| ≤ M)
    (hq_neg : ∀ x : ℝ, R₀ ≤ x → q x - lam < 0)
    (hφ_pos : ∀ x : ℝ, 0 < φ x) (hφ_top : Tendsto φ atTop (𝓝 0))
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    ∀ x : ℝ, R₀ ≤ x → -Real.sqrt (2 * M) * φ x ≤ φ' x ∧ φ' x < 0 := by
  have hφ'_mono : MonotoneOn φ' (Ici R₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R₀)
      (continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt).continuousOn
      (fun x _ ↦ (hφ' x).2.differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hφ' x).2.deriv]
    nlinarith [hφ_pos x, hq_neg x (interior_subset hx)]
  have hφ'_neg : ∀ x : ℝ, R₀ ≤ x → φ' x < 0 := fun x hx ↦ by
    by_contra hge; push Not at hge
    have hφ_mono : MonotoneOn φ (Ici x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici x)
        (continuous_iff_continuousAt.mpr fun t ↦ (hφ' t).1.continuousAt).continuousOn
        (fun t _ ↦ (hφ' t).1.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hφ' t).1.deriv]
      have htx : x ≤ t := interior_subset ht
      exact hge.trans (hφ'_mono hx (hx.trans htx) htx)
    have hle : φ x ≤ 0 :=
      ge_of_tendsto hφ_top (eventually_ge_atTop x |>.mono fun t ht ↦ hφ_mono le_rfl ht ht)
    linarith [hφ_pos x]
  let r : ℝ → ℝ := fun x ↦ φ' x / φ x
  have hr_deriv : ∀ x : ℝ, HasDerivAt r ((lam - q x) - r x ^ 2) x := fun x ↦ by
    convert (hφ' x).2.div (hφ' x).1 (hφ_pos x).ne' using 1
    dsimp only [r]; field_simp [(hφ_pos x).ne']; ring
  let B : ℝ := -Real.sqrt (2 * M)
  have hB_sq : B ^ 2 = 2 * M := by dsimp only [B]; rw [neg_sq, Real.sq_sqrt (by positivity)]
  have hr_ge : ∀ x : ℝ, R₀ ≤ x → B ≤ r x := fun x₀ hx₀ ↦ by
    by_contra hlt; push Not at hlt
    have hstay : ∀ x : ℝ, x₀ ≤ x → r x < B := fun x hx ↦ by
      by_contra hgeB; push Not at hgeB
      let S : Set ℝ := {s ∈ Icc x₀ x | B ≤ r s}
      have hr_cont : Continuous r :=
        continuous_iff_continuousAt.mpr fun t ↦ (hr_deriv t).continuousAt
      have hS_closed : IsClosed S :=
        hr_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S := ⟨x₀, fun _ hs ↦ hs.1.1⟩
      let sstar : ℝ := sInf S
      have hmem : sstar ∈ S := hS_closed.csInf_mem ⟨x, ⟨hx, le_rfl⟩, hgeB⟩ hS_bdd
      have hx₀_lt : x₀ < sstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
      have hbefore : ∀ t ∈ Ico x₀ sstar, r t < B := fun t ht ↦ by
        by_contra hge'
        exact (not_le_of_gt ht.2) (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, not_lt.mp hge'⟩)
      have hsstar_eq : r sstar = B := le_antisymm
        (le_of_tendsto (hr_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (mem_of_superset (Ioo_mem_nhdsLT hx₀_lt) fun t ht ↦ (hbefore t ⟨ht.1.le, ht.2⟩).le))
        hmem.2
      have hr'_neg : (lam - q sstar) - r sstar ^ 2 < 0 := by
        rw [hsstar_eq, hB_sq]; linarith [(abs_le.mp (hq_bdd sstar)).1]
      have hslope : Tendsto (slope r sstar) (𝓝[<] sstar) (𝓝 ((lam - q sstar) - r sstar ^ 2)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hr_deriv sstar)).mono_left
          (nhdsWithin_mono sstar fun _ (ht : _ < sstar) ↦ ne_of_lt ht)
      obtain ⟨t, ht_slope, ht_Ioo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hr'_neg)).and (Ioo_mem_nhdsLT hx₀_lt)).exists
      have hrt_lt : r t < B := hbefore t ⟨ht_Ioo.1.le, ht_Ioo.2⟩
      have hslope_nn : 0 ≤ slope r sstar t := by
        rw [slope_def_field, hsstar_eq]
        exact div_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ht_Ioo.2.le)
      linarith
    have hB_neg : B < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))
    let g : ℝ → ℝ := fun x ↦ -1 / r x
    have hr_neg : ∀ x : ℝ, x₀ ≤ x → r x < 0 := fun x hx ↦ (hstay x hx).trans hB_neg
    have hg_pos : ∀ x : ℝ, x₀ ≤ x → 0 < g x := fun x hx ↦
      div_pos_of_neg_of_neg (by norm_num) (hr_neg x hx)
    have hg_deriv : ∀ x : ℝ, x₀ ≤ x →
        HasDerivAt (fun t ↦ g t + t / 2) (((lam - q x) - r x ^ 2) / r x ^ 2 + 1 / 2) x := by
      intro x hx
      have hne : r x ≠ 0 := (hr_neg x hx).ne
      have h1 : HasDerivAt g (((lam - q x) - r x ^ 2) / r x ^ 2) x := by
        convert ((hr_deriv x).inv hne).const_mul (-1 : ℝ) using 1
        · ext t; dsimp only [g, Pi.inv_apply]; ring
        · field_simp [hne]
      exact h1.add ((hasDerivAt_id x).div_const 2)
    have hg_anti : AntitoneOn (fun t ↦ g t + t / 2) (Ici x₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
        (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      have hxx₀ : x₀ ≤ x := interior_subset hx
      rw [(hg_deriv x hxx₀).deriv]
      have hr_sq_gt : 2 * M < r x ^ 2 := by
        have hltB : r x < B := hstay x hxx₀
        nlinarith [hB_sq]
      have hdiv : ((lam - q x) - r x ^ 2) / r x ^ 2 ≤ -(1 / 2) := by
        rw [div_le_iff₀ (sq_pos_of_neg (hr_neg x hxx₀))]
        linarith [(abs_le.mp (hq_bdd x)).1]
      linarith
    let x₁ : ℝ := x₀ + 2 * g x₀ + 2
    have hx₀_le_x₁ : x₀ ≤ x₁ := by dsimp only [x₁]; linarith [hg_pos x₀ le_rfl]
    have hle := hg_anti le_rfl hx₀_le_x₁ hx₀_le_x₁
    have hgx₁_pos : 0 < g x₁ := hg_pos x₁ hx₀_le_x₁
    dsimp only [x₁] at hle
    linarith
  exact fun x hx ↦ ⟨(le_div_iff₀ (hφ_pos x)).mp (hr_ge x hx), hφ'_neg x hx⟩

/-- Bounded logarithmic derivative for a 1D principal eigenfunction: if `q` is continuous with
limit `q_inf < lam` at `±∞`, then `|φ'(x)| ≤ C * φ(x)` for some constant `C > 0` and all `x : ℝ`. -/
theorem IsPrincipalEigenpair1D.exists_abs_deriv_le_mul
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ φ' : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    ∃ C > 0, ∀ x : ℝ, |φ' x| ≤ C * φ x := by
  obtain ⟨M, hM, hq_bdd⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const lam) (hq_bot.sub_const lam)
  let η : ℝ := lam - q_inf
  have hη : 0 < η := sub_pos.mpr hlam
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp (hq_top.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atBot.mp (hq_bot.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  let R₀ : ℝ := max (max R₁ (-R₂)) 1
  have hq_tail : ∀ x : ℝ, R₀ ≤ |x| → q x - lam < 0 := fun x hx ↦ by
    rcases le_abs.mp hx with hpos | hneg
    · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hpos)
      rw [Real.dist_eq] at hb; dsimp only [η] at hb; linarith [le_abs_self (q x - q_inf)]
    · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left (max R₁ (-R₂)) 1)])
      rw [Real.dist_eq] at hb; dsimp only [η] at hb; linarith [le_abs_self (q x - q_inf)]
  have hright := right_tail_log_deriv_bound hM hq_bdd
    (fun x hx ↦ hq_tail x (hx.trans (le_abs_self x))) hφ.pos hφ.tendsto_atTop hφ'
  have hleft_raw := right_tail_log_deriv_bound (q := fun x ↦ q (-x)) (φ := fun x ↦ φ (-x))
    (φ' := fun x ↦ -φ' (-x)) (lam := lam) (M := M) (R₀ := R₀) hM
    (fun x ↦ hq_bdd (-x))
    (fun x hx ↦ hq_tail (-x) (by rw [abs_neg]; exact hx.trans (le_abs_self x)))
    (fun x ↦ hφ.pos (-x)) (hφ.tendsto_atBot.comp tendsto_neg_atTop_atBot) fun x ↦ by
      have h1 : HasDerivAt (fun t ↦ φ (-t)) (-φ' (-x)) x := by
        simpa only [Function.comp_def, mul_neg_one] using (hφ' (-x)).1.comp x (hasDerivAt_neg x)
      have h2 : HasDerivAt (fun t ↦ -φ' (-t)) (-φ (-x) * (q (-x) - lam)) x := by
        convert ((hφ' (-x)).2.comp x (hasDerivAt_neg x)).neg using 1
        · ext t; rfl
        · ring
      exact ⟨h1, h2⟩
  have hr_cont : Continuous (fun x ↦ |φ' x / φ x|) :=
    ((continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt).div hφ.continuous
      fun x ↦ (hφ.pos x).ne').abs
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr_cont.continuousOn (s := Icc (-R₀) R₀))
  let C : ℝ := max (max C₀ (Real.sqrt (2 * M))) 1
  refine ⟨C, zero_lt_one.trans_le (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R₀) R₀
  · have h1 := hC₀ x hx
    rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos (hφ.pos x), div_le_iff₀ (hφ.pos x)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ _).trans (le_max_left _ 1)) (hφ.pos x).le)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · have hl := hleft_raw (-x) (by linarith)
      simp only [neg_neg] at hl
      rw [abs_of_pos (by linarith : 0 < φ' x)]
      exact (by linarith : φ' x ≤ Real.sqrt (2 * M) * φ x).trans (mul_le_mul_of_nonneg_right
        ((le_max_right C₀ _).trans (le_max_left _ 1)) (hφ.pos x).le)
    · have hr := hright x hgt.le
      rw [abs_of_neg hr.2]
      exact (by linarith : -φ' x ≤ Real.sqrt (2 * M) * φ x).trans (mul_le_mul_of_nonneg_right
        ((le_max_right C₀ _).trans (le_max_left _ 1)) (hφ.pos x).le)

/-- Every principal eigenfunction `φ` is square-integrable on `ℝ`. -/
theorem IsPrincipalEigenpair1D.sq_integrable {q : ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPrincipalEigenpair1D q lam φ) : Integrable (fun x : ℝ ↦ φ x ^ 2) volume := by
  obtain ⟨M, hM⟩ := hφ.bounded
  refine (hφ.integrable.const_mul (max M 0)).mono' (hφ.continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (φ x)), sq]
  exact mul_le_mul_of_nonneg_right (((le_abs_self (φ x)).trans (hM x)).trans (le_max_left M 0))
    (hφ.pos x).le

/-- The squared `L²` norm `∫ x, φ(x)²` of a principal eigenfunction is strictly positive. -/
theorem IsPrincipalEigenpair1D.integral_sq_pos {q : ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPrincipalEigenpair1D q lam φ) : 0 < ∫ x : ℝ, φ x ^ 2 :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (hφ.continuous.pow 2) hφ.sq_integrable
    (fun x ↦ sq_nonneg (φ x)) (pow_ne_zero 2 (hφ.pos 0).ne')

/-- The derivative `φ'` of a principal eigenfunction is integrable on `ℝ`. -/
theorem IsPrincipalEigenpair1D.deriv_integrable {q : ℝ → ℝ} {q_inf lam : ℝ} {φ φ' : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    Integrable φ' volume := by
  obtain ⟨C, _, hC⟩ := hφ.exists_abs_deriv_le_mul hq_cont hq_top hq_bot hlam hφ'
  refine (hφ.integrable.const_mul C).mono'
    (continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_eq_abs]; exact hC x

/-- The derivative `φ'` of a principal eigenfunction is square-integrable on `ℝ`. -/
theorem IsPrincipalEigenpair1D.deriv_sq_integrable {q : ℝ → ℝ} {q_inf lam : ℝ} {φ φ' : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    Integrable (fun x : ℝ ↦ φ' x ^ 2) volume := by
  obtain ⟨C, _, hC⟩ := hφ.exists_abs_deriv_le_mul hq_cont hq_top hq_bot hlam hφ'
  refine (hφ.sq_integrable.const_mul (C ^ 2)).mono'
    ((continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (φ' x)), ← sq_abs (φ' x)]
  nlinarith [abs_nonneg (φ' x), hC x]

/-- The derivative `φ'` of a principal eigenfunction vanishes as `x → +∞`. -/
theorem IsPrincipalEigenpair1D.deriv_tendsto_atTop {q : ℝ → ℝ} {q_inf lam : ℝ} {φ φ' : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    Tendsto φ' atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hφ.exists_abs_deriv_le_mul hq_cont hq_top hq_bot hlam hφ'
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun x ↦ C * φ x)
    (fun _ ↦ norm_nonneg _) (fun x ↦ by rw [Real.norm_eq_abs]; exact hC x) ?_)
  simpa only [mul_zero] using hφ.tendsto_atTop.const_mul C

/-- The derivative `φ'` of a principal eigenfunction vanishes as `x → -∞`. -/
theorem IsPrincipalEigenpair1D.deriv_tendsto_atBot {q : ℝ → ℝ} {q_inf lam : ℝ} {φ φ' : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    Tendsto φ' atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hφ.exists_abs_deriv_le_mul hq_cont hq_top hq_bot hlam hφ'
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun x ↦ C * φ x)
    (fun _ ↦ norm_nonneg _) (fun x ↦ by rw [Real.norm_eq_abs]; exact hC x) ?_)
  simpa only [mul_zero] using hφ.tendsto_atBot.const_mul C

/-! ### Section 3: One-dimensional `H¹` vanishing at `±∞` and Agmon inequality -/

private lemma tendsto_zero_atTop_of_sq_integrable_of_deriv_sq_integrable {w w' : ℝ → ℝ}
    (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) :
    Tendsto w atTop (𝓝 0) := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt
  have hww'_int : Integrable (fun x : ℝ ↦ 2 * w x * w' x) volume :=
    ((integrable_mul_of_sq_integrable hw_cont.aestronglyMeasurable
      (measurable_of_hasDerivAt hw').aestronglyMeasurable hw_sq hw'_sq).const_mul 2).congr
      (Eventually.of_forall fun x ↦ by ring)
  have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ w t ^ 2) (2 * w x * w' x) x := fun x ↦ by
    convert (hw' x).pow 2 using 1; ring
  have hftc : ∀ x : ℝ, w x ^ 2 = w 0 ^ 2 + ∫ t in (0 : ℝ)..x, 2 * w t * w' t := fun x ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
      (fun t _ ↦ hsq_deriv t) (hww'_int.intervalIntegrable (a := 0) (b := x))
    linarith
  let L : ℝ := w 0 ^ 2 + ∫ t in Ioi (0 : ℝ), 2 * w t * w' t
  have hsq_lim : Tendsto (fun x : ℝ ↦ w x ^ 2) atTop (𝓝 L) :=
    (tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hww'_int.integrableOn tendsto_id)).congr
      fun x ↦ (hftc x).symm
  have hL_nn : 0 ≤ L := ge_of_tendsto hsq_lim (Eventually.of_forall fun x ↦ sq_nonneg (w x))
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (hsq_lim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x : ℝ, w x ^ 2) / (L / 2))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 ≤ (∫ x : ℝ, w x ^ 2) / (L / 2) :=
        div_nonneg (integral_nonneg fun x ↦ sq_nonneg _) (half_pos hL_pos).le
      linarith
    have hle1 : ∫ _t in Ioc R (R + (N : ℝ)), (L / 2) ≤ ∫ t in Ioc R (R + (N : ℝ)), w t ^ 2 :=
      setIntegral_mono_on (integrableOn_const (by simp)) hw_sq.integrableOn measurableSet_Ioc
        fun t ht ↦ (hR t ht.1.le).le
    have hle2 : ∫ t in Ioc R (R + (N : ℝ)), w t ^ 2 ≤ ∫ t : ℝ, w t ^ 2 :=
      setIntegral_le_integral hw_sq (Eventually.of_forall fun t ↦ sq_nonneg (w t))
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      show R + (N : ℝ) - R = (N : ℝ) by ring, ENNReal.toReal_ofReal hN_pos.le] at hle1
    have hN_mul : ∫ x : ℝ, w x ^ 2 < (N : ℝ) * (L / 2) := (div_lt_iff₀ (half_pos hL_pos)).mp hN
    linarith
  rw [hL_zero] at hsq_lim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun x ↦ by simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- Any differentiable function `w : ℝ → ℝ` with `w, w' ∈ L²(ℝ)` vanishes at both `±∞`. -/
theorem tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
    {w w' : ℝ → ℝ} (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) :
    Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) := by
  refine ⟨tendsto_zero_atTop_of_sq_integrable_of_deriv_sq_integrable hw' hw_sq hw'_sq, ?_⟩
  have hbot := tendsto_zero_atTop_of_sq_integrable_of_deriv_sq_integrable
    (w := fun x ↦ w (-x)) (w' := fun x ↦ -w' (-x))
    (fun x ↦ by
      simpa only [Function.comp_def, mul_neg_one] using (hw' (-x)).comp x (hasDerivAt_neg x))
    hw_sq.comp_neg
    (hw'_sq.comp_neg.congr (Eventually.of_forall fun x ↦ by simp only [neg_sq]))
  exact (hbot.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
    simp only [Function.comp_def, neg_neg]

/-- One-dimensional Agmon inequality: for any differentiable `w : ℝ → ℝ` with `w, w' ∈ L²(ℝ)` and
every `x : ℝ`, `w(x)² ≤ 2 √(∫ w²) √(∫ w'²)`. -/
theorem sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq
    {w w' : ℝ → ℝ} (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) (x : ℝ) :
    w x ^ 2 ≤ 2 * Real.sqrt (∫ t : ℝ, w t ^ 2) * Real.sqrt (∫ t : ℝ, w' t ^ 2) := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw' t).continuousAt
  have hww'_int : Integrable (fun t : ℝ ↦ w t * w' t) volume :=
    integrable_mul_of_sq_integrable hw_cont.aestronglyMeasurable
      (measurable_of_hasDerivAt hw').aestronglyMeasurable hw_sq hw'_sq
  have h2ww'_int : Integrable (fun t : ℝ ↦ 2 * w t * w' t) volume :=
    (hww'_int.const_mul 2).congr (Eventually.of_forall fun t ↦ by ring)
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ w s ^ 2) (2 * w t * w' t) t := fun t ↦ by
    convert (hw' t).pow 2 using 1; ring
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hw_sq hw'_sq hww'_int.abs
  have hbound : ∀ a : ℝ, a ≤ x → w x ^ 2 - w a ^ 2 ≤ 2 * ∫ t : ℝ, |w t * w' t| := fun a hax ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
      (fun t _ ↦ hsq_deriv t) (h2ww'_int.intervalIntegrable (a := a) (b := x))
    rw [← hftc, intervalIntegral.integral_of_le hax]
    calc ∫ t in Ioc a x, 2 * w t * w' t
        ≤ ∫ t in Ioc a x, 2 * |w t * w' t| :=
          setIntegral_mono_on h2ww'_int.integrableOn (hww'_int.abs.const_mul 2).integrableOn
            measurableSet_Ioc fun t _ ↦ by linarith [le_abs_self (w t * w' t)]
      _ ≤ ∫ t : ℝ, 2 * |w t * w' t| :=
          setIntegral_le_integral (hww'_int.abs.const_mul 2)
            (Eventually.of_forall fun t ↦ mul_nonneg zero_le_two (abs_nonneg _))
      _ = 2 * ∫ t : ℝ, |w t * w' t| := integral_const_mul 2 _
  have hbot := (tendsto_zero_of_sq_integrable_of_deriv_sq_integrable hw' hw_sq hw'_sq).2
  have hlim : Tendsto (fun a : ℝ ↦ w x ^ 2 - w a ^ 2) atBot (𝓝 (w x ^ 2)) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using tendsto_const_nhds.sub (hbot.pow 2)
  have hle : w x ^ 2 ≤ 2 * ∫ t : ℝ, |w t * w' t| :=
    le_of_tendsto hlim (eventually_le_atBot x |>.mono hbound)
  linarith

/-! ### Section 4: Exact global Darboux / ground-state factorization -/

private lemma darboux_rhs_integrable {r w w' : ℝ → ℝ} {C : ℝ}
    (hr_cont : Continuous r) (hr_bdd : ∀ x : ℝ, |r x| ≤ C)
    (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) :
    Integrable (fun x : ℝ ↦ (w' x - r x * w x) ^ 2) volume := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (w' x - r x * w x) ^ 2) volume :=
    (((measurable_of_hasDerivAt hw').sub
      (hr_cont.measurable.mul hw_cont.measurable)).pow_const 2).aestronglyMeasurable
  refine ((hw'_sq.const_mul 2).add (hw_sq.const_mul (2 * C ^ 2))).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (w' x - r x * w x) ^ 2 ≤ 2 * w' x ^ 2 + 2 * C ^ 2 * w x ^ 2
  have h1 : (w' x - r x * w x) ^ 2 ≤ 2 * w' x ^ 2 + 2 * (r x * w x) ^ 2 := by
    nlinarith [sq_nonneg (w' x + r x * w x)]
  have hr2 : r x ^ 2 ≤ C ^ 2 := by rw [← sq_abs (r x)]; nlinarith [abs_nonneg (r x), hr_bdd x]
  have h2 : (r x * w x) ^ 2 ≤ C ^ 2 * w x ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hr2 (sq_nonneg (w x))
  linarith

private lemma quadForm_integrable {q w w' : ℝ → ℝ} {lam M : ℝ}
    (hq_cont : Continuous q) (hq_bdd : ∀ x : ℝ, |q x - lam| ≤ M)
    (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) :
    Integrable (fun x : ℝ ↦ w' x ^ 2 - (q x - lam) * w x ^ 2) volume := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt
  refine hw'_sq.sub ((hw_sq.const_mul M).mono'
    ((hq_cont.sub continuous_const).mul (hw_cont.pow 2)).aestronglyMeasurable ?_)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w x))]
  exact mul_le_mul_of_nonneg_right (hq_bdd x) (sq_nonneg (w x))

/-- Exact global Darboux (ground-state) factorization for the shifted 1D Schrödinger quadratic
form: if `q ∈ C(ℝ, ℝ)` tends to `q_inf < lam` at `±∞` and `(lam, φ)` is a principal eigenpair,
then `∫ (w'² - (q - lam) w²) = ∫ (w' - (φ'/φ) w)²` for every differentiable `w` with
`w, w' ∈ L²(ℝ)`. -/
theorem schrodinger_darboux_identity
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ φ' w w' : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x)
    (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) :
    ∫ x : ℝ, (w' x ^ 2 - (q x - lam) * w x ^ 2) =
      ∫ x : ℝ, (w' x - (φ' x / φ x) * w x) ^ 2 := by
  obtain ⟨M, _, hq_bdd⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const lam) (hq_bot.sub_const lam)
  obtain ⟨C, _, hC⟩ := hφ.exists_abs_deriv_le_mul hq_cont hq_top hq_bot hlam hφ'
  let r : ℝ → ℝ := fun x ↦ φ' x / φ x
  have hr_cont : Continuous r :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt).div hφ.continuous
      fun x ↦ (hφ.pos x).ne'
  have hr_bdd : ∀ x : ℝ, |r x| ≤ C := fun x ↦ by
    dsimp only [r]; rw [abs_div, abs_of_pos (hφ.pos x), div_le_iff₀ (hφ.pos x)]; exact hC x
  have hr_deriv : ∀ x : ℝ, HasDerivAt r ((lam - q x) - r x ^ 2) x := fun x ↦ by
    convert (hφ' x).2.div (hφ' x).1 (hφ.pos x).ne' using 1
    dsimp only [r]; field_simp [(hφ.pos x).ne']; ring
  have hlhs_int := quadForm_integrable hq_cont hq_bdd hw' hw_sq hw'_sq
  have hrhs_int := darboux_rhs_integrable hr_cont hr_bdd hw' hw_sq hw'_sq
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ r t * w t ^ 2)
      ((w' x ^ 2 - (q x - lam) * w x ^ 2) - (w' x - r x * w x) ^ 2) x := fun x ↦ by
    convert (hr_deriv x).mul ((hw' x).pow 2) using 1
    simp only [Pi.pow_apply]; ring
  obtain ⟨hw_top, hw_bot⟩ := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable hw' hw_sq hw'_sq
  have hF_top : Tendsto (fun t : ℝ ↦ r t * w t ^ 2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun t ↦ C * w t ^ 2)
      (fun _ ↦ norm_nonneg _)
      (fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w t))]
        exact mul_le_mul_of_nonneg_right (hr_bdd t) (sq_nonneg (w t)))
      (by simpa only [zero_pow two_ne_zero, mul_zero] using (hw_top.pow 2).const_mul C))
  have hF_bot : Tendsto (fun t : ℝ ↦ r t * w t ^ 2) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun t ↦ C * w t ^ 2)
      (fun _ ↦ norm_nonneg _)
      (fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w t))]
        exact mul_le_mul_of_nonneg_right (hr_bdd t) (sq_nonneg (w t)))
      (by simpa only [zero_pow two_ne_zero, mul_zero] using (hw_bot.pow 2).const_mul C))
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hF_deriv
    (hlhs_int.sub hrhs_int) hF_bot hF_top
  rw [sub_self, integral_sub hlhs_int hrhs_int] at hftc
  linarith

/-! ### Section 5: Strict spectral gap on `φ^⊥` and Pöschl–Teller witness -/

private lemma exists_radius_spectral_cutoff {q : ℝ → ℝ} {q_inf lam M : ℝ} {φ : ℝ → ℝ}
    (hM : 0 < M) (hq_top : Tendsto q atTop (𝓝 q_inf)) (hq_bot : Tendsto q atBot (𝓝 q_inf))
    (hlam : q_inf < lam) (hφ : IsPrincipalEigenpair1D q lam φ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x : ℝ, R ≤ |x| → q x - lam ≤ -(lam - q_inf) / 2) ∧
      0 < ∫ x in Icc (-R) R, φ x ^ 2 ∧
      ∫ x in (Icc (-R) R)ᶜ, φ x ^ 2 ≤ ((lam - q_inf) / (8 * M)) * ∫ x in Icc (-R) R, φ x ^ 2 := by
  let η : ℝ := lam - q_inf
  have hη : 0 < η := sub_pos.mpr hlam
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp (hq_top.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atBot.mp (hq_bot.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  let R₀ : ℝ := max (max R₁ (-R₂)) 1
  let Iall : ℝ := ∫ x : ℝ, φ x ^ 2
  have hIall_pos : 0 < Iall := hφ.integral_sq_pos
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x in Icc (-(n : ℝ)) (n : ℝ), φ x ^ 2) atTop (𝓝 Iall) := by
    have heq : ∀ n : ℕ, ∫ x in Icc (-(n : ℝ)) (n : ℝ), φ x ^ 2 =
        ∫ x : ℝ, (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun t ↦ φ t ^ 2) x := fun n ↦
      (integral_indicator measurableSet_Icc).symm
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ φ x ^ 2)
      (fun n ↦ (hφ.continuous.pow 2).aestronglyMeasurable.indicator measurableSet_Icc)
      hφ.sq_integrable
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ)
        · rw [indicator_of_mem hx, abs_of_nonneg (sq_nonneg (φ x))]
        · rw [indicator_of_notMem hx, abs_zero]; exact sq_nonneg (φ x))
      (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
      indicator_of_mem (abs_le.mp (hN.trans (Nat.cast_le.mpr hn))) _
  let ε : ℝ := min (Iall / 2) ((η / (8 * M)) * (Iall / 2))
  have hε : 0 < ε := lt_min (half_pos hIall_pos) (mul_pos (by positivity) (half_pos hIall_pos))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds Iall hε))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge R₀
  let N : ℕ := max N₁ N₂
  let R : ℝ := (N : ℝ)
  have hR_ge : R₀ ≤ R := hN₂.trans (Nat.cast_le.mpr (le_max_right N₁ N₂))
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_right _ 1)).trans_le hR_ge
  have hball : |(∫ x in Icc (-R) R, φ x ^ 2) - Iall| < ε := by
    simpa only [Real.dist_eq, R] using hN₁ N (le_max_left N₁ N₂)
  have hsplit : (∫ x in Icc (-R) R, φ x ^ 2) + ∫ x in (Icc (-R) R)ᶜ, φ x ^ 2 = Iall :=
    integral_add_compl measurableSet_Icc hφ.sq_integrable
  have hIR_gt : Iall / 2 < ∫ x in Icc (-R) R, φ x ^ 2 := by
    have h1 : |(∫ x in Icc (-R) R, φ x ^ 2) - Iall| < Iall / 2 := hball.trans_le (min_le_left _ _)
    linarith [neg_abs_le ((∫ x in Icc (-R) R, φ x ^ 2) - Iall)]
  have hcompl_lt : ∫ x in (Icc (-R) R)ᶜ, φ x ^ 2 < (η / (8 * M)) * (Iall / 2) := by
    have h1 : |(∫ x in Icc (-R) R, φ x ^ 2) - Iall| < (η / (8 * M)) * (Iall / 2) :=
      hball.trans_le (min_le_right _ _)
    linarith [neg_abs_le ((∫ x in Icc (-R) R, φ x ^ 2) - Iall)]
  refine ⟨R, hR_pos, fun x hx ↦ ?_, (half_pos hIall_pos).trans hIR_gt,
    hcompl_lt.le.trans (mul_le_mul_of_nonneg_left hIR_gt.le (by positivity))⟩
  rcases le_abs.mp (hR_ge.trans hx) with hpos | hneg
  · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hpos)
    rw [Real.dist_eq] at hb; dsimp only [η] at hb; linarith [le_abs_self (q x - q_inf)]
  · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left (max R₁ (-R₂)) 1)])
    rw [Real.dist_eq] at hb; dsimp only [η] at hb; linarith [le_abs_self (q x - q_inf)]

private lemma spectralGap_local_poincare {φ φ' w w' : ℝ → ℝ} {R mR : ℝ}
    (hR_pos : 0 < R) (hmR_pos : 0 < mR)
    (hφ_pos : ∀ x : ℝ, 0 < φ x) (hφ_cont : Continuous φ)
    (hφ_sq : Integrable (fun x : ℝ ↦ φ x ^ 2) volume)
    (hmR_le : ∀ x ∈ Icc (-R) R, mR ≤ φ x)
    (hIR_pos : 0 < ∫ x in Icc (-R) R, φ x ^ 2)
    (hφ'_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x)
    (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hdarb_int : Integrable (fun x : ℝ ↦ (w' x - (φ' x / φ x) * w x) ^ 2) volume) :
    let K : Set ℝ := Icc (-R) R
    let IR : ℝ := ∫ x in K, φ x ^ 2
    let Q : ℝ := ∫ x : ℝ, (w' x - (φ' x / φ x) * w x) ^ 2
    ∫ x in K, w x ^ 2 ≤
      2 * ((2 * R * IR / mR ^ 2) * Q) + 2 * ((∫ x in K, φ x * w x) ^ 2 / IR) := by
  intro K IR Q
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt
  have hQ_nn : 0 ≤ Q := integral_nonneg fun x ↦ sq_nonneg _
  let r : ℝ → ℝ := fun x ↦ φ' x / φ x
  let f : ℝ → ℝ := fun x ↦ w x / φ x
  let f' : ℝ → ℝ := fun x ↦ (w' x - r x * w x) / φ x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    convert (hw' x).div (hφ'_deriv x) (hφ_pos x).ne' using 1
    dsimp only [f', r]; field_simp [(hφ_pos x).ne']
  have hf'_meas : Measurable f' := measurable_of_hasDerivAt hf_deriv
  have hf'_sq_bound : ∀ x ∈ K, f' x ^ 2 ≤ mR⁻¹ ^ 2 * (w' x - r x * w x) ^ 2 := fun x hx ↦ by
    dsimp only [f']
    rw [div_pow, div_eq_inv_mul]
    have hinv : (φ x ^ 2)⁻¹ ≤ mR⁻¹ ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hmR_pos)
        (sq_le_sq' (by linarith [hmR_le x hx]) (hmR_le x hx))
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hf'_sq_int : IntegrableOn (fun x ↦ f' x ^ 2) K volume := by
    refine (hdarb_int.integrableOn.const_mul (mR⁻¹ ^ 2)).mono'
      (hf'_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f' x))]
    exact hf'_sq_bound x hx
  have hf'_sq_le : ∫ x in K, f' x ^ 2 ≤ mR⁻¹ ^ 2 * Q := by
    have h1 := setIntegral_mono_on hf'_sq_int (hdarb_int.integrableOn.const_mul (mR⁻¹ ^ 2))
      measurableSet_Icc hf'_sq_bound
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hdarb_int (Eventually.of_forall fun _ ↦ sq_nonneg _)) (sq_nonneg _))
  have hf'_int : IntegrableOn f' K volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hf'_sq_int).mono'
      hf'_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |f' x| ≤ 1 + f' x ^ 2
    nlinarith [sq_nonneg (|f' x| - 1), sq_abs (f' x)]
  let D : ℝ := (Real.sqrt (2 * R) / mR) * Real.sqrt Q
  have hf_osc : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ D := fun x hx y hy ↦ by
    have hsub_u : uIoc y x ⊆ K := fun t ht ↦
      ⟨le_trans (le_min hy.1 hx.1) ht.1.le, le_trans ht.2 (max_le hy.2 hx.2)⟩
    have hint_yx : IntervalIntegrable f' volume y x :=
      intervalIntegrable_iff.mpr (hf'_int.mono_set hsub_u)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
      (fun t _ ↦ hf_deriv t) hint_yx]
    have habs_le : |∫ t in y..x, f' t| ≤ ∫ t in K, |f' t| := by
      rcases le_total y x with hyx | hxy
      · rw [intervalIntegral.integral_of_le hyx]
        have hsub : Ioc y x ⊆ K := fun t ht ↦ ⟨hy.1.trans ht.1.le, ht.2.trans hx.2⟩
        exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hf'_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset)
      · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hxy]
        have hsub : Ioc x y ⊆ K := fun t ht ↦ ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩
        exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hf'_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset)
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt (μ := volume.restrict K)
      (f := fun _ ↦ (1 : ℝ)) (g := f')
      (integrableOn_const (C := (1 : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)) hf'_sq_int
      (hf'_int.abs.congr (Eventually.of_forall fun t ↦ by simp))
    simp only [one_mul, one_pow] at hcs
    have hvol : ∫ _t in K, (1 : ℝ) = 2 * R := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        show R - -R = 2 * R by ring, ENNReal.toReal_ofReal (by linarith)]
    rw [hvol] at hcs
    have hsqrt_le : Real.sqrt (∫ t in K, f' t ^ 2) ≤ mR⁻¹ * Real.sqrt Q := by
      calc Real.sqrt (∫ t in K, f' t ^ 2)
          ≤ Real.sqrt (mR⁻¹ ^ 2 * Q) := Real.sqrt_le_sqrt hf'_sq_le
        _ = mR⁻¹ * Real.sqrt Q := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hmR_pos).le]
    calc |∫ t in y..x, f' t|
        ≤ Real.sqrt (2 * R) * Real.sqrt (∫ t in K, f' t ^ 2) := habs_le.trans hcs
      _ ≤ Real.sqrt (2 * R) * (mR⁻¹ * Real.sqrt Q) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = D := by dsimp only [D]; ring
  have hφw_int : Integrable (fun x : ℝ ↦ φ x * w x) volume :=
    integrable_mul_of_sq_integrable hφ_cont.aestronglyMeasurable
      hw_cont.aestronglyMeasurable hφ_sq hw_sq
  have hIR_ne : IR ≠ 0 := hIR_pos.ne'
  let fBar : ℝ := IR⁻¹ * ∫ y in K, φ y * w y
  have hf_bar_diff : ∀ x ∈ K, |f x - fBar| ≤ D := fun x hx ↦ by
    have hrew : f x - fBar = IR⁻¹ * ∫ y in K, φ y ^ 2 * (f x - f y) := by
      have h1 : IntegrableOn (fun y ↦ φ y ^ 2 * f x) K volume :=
        hφ_sq.integrableOn.mul_const (f x)
      have h2 : IntegrableOn (fun y ↦ φ y ^ 2 * f y) K volume :=
        hφw_int.integrableOn.congr_fun (fun y _ ↦ by dsimp only [f]; field_simp [(hφ_pos y).ne'])
          measurableSet_Icc
      have hsub_eq : ∫ y in K, φ y ^ 2 * (f x - f y) =
          (∫ y in K, φ y ^ 2 * f x) - ∫ y in K, φ y ^ 2 * f y := by
        rw [← integral_sub h1 h2]
        exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring
      have hfw_eq : ∫ y in K, φ y ^ 2 * f y = ∫ y in K, φ y * w y :=
        setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by
          dsimp only [f]; field_simp [(hφ_pos y).ne']
      rw [hsub_eq, integral_mul_const (f x), hfw_eq]
      dsimp only [fBar]
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hIR_ne, one_mul]
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hIR_pos)]
    have h2 : ∫ y in K, |φ y ^ 2 * (f x - f y)| ≤ IR * D := by
      have hint_abs : IntegrableOn (fun y ↦ |φ y ^ 2 * (f x - f y)|) K volume := by
        refine (hφ_sq.integrableOn.mul_const D).mono'
          ((hφ_cont.pow 2).mul (continuous_const.sub
            (hw_cont.div hφ_cont fun y ↦ (hφ_pos y).ne'))).abs.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ y))]
        exact mul_le_mul_of_nonneg_left (hf_osc x hx y hy) (sq_nonneg (φ y))
      have hle := setIntegral_mono_on hint_abs (hφ_sq.integrableOn.mul_const D) measurableSet_Icc
        fun y hy ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (φ y))]
          exact mul_le_mul_of_nonneg_left (hf_osc x hx y hy) (sq_nonneg (φ y))
      rwa [integral_mul_const] at hle
    calc IR⁻¹ * |∫ y in K, φ y ^ 2 * (f x - f y)|
        ≤ IR⁻¹ * (IR * D) :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h2) (inv_pos.mpr hIR_pos).le
      _ = D := inv_mul_cancel_left₀ hIR_ne D
  have hpt : ∀ x ∈ K, w x ^ 2 ≤ 2 * (D ^ 2 * φ x ^ 2) + 2 * (fBar ^ 2 * φ x ^ 2) := fun x hx ↦ by
    have hw_eq : w x = φ x * (f x - fBar) + φ x * fBar := by
      dsimp only [f]; field_simp [(hφ_pos x).ne']; ring
    have hsq_osc : (f x - fBar) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs (f x - fBar)]; nlinarith [abs_nonneg (f x - fBar), hf_bar_diff x hx]
    have hstep : w x ^ 2 ≤ 2 * (φ x * (f x - fBar)) ^ 2 + 2 * (φ x * fBar) ^ 2 := by
      rw [hw_eq]; nlinarith [sq_nonneg (φ x * (f x - fBar) - φ x * fBar)]
    have h1 : (φ x * (f x - fBar)) ^ 2 ≤ D ^ 2 * φ x ^ 2 := by
      rw [mul_pow, mul_comm (D ^ 2)]; exact mul_le_mul_of_nonneg_left hsq_osc (sq_nonneg (φ x))
    have h2 : (φ x * fBar) ^ 2 = fBar ^ 2 * φ x ^ 2 := by ring
    linarith
  have hint_rhs : IntegrableOn
      (fun x ↦ 2 * (D ^ 2 * φ x ^ 2) + 2 * (fBar ^ 2 * φ x ^ 2)) K volume :=
    ((hφ_sq.integrableOn.const_mul (D ^ 2)).const_mul 2).add
      ((hφ_sq.integrableOn.const_mul (fBar ^ 2)).const_mul 2)
  have hint_le := setIntegral_mono_on hw_sq.integrableOn hint_rhs measurableSet_Icc hpt
  rw [integral_add ((hφ_sq.integrableOn.const_mul (D ^ 2)).const_mul 2)
    ((hφ_sq.integrableOn.const_mul (fBar ^ 2)).const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have hD2 : D ^ 2 * IR = (2 * R * IR / mR ^ 2) * Q := by
    dsimp only [D]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hQ_nn]; ring
  have hfbar2 : fBar ^ 2 * IR = (∫ x in K, φ x * w x) ^ 2 / IR := by
    dsimp only [fBar]; field_simp [hIR_ne]
  linarith

private lemma spectralGap_quadForm_lower {q w w' : ℝ → ℝ} {lam M η R : ℝ}
    (hq_cont : Continuous q) (hq_bdd : ∀ x : ℝ, |q x - lam| ≤ M)
    (hq_tail : ∀ x : ℝ, R ≤ |x| → q x - lam ≤ -η / 2)
    (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hw_sq : Integrable (fun x : ℝ ↦ w x ^ 2) volume)
    (hw'_sq : Integrable (fun x : ℝ ↦ w' x ^ 2) volume) :
    -M * (∫ x in Icc (-R) R, w x ^ 2) + (η / 2) * (∫ x in (Icc (-R) R)ᶜ, w x ^ 2) ≤
      ∫ x : ℝ, (w' x ^ 2 - (q x - lam) * w x ^ 2) := by
  have hQ_int := quadForm_integrable hq_cont hq_bdd hw' hw_sq hw'_sq
  have hsplit := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hQ_int
  have hK : -M * (∫ x in Icc (-R) R, w x ^ 2) ≤
      ∫ x in Icc (-R) R, (w' x ^ 2 - (q x - lam) * w x ^ 2) := by
    have h1 : ∫ x in Icc (-R) R, (-M) * w x ^ 2 ≤
        ∫ x in Icc (-R) R, (w' x ^ 2 - (q x - lam) * w x ^ 2) :=
      setIntegral_mono_on (hw_sq.integrableOn.const_mul (-M)) hQ_int.integrableOn
        measurableSet_Icc fun x _ ↦ by
          have hq1 : q x - lam ≤ M := (abs_le.mp (hq_bdd x)).2
          nlinarith [sq_nonneg (w x), sq_nonneg (w' x)]
    rwa [integral_const_mul] at h1
  have hKc : (η / 2) * (∫ x in (Icc (-R) R)ᶜ, w x ^ 2) ≤
      ∫ x in (Icc (-R) R)ᶜ, (w' x ^ 2 - (q x - lam) * w x ^ 2) := by
    have h1 : ∫ x in (Icc (-R) R)ᶜ, (η / 2) * w x ^ 2 ≤
        ∫ x in (Icc (-R) R)ᶜ, (w' x ^ 2 - (q x - lam) * w x ^ 2) :=
      setIntegral_mono_on (hw_sq.integrableOn.const_mul (η / 2)) hQ_int.integrableOn
        measurableSet_Icc.compl fun x hx ↦ by
          have hx_abs : R ≤ |x| := by
            rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hlt | hgt
            · exact le_abs.mpr (Or.inr (by linarith))
            · exact le_abs.mpr (Or.inl hgt.le)
          nlinarith [hq_tail x hx_abs, sq_nonneg (w x), sq_nonneg (w' x)]
    rwa [integral_const_mul] at h1
  linarith

/-- Strict spectral gap on `φ^⊥`: if `q ∈ C(ℝ, ℝ)` tends to `q_inf < lam` at `±∞` and `(lam, φ)`
is a principal eigenpair, then there exists `γ > 0` such that
`γ ∫ w² ≤ ∫ (w'² - (q - lam) w²)` for every differentiable `w` with `w, w' ∈ L²(ℝ)` and
`∫ φ w = 0`. -/
theorem exists_spectralGap_of_isPrincipalEigenpair1D
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) :
    ∃ γ > 0, ∀ (w w' : ℝ → ℝ),
      (∀ x : ℝ, HasDerivAt w (w' x) x) →
      Integrable (fun x : ℝ ↦ w x ^ 2) volume →
      Integrable (fun x : ℝ ↦ w' x ^ 2) volume →
      (∫ x : ℝ, φ x * w x = 0) →
      γ * ∫ x : ℝ, w x ^ 2 ≤ ∫ x : ℝ, (w' x ^ 2 - (q x - lam) * w x ^ 2) := by
  obtain ⟨φ', hφ'⟩ := hφ.ode
  let η : ℝ := lam - q_inf
  have hη : 0 < η := sub_pos.mpr hlam
  obtain ⟨M, hM, hq_bdd_raw⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const lam) (hq_bot.sub_const lam)
  have hq_bdd : ∀ x : ℝ, |q x - lam| ≤ M := hq_bdd_raw
  obtain ⟨R, hR_pos, hq_tail, hIR_pos, htail_le⟩ :=
    exists_radius_spectral_cutoff hM hq_top hq_bot hlam hφ
  obtain ⟨Cr, _, hCr⟩ := hφ.exists_abs_deriv_le_mul hq_cont hq_top hq_bot hlam hφ'
  have hr_cont : Continuous (fun x ↦ φ' x / φ x) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt).div hφ.continuous
      fun x ↦ (hφ.pos x).ne'
  have hr_bdd : ∀ x : ℝ, |φ' x / φ x| ≤ Cr := fun x ↦ by
    rw [abs_div, abs_of_pos (hφ.pos x), div_le_iff₀ (hφ.pos x)]; exact hCr x
  let K : Set ℝ := Icc (-R) R
  obtain ⟨xmin, _, hxmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨by linarith, hR_pos.le⟩⟩ : K.Nonempty) hφ.continuous.continuousOn
  let mR : ℝ := φ xmin
  have hmR_pos : 0 < mR := hφ.pos xmin
  let IR : ℝ := ∫ x in K, φ x ^ 2
  let C₁ : ℝ := 2 * R * IR / mR ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  let C_tot : ℝ := 4 * (1 + 2 * M * C₁) / η + (2 * C₁ + (1 + 2 * M * C₁) / M)
  have hCtot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot⁻¹, inv_pos.mpr hCtot_pos, fun w w' hw' hw_sq hw'_sq horth ↦ ?_⟩
  let Q : ℝ := ∫ x : ℝ, (w' x ^ 2 - (q x - lam) * w x ^ 2)
  let A : ℝ := ∫ x in K, w x ^ 2
  let B : ℝ := ∫ x in Kᶜ, w x ^ 2
  have hAB : A + B = ∫ x : ℝ, w x ^ 2 := integral_add_compl measurableSet_Icc hw_sq
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg _
  have hdarb : Q = ∫ x : ℝ, (w' x - (φ' x / φ x) * w x) ^ 2 :=
    schrodinger_darboux_identity hq_cont hq_top hq_bot hlam hφ hφ' hw' hw_sq hw'_sq
  have hpoinc : A ≤ 2 * (C₁ * Q) + 2 * ((∫ x in K, φ x * w x) ^ 2 / IR) := by
    rw [hdarb]
    exact spectralGap_local_poincare hR_pos hmR_pos hφ.pos hφ.continuous hφ.sq_integrable
      (fun x hx ↦ hxmin hx) hIR_pos (fun x ↦ (hφ' x).1) hw' hw_sq
      (darboux_rhs_integrable hr_cont hr_bdd hw' hw_sq hw'_sq)
  have hφw_int : Integrable (fun x : ℝ ↦ φ x * w x) volume :=
    integrable_mul_of_sq_integrable hφ.continuous.aestronglyMeasurable
      (continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt).aestronglyMeasurable
      hφ.sq_integrable hw_sq
  have hmean_sq : (∫ x in K, φ x * w x) ^ 2 / IR ≤ (η / (8 * M)) * B := by
    have heq_neg : ∫ x in K, φ x * w x = -(∫ x in Kᶜ, φ x * w x) := by
      linarith [integral_add_compl (s := K) measurableSet_Icc hφw_int]
    have hcs := abs_integral_le_integral_abs.trans
      (integral_abs_mul_le_sqrt_mul_sqrt (μ := volume.restrict Kᶜ)
        hφ.sq_integrable.integrableOn hw_sq.integrableOn hφw_int.abs.integrableOn)
    have hsq_compl : (∫ x in Kᶜ, φ x * w x) ^ 2 ≤ (∫ x in Kᶜ, φ x ^ 2) * B := by
      have hsq : |∫ x in Kᶜ, φ x * w x| ^ 2 ≤
          (Real.sqrt (∫ x in Kᶜ, φ x ^ 2) * Real.sqrt B) ^ 2 := by
        nlinarith [abs_nonneg (∫ x in Kᶜ, φ x * w x),
          mul_nonneg (Real.sqrt_nonneg (∫ x in Kᶜ, φ x ^ 2)) (Real.sqrt_nonneg B)]
      rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt hB_nn] at hsq
      exact hsq
    rw [heq_neg, neg_sq, div_le_iff₀ hIR_pos]
    calc (∫ x in Kᶜ, φ x * w x) ^ 2
        ≤ (∫ x in Kᶜ, φ x ^ 2) * B := hsq_compl
      _ ≤ ((η / (8 * M)) * IR) * B := mul_le_mul_of_nonneg_right htail_le hB_nn
      _ = (η / (8 * M)) * B * IR := by ring
  have hA_le : A ≤ 2 * C₁ * Q + (η / (4 * M)) * B := by
    have h2 : 2 * ((η / (8 * M)) * B) = (η / (4 * M)) * B := by ring
    linarith
  have hQ_lower : -M * A + (η / 2) * B ≤ Q :=
    spectralGap_quadForm_lower hq_cont hq_bdd hq_tail hw' hw_sq hw'_sq
  have hB_bound : B ≤ (4 * (1 + 2 * M * C₁) / η) * Q := by
    have hMA : M * A ≤ 2 * M * C₁ * Q + (η / 4) * B := by
      have h1 := mul_le_mul_of_nonneg_left hA_le hM.le
      have h2 : M * (2 * C₁ * Q + (η / (4 * M)) * B) = 2 * M * C₁ * Q + (η / 4) * B := by
        field_simp [hM.ne']
      linarith
    have h2 : B ≤ (1 + 2 * M * C₁) * Q / (η / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h3 : (1 + 2 * M * C₁) * Q / (η / 4) = (4 * (1 + 2 * M * C₁) / η) * Q := by
      field_simp [hη.ne']
    linarith
  have hA_bound : A ≤ (2 * C₁ + (1 + 2 * M * C₁) / M) * Q := by
    have h1 := mul_le_mul_of_nonneg_left hB_bound (by positivity : 0 ≤ η / (4 * M))
    have h2 : (η / (4 * M)) * ((4 * (1 + 2 * M * C₁) / η) * Q) = ((1 + 2 * M * C₁) / M) * Q := by
      field_simp [hη.ne', hM.ne']
    linarith
  refine (inv_mul_le_iff₀ hCtot_pos).mpr ?_
  have hsum : (4 * (1 + 2 * M * C₁) / η + (2 * C₁ + (1 + 2 * M * C₁) / M)) * Q =
      (4 * (1 + 2 * M * C₁) / η) * Q + (2 * C₁ + (1 + 2 * M * C₁) / M) * Q := by ring
  dsimp only [C_tot]
  linarith

/-- Non-vacuity witness: the Pöschl–Teller potential `q(x) = c + 2 sech²(x)` with principal
eigenpair `(c + 1, x ↦ π⁻¹ sech x)` admits a strict spectral gap on `φ^⊥`. -/
theorem poschlTeller_exists_spectralGap (c : ℝ) :
    ∃ γ > 0, ∀ (w w' : ℝ → ℝ),
      (∀ x : ℝ, HasDerivAt w (w' x) x) →
      Integrable (fun x : ℝ ↦ w x ^ 2) volume →
      Integrable (fun x : ℝ ↦ w' x ^ 2) volume →
      (∫ x : ℝ, (Real.pi⁻¹ * (Real.cosh x)⁻¹) * w x = 0) →
      γ * ∫ x : ℝ, w x ^ 2 ≤
        ∫ x : ℝ, (w' x ^ 2 - (c + 2 * (Real.cosh x)⁻¹ ^ 2 - (c + 1)) * w x ^ 2) := by
  have hcosh_top : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)])
      (Real.tendsto_exp_atTop.atTop_div_const two_pos)
  have hcosh_bot : Tendsto Real.cosh atBot atTop :=
    tendsto_atTop_mono
      (fun x ↦ by dsimp only [Function.comp_def]; rw [Real.cosh_eq]; linarith [Real.exp_pos x])
      ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const two_pos)
  have hq_cont : Continuous (fun x : ℝ ↦ c + 2 * (Real.cosh x)⁻¹ ^ 2) :=
    continuous_const.add (continuous_const.mul
      ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2))
  have hq_top : Tendsto (fun x : ℝ ↦ c + 2 * (Real.cosh x)⁻¹ ^ 2) atTop (𝓝 c) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, add_zero] using
      tendsto_const_nhds.add ((((tendsto_inv_atTop_zero.comp hcosh_top).pow 2)).const_mul 2)
  have hq_bot : Tendsto (fun x : ℝ ↦ c + 2 * (Real.cosh x)⁻¹ ^ 2) atBot (𝓝 c) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, add_zero] using
      tendsto_const_nhds.add ((((tendsto_inv_atTop_zero.comp hcosh_bot).pow 2)).const_mul 2)
  exact exists_spectralGap_of_isPrincipalEigenpair1D hq_cont hq_top hq_bot (by linarith)
    (poschlTellerPrincipalEigenpair1D c)

end WholeSpaceSchrodinger
