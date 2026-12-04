/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.KaramataInverse

/-!
# Bingham–Goldie–Teugels Uniform Perturbation Theorem for Slowly Varying Functions

This module proves the zero-side Bingham–Goldie–Teugels uniform perturbation theorem
(Bingham–Goldie–Teugels, *Regular Variation*, Theorem 2.3.1) under standard Lean axioms, together
with its
power-scaled form, asymptotic-equivalence corollaries, a genuinely slowly varying non-vacuity
witness, and sharp counterexamples showing the necessity of both $\lambda \ne 1$ and the sharp
threshold $\Delta < \alpha / \gamma$.

## Main declarations

- `Asymptotics.IsSlowlyVaryingAtZero.tendstoUniformlyOn_div_mul_rpow`:
  Bingham–Goldie–Teugels Theorem 2.3.1 at $0^+$: for Borel measurable $L \in \mathrm{SV}_0$,
  $\psi > 0$ near $0^+$, $\beta > 0$ with $x \mapsto x^\beta \psi(x)$ nondecreasing on $(0, x_0]$,
  $\Delta < 1 / \beta$, and $\lambda > 0$ with $\lambda \ne 1$, if
  $(L(\lambda x) / L(x) - 1) \log(\psi(x)) \to 0$ as $x \to 0^+$, then
  $L(x \psi(x)^\delta) / L(x) \to 1$ uniformly for $\delta \in [0, \Delta]$ as $x \to 0^+$.
- `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_comp_mul`:
  specialization at $\delta = 1$ (for $\beta < 1$) yielding $L(x \psi(x)) \sim L(x)$ as $x \to 0^+$.
- `Asymptotics.IsSlowlyVaryingAtZero.tendstoUniformlyOn_div_rpow_mul_rpow`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_comp_rpow_mul`:
  $\alpha$-scaled form ($x = t^{1/\alpha}$, $\beta = \gamma / \alpha$, sharp range
  $\Delta < \alpha / \gamma$).
- `Asymptotics.bgt_uniform_perturbation_witness`:
  non-vacuity witness with genuinely slowly varying $L(x) = 1 + \log(1 + \max(0, \log(x^{-1})))$
  and $\psi(x) = (1 + \max(0, \log(x^{-1})))^{-1}$.
- `Asymptotics.bgt_uniform_perturbation_counterexample_lambda_eq_one`:
  sharpness counterexample showing the hypothesis $\lambda \ne 1$ cannot be omitted (with both
  $L, G \in \mathrm{SV}_0$).
- `Asymptotics.bgt_uniform_perturbation_counterexample_delta_ge_div`:
  sharpness counterexample showing the threshold $\Delta < \alpha / \gamma$ cannot be weakened to
  $\Delta < 1 / \gamma$ when $\alpha \in (0, 1)$.
-/

@[expose] public section

open Filter Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Elementary Logarithm / Exponential Bounds and Multiplicative Telescoping -/

private lemma abs_log_le_two_mul_abs_sub_one {r : ℝ} (hr : |r - 1| ≤ 1 / 2) :
    |Real.log r| ≤ 2 * |r - 1| := by
  have hr_ge : (1 / 2 : ℝ) ≤ r := by linarith [(abs_le.mp hr).1]
  have hr_pos : 0 < r := by linarith
  rw [abs_le]
  constructor
  · have hinv : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    rw [Real.log_inv] at hinv
    have hdiff : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr_pos.ne']
    rw [hdiff] at hinv
    have hle : (1 - r) / r ≤ 2 * |r - 1| := by
      have hnum : 1 - r ≤ |r - 1| := by
        rw [← abs_neg, neg_sub]; exact le_abs_self (1 - r)
      calc (1 - r) / r ≤ |r - 1| / r := div_le_div_of_nonneg_right hnum hr_pos.le
        _ ≤ |r - 1| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hr_ge
        _ = 2 * |r - 1| := by ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hr_pos
    have h2 : r - 1 ≤ |r - 1| := le_abs_self (r - 1)
    have h3 : 0 ≤ |r - 1| := abs_nonneg _
    linarith

private lemma abs_exp_sub_one_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hu_le : u ≤ 1 / 2 := (abs_le.mp hu).2
  have h1m : (1 / 2 : ℝ) ≤ 1 - u := by linarith
  have h1m_pos : 0 < 1 - u := by linarith
  rw [abs_le]
  constructor
  · have hlow : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have hneg : -|u| ≤ u := neg_abs_le u
    linarith [abs_nonneg u]
  · have hexp_neg : 1 - u ≤ Real.exp (-u) := by
      simpa [sub_eq_neg_add] using Real.add_one_le_exp (-u)
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [Real.exp_neg] at hexp_neg
      simpa [inv_inv] using inv_anti₀ h1m_pos hexp_neg
    have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1m_pos.ne']; ring
    have hbound : u / (1 - u) ≤ 2 * |u| := by
      calc u / (1 - u) ≤ |u| / (1 - u) := div_le_div_of_nonneg_right (le_abs_self u) h1m_pos.le
        _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1m
        _ = 2 * |u| := by ring
    linarith

/-- Multiplicative telescoping estimate on `[a, b] ⊂ (0, ∞)` using steps of size `lam`
(`lam > 0`, `lam ≠ 1`), unifying both `lam > 1` and `0 < lam < 1`. -/
private lemma abs_log_div_le_of_telescope {L : ℝ → ℝ} {a b lam η τ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hη : 0 ≤ η) (hL_pos : ∀ u ∈ Icc a b, 0 < L u)
    (hstep : ∀ u ∈ Icc a b, |Real.log (L (lam * u) / L u)| ≤ η)
    (hrem : ∀ r ∈ Icc (1 : ℝ) (max lam lam⁻¹), ∀ u ∈ Icc a b,
      |Real.log (L (r * u) / L u)| ≤ τ) :
    |Real.log (L b / L a)| ≤ Real.log (b / a) / Real.log (max lam lam⁻¹) * η + τ := by
  set μ : ℝ := max lam lam⁻¹
  have hμ_gt : 1 < μ := by
    rcases lt_or_gt_of_ne hlam_ne with hlt | hgt
    · exact lt_max_of_lt_right ((one_lt_inv₀ hlam_pos).mpr hlt)
    · exact lt_max_of_lt_left hgt
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt
  have hlogμ_pos : 0 < Real.log μ := Real.log_pos hμ_gt
  have hlogba_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  set q : ℝ := Real.log (b / a) / Real.log μ
  have hq_nn : 0 ≤ q := div_nonneg hlogba_nn hlogμ_pos.le
  set N : ℕ := ⌊q⌋₊
  have hN_le : (N : ℝ) ≤ q := Nat.floor_le hq_nn
  have hlt_N1 : q < (N : ℝ) + 1 := Nat.lt_floor_add_one q
  let y : ℕ → ℝ := fun k ↦ a * μ ^ k
  have hy_mem : ∀ k ≤ N, y k ∈ Icc a b := fun k hk ↦ by
    refine ⟨le_mul_of_one_le_right ha.le (one_le_pow₀ hμ_gt.le), ?_⟩
    have hk_le : (k : ℝ) ≤ q := (Nat.cast_le.mpr hk).trans hN_le
    have hlog_pow : Real.log (μ ^ k) ≤ Real.log (b / a) := by
      rw [Real.log_pow]
      exact (mul_le_mul_of_nonneg_right hk_le hlogμ_pos.le).trans_eq
        (div_mul_cancel₀ _ hlogμ_pos.ne')
    have hpow_le : μ ^ k ≤ b / a :=
      (Real.log_le_log_iff (pow_pos hμ_pos k) (div_pos (ha.trans_le hab) ha)).mp hlog_pow
    exact (le_div_iff₀ ha).mp hpow_le |> fun h ↦ by linarith
  have hyN_pos : 0 < y N := mul_pos ha (pow_pos hμ_pos N)
  set r : ℝ := b / y N
  have hr_mem : r ∈ Icc (1 : ℝ) μ := by
    refine ⟨(one_le_div hyN_pos).mpr (hy_mem N le_rfl).2, ?_⟩
    rw [div_le_iff₀ hyN_pos]
    have hlog_lt : Real.log (b / a) < Real.log (μ ^ (N + 1)) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hlogμ_pos).mp hlt_N1
    have hba_lt : b / a < μ ^ (N + 1) :=
      (Real.log_lt_log_iff (div_pos (ha.trans_le hab) ha) (pow_pos hμ_pos _)).mp hlog_lt
    have hb_lt : b < a * μ ^ (N + 1) := (div_lt_iff₀ ha).mp hba_lt |> fun h ↦ by linarith
    have hpow : a * μ ^ (N + 1) = μ * y N := by dsimp only [y]; rw [pow_succ]; ring
    linarith
  have hrb : r * y N = b := div_mul_cancel₀ b hyN_pos.ne'
  have hLa_pos : 0 < L a := hL_pos a ⟨le_rfl, hab⟩
  have hLb_pos : 0 < L b := hL_pos b ⟨hab, le_rfl⟩
  have hLyN_pos : 0 < L (y N) := hL_pos (y N) (hy_mem N le_rfl)
  have htele : Real.log (L (y N)) - Real.log (L a) =
      ∑ k ∈ Finset.range N, (Real.log (L (y (k + 1))) - Real.log (L (y k))) := by
    have h := Finset.sum_range_sub (fun k ↦ Real.log (L (y k))) N
    simpa [y] using h.symm
  have hdecomp : Real.log (L b / L a) =
      (∑ k ∈ Finset.range N, (Real.log (L (y (k + 1))) - Real.log (L (y k)))) +
        Real.log (L (r * y N) / L (y N)) := by
    rw [← htele, hrb, Real.log_div hLb_pos.ne' hLa_pos.ne',
      Real.log_div hLb_pos.ne' hLyN_pos.ne']
    ring
  have hterm_le : ∀ k ∈ Finset.range N,
      |Real.log (L (y (k + 1))) - Real.log (L (y k))| ≤ η := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hyk_mem : y k ∈ Icc a b := hy_mem k hkN.le
    have hyk1_mem : y (k + 1) ∈ Icc a b := hy_mem (k + 1) hkN
    have hLyk_pos : 0 < L (y k) := hL_pos (y k) hyk_mem
    have hLyk1_pos : 0 < L (y (k + 1)) := hL_pos (y (k + 1)) hyk1_mem
    rcases lt_or_gt_of_ne hlam_ne with hlt | hgt
    · have hμ_eq : μ = lam⁻¹ :=
        max_eq_right (le_trans hlt.le ((one_lt_inv₀ hlam_pos).mpr hlt).le)
      have hrel : lam * y (k + 1) = y k := by
        dsimp only [y]; rw [pow_succ, hμ_eq]; field_simp [hlam_pos.ne']
      rw [← Real.log_div hLyk1_pos.ne' hLyk_pos.ne', ← abs_neg, ← Real.log_inv,
        inv_div, ← hrel]
      exact hstep (y (k + 1)) hyk1_mem
    · have hμ_eq : μ = lam := max_eq_left (le_trans ((inv_lt_one_of_one_lt₀ hgt).le) hgt.le)
      have hrel : lam * y k = y (k + 1) := by
        dsimp only [y]; rw [pow_succ, hμ_eq]; ring
      rw [← Real.log_div hLyk1_pos.ne' hLyk_pos.ne', ← hrel]
      exact hstep (y k) hyk_mem
  have hsum_le : |∑ k ∈ Finset.range N, (Real.log (L (y (k + 1))) - Real.log (L (y k)))| ≤
      (N : ℝ) * η := by
    calc |∑ k ∈ Finset.range N, (Real.log (L (y (k + 1))) - Real.log (L (y k)))|
        ≤ ∑ k ∈ Finset.range N, |Real.log (L (y (k + 1))) - Real.log (L (y k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, η := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) * η := by simp
  calc |Real.log (L b / L a)|
      ≤ |∑ k ∈ Finset.range N, (Real.log (L (y (k + 1))) - Real.log (L (y k)))| +
          |Real.log (L (r * y N) / L (y N))| := by rw [hdecomp]; exact abs_add_le _ _
    _ ≤ (N : ℝ) * η + τ := add_le_add hsum_le (hrem r hr_mem (y N) (hy_mem N le_rfl))
    _ ≤ q * η + τ := add_le_add (mul_le_mul_of_nonneg_right hN_le hη) le_rfl

/-! ### 2. Bingham–Goldie–Teugels Theorem 2.3.1 at $0^+$ -/

/-- **Bingham–Goldie–Teugels Theorem 2.3.1 (zero-side uniform perturbation)**:
let $L \in \mathrm{SV}_0$ be Borel measurable, let $\psi > 0$ near $0^+$ satisfy that
$x \mapsto x^\beta \psi(x)$ is nondecreasing on $(0, x_0]$ for some $\beta > 0$ and $x_0 > 0$,
and suppose $\lambda > 0$ with $\lambda \ne 1$ satisfies
$(L(\lambda x) / L(x) - 1) \log(\psi(x)) \to 0$ as $x \to 0^+$.
Then for every $\Delta < 1 / \beta$,
$$
  \frac{L(x\,\psi(x)^\delta)}{L(x)} \longrightarrow 1 \qquad (x \to 0^+)
$$
uniformly in $\delta \in [0, \Delta]$. -/
theorem IsSlowlyVaryingAtZero.tendstoUniformlyOn_div_mul_rpow {L ψ : ℝ → ℝ}
    {β x₀ Δ lam : ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    (hψ_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < ψ x)
    (hβ : 0 < β) (hx₀ : 0 < x₀)
    (hmono : MonotoneOn (fun x ↦ x ^ β * ψ x) (Ioc 0 x₀))
    (hΔ_lt : Δ < 1 / β) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hratio : Tendsto (fun x ↦ (L (lam * x) / L x - 1) * Real.log (ψ x))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    TendstoUniformlyOn (fun x δ ↦ L (x * ψ x ^ δ) / L x) (fun _ ↦ 1)
      (𝓝[>] (0 : ℝ)) (Icc 0 Δ) := by
  by_cases hΔ0 : Δ ≤ 0
  · rcases lt_or_eq_of_le hΔ0 with hlt | rfl
    · rw [Icc_eq_empty (not_le.mpr hlt)]; exact tendstoUniformlyOn_empty
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hL.eventually_pos] with x hLx δ hδ
      have hδ0 : δ = 0 := le_antisymm hδ.2 hδ.1
      subst hδ0
      simpa [Real.rpow_zero, mul_one, div_self hLx.ne'] using hε
  push Not at hΔ0
  set θ : ℝ := 1 - Δ * β
  have hθ : 0 < θ := by
    have hmul : Δ * β < 1 := (lt_div_iff₀ hβ).mp hΔ_lt |> fun h ↦ by linarith
    linarith
  set μ : ℝ := max lam lam⁻¹
  have hμ_gt : 1 < μ := by
    rcases lt_or_gt_of_ne hlam_ne with hlt | hgt
    · exact lt_max_of_lt_right ((one_lt_inv₀ hlam_pos).mpr hlt)
    · exact lt_max_of_lt_left hgt
  have hlogμ_pos : 0 < Real.log μ := Real.log_pos hμ_gt
  obtain ⟨x₁, hx₁_pos, hx₁_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Filter.inter_mem (Ioc_mem_nhdsGT hx₀) (Filter.inter_mem hψ_pos hL.eventually_pos))
  have hx₁_le : x₁ ≤ x₀ := (hx₁_sub ⟨hx₁_pos, le_rfl⟩).1.2
  have hψx₁_pos : 0 < ψ x₁ := (hx₁_sub ⟨hx₁_pos, le_rfl⟩).2.1
  set C₁ : ℝ := x₁ ^ β * ψ x₁
  have hC₁_pos : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos hx₁_pos β) hψx₁_pos
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set ρ : ℝ := min (1 / 2) (ε / 4)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_bound : 2 * ρ < ε := by
    have : ρ ≤ ε / 4 := min_le_right _ _
    linarith
  set c_rat : ℝ := θ * Real.log μ * ρ / (4 * Δ)
  have hc_rat_pos : 0 < c_rat := by positivity
  set c_uct : ℝ := min (1 / 2) (ρ / 4)
  have hc_uct_pos : 0 < c_uct := lt_min (by norm_num) (by positivity)
  have huct := Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div hL_meas (a := Real.exp (-Δ)) (b := max μ (Real.exp Δ))
      (Real.exp_pos _)) c_uct hc_uct_pos
  have hlam_lim : ∀ᶠ u in 𝓝[>] (0 : ℝ), |L (lam * u) / L u - 1| ≤ 1 / 2 := by
    have h := (Metric.tendsto_nhds.mp (hL.tendsto_div hlam_pos)) (1 / 2) (by norm_num)
    exact h.mono fun u hu ↦ by rw [Real.dist_eq] at hu; exact hu.le
  have hrat_lim : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      |(L (lam * u) / L u - 1) * Real.log (ψ u)| ≤ c_rat := by
    have h := (Metric.tendsto_nhds.mp hratio) c_rat hc_rat_pos
    exact h.mono fun u hu ↦ by simpa [Real.dist_eq] using hu.le
  obtain ⟨x_star, hx_star_pos, hx_star_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Filter.inter_mem (Ioc_mem_nhdsGT hx₁_pos)
      (Filter.inter_mem hlam_lim (Filter.inter_mem hrat_lim huct)))
  have hx_star_le : x_star ≤ x₁ := (hx_star_sub ⟨hx_star_pos, le_rfl⟩).1.2
  have hpow_zero : Tendsto (fun x : ℝ ↦ C₁ ^ Δ * x ^ θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto
    rw [Real.zero_rpow hθ.ne'] at hc
    simpa only [mul_zero] using (hc.mono_left nhdsWithin_le_nhds).const_mul (C₁ ^ Δ)
  have hcap : ∀ᶠ x in 𝓝[>] (0 : ℝ), C₁ ^ Δ * x ^ θ ≤ x_star :=
    (hpow_zero.eventually (Iio_mem_nhds hx_star_pos)).mono fun _ h ↦ h.le
  filter_upwards [Ioc_mem_nhdsGT hx_star_pos, hcap] with x hx hcap_x δ hδ
  have hx_pos : 0 < x := hx.1
  have hx_le_star : x ≤ x_star := hx.2
  have hx_le_x₁ : x ≤ x₁ := hx_le_star.trans hx_star_le
  have hx_le_x₀ : x ≤ x₀ := hx_le_x₁.trans hx₁_le
  have hψx_pos : 0 < ψ x := (hx₁_sub ⟨hx_pos, hx_le_x₁⟩).2.1
  have hLx_pos : 0 < L x := (hx₁_sub ⟨hx_pos, hx_le_x₁⟩).2.2
  have huct_rem : ∀ r ∈ Icc (1 : ℝ) μ, ∀ u ∈ Ioc (0 : ℝ) x_star,
      |Real.log (L (r * u) / L u)| ≤ ρ / 2 := by
    intro r hr u hu
    have hr' : r ∈ Icc (Real.exp (-Δ)) (max μ (Real.exp Δ)) := by
      refine ⟨?_, hr.2.trans (le_max_left _ _)⟩
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans hr.1
    have hdu := (hx_star_sub hu).2.2.2 r hr'
    rw [Real.dist_eq, abs_sub_comm] at hdu
    have hle1 : |L (r * u) / L u - 1| ≤ 1 / 2 := hdu.le.trans (min_le_left _ _)
    have hle2 : |L (r * u) / L u - 1| ≤ ρ / 4 := hdu.le.trans (min_le_right _ _)
    exact (abs_log_le_two_mul_abs_sub_one hle1).trans (by linarith)
  rw [Real.dist_eq, abs_sub_comm]
  by_cases hlow : ψ x < Real.exp (-1)
  · -- Case 1: `ψ x < exp (-1)` (downward perturbation `s ≤ x`)
    have hlogψ_neg : Real.log (ψ x) < -1 := by
      rw [← Real.log_exp (-1)]; exact Real.log_lt_log hψx_pos hlow
    have habs_logψ_pos : 0 < |Real.log (ψ x)| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hψ_lt_one : ψ x < 1 := hlow.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    set s : ℝ := x * ψ x ^ δ
    have hs_pos : 0 < s := mul_pos hx_pos (Real.rpow_pos_of_pos hψx_pos δ)
    have hs_le_x : s ≤ x :=
      mul_le_of_le_one_right hx_pos.le (Real.rpow_le_one hψx_pos.le hψ_lt_one.le hδ.1)
    set η : ℝ := Real.log μ * ρ / (2 * Δ * |Real.log (ψ x)|)
    have hη_nn : 0 ≤ η := by positivity
    have hstep_Icc : ∀ u ∈ Icc s x, |Real.log (L (lam * u) / L u)| ≤ η := by
      intro u hu
      have hu_pos : 0 < u := hs_pos.trans_le hu.1
      have hu_star : u ∈ Ioc (0 : ℝ) x_star := ⟨hu_pos, hu.2.trans hx_le_star⟩
      have hu_x₁ : u ∈ Ioc (0 : ℝ) x₁ := ⟨hu_pos, hu.2.trans hx_le_x₁⟩
      have hψu_pos : 0 < ψ u := (hx₁_sub hu_x₁).2.1
      have hmu := hmono ⟨hu_pos, hu.2.trans hx_le_x₀⟩ ⟨hx_pos, hx_le_x₀⟩ hu.2
      have hdiv_le : x / u ≤ ψ x ^ (-δ) := by
        have h1 : x / u ≤ x / s := div_le_div_of_nonneg_left hx_pos.le hs_pos hu.1
        have h2 : x / s = ψ x ^ (-δ) := by
          dsimp only [s]; rw [Real.rpow_neg hψx_pos.le]; field_simp [hx_pos.ne']
        rwa [h2] at h1
      have hψu_le : ψ u ≤ ψ x ^ θ := by
        have h1 : ψ u ≤ (x / u) ^ β * ψ x := by
          rw [Real.div_rpow hx_pos.le hu_pos.le]
          have hposu : 0 < u ^ β := Real.rpow_pos_of_pos hu_pos β
          rw [div_mul_eq_mul_div, le_div_iff₀ hposu]
          linarith
        have h2 : (x / u) ^ β ≤ (ψ x ^ (-δ)) ^ β :=
          Real.rpow_le_rpow (div_nonneg hx_pos.le hu_pos.le) hdiv_le hβ.le
        have h3 : (ψ x ^ (-δ)) ^ β = ψ x ^ (-δ * β) := by
          rw [← Real.rpow_mul hψx_pos.le]
        have h4 : ψ x ^ (-δ * β) ≤ ψ x ^ (-Δ * β) :=
          Real.rpow_le_rpow_of_exponent_ge hψx_pos hψ_lt_one.le (by nlinarith [hδ.2])
        have h5 : ψ x ^ (-Δ * β) * ψ x = ψ x ^ θ := by
          conv_lhs => arg 2; rw [← Real.rpow_one (ψ x)]
          rw [← Real.rpow_add hψx_pos]; congr 1; dsimp only [θ]; ring
        calc ψ u ≤ (x / u) ^ β * ψ x := h1
          _ ≤ ψ x ^ (-Δ * β) * ψ x :=
              mul_le_mul_of_nonneg_right (h2.trans (h3.symm ▸ h4)) hψx_pos.le
          _ = ψ x ^ θ := h5
      have hlogψu_le : Real.log (ψ u) ≤ θ * Real.log (ψ x) := by
        have := Real.log_le_log hψu_pos hψu_le
        rwa [Real.log_rpow hψx_pos] at this
      have habs_logψu : θ * |Real.log (ψ x)| ≤ |Real.log (ψ u)| := by
        have hneg_u : Real.log (ψ u) < 0 := by nlinarith
        rw [abs_of_neg hneg_u, abs_of_neg (by linarith)]; linarith
      have habs_logψu_pos : 0 < |Real.log (ψ u)| :=
        (mul_pos hθ habs_logψ_pos).trans_le habs_logψu
      have hlam_u : |L (lam * u) / L u - 1| ≤ 1 / 2 := (hx_star_sub hu_star).2.1
      have hrat_u : |(L (lam * u) / L u - 1) * Real.log (ψ u)| ≤ c_rat :=
        (hx_star_sub hu_star).2.2.1
      rw [abs_mul] at hrat_u
      have hratio_div : |L (lam * u) / L u - 1| ≤ c_rat / |Real.log (ψ u)| :=
        (le_div_iff₀ habs_logψu_pos).mpr hrat_u
      calc |Real.log (L (lam * u) / L u)|
          ≤ 2 * |L (lam * u) / L u - 1| := abs_log_le_two_mul_abs_sub_one hlam_u
        _ ≤ 2 * (c_rat / |Real.log (ψ u)|) := by linarith
        _ ≤ 2 * (c_rat / (θ * |Real.log (ψ x)|)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hc_rat_pos.le (mul_pos hθ habs_logψ_pos) habs_logψu)
              zero_le_two
        _ = η := by
            dsimp only [c_rat, η]
            field_simp [hθ.ne', hΔ0.ne', habs_logψ_pos.ne']
            ring
    have htele := abs_log_div_le_of_telescope hs_pos hs_le_x hlam_pos hlam_ne hη_nn
      (fun u hu ↦ (hx₁_sub ⟨hs_pos.trans_le hu.1, hu.2.trans hx_le_x₁⟩).2.2)
      hstep_Icc
      (fun r hr u hu ↦ huct_rem r hr u ⟨hs_pos.trans_le hu.1, hu.2.trans hx_le_star⟩)
    have hlog_xs : Real.log (x / s) = δ * |Real.log (ψ x)| := by
      have hxs : x / s = ψ x ^ (-δ) := by
        dsimp only [s]; rw [Real.rpow_neg hψx_pos.le]; field_simp [hx_pos.ne']
      rw [hxs, Real.log_rpow hψx_pos, abs_of_neg (by linarith)]; ring
    have hlog_sx_le : |Real.log (L s / L x)| ≤ ρ := by
      have hLs_pos : 0 < L s := (hx₁_sub ⟨hs_pos, hs_le_x.trans hx_le_x₁⟩).2.2
      rw [← abs_neg, ← Real.log_inv, inv_div]
      refine htele.trans ?_
      rw [hlog_xs]
      have hfirst : δ * |Real.log (ψ x)| / Real.log μ * η ≤ ρ / 2 := by
        have hEq : δ * |Real.log (ψ x)| / Real.log μ * η = (δ / Δ) * (ρ / 2) := by
          dsimp only [η]; field_simp [hlogμ_pos.ne', hΔ0.ne', habs_logψ_pos.ne']
        rw [hEq]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hΔ0).mpr hδ.2)
      linarith
    have hLs_pos : 0 < L s := (hx₁_sub ⟨hs_pos, hs_le_x.trans hx_le_x₁⟩).2.2
    have hexp_eq : Real.exp (Real.log (L s / L x)) = L s / L x :=
      Real.exp_log (div_pos hLs_pos hLx_pos)
    have hfin := abs_exp_sub_one_le_two_mul_abs (hlog_sx_le.trans hρ_le_half)
    rw [hexp_eq] at hfin
    exact lt_of_le_of_lt (hfin.trans (by linarith)) hρ_bound
  · push Not at hlow
    by_cases hhigh : Real.exp 1 < ψ x
    · -- Case 2: `exp 1 < ψ x` (upward perturbation `x ≤ s ≤ x_star`)
      have hlogψ_gt : 1 < Real.log (ψ x) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hhigh
      have habs_logψ_pos : 0 < |Real.log (ψ x)| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hψ_gt_one : 1 < ψ x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hhigh
      set s : ℝ := x * ψ x ^ δ
      have hx_le_s : x ≤ s :=
        le_mul_of_one_le_right hx_pos.le (Real.one_le_rpow hψ_gt_one.le hδ.1)
      have hs_le_star : s ≤ x_star := by
        have hmx : x ^ β * ψ x ≤ C₁ :=
          hmono ⟨hx_pos, hx_le_x₀⟩ ⟨hx₁_pos, hx₁_le⟩ hx_le_x₁
        have hψ_le : ψ x ≤ C₁ * x ^ (-β) := by
          rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hx_pos β)).mpr (by linarith)
        have hψδ_le : ψ x ^ δ ≤ ψ x ^ Δ :=
          Real.rpow_le_rpow_of_exponent_le hψ_gt_one.le hδ.2
        have hψΔ_le : ψ x ^ Δ ≤ C₁ ^ Δ * x ^ (-Δ * β) := by
          calc ψ x ^ Δ ≤ (C₁ * x ^ (-β)) ^ Δ :=
                Real.rpow_le_rpow hψx_pos.le hψ_le hΔ0.le
            _ = C₁ ^ Δ * (x ^ (-β)) ^ Δ :=
                Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hx_pos.le _)
            _ = C₁ ^ Δ * x ^ (-Δ * β) := by
                rw [← Real.rpow_mul hx_pos.le]; congr 2; ring
        have hs_le_pow : s ≤ C₁ ^ Δ * x ^ θ := by
          calc s = x * ψ x ^ δ := rfl
            _ ≤ x * (C₁ ^ Δ * x ^ (-Δ * β)) :=
                mul_le_mul_of_nonneg_left (hψδ_le.trans hψΔ_le) hx_pos.le
            _ = C₁ ^ Δ * (x * x ^ (-Δ * β)) := by ring
            _ = C₁ ^ Δ * x ^ θ := by
                congr 1
                conv_lhs => arg 1; rw [← Real.rpow_one x]
                rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [θ]; ring
        exact hs_le_pow.trans hcap_x
      set η : ℝ := Real.log μ * ρ / (2 * Δ * |Real.log (ψ x)|)
      have hη_nn : 0 ≤ η := by positivity
      have hstep_Icc : ∀ u ∈ Icc x s, |Real.log (L (lam * u) / L u)| ≤ η := by
        intro u hu
        have hu_pos : 0 < u := hx_pos.trans_le hu.1
        have hu_star : u ∈ Ioc (0 : ℝ) x_star := ⟨hu_pos, hu.2.trans hs_le_star⟩
        have hu_x₁ : u ∈ Ioc (0 : ℝ) x₁ := ⟨hu_pos, hu_star.2.trans hx_star_le⟩
        have hψu_pos : 0 < ψ u := (hx₁_sub hu_x₁).2.1
        have hmu := hmono ⟨hx_pos, hx_le_x₀⟩ ⟨hu_pos, hu_x₁.2.trans hx₁_le⟩ hu.1
        have hdiv_ge : ψ x ^ (-δ) ≤ x / u := by
          have h1 : x / s ≤ x / u := div_le_div_of_nonneg_left hx_pos.le hu_pos hu.2
          have h2 : x / s = ψ x ^ (-δ) := by
            dsimp only [s]; rw [Real.rpow_neg hψx_pos.le]; field_simp [hx_pos.ne']
          rwa [← h2]
        have hψu_ge : ψ x ^ θ ≤ ψ u := by
          have h1 : (x / u) ^ β * ψ x ≤ ψ u := by
            rw [Real.div_rpow hx_pos.le hu_pos.le]
            have hposu : 0 < u ^ β := Real.rpow_pos_of_pos hu_pos β
            rw [div_mul_eq_mul_div, div_le_iff₀ hposu]
            linarith
          have h2 : (ψ x ^ (-δ)) ^ β ≤ (x / u) ^ β :=
            Real.rpow_le_rpow (Real.rpow_nonneg hψx_pos.le _) hdiv_ge hβ.le
          have h3 : (ψ x ^ (-δ)) ^ β = ψ x ^ (-δ * β) := by
            rw [← Real.rpow_mul hψx_pos.le]
          have h4 : ψ x ^ (-Δ * β) ≤ ψ x ^ (-δ * β) :=
            Real.rpow_le_rpow_of_exponent_le hψ_gt_one.le (by nlinarith [hδ.2])
          have h5 : ψ x ^ (-Δ * β) * ψ x = ψ x ^ θ := by
            conv_lhs => arg 2; rw [← Real.rpow_one (ψ x)]
            rw [← Real.rpow_add hψx_pos]; congr 1; dsimp only [θ]; ring
          calc ψ x ^ θ = ψ x ^ (-Δ * β) * ψ x := h5.symm
            _ ≤ (x / u) ^ β * ψ x :=
                mul_le_mul_of_nonneg_right (h4.trans (h3.symm ▸ h2)) hψx_pos.le
            _ ≤ ψ u := h1
        have hlogψu_ge : θ * Real.log (ψ x) ≤ Real.log (ψ u) := by
          have := Real.log_le_log (Real.rpow_pos_of_pos hψx_pos θ) hψu_ge
          rwa [Real.log_rpow hψx_pos] at this
        have habs_logψu : θ * |Real.log (ψ x)| ≤ |Real.log (ψ u)| := by
          have hpos_u : 0 < Real.log (ψ u) := by nlinarith
          rw [abs_of_pos hpos_u, abs_of_pos (by linarith)]; exact hlogψu_ge
        have habs_logψu_pos : 0 < |Real.log (ψ u)| :=
          (mul_pos hθ habs_logψ_pos).trans_le habs_logψu
        have hlam_u : |L (lam * u) / L u - 1| ≤ 1 / 2 := (hx_star_sub hu_star).2.1
        have hrat_u : |(L (lam * u) / L u - 1) * Real.log (ψ u)| ≤ c_rat :=
          (hx_star_sub hu_star).2.2.1
        rw [abs_mul] at hrat_u
        have hratio_div : |L (lam * u) / L u - 1| ≤ c_rat / |Real.log (ψ u)| :=
          (le_div_iff₀ habs_logψu_pos).mpr hrat_u
        calc |Real.log (L (lam * u) / L u)|
            ≤ 2 * |L (lam * u) / L u - 1| := abs_log_le_two_mul_abs_sub_one hlam_u
          _ ≤ 2 * (c_rat / |Real.log (ψ u)|) := by linarith
          _ ≤ 2 * (c_rat / (θ * |Real.log (ψ x)|)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hc_rat_pos.le (mul_pos hθ habs_logψ_pos) habs_logψu)
                zero_le_two
          _ = η := by
              dsimp only [c_rat, η]
              field_simp [hθ.ne', hΔ0.ne', habs_logψ_pos.ne']
              ring
      have htele := abs_log_div_le_of_telescope hx_pos hx_le_s hlam_pos hlam_ne hη_nn
        (fun u hu ↦
          (hx₁_sub ⟨hx_pos.trans_le hu.1, (hu.2.trans hs_le_star).trans hx_star_le⟩).2.2)
        hstep_Icc
        (fun r hr u hu ↦ huct_rem r hr u ⟨hx_pos.trans_le hu.1, hu.2.trans hs_le_star⟩)
      have hlog_sx : Real.log (s / x) = δ * |Real.log (ψ x)| := by
        have hsx : s / x = ψ x ^ δ := mul_div_cancel_left₀ _ hx_pos.ne'
        rw [hsx, Real.log_rpow hψx_pos, abs_of_pos (by linarith)]
      have hlog_sx_le : |Real.log (L s / L x)| ≤ ρ := by
        refine htele.trans ?_
        rw [hlog_sx]
        have hfirst : δ * |Real.log (ψ x)| / Real.log μ * η ≤ ρ / 2 := by
          have hEq : δ * |Real.log (ψ x)| / Real.log μ * η = (δ / Δ) * (ρ / 2) := by
            dsimp only [η]; field_simp [hlogμ_pos.ne', hΔ0.ne', habs_logψ_pos.ne']
          rw [hEq]
          exact mul_le_of_le_one_left (by positivity) ((div_le_one hΔ0).mpr hδ.2)
        linarith
      have hLs_pos : 0 < L s :=
        (hx₁_sub ⟨hx_pos.trans_le hx_le_s, hs_le_star.trans hx_star_le⟩).2.2
      have hexp_eq : Real.exp (Real.log (L s / L x)) = L s / L x :=
        Real.exp_log (div_pos hLs_pos hLx_pos)
      have hfin := abs_exp_sub_one_le_two_mul_abs (hlog_sx_le.trans hρ_le_half)
      rw [hexp_eq] at hfin
      exact lt_of_le_of_lt (hfin.trans (by linarith)) hρ_bound
    · -- Case 3: `ψ x ∈ [exp (-1), exp 1]` (direct UCT)
      push Not at hhigh
      have hmem : ψ x ^ δ ∈ Icc (Real.exp (-Δ)) (max μ (Real.exp Δ)) := by
        constructor
        · calc Real.exp (-Δ) = Real.exp (-1) ^ Δ := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (-1) ^ δ :=
                Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _)
                  (Real.exp_le_one_iff.mpr (by norm_num)) hδ.2
            _ ≤ ψ x ^ δ := Real.rpow_le_rpow (Real.exp_pos _).le hlow hδ.1
        · refine le_trans ?_ (le_max_right μ (Real.exp Δ))
          calc ψ x ^ δ ≤ Real.exp 1 ^ δ := Real.rpow_le_rpow hψx_pos.le hhigh hδ.1
            _ ≤ Real.exp 1 ^ Δ :=
                Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) hδ.2
            _ = Real.exp Δ := by rw [← Real.exp_mul]; congr 1; ring
      have hdu := (hx_star_sub ⟨hx_pos, hx_le_star⟩).2.2.2 (ψ x ^ δ) hmem
      rw [Real.dist_eq, abs_sub_comm, mul_comm (ψ x ^ δ) x] at hdu
      exact hdu.trans_le ((min_le_right _ _).trans (by linarith))

/-- Specialization of Bingham–Goldie–Teugels Theorem 2.3.1 at $\delta = 1$ (when $\beta < 1$):
$L(x\,\psi(x)) \sim L(x)$ as $x \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_comp_mul {L ψ : ℝ → ℝ} {β x₀ lam : ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    (hψ_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < ψ x)
    (hβ : 0 < β) (hβ1 : β < 1) (hx₀ : 0 < x₀)
    (hmono : MonotoneOn (fun x ↦ x ^ β * ψ x) (Ioc 0 x₀))
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hratio : Tendsto (fun x ↦ (L (lam * x) / L x - 1) * Real.log (ψ x))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (fun x ↦ L (x * ψ x)) ~[𝓝[>] (0 : ℝ)] L := by
  have hunif := hL.tendstoUniformlyOn_div_mul_rpow hL_meas hψ_pos hβ hx₀ hmono
    (Δ := 1) ((lt_div_iff₀ hβ).mpr (by linarith)) hlam_pos hlam_ne hratio
  have h1 := hunif.tendsto_at (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  exact Asymptotics.isEquivalent_of_tendsto_one (by simpa [Pi.div_def] using h1)

/-- Power-scaled form of Bingham–Goldie–Teugels Theorem 2.3.1: substituting $x = t^{1/\alpha}$
and $\psi(x) = G(x^\alpha)$ yields uniform convergence
$L(t^{1/\alpha} G(t)^\delta) / L(t^{1/\alpha}) \to 1$ on $\delta \in [0, \Delta]$ for every
$\Delta < \alpha / \gamma$ whenever $t \mapsto t^{\gamma / \alpha} G(t^\alpha)$ is nondecreasing
on $(0, t_0]$. -/
theorem IsSlowlyVaryingAtZero.tendstoUniformlyOn_div_rpow_mul_rpow {L G : ℝ → ℝ}
    {α γ t₀ Δ lam : ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    (hG_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t)
    (hα : 0 < α) (hγ : 0 < γ) (ht₀ : 0 < t₀)
    (hmono : MonotoneOn (fun t ↦ t ^ (γ / α) * G (t ^ α)) (Ioc 0 t₀))
    (hΔ_lt : Δ < α / γ) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hratio : Tendsto (fun t ↦ (L (lam * t ^ (1 / α)) / L (t ^ (1 / α)) - 1) * Real.log (G t))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    TendstoUniformlyOn (fun t δ ↦ L (t ^ (1 / α) * G t ^ δ) / L (t ^ (1 / α))) (fun _ ↦ 1)
      (𝓝[>] (0 : ℝ)) (Icc 0 Δ) := by
  have hpow_α : Tendsto (fun x : ℝ ↦ x ^ α) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono
      fun x (hx : 0 < x) ↦ Real.rpow_pos_of_pos hx α⟩
    have hc := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hpow_inv :
      Tendsto (fun t : ℝ ↦ t ^ (1 / α)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono
      fun t (ht : 0 < t) ↦ Real.rpow_pos_of_pos ht _⟩
    have hc := (Real.continuousAt_rpow_const 0 (1 / α) (Or.inr (div_pos one_pos hα).le)).tendsto
    rw [Real.zero_rpow (div_pos one_pos hα).ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hratio_x : Tendsto (fun x ↦ (L (lam * x) / L x - 1) * Real.log (G (x ^ α)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (hratio.comp hpow_α).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hx.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  have hunif_x := hL.tendstoUniformlyOn_div_mul_rpow (ψ := fun x ↦ G (x ^ α)) hL_meas
    (hpow_α.eventually hG_pos) (div_pos hγ hα) ht₀ hmono
    (by simpa [one_div_div] using hΔ_lt) hlam_pos hlam_ne hratio_x
  rw [Metric.tendstoUniformlyOn_iff] at hunif_x ⊢
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hpow_inv.eventually (hunif_x ε hε)] with
    t (ht : 0 < t) ht_unif δ hδ
  have hstep := ht_unif δ hδ
  rwa [← Real.rpow_mul ht.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hstep

/-- Specialization of the power-scaled Bingham–Goldie–Teugels Theorem 2.3.1 at $\delta = 1$
(when $\gamma < \alpha$): $L(t^{1/\alpha} G(t)) \sim L(t^{1/\alpha})$ as $t \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_comp_rpow_mul {L G : ℝ → ℝ} {α γ t₀ lam : ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    (hG_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t)
    (hα : 0 < α) (hγ : 0 < γ) (hγα : γ < α) (ht₀ : 0 < t₀)
    (hmono : MonotoneOn (fun t ↦ t ^ (γ / α) * G (t ^ α)) (Ioc 0 t₀))
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hratio : Tendsto (fun t ↦ (L (lam * t ^ (1 / α)) / L (t ^ (1 / α)) - 1) * Real.log (G t))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (fun t ↦ L (t ^ (1 / α) * G t)) ~[𝓝[>] (0 : ℝ)] (fun t ↦ L (t ^ (1 / α))) := by
  have hunif := hL.tendstoUniformlyOn_div_rpow_mul_rpow hL_meas hG_pos hα hγ ht₀ hmono
    (Δ := 1) ((one_lt_div hγ).mpr hγα) hlam_pos hlam_ne hratio
  have h1 := hunif.tendsto_at (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  exact Asymptotics.isEquivalent_of_tendsto_one (by simpa [Pi.div_def] using h1)

/-! ### 3. Non-Vacuity Witness and Sharpness Counterexamples -/

private lemma abs_log_one_add_sub_le {u d : ℝ} (hu : 1 < u) (hd : 2 * |d| ≤ 1 + u) :
    |Real.log (1 + (u - d)) - Real.log (1 + u)| ≤ 2 * |d| / (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have h1ud : 0 < 1 + (u - d) := by linarith [le_abs_self d]
  have hfrac : (1 + (u - d)) / (1 + u) - 1 = -d / (1 + u) := by
    rw [div_sub_one h1u.ne']; ring
  have hrat : |(1 + (u - d)) / (1 + u) - 1| ≤ 1 / 2 := by
    rw [hfrac, abs_div, abs_neg, abs_of_pos h1u, div_le_iff₀ h1u]; linarith
  rw [← Real.log_div h1ud.ne' h1u.ne']
  refine (abs_log_le_two_mul_abs_sub_one hrat).trans ?_
  rw [hfrac, abs_div, abs_neg, abs_of_pos h1u, mul_div_assoc]

private lemma isSlowlyVaryingAtZero_one_add_log_one_add_log_inv :
    IsSlowlyVaryingAtZero (fun x : ℝ ↦ 1 + Real.log (1 + max 0 (Real.log x⁻¹))) := by
  rw [isSlowlyVaryingAtZero_iff]
  refine ⟨Eventually.of_forall fun x ↦ by
    have hge : 1 ≤ 1 + max 0 (Real.log x⁻¹) :=
      by linarith [le_max_left (0 : ℝ) (Real.log x⁻¹)]
    linarith [Real.log_nonneg hge], fun c hc ↦ ?_⟩
  have hlog_top : Tendsto (fun x : ℝ ↦ Real.log x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hll_top : Tendsto (fun x : ℝ ↦ 1 + Real.log (1 + Real.log x⁻¹))
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ 1 hlog_top))
  have hdiff_zero : Tendsto (fun x : ℝ ↦
      (1 + Real.log (1 + max 0 (Real.log (c * x)⁻¹))) /
        (1 + Real.log (1 + max 0 (Real.log x⁻¹))) - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := 2 * |Real.log c|)).div_atTop hll_top)
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually (eventually_gt_atTop (max 1 (2 * |Real.log c| + 1)))] with
      x (hx : 0 < x) hbig
    have hlogx_gt : 1 < Real.log x⁻¹ := (le_max_left _ _).trans_lt hbig
    have hlogx_c : 2 * |Real.log c| + 1 < Real.log x⁻¹ := (le_max_right _ _).trans_lt hbig
    have hcx_log : Real.log (c * x)⁻¹ = Real.log x⁻¹ - Real.log c := by
      rw [mul_inv_rev, Real.log_mul (inv_ne_zero hx.ne') (inv_ne_zero hc.ne'), Real.log_inv c]; ring
    have hcx_nn : 0 ≤ Real.log (c * x)⁻¹ := by
      rw [hcx_log]; linarith [le_abs_self (Real.log c)]
    have hden_pos : 0 < 1 + Real.log (1 + Real.log x⁻¹) := by
      linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log x⁻¹ by linarith)]
    have hlog_diff := abs_log_one_add_sub_le (d := Real.log c) hlogx_gt (by linarith)
    rw [Real.norm_eq_abs, max_eq_right (zero_lt_one.trans hlogx_gt).le, max_eq_right hcx_nn,
      div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos, hcx_log,
      show 1 + Real.log (1 + (Real.log x⁻¹ - Real.log c)) -
          (1 + Real.log (1 + Real.log x⁻¹)) =
        Real.log (1 + (Real.log x⁻¹ - Real.log c)) - Real.log (1 + Real.log x⁻¹) by ring]
    exact div_le_div_of_nonneg_right
      (hlog_diff.trans (div_le_self (by positivity) (by linarith))) hden_pos.le
  simpa using hdiff_zero.add_const (1 : ℝ)

private lemma measurable_one_add_log_one_add_log_inv :
    Measurable (fun x : ℝ ↦ 1 + Real.log (1 + max 0 (Real.log x⁻¹))) := by
  fun_prop

/-- **Non-vacuity witness** for Bingham–Goldie–Teugels Theorem 2.3.1: with the genuinely slowly
varying functions $L(x) = 1 + \log(1 + \max(0, \log(x^{-1})))$ and
$\psi(x) = (1 + \max(0, \log(x^{-1})))^{-1}$, all hypotheses of
`IsSlowlyVaryingAtZero.tendstoUniformlyOn_div_mul_rpow` hold with $\beta = 1/2$, $x_0 = 1$,
$\Delta = 1 < 1/\beta$, and $\lambda = 2$, yielding uniform convergence on $[0, 1]$. -/
theorem bgt_uniform_perturbation_witness :
    let L : ℝ → ℝ := fun x ↦ 1 + Real.log (1 + max 0 (Real.log x⁻¹))
    let ψ : ℝ → ℝ := fun x ↦ (1 + max 0 (Real.log x⁻¹))⁻¹
    IsSlowlyVaryingAtZero L ∧ Measurable L ∧
    (∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < ψ x) ∧
    MonotoneOn (fun x ↦ x ^ (1 / 2 : ℝ) * ψ x) (Ioc 0 1) ∧
    Tendsto (fun x ↦ (L (2 * x) / L x - 1) * Real.log (ψ x)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    TendstoUniformlyOn (fun x δ ↦ L (x * ψ x ^ δ) / L x) (fun _ ↦ 1)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  intro L ψ
  have hL_sv : IsSlowlyVaryingAtZero L := isSlowlyVaryingAtZero_one_add_log_one_add_log_inv
  have hL_meas : Measurable L := measurable_one_add_log_one_add_log_inv
  have hψ_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < ψ x :=
    Eventually.of_forall fun x ↦
      inv_pos.mpr (by linarith [le_max_left (0 : ℝ) (Real.log x⁻¹)])
  have hmono : MonotoneOn (fun x ↦ x ^ (1 / 2 : ℝ) * ψ x) (Ioc 0 1) := by
    intro a ha b hb hab
    have hlog_b_nn : 0 ≤ Real.log b⁻¹ := Real.log_nonneg ((one_le_inv₀ hb.1).mpr hb.2)
    have hlog_a_nn : 0 ≤ Real.log a⁻¹ := Real.log_nonneg ((one_le_inv₀ ha.1).mpr ha.2)
    have hlog_le : Real.log b⁻¹ ≤ Real.log a⁻¹ :=
      Real.log_le_log (inv_pos.mpr hb.1) (inv_anti₀ ha.1 hab)
    have h1b : 0 < 1 + max 0 (Real.log b⁻¹) :=
      by linarith [le_max_left (0 : ℝ) (Real.log b⁻¹)]
    have hψ_le : ψ a ≤ ψ b :=
      inv_anti₀ h1b (by simp only [max_eq_right hlog_a_nn, max_eq_right hlog_b_nn]; linarith)
    have hpow_le : a ^ (1 / 2 : ℝ) ≤ b ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ha.1.le hab (by norm_num)
    exact mul_le_mul hpow_le hψ_le
      (inv_nonneg.mpr (by linarith [le_max_left (0 : ℝ) (Real.log a⁻¹)]))
      (Real.rpow_nonneg hb.1.le _)
  have hratio : Tendsto (fun x ↦ (L (2 * x) / L x - 1) * Real.log (ψ x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlog_top : Tendsto (fun x : ℝ ↦ Real.log x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have hll_top : Tendsto (fun x : ℝ ↦ 1 + Real.log (1 + Real.log x⁻¹))
        (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left _ 1 hlog_top))
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := 2 * |Real.log 2|)).div_atTop hll_top)
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually (eventually_gt_atTop (max 1 (2 * |Real.log 2| + 1)))] with
      x (hx : 0 < x) hbig
    have hlogx_gt : 1 < Real.log x⁻¹ := (le_max_left _ _).trans_lt hbig
    have hlogx_c : 2 * |Real.log 2| + 1 < Real.log x⁻¹ := (le_max_right _ _).trans_lt hbig
    have h2x_log : Real.log (2 * x)⁻¹ = Real.log x⁻¹ - Real.log 2 := by
      rw [mul_inv_rev, Real.log_mul (inv_ne_zero hx.ne') (inv_ne_zero two_ne_zero),
        Real.log_inv (2 : ℝ)]
      ring
    have h2x_nn : 0 ≤ Real.log (2 * x)⁻¹ := by
      rw [h2x_log]; linarith [le_abs_self (Real.log 2)]
    have h1x_pos : 0 < 1 + Real.log x⁻¹ := by linarith
    have hden_pos : 0 < 1 + Real.log (1 + Real.log x⁻¹) := by
      linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log x⁻¹ by linarith)]
    have hlog_diff := abs_log_one_add_sub_le (d := Real.log 2) hlogx_gt (by linarith)
    have hlogψ_abs : |Real.log (ψ x)| ≤ 1 + Real.log x⁻¹ := by
      dsimp only [ψ]
      rw [max_eq_right (zero_lt_one.trans hlogx_gt).le, Real.log_inv (1 + Real.log x⁻¹), abs_neg,
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      linarith [Real.log_le_sub_one_of_pos h1x_pos]
    rw [Real.norm_eq_abs, abs_mul]
    have hL_ratio : |L (2 * x) / L x - 1| ≤
        2 * |Real.log 2| / (1 + Real.log x⁻¹) / (1 + Real.log (1 + Real.log x⁻¹)) := by
      dsimp only [L]
      rw [max_eq_right (zero_lt_one.trans hlogx_gt).le, max_eq_right h2x_nn,
        div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos, h2x_log,
        show 1 + Real.log (1 + (Real.log x⁻¹ - Real.log 2)) -
            (1 + Real.log (1 + Real.log x⁻¹)) =
          Real.log (1 + (Real.log x⁻¹ - Real.log 2)) - Real.log (1 + Real.log x⁻¹) by ring]
      exact div_le_div_of_nonneg_right hlog_diff hden_pos.le
    calc |L (2 * x) / L x - 1| * |Real.log (ψ x)|
        ≤ (2 * |Real.log 2| / (1 + Real.log x⁻¹) / (1 + Real.log (1 + Real.log x⁻¹))) *
            (1 + Real.log x⁻¹) :=
          mul_le_mul hL_ratio hlogψ_abs (abs_nonneg _) (by positivity)
      _ = 2 * |Real.log 2| / (1 + Real.log (1 + Real.log x⁻¹)) := by
          rw [div_right_comm, div_mul_cancel₀ _ h1x_pos.ne']
  exact ⟨hL_sv, hL_meas, hψ_pos, hmono, hratio,
    hL_sv.tendstoUniformlyOn_div_mul_rpow hL_meas hψ_pos (by norm_num : (0 : ℝ) < 1 / 2)
      zero_lt_one hmono (by norm_num : (1 : ℝ) < 1 / (1 / 2)) zero_lt_two (by norm_num) hratio⟩

private lemma rpow_three_fourths_pow_four {u : ℝ} (hu : 0 ≤ u) :
    (u ^ (3 / 4 : ℝ)) ^ 4 = u ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

private lemma abs_rpow_three_fourths_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a ^ (3 / 4 : ℝ) - b ^ (3 / 4 : ℝ)| ≤ |a ^ 3 - b ^ 3| / b ^ (9 / 4 : ℝ) := by
  set A := a ^ (3 / 4 : ℝ)
  set B := b ^ (3 / 4 : ℝ)
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hB : 0 < B := Real.rpow_pos_of_pos hb _
  have hS_pos : 0 < A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 := by positivity
  have hS_ge : b ^ (9 / 4 : ℝ) ≤ A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 := by
    have hB3 : B ^ 3 = b ^ (9 / 4 : ℝ) := by
      dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    rw [← hB3]; linarith [pow_pos hA 3, mul_pos (pow_pos hA 2) hB, mul_pos hA (pow_pos hB 2)]
  have hfac : (A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) = a ^ 3 - b ^ 3 := by
    calc (A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3)
        = A ^ 4 - B ^ 4 := by ring
      _ = a ^ 3 - b ^ 3 := by
          rw [rpow_three_fourths_pow_four ha.le, rpow_three_fourths_pow_four hb.le]
  have habs_fac : |A - B| = |a ^ 3 - b ^ 3| / (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) := by
    rw [eq_div_iff hS_pos.ne', ← abs_of_pos hS_pos, ← abs_mul, hfac]
  rw [habs_fac]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hb _) hS_ge

/-- **Sharpness counterexample ($\lambda = 1$ fails)**:
with $L(x) = \exp(-(\max(0, \log(x^{-1})))^{3/4}) \in \mathrm{SV}_0$ and
$G(t) = \exp(-(\max(0, \log(t^{-1})))^{1/2}) \in \mathrm{SV}_0$ ($\alpha = 1$, $\gamma = 1$,
$\Delta = 1/2 < 1$), the monotonicity hypothesis $t \mapsto t G(t)$ holds on $(0, 1]$ and the
ratio hypothesis holds vacuously at $\lambda = 1$, yet $L(t G(t)^{1/2}) / L(t) \to 0 \ne 1$. -/
theorem bgt_uniform_perturbation_counterexample_lambda_eq_one :
    let L : ℝ → ℝ := fun x ↦ Real.exp (-(max 0 (Real.log x⁻¹)) ^ (3 / 4 : ℝ))
    let G : ℝ → ℝ := fun t ↦ Real.exp (-(max 0 (Real.log t⁻¹)) ^ (1 / 2 : ℝ))
    IsSlowlyVaryingAtZero L ∧ Measurable L ∧
    IsSlowlyVaryingAtZero G ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t) ∧
    MonotoneOn (fun t ↦ t ^ (1 / 1 : ℝ) * G (t ^ (1 : ℝ))) (Ioc 0 1) ∧
    Tendsto (fun t ↦ (L (1 * t ^ (1 / 1 : ℝ)) / L (t ^ (1 / 1 : ℝ)) - 1) * Real.log (G t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ¬ TendstoUniformlyOn (fun t δ ↦ L (t ^ (1 / 1 : ℝ) * G t ^ δ) / L (t ^ (1 / 1 : ℝ)))
        (fun _ ↦ 1) (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) (1 / 2)) := by
  intro L G
  have hlog_top : Tendsto (fun x : ℝ ↦ Real.log x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hL_meas : Measurable L := by fun_prop
  have hL_sv : IsSlowlyVaryingAtZero L := by
    rw [isSlowlyVaryingAtZero_iff]
    refine ⟨Eventually.of_forall fun _ ↦ Real.exp_pos _, fun c hc ↦ ?_⟩
    have hexp0 : Tendsto (fun x : ℝ ↦
        (max 0 (Real.log x⁻¹)) ^ (3 / 4 : ℝ) - (max 0 (Real.log (c * x)⁻¹)) ^ (3 / 4 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hdecay : Tendsto (fun x : ℝ ↦
          (4 * |Real.log c| + 4 * |Real.log c| ^ 2 + |Real.log c| ^ 3) *
            (Real.log x⁻¹) ^ (-(1 / 4 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top).const_mul
            (4 * |Real.log c| + 4 * |Real.log c| ^ 2 + |Real.log c| ^ 3)
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [self_mem_nhdsWithin,
        hlog_top.eventually (eventually_gt_atTop (max 1 (2 * |Real.log c| + 1)))] with
        x (hx : 0 < x) hbig
      set u := Real.log x⁻¹
      have hu1 : 1 < u := (le_max_left _ _).trans_lt hbig
      have hu_c : 2 * |Real.log c| + 1 < u := (le_max_right _ _).trans_lt hbig
      have hcx : Real.log (c * x)⁻¹ = u - Real.log c := by
        dsimp only [u]
        rw [mul_inv_rev, Real.log_mul (inv_ne_zero hx.ne') (inv_ne_zero hc.ne'), Real.log_inv c]
        ring
      have hcx_pos : 0 < u - Real.log c := by linarith [le_abs_self (Real.log c)]
      rw [Real.norm_eq_abs, hcx, max_eq_right (zero_lt_one.trans hu1).le,
        max_eq_right hcx_pos.le, abs_sub_comm]
      have hbd := abs_rpow_three_fourths_sub_le hcx_pos (zero_lt_one.trans hu1)
      have hpoly : |(u - Real.log c) ^ 3 - u ^ 3| ≤
          (4 * |Real.log c| + 4 * |Real.log c| ^ 2 + |Real.log c| ^ 3) * u ^ 2 := by
        have h1 : (u - Real.log c) ^ 3 - u ^ 3 =
            -3 * u ^ 2 * Real.log c + 3 * u * Real.log c ^ 2 - Real.log c ^ 3 := by ring
        rw [h1]
        have hu_le_u2 : u ≤ u ^ 2 := by nlinarith
        have h1_le_u2 : 1 ≤ u ^ 2 := by nlinarith
        have hterm : |-3 * u ^ 2 * Real.log c| + |3 * u * Real.log c ^ 2| + |Real.log c ^ 3| =
            3 * u ^ 2 * |Real.log c| + 3 * u * |Real.log c| ^ 2 + |Real.log c| ^ 3 := by
          simp only [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (zero_lt_one.trans hu1)]
        calc |-3 * u ^ 2 * Real.log c + 3 * u * Real.log c ^ 2 - Real.log c ^ 3|
            ≤ |-3 * u ^ 2 * Real.log c + 3 * u * Real.log c ^ 2| + |Real.log c ^ 3| :=
              abs_sub _ _
          _ ≤ |-3 * u ^ 2 * Real.log c| + |3 * u * Real.log c ^ 2| + |Real.log c ^ 3| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = 3 * u ^ 2 * |Real.log c| + 3 * u * |Real.log c| ^ 2 + |Real.log c| ^ 3 := hterm
          _ ≤ (4 * |Real.log c| + 4 * |Real.log c| ^ 2 + |Real.log c| ^ 3) * u ^ 2 := by
              nlinarith [abs_nonneg (Real.log c), sq_nonneg |Real.log c|,
                pow_nonneg (abs_nonneg (Real.log c)) 3]
      refine hbd.trans ?_
      have hdiv_eq : u ^ 2 / u ^ (9 / 4 : ℝ) = u ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_sub (zero_lt_one.trans hu1)]; norm_num
      calc |(u - Real.log c) ^ 3 - u ^ 3| / u ^ (9 / 4 : ℝ)
          ≤ ((4 * |Real.log c| + 4 * |Real.log c| ^ 2 + |Real.log c| ^ 3) * u ^ 2) /
              u ^ (9 / 4 : ℝ) :=
            div_le_div_of_nonneg_right hpoly (Real.rpow_nonneg (zero_lt_one.trans hu1).le _)
        _ = (4 * |Real.log c| + 4 * |Real.log c| ^ 2 + |Real.log c| ^ 3) *
              u ^ (-(1 / 4 : ℝ)) := by rw [mul_div_assoc, hdiv_eq]
    have hlim := (Real.continuous_exp.tendsto 0).comp hexp0
    rw [Real.exp_zero] at hlim
    refine hlim.congr (fun x ↦ ?_)
    dsimp only [Function.comp_apply, L]
    rw [← Real.exp_sub]; ring_nf
  have hG_sv : IsSlowlyVaryingAtZero G := by
    rw [isSlowlyVaryingAtZero_iff]
    refine ⟨Eventually.of_forall fun _ ↦ Real.exp_pos _, fun c hc ↦ ?_⟩
    have hexp0 : Tendsto (fun x : ℝ ↦
        (max 0 (Real.log x⁻¹)) ^ (1 / 2 : ℝ) - (max 0 (Real.log (c * x)⁻¹)) ^ (1 / 2 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hdecay : Tendsto (fun x : ℝ ↦ |Real.log c| * (Real.log x⁻¹) ^ (-(1 / 2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top).const_mul
            |Real.log c|
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [self_mem_nhdsWithin,
        hlog_top.eventually (eventually_gt_atTop (max 1 (2 * |Real.log c| + 1)))] with
        x (hx : 0 < x) hbig
      set u := Real.log x⁻¹
      have hu1 : 1 < u := (le_max_left _ _).trans_lt hbig
      have hu_c : 2 * |Real.log c| + 1 < u := (le_max_right _ _).trans_lt hbig
      have hcx : Real.log (c * x)⁻¹ = u - Real.log c := by
        dsimp only [u]
        rw [mul_inv_rev, Real.log_mul (inv_ne_zero hx.ne') (inv_ne_zero hc.ne'), Real.log_inv c]
        ring
      have hcx_pos : 0 < u - Real.log c := by linarith [le_abs_self (Real.log c)]
      rw [Real.norm_eq_abs, hcx, max_eq_right (zero_lt_one.trans hu1).le, max_eq_right hcx_pos.le]
      set A := u ^ (1 / 2 : ℝ)
      set B := (u - Real.log c) ^ (1 / 2 : ℝ)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans hu1) _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hcx_pos _
      have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
      have hsq : (A - B) * (A + B) = Real.log c := by
        have hA2 : A ^ 2 = u := by
          dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hu1).le]
          norm_num
        have hB2 : B ^ 2 = u - Real.log c := by
          dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hcx_pos.le]; norm_num
        nlinarith
      have heq_div : |A - B| = |Real.log c| / (A + B) := by
        rw [eq_div_iff hAB_pos.ne', ← abs_of_pos hAB_pos, ← abs_mul, hsq]
      rw [heq_div, Real.rpow_neg (zero_lt_one.trans hu1).le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hA_pos (by linarith)
    have hlim := (Real.continuous_exp.tendsto 0).comp hexp0
    rw [Real.exp_zero] at hlim
    refine hlim.congr (fun x ↦ ?_)
    dsimp only [Function.comp_apply, G]
    rw [← Real.exp_sub]; ring_nf
  have hmono : MonotoneOn (fun t ↦ t ^ (1 / 1 : ℝ) * G (t ^ (1 : ℝ))) (Ioc 0 1) := by
    intro a ha b hb hab
    simp only [div_one, Real.rpow_one]
    have hlog_b_nn : 0 ≤ Real.log b⁻¹ := Real.log_nonneg ((one_le_inv₀ hb.1).mpr hb.2)
    have hlog_a_nn : 0 ≤ Real.log a⁻¹ := Real.log_nonneg ((one_le_inv₀ ha.1).mpr ha.2)
    have hlog_le : Real.log b⁻¹ ≤ Real.log a⁻¹ :=
      Real.log_le_log (inv_pos.mpr hb.1) (inv_anti₀ ha.1 hab)
    have hG_le : G a ≤ G b := by
      dsimp only [G]
      rw [max_eq_right hlog_a_nn, max_eq_right hlog_b_nn]
      exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow hlog_b_nn hlog_le (by norm_num)))
    exact mul_le_mul hab hG_le (Real.exp_pos _).le hb.1.le
  have hratio : Tendsto (fun t ↦ (L (1 * t ^ (1 / 1 : ℝ)) / L (t ^ (1 / 1 : ℝ)) - 1) *
      Real.log (G t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr fun t ↦ ?_
    simp [L]
  refine ⟨hL_sv, hL_meas, hG_sv,
    Eventually.of_forall fun _ ↦ Real.exp_pos _, hmono, hratio, ?_⟩
  intro hunif
  have hhalf := hunif.tendsto_at (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by norm_num)
  have hzero : Tendsto
      (fun t : ℝ ↦ L (t ^ (1 / 1 : ℝ) * G t ^ (1 / 2 : ℝ)) / L (t ^ (1 / 1 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv_top : Tendsto (fun t : ℝ ↦ (3 / 64 : ℝ) * (Real.log t⁻¹) ^ (1 / 4 : ℝ))
        (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top)
    have hexp_zero : Tendsto
        (fun t : ℝ ↦ Real.exp (-((3 / 64 : ℝ) * (Real.log t⁻¹) ^ (1 / 4 : ℝ))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv_top
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le) ?_ hexp_zero
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
      hlog_top.eventually (eventually_gt_atTop (1 : ℝ))] with t ht hbig
    set u := Real.log t⁻¹
    have hu1 : 1 < u := hbig
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hGt_pow : G t ^ (1 / 2 : ℝ) = Real.exp (-(1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by
      dsimp only [G]; rw [max_eq_right hu_pos.le, ← Real.exp_mul]; congr 1; ring
    have harg_log :
        Real.log (t * G t ^ (1 / 2 : ℝ))⁻¹ = u + (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
      rw [hGt_pow, mul_inv_rev,
        Real.log_mul (inv_ne_zero (Real.exp_pos _).ne') (inv_ne_zero ht.1.ne'),
        Real.log_inv (Real.exp _), Real.log_exp]
      dsimp only [u]; ring
    set v := u + (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)
    have hv_pos : 0 < v := by positivity
    have hv_le : v ≤ 2 * u := by
      have hsq : u ^ (1 / 2 : ℝ) ≤ u := by
        have h := Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      dsimp only [v]; linarith
    have hdiff_ge :
        (3 / 64 : ℝ) * u ^ (1 / 4 : ℝ) ≤ v ^ (3 / 4 : ℝ) - u ^ (3 / 4 : ℝ) := by
      set A := v ^ (3 / 4 : ℝ)
      set B := u ^ (3 / 4 : ℝ)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hv_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hu_pos _
      have hS_pos : 0 < A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 := by positivity
      have h2_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 4 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have hA_le : A ≤ 2 * B := by
        calc A ≤ (2 * u) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hv_pos.le hv_le (by norm_num)
          _ = 2 ^ (3 / 4 : ℝ) * B := Real.mul_rpow (by norm_num) hu_pos.le
          _ ≤ 2 * B := mul_le_mul_of_nonneg_right h2_le hB_pos.le
      have hS_le : A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 ≤ 32 * u ^ (9 / 4 : ℝ) := by
        have hB3 : B ^ 3 = u ^ (9 / 4 : ℝ) := by
          dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
        have hA2 : A ^ 2 ≤ 4 * B ^ 2 := by nlinarith
        have hA3 : A ^ 3 ≤ 8 * B ^ 3 := by nlinarith
        have hA2B : A ^ 2 * B ≤ 4 * B ^ 3 := by nlinarith
        have hAB2 : A * B ^ 2 ≤ 2 * B ^ 3 := by nlinarith [sq_nonneg B]
        linarith
      have hnum_ge : (3 / 2 : ℝ) * u ^ (5 / 2 : ℝ) ≤ v ^ 3 - u ^ 3 := by
        have hpow : u ^ 2 * u ^ (1 / 2 : ℝ) = u ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; norm_num
        have hvu : v ^ 3 - u ^ 3 =
            3 * u ^ 2 * ((1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) +
              3 * u * ((1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) ^ 2 +
              ((1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) ^ 3 := by dsimp only [v]; ring
        rw [hvu, ← hpow]
        have ht2 : 0 ≤ 3 * u * ((1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) ^ 2 := by positivity
        have ht3 : 0 ≤ ((1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) ^ 3 := by positivity
        linarith
      have hfac : (A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) = v ^ 3 - u ^ 3 := by
        calc (A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3)
            = A ^ 4 - B ^ 4 := by ring
          _ = v ^ 3 - u ^ 3 := by
              rw [rpow_three_fourths_pow_four hv_pos.le, rpow_three_fourths_pow_four hu_pos.le]
      have hdiv_ge : (3 / 64 : ℝ) * u ^ (1 / 4 : ℝ) =
          (3 / 2 : ℝ) * u ^ (5 / 2 : ℝ) / (32 * u ^ (9 / 4 : ℝ)) := by
        have h1 : u ^ (5 / 2 : ℝ) / u ^ (9 / 4 : ℝ) = u ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_sub hu_pos]; norm_num
        rw [← h1]; ring
      rw [hdiv_ge]
      calc (3 / 2 : ℝ) * u ^ (5 / 2 : ℝ) / (32 * u ^ (9 / 4 : ℝ))
          ≤ (v ^ 3 - u ^ 3) / (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) :=
            div_le_div₀ (by linarith [Real.rpow_pos_of_pos hu_pos (5 / 2)]) hnum_ge hS_pos hS_le
        _ = A - B := by rw [← hfac, mul_div_cancel_right₀ _ hS_pos.ne']
    simp only [div_one, Real.rpow_one, L]
    rw [harg_log, max_eq_right hv_pos.le, max_eq_right hu_pos.le, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith [tendsto_nhds_unique hhalf hzero]

/-- **Sharpness counterexample ($\Delta < \alpha / \gamma$ cannot be weakened to
$\Delta < 1 / \gamma$ when $\alpha \in (0, 1)$)**:
taking $\alpha = 1/2$, $\gamma = 1$, $\Delta = 3/4 \in (\alpha/\gamma, 1/\gamma) = (1/2, 1)$,
$L(x) = 1 + \log(1 + \max(0, \log(x^{-1}))) \in \mathrm{SV}_0$, and $G(t) = t^{-4}$, the function
$t \mapsto t^{\gamma / \alpha} G(t^\alpha) \equiv 1$ is nondecreasing on $(0, 1]$ and
$(L(\lambda t^{1/\alpha}) / L(t^{1/\alpha}) - 1) \log(G(t)) \to 0$ for **every** $\lambda > 0$,
yet at $\delta = 3/4 \in [0, \Delta]$ the ratio $L(t^{1/\alpha} G(t)^{3/4}) / L(t^{1/\alpha})$
tends to $0 \ne 1$. -/
theorem bgt_uniform_perturbation_counterexample_delta_ge_div :
    let L : ℝ → ℝ := fun x ↦ 1 + Real.log (1 + max 0 (Real.log x⁻¹))
    let G : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ)
    IsSlowlyVaryingAtZero L ∧ Measurable L ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t) ∧
    MonotoneOn (fun t ↦ t ^ ((1 : ℝ) / (1 / 2)) * G (t ^ (1 / 2 : ℝ))) (Ioc 0 1) ∧
    (∀ lam > (0 : ℝ), Tendsto (fun t ↦
      (L (lam * t ^ (1 / (1 / 2 : ℝ))) / L (t ^ (1 / (1 / 2 : ℝ))) - 1) * Real.log (G t))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ((3 / 4 : ℝ) < 1 / (1 : ℝ)) ∧
    ¬ TendstoUniformlyOn
        (fun t δ ↦ L (t ^ (1 / (1 / 2 : ℝ)) * G t ^ δ) / L (t ^ (1 / (1 / 2 : ℝ))))
        (fun _ ↦ 1) (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) (3 / 4)) := by
  intro L G
  have hL_sv : IsSlowlyVaryingAtZero L := isSlowlyVaryingAtZero_one_add_log_one_add_log_inv
  have hL_meas : Measurable L := measurable_one_add_log_one_add_log_inv
  have hG_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ Real.rpow_pos_of_pos ht _
  have hmono :
      MonotoneOn (fun t ↦ t ^ ((1 : ℝ) / (1 / 2)) * G (t ^ (1 / 2 : ℝ))) (Ioc 0 1) := by
    have hconst : ∀ t ∈ Ioc (0 : ℝ) 1,
        t ^ ((1 : ℝ) / (1 / 2)) * G (t ^ (1 / 2 : ℝ)) = 1 := fun t ht ↦ by
      dsimp only [G]
      rw [← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
      norm_num
    intro a ha b hb _
    dsimp only
    rw [hconst a ha, hconst b hb]
  have hlog_top : Tendsto (fun t : ℝ ↦ Real.log t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hratio : ∀ lam > (0 : ℝ), Tendsto (fun t ↦
      (L (lam * t ^ (1 / (1 / 2 : ℝ))) / L (t ^ (1 / (1 / 2 : ℝ))) - 1) * Real.log (G t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro lam hlam
    have hll_top : Tendsto (fun t : ℝ ↦ 1 + Real.log (1 + 2 * Real.log t⁻¹))
        (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop two_pos hlog_top)))
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := 4 * |Real.log lam|)).div_atTop hll_top)
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually (eventually_gt_atTop (max 1 (|Real.log lam| + 1)))] with
      t (ht : 0 < t) hbig
    set u := Real.log t⁻¹
    have hu1 : 1 < u := (le_max_left _ _).trans_lt hbig
    have hu_lam : |Real.log lam| + 1 < u := (le_max_right _ _).trans_lt hbig
    have hpow2 : t ^ (1 / (1 / 2 : ℝ)) = t ^ 2 := by norm_num
    have hlogt2 : Real.log (t ^ 2)⁻¹ = 2 * u := by
      dsimp only [u]; rw [← inv_pow, Real.log_pow]; norm_num
    have hloglt2 : Real.log (lam * t ^ 2)⁻¹ = 2 * u - Real.log lam := by
      rw [mul_inv_rev, Real.log_mul (inv_ne_zero (pow_pos ht 2).ne') (inv_ne_zero hlam.ne'),
        hlogt2, Real.log_inv lam]
      ring
    have h2u_nn : 0 ≤ 2 * u := by linarith
    have h2u_sub_nn : 0 ≤ 2 * u - Real.log lam := by linarith [le_abs_self (Real.log lam)]
    have h12u_pos : 0 < 1 + 2 * u := by linarith
    have hden_pos : 0 < 1 + Real.log (1 + 2 * u) := by
      linarith [Real.log_nonneg (show 1 ≤ 1 + 2 * u by linarith)]
    have hlog_diff := abs_log_one_add_sub_le (show 1 < 2 * u by linarith) (by linarith)
    have hlogG : |Real.log (G t)| = 4 * u := by
      dsimp only [G, u]
      rw [Real.log_rpow ht, Real.log_inv t, show (-4 : ℝ) * Real.log t = 4 * -Real.log t by ring,
        abs_of_pos (by linarith [Real.log_inv t])]
    rw [Real.norm_eq_abs, abs_mul, hpow2, hlogG]
    have hL_ratio : |L (lam * t ^ 2) / L (t ^ 2) - 1| ≤
        2 * |Real.log lam| / (1 + 2 * u) / (1 + Real.log (1 + 2 * u)) := by
      dsimp only [L]
      rw [hloglt2, hlogt2, max_eq_right h2u_sub_nn, max_eq_right h2u_nn,
        div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos,
        show 1 + Real.log (1 + (2 * u - Real.log lam)) - (1 + Real.log (1 + 2 * u)) =
          Real.log (1 + (2 * u - Real.log lam)) - Real.log (1 + 2 * u) by ring]
      exact div_le_div_of_nonneg_right hlog_diff hden_pos.le
    calc |L (lam * t ^ 2) / L (t ^ 2) - 1| * (4 * u)
        ≤ (2 * |Real.log lam| / (1 + 2 * u) / (1 + Real.log (1 + 2 * u))) * (4 * u) :=
          mul_le_mul_of_nonneg_right hL_ratio (by linarith)
      _ ≤ (2 * |Real.log lam| / (1 + 2 * u) / (1 + Real.log (1 + 2 * u))) * (2 * (1 + 2 * u)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * |Real.log lam| / (1 + Real.log (1 + 2 * u)) := by
          field_simp [h12u_pos.ne', hden_pos.ne']; ring
  refine ⟨hL_sv, hL_meas, hG_pos, hmono, hratio, by norm_num, ?_⟩
  intro hunif
  have h34 := hunif.tendsto_at (show (3 / 4 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) by norm_num)
  have hzero : Tendsto (fun t : ℝ ↦
      L (t ^ (1 / (1 / 2 : ℝ)) * G t ^ (3 / 4 : ℝ)) / L (t ^ (1 / (1 / 2 : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hll_top : Tendsto (fun t : ℝ ↦ 1 + Real.log (1 + 2 * Real.log t⁻¹))
        (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop two_pos hlog_top)))
    refine (tendsto_inv_atTop_zero.comp hll_top).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    dsimp only [Function.comp_apply, L, G]
    have hprod : t ^ (1 / (1 / 2 : ℝ)) * (t ^ (-4 : ℝ)) ^ (3 / 4 : ℝ) = t⁻¹ := by
      rw [← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1,
        show (1 / (1 / 2 : ℝ) + -4 * (3 / 4 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hlog_inv_inv : Real.log (t⁻¹)⁻¹ ≤ 0 := by
      rw [inv_inv]; exact Real.log_nonpos ht.1.le ht.2
    have hpow2 : t ^ (1 / (1 / 2 : ℝ)) = t ^ 2 := by norm_num
    have hlogt2 : Real.log (t ^ 2)⁻¹ = 2 * Real.log t⁻¹ := by
      rw [← inv_pow, Real.log_pow]; norm_num
    have h2_nn : 0 ≤ 2 * Real.log t⁻¹ :=
      mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ ht.1).mpr ht.2))
    rw [hprod, max_eq_left hlog_inv_inv, add_zero, Real.log_one, add_zero, hpow2, hlogt2,
      max_eq_right h2_nn, one_div]
  linarith [tendsto_nhds_unique h34 hzero]

end Asymptotics
