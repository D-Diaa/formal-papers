module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Pringsheim–Tonelli Rigidity for Nonnegative Borel-Summable Series

This module establishes the real-line Pringsheim theorem along `[0, ∞)` and its Tonelli
consequence for classical Borel summation:

1. **`Asymptotics.hasSum_ofScalars_nonneg_of_analyticOnNhd`**: if a power series
   $\sum_{n=0}^{\infty} c_n \xi^n$ with nonnegative real coefficients ($c_n \ge 0$) converges on a
   neighborhood of $0$ to a function $B$ admitting real-analytic continuation across $[0, \infty)$
   (`AnalyticOnNhd ℝ B (Set.Ici 0)`), then its radius of convergence is $\infty$ and
   $\sum_{n=0}^{\infty} c_n x^n = B(x)$ for every $x \ge 0$ (in particular, $B(x) \ge 0$ on
   $[0, \infty)$).
2. **`Asymptotics.summable_and_tsum_eq_of_hasBorelSum_nonneg`**: every nonnegative real series
   $a_n \ge 0$ that is Borel-summable (`Asymptotics.HasBorelSum a B S`) is already convergent with
   $\sum_{n=0}^{\infty} a_n = S$.
3. **`Asymptotics.hasBorelSum_norm_iff_summable_norm`**: in any normed additive commutative group
   $E$, the norm series $\sum_{n=0}^{\infty} \|a_n\|$ is Borel-summable if and only if
   $\sum_{n=0}^{\infty} \|a_n\|$ converges.

## Main declarations

- `Asymptotics.hasSum_ofScalars_nonneg_of_analyticOnNhd`
- `Asymptotics.summable_and_tsum_eq_of_hasBorelSum_nonneg`
- `Asymptotics.hasBorelSum_norm_iff_summable_norm`
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Asymptotics

/-- **Real Pringsheim theorem along `[0, ∞)`**: if a power series $\sum_{n=0}^{\infty} c_n \xi^n$
with nonnegative real coefficients ($c_n \ge 0$) converges on a neighborhood of $0$ to a function
$B$ that is real-analytic on `[0, ∞)`, then the power series has infinite radius of convergence
and sums to $B(x)$ for every $x \ge 0$. -/
theorem hasSum_ofScalars_nonneg_of_analyticOnNhd {c : ℕ → ℝ} {B : ℝ → ℝ}
    (hc : ∀ n, 0 ≤ c n)
    (hloc : ∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ → HasSum (fun n ↦ c n * ξ ^ n) (B ξ))
    (hB : AnalyticOnNhd ℝ B (Ici 0)) :
    ∀ x : ℝ, 0 ≤ x → HasSum (fun n ↦ c n * x ^ n) (B x) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hp_apply : ∀ (n : ℕ) (x : ℝ), p n (fun _ ↦ x) = c n * x ^ n := fun n x ↦ by
    simp [p, FormalMultilinearSeries.ofScalars]
  have hp_norm : ∀ n : ℕ, ‖p n‖ = c n := fun n ↦ by
    have h1 : ‖p n‖ = ‖c n‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ := by
      simp [p, FormalMultilinearSeries.ofScalars, norm_smul]
    rw [h1, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, Real.norm_of_nonneg (hc n)]
  have hp_pos : 0 < p.radius := by
    obtain ⟨ρ, hρ, hρ_sum⟩ := hloc
    obtain ⟨C, hC⟩ := ((hρ_sum (ρ / 2)
      (by rw [abs_of_pos (half_pos hρ)]; exact half_lt_self hρ)).summable.tendsto_atTop_zero
      ).norm.bddAbove_range
    have hr : ENNReal.ofReal (ρ / 2) ≤ p.radius := by
      rw [ENNReal.ofReal_eq_coe_nnreal (half_pos hρ).le]
      refine p.le_radius_of_bound (max C 0) fun n ↦ ?_
      rw [hp_norm n]
      have hterm : c n * (ρ / 2) ^ n ≤ C := by
        have hmem := hC ⟨n, rfl⟩
        simpa [Real.norm_of_nonneg (mul_nonneg (hc n) (pow_nonneg (half_pos hρ).le n))] using hmem
      exact hterm.trans (le_max_left _ _)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hρ)) hr
  have hB_eq : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < p.radius → p.sum x = B x := by
    obtain ⟨ρ, hρ, hρ_sum⟩ := hloc
    let r : ℝ≥0∞ := p.radius
    have hana_p : AnalyticOnNhd ℝ p.sum (Metric.eball 0 r) :=
      (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd
    have heq_nhds : p.sum =ᶠ[𝓝 (0 : ℝ)] B := by
      let δ : ℝ := min ρ (if r = ⊤ then 1 else r.toReal / 2)
      have hδ : 0 < δ := lt_min hρ (by
        split_ifs with htop
        · exact zero_lt_one
        · exact half_pos (ENNReal.toReal_pos hp_pos.ne' htop))
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      have hx_ρ : |x| < ρ := hx.trans_le (min_le_left _ _)
      have hx_r : ENNReal.ofReal |x| < r := by
        by_cases htop : r = ⊤
        · rw [htop]; exact ENNReal.ofReal_lt_top
        · have hle : δ ≤ r.toReal / 2 := (min_le_right _ _).trans_eq (ite_eq_right htop)
          calc ENNReal.ofReal |x| < ENNReal.ofReal r.toReal :=
                (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hp_pos.ne' htop)).mpr
                  (by linarith [ENNReal.toReal_pos hp_pos.ne' htop])
            _ = r := ENNReal.ofReal_toReal htop
      have hps : HasSum (fun n ↦ c n * x ^ n) (p.sum x) := by
        simpa [hp_apply] using p.hasSum (by
          simpa [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] using hx_r)
      exact hps.unique (hρ_sum x hx_ρ)
    intro x hx hxr
    let S : Set ℝ := Ici 0 ∩ Metric.eball 0 r
    have hS_conn : IsPreconnected S := ((convex_Ici 0).inter (convex_eball 0 r)).isPreconnected
    have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, Metric.mem_eball_self hp_pos⟩
    have hxS : x ∈ S := ⟨hx, by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hx]; exact hxr⟩
    exact (hana_p.mono inter_subset_right).eqOn_of_preconnected_of_eventuallyEq
      (hB.mono inter_subset_left) hS_conn h0S heq_nhds hxS
  have hp_top : p.radius = ⊤ := by
    by_contra hne_top
    let R : ℝ := p.radius.toReal
    have hR_pos : 0 < R := ENNReal.toReal_pos hp_pos.ne' hne_top
    have hR_coe : ENNReal.ofReal R = p.radius := ENNReal.ofReal_toReal hne_top
    obtain ⟨q, r_q, hq⟩ := hB R hR_pos.le
    obtain ⟨δ, hδ_pos, hδ_lt_R, hδ_lt_q⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ENNReal.ofReal (2 * δ) < r_q := by
      have hrq_pos : 0 < r_q := hq.r_pos
      let δ₀ : ℝ := min (R / 2) (if r_q = ⊤ then 1 else r_q.toReal / 4)
      refine ⟨δ₀, lt_min (half_pos hR_pos) (by
        split_ifs with htop
        · exact zero_lt_one
        · exact div_pos (ENNReal.toReal_pos hrq_pos.ne' htop) (by norm_num)),
        (min_le_left _ _).trans_lt (half_lt_self hR_pos), ?_⟩
      by_cases htop : r_q = ⊤
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hle : δ₀ ≤ r_q.toReal / 4 := (min_le_right _ _).trans_eq (ite_eq_right htop)
        have hrq_pos' : 0 < r_q.toReal := ENNReal.toReal_pos hrq_pos.ne' htop
        calc ENNReal.ofReal (2 * δ₀) < ENNReal.ofReal r_q.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hrq_pos').mpr (by linarith)
          _ = r_q := ENNReal.ofReal_toReal htop
    let x₀ : ℝ := R - δ / 2
    have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
    have hx₀_lt_R : x₀ < R := by dsimp [x₀]; linarith
    have hx₀_mem_p : x₀ ∈ Metric.eball (0 : ℝ) p.radius := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hx₀_pos.le, ← hR_coe]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hx₀_lt_R
    have hx₀_mem_q : (x₀ - R) ∈ Metric.eball (0 : ℝ) r_q := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
        show x₀ - R = -(δ / 2) by dsimp [x₀]; ring, abs_neg, abs_of_pos (half_pos hδ_pos)]
      exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hδ_lt_q
    have hp_at_x₀ : HasFPowerSeriesAt B (p.changeOrigin x₀) x₀ := by
      have hp_shift := (p.hasFPowerSeriesOnBall hp_pos).changeOrigin hx₀_mem_p
      have hev : p.sum =ᶠ[𝓝 x₀] B := by
        let ε : ℝ := min x₀ (R - x₀)
        have hε : 0 < ε := lt_min hx₀_pos (sub_pos.mpr hx₀_lt_R)
        filter_upwards [Metric.ball_mem_nhds x₀ hε] with y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have hy0 : 0 ≤ y := by linarith [min_le_left x₀ (R - x₀)]
        have hyR : y < R := by linarith [min_le_right x₀ (R - x₀)]
        exact hB_eq y hy0 (by rw [← hR_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hyR)
      simpa using hp_shift.hasFPowerSeriesAt.congr (by simpa using hev)
    have hq_shift :
        HasFPowerSeriesOnBall B (q.changeOrigin (x₀ - R)) x₀ (r_q - (‖x₀ - R‖₊ : ℝ≥0∞)) := by
      simpa [add_sub_cancel] using hq.changeOrigin hx₀_mem_q
    have hseries_eq : p.changeOrigin x₀ = q.changeOrigin (x₀ - R) :=
      hp_at_x₀.eq_formalMultilinearSeries hq_shift.hasFPowerSeriesAt
    have hδ_in : ENNReal.ofReal δ < r_q - (‖x₀ - R‖₊ : ℝ≥0∞) := by
      rw [show (‖x₀ - R‖₊ : ℝ≥0∞) = ENNReal.ofReal |x₀ - R| by
        rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm],
        show x₀ - R = -(δ / 2) by dsimp [x₀]; ring, abs_neg, abs_of_pos (half_pos hδ_pos)]
      refine lt_tsub_iff_right.mpr ?_
      rw [← ENNReal.ofReal_add hδ_pos.le (half_pos hδ_pos).le]
      exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hδ_lt_q
    have hsum_k : Summable fun k : ℕ ↦ (p.changeOrigin x₀ k) (fun _ ↦ δ) := by
      rw [hseries_eq]
      exact (hq_shift.hasSum (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hδ_pos.le]
        exact hδ_in)).summable
    have hterm_eval : ∀ k l : ℕ,
        (p.changeOriginSeries k l fun _ ↦ x₀) (fun _ ↦ δ) =
          ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l * δ ^ k := by
      intro k l
      simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply,
        FormalMultilinearSeries.changeOriginSeriesTerm_apply]
      have hconst : ∀ s : {s : Finset (Fin (k + l)) // s.card = l},
          (p (k + l) (s.1.piecewise (fun _ ↦ x₀) (fun _ ↦ δ))) = c (k + l) * x₀ ^ l * δ ^ k := by
        intro s
        simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
        have hprod : (∏ i : Fin (k + l), s.1.piecewise (fun _ ↦ x₀) (fun _ ↦ δ) i) =
            x₀ ^ l * δ ^ k := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ s.1)]
          have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∈ s.1),
              s.1.piecewise (fun _ ↦ x₀) (fun _ ↦ δ) i) = x₀ ^ l := by
            have hset : Finset.univ.filter (fun i ↦ i ∈ s.1) = s.1 := by ext i; simp
            rw [hset]
            trans (∏ _i ∈ s.1, x₀)
            · refine Finset.prod_congr rfl fun i hi ↦ by simp [Finset.piecewise, hi]
            · simp [s.2]
          have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ s.1),
              s.1.piecewise (fun _ ↦ x₀) (fun _ ↦ δ) i) = δ ^ k := by
            have hset : Finset.univ.filter (fun i ↦ i ∉ s.1) = s.1ᶜ := by ext i; simp
            rw [hset]
            trans (∏ _i ∈ s.1ᶜ, δ)
            · refine Finset.prod_congr rfl fun i hi ↦ by
                have hi' : i ∉ s.1 := Finset.mem_compl.mp hi
                simp [Finset.piecewise, hi']
            · rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin, s.2, Nat.add_sub_cancel]
          rw [h1, h2]
        rw [hprod]; ring
      simp_rw [hconst]
      have hcard : (Finset.univ.filter fun s : Finset (Fin (k + l)) ↦ s.card = l).card =
          (k + l).choose l := by
        have hpow : Finset.powersetCard l (Finset.univ : Finset (Fin (k + l))) =
            Finset.univ.filter (fun s : Finset (Fin (k + l)) ↦ s.card = l) := by
          ext s; simp [Finset.mem_powersetCard]
        rw [← hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, hcard, nsmul_eq_mul]
      ring
    have hchange_hasSum : ∀ k : ℕ,
        HasSum (fun l : ℕ ↦ ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l * δ ^ k)
          ((p.changeOrigin x₀ k) (fun _ ↦ δ)) := by
      intro k
      have hrad : ENNReal.ofReal x₀ < (p.changeOriginSeries k).radius :=
        lt_of_lt_of_le (by
          rw [← hR_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hx₀_lt_R)
          (p.le_changeOriginSeries_radius k)
      have hs := (p.changeOriginSeries k).hasSum (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hx₀_pos.le]
        exact hrad)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ δ)).hasSum hs
        ).congr_fun fun l ↦ (hterm_eval k l).symm
    have hbound : ∀ n : ℕ, c n * (x₀ + δ) ^ n ≤ ∑' k : ℕ, (p.changeOrigin x₀ k) (fun _ ↦ δ) := by
      intro n
      have hterm_nonneg : ∀ k : ℕ, 0 ≤ (p.changeOrigin x₀ k) (fun _ ↦ δ) := fun k ↦
        (hchange_hasSum k).nonneg fun l ↦ by positivity [hc (k + l)]
      have hle_sum : ∑ k ∈ range (n + 1), ((n.choose k : ℝ) * c n * x₀ ^ (n - k) * δ ^ k) ≤
          ∑ k ∈ range (n + 1), (p.changeOrigin x₀ k) (fun _ ↦ δ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsingle := (hchange_hasSum k).summable.le_tsum (n - k)
          (fun l _ ↦ by positivity [hc (k + l)])
        rw [(hchange_hasSum k).tsum_eq, Nat.add_sub_of_le hkn, Nat.choose_symm hkn] at hsingle
        exact hsingle
      have hbinom : c n * (x₀ + δ) ^ n =
          ∑ k ∈ range (n + 1), ((n.choose k : ℝ) * c n * x₀ ^ (n - k) * δ ^ k) := by
        rw [add_comm x₀ δ, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hbinom]
      exact hle_sum.trans (hsum_k.sum_le_tsum (range (n + 1)) fun k _ ↦ hterm_nonneg k)
    have hr_ge : ENNReal.ofReal (x₀ + δ) ≤ p.radius := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      refine p.le_radius_of_bound (∑' k : ℕ, (p.changeOrigin x₀ k) (fun _ ↦ δ)) fun n ↦ ?_
      rw [hp_norm n]
      exact hbound n
    have hr_lt : p.radius < ENNReal.ofReal (x₀ + δ) := by
      rw [← hR_coe]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [x₀]; linarith)
    exact not_le_of_gt hr_lt hr_ge
  intro x hx
  have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by rw [hp_top]; simp
  have hps : HasSum (fun n ↦ c n * x ^ n) (p.sum x) := by simpa [hp_apply] using p.hasSum hmem
  rwa [hB_eq x hx (by rw [hp_top]; exact ENNReal.ofReal_lt_top)] at hps

/-- **Tonelli–Pringsheim rigidity for nonnegative Borel-summable series**: if $a_n \ge 0$ for all
$n$ and $\sum_{n=0}^{\infty} a_n$ has Borel sum $S$ via $B$, then $\sum_{n=0}^{\infty} a_n$
converges in the usual sense with $\sum_{n=0}^{\infty} a_n = S$. -/
theorem summable_and_tsum_eq_of_hasBorelSum_nonneg {a : ℕ → ℝ} {B : ℝ → ℝ} {S : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hB : HasBorelSum a B S) :
    Summable a ∧ (∑' n : ℕ, a n) = S := by
  have hc : ∀ n, 0 ≤ a n / (n ! : ℝ) := fun n ↦ div_nonneg (ha n) (Nat.cast_nonneg _)
  have hloc : ∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ → HasSum (fun n ↦ (a n / (n ! : ℝ)) * ξ ^ n) (B ξ) := by
    obtain ⟨ρ, hρ, hsum⟩ := hB.1
    refine ⟨ρ, hρ, fun ξ hξ ↦ (hsum ξ hξ).congr_fun fun n ↦ ?_⟩
    rw [smul_eq_mul]; ring
  have hB_sum : ∀ ξ : ℝ, 0 ≤ ξ → HasSum (fun n ↦ (a n / (n ! : ℝ)) * ξ ^ n) (B ξ) :=
    hasSum_ofScalars_nonneg_of_analyticOnNhd hc hloc hB.2.1
  have hpart_le : ∀ N : ℕ, (∑ n ∈ range N, a n) ≤ S := by
    intro N
    have hpt_le : ∀ ξ : ℝ, 0 ≤ ξ →
        (∑ n ∈ range N, exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n)) ≤ exp (-ξ) * B ξ := fun ξ hξ ↦ by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_hasSum (range N) (fun n _ ↦ mul_nonneg (hc n) (pow_nonneg hξ n)) (hB_sum ξ hξ))
        (exp_pos _).le
    have hint_part : ∀ R : ℝ, 0 ≤ R →
        (∑ n ∈ range N, ∫ ξ in (0 : ℝ)..R, exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n)) ≤
          ∫ ξ in (0 : ℝ)..R, exp (-ξ) * B ξ := by
      intro R hR
      have hint_term : ∀ n : ℕ, IntervalIntegrable
          (fun ξ : ℝ ↦ exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n)) volume 0 R := fun n ↦
        (by fun_prop : Continuous fun ξ : ℝ ↦
          exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n)).intervalIntegrable 0 R
      have hint_sum : ∀ M : ℕ, IntervalIntegrable
          (fun ξ : ℝ ↦ ∑ n ∈ range M, exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n)) volume 0 R := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          simpa [Finset.sum_range_succ] using ih.add (hint_term m)
      have hsum_int : ∀ M : ℕ,
          (∑ n ∈ range M, ∫ ξ in (0 : ℝ)..R, exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n)) =
            ∫ ξ in (0 : ℝ)..R, ∑ n ∈ range M, exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_add (hint_sum m) (hint_term m)]
          congr 1; ext ξ; rw [Finset.sum_range_succ]
      rw [hsum_int N]
      refine intervalIntegral.integral_mono_on hR (hint_sum N) (hB.2.2.1 R hR) fun ξ hξ ↦
        hpt_le ξ hξ.1
    have hterm_lim : ∀ n : ℕ,
        Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n))
          atTop (𝓝 (a n)) := by
      intro n
      have hint_Ioi : IntegrableOn (fun ξ : ℝ ↦ ξ ^ n * exp (-ξ)) (Ioi 0) volume := by
        have h := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        refine h.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
        simp [Real.rpow_natCast, mul_comm]
      have hgamma : (∫ ξ in Ioi (0 : ℝ), ξ ^ n * exp (-ξ)) = (n ! : ℝ) := by
        rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
        refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
        simp [Real.rpow_natCast, mul_comm]
      have h1 := intervalIntegral_tendsto_integral_Ioi 0
        (hint_Ioi.const_mul (a n / (n ! : ℝ))) tendsto_id
      have hval : (∫ ξ in Ioi (0 : ℝ), (a n / (n ! : ℝ)) * (ξ ^ n * exp (-ξ))) = a n := by
        rw [integral_const_mul, hgamma,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      rw [hval] at h1
      refine h1.congr fun R ↦ intervalIntegral.integral_congr fun ξ _ ↦ ?_
      ring
    have hsum_lim : ∀ M : ℕ,
        Tendsto (fun R : ℝ ↦ ∑ n ∈ range M, ∫ ξ in (0 : ℝ)..R,
            exp (-ξ) * ((a n / (n ! : ℝ)) * ξ ^ n))
          atTop (𝓝 (∑ n ∈ range M, a n)) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm_lim m)
    exact le_of_tendsto_of_tendsto (hsum_lim N) hB.2.2.2
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ hint_part R hR)
  have hsum_a : Summable a := summable_of_sum_range_le ha hpart_le
  exact ⟨hsum_a, (hasBorelSum_of_summable hsum_a).unique_sum hB⟩

/-- **Equivalence of norm-Borel summability and absolute convergence**: for any series
$\sum_{n=0}^{\infty} a_n$ in a normed additive commutative group $E$, the series of norms
$\sum_{n=0}^{\infty} \|a_n\|$ is Borel-summable if and only if $\sum_{n=0}^{\infty} \|a_n\|$
converges. -/
theorem hasBorelSum_norm_iff_summable_norm {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} :
    (∃ B S, HasBorelSum (fun n ↦ ‖a n‖) B S) ↔ Summable (fun n ↦ ‖a n‖) :=
  ⟨fun ⟨_, _, hB⟩ ↦ (summable_and_tsum_eq_of_hasBorelSum_nonneg (fun _ ↦ norm_nonneg _) hB).1,
   fun h ↦ ⟨borelTransform (fun n ↦ ‖a n‖), ∑' n, ‖a n‖, hasBorelSum_of_summable h⟩⟩

end Asymptotics
