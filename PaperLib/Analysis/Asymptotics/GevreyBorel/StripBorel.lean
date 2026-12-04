module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Strip-Holomorphic Borel Calculus and Analytic Differentiation

This module develops the analytic calculus layer for strip-holomorphic Borel representations
(`IsStripBorelRep`, from `BorelSummation`): Cauchy derivative bounds on shrunken Borel strips,
termwise differentiation of Borel series on open disks, Laplace integration by parts on
$(0, \infty)$, the Borel--Laplace identity sum, term-shift closure, the Borel differentiation
operator (`borelDeriv`), arbitrary-order analytic differentiation of `borelLaplaceSumℂ`, and
positive/negative non-vacuity witnesses for `IsStripBorelRep`.

## Main declarations

- `Asymptotics.norm_deriv_le_on_borelStrip`, `Asymptotics.norm_deriv_mul_id_le_on_borelStrip`,
  `Asymptotics.hasSum_deriv_borelSeries_ball`, `Asymptotics.integral_cexp_neg_mul_deriv_of_zero`:
  reusable Cauchy strip derivative bounds, termwise Borel-series differentiation on disks, and
  Laplace integration by parts for strip-holomorphic functions vanishing at $0$.
- `Asymptotics.borelLaplaceSumℂ_id`, `Asymptotics.IsStripBorelRep.shift`,
  `Asymptotics.borelLaplaceSumℂ_deriv`: Borel--Laplace integral of the identity transform,
  term-shift closure of `IsStripBorelRep`, and the Laplace shift identity
  $z (\mathcal{S} B')(z) = (\mathcal{S} B)(z) - c_0$.
- `Asymptotics.borelDeriv`, `Asymptotics.borelDeriv_def`, `Asymptotics.borelDeriv_apply`,
  `Asymptotics.IsStripBorelRep.borelDeriv_of_lt`, `Asymptotics.IsStripBorelRep.borelDeriv`,
  `Asymptotics.deriv_borelLaplaceSumℂ`, `Asymptotics.IsStripBorelRep.iterate_borelDeriv`,
  `Asymptotics.iteratedDeriv_borelLaplaceSumℂ`: Borel differentiation operator, closure of
  strip-holomorphic representations under arbitrary iterated formal differentiation, and
  higher-order analytic differentiation of `borelLaplaceSumℂ`.
- `Asymptotics.isStripBorelRep_eulerSeries`, `Asymptotics.not_isStripBorelRep_factorial_sq`,
  `Asymptotics.exists_not_isStripBorelRep`: positive and negative non-vacuity witnesses for
  `IsStripBorelRep`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators PowerSeries

namespace Asymptotics

/-! ### Cauchy Strip Bounds, Termwise Differentiation, and Laplace Integration by Parts -/

section StripBorelCalculus

/-- **Cauchy derivative bound on a shrunken Borel strip**: if $f$ is holomorphic on
`borelStrip δ` and satisfies $\|f(u)\| \le M e^{\sigma \|u\|}$ ($\sigma \ge 0$), then on every
shrunken strip `borelStrip δ'` ($\delta' < \delta$) its derivative satisfies
$\|f'(w)\| \le \frac{4}{\delta - \delta'} M e^{\sigma (\delta - \delta') / 2} e^{\sigma \|w\|}$. -/
theorem norm_deriv_le_on_borelStrip {f : ℂ → ℂ} {δ δ' M σ : ℝ}
    (hδ' : δ' < δ) (hσ : 0 ≤ σ) (hf : DifferentiableOn ℂ f (borelStrip δ))
    (hbound : ∀ u ∈ borelStrip δ, ‖f u‖ ≤ M * Real.exp (σ * ‖u‖)) :
    ∀ w ∈ borelStrip δ', ‖deriv f w‖ ≤
      ((4 / (δ - δ')) * M * Real.exp (σ * ((δ - δ') / 2))) * Real.exp (σ * ‖w‖) := by
  intro w hw
  set r : ℝ := (δ - δ') / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : Metric.ball w r ⊆ borelStrip δ :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_borelStrip_of_mem hδ' hw)
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg (f w)).trans (hbound w (hsub (Metric.mem_ball_self hr)))) (Real.exp_pos _)
  set Bw : ℝ := M * Real.exp (σ * (‖w‖ + r))
  have hmaps : MapsTo f (Metric.ball w r) (Metric.closedBall (f w) (2 * Bw)) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ ‖w‖ + r := by
      calc ‖z‖ = ‖w + (z - w)‖ := by abel_nf
        _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + r := by linarith
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖f z - f w‖ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
      _ ≤ M * Real.exp (σ * ‖z‖) + M * Real.exp (σ * ‖w‖) :=
          add_le_add (hbound z (hsub (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hz))))
            (hbound w (hsub (Metric.mem_ball_self hr)))
      _ ≤ Bw + Bw := by
          dsimp [Bw]
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzn hσ)) hM0
          · exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hσ)) hM0
      _ = 2 * Bw := by ring
  calc ‖deriv f w‖ ≤ (2 * Bw) / r :=
        Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps hr
    _ = ((4 / (δ - δ')) * M * Real.exp (σ * r)) * Real.exp (σ * ‖w‖) := by
        dsimp [Bw, r]; rw [mul_add, Real.exp_add]; field_simp [hr.ne']; ring

/-- **Cauchy derivative bound for $u \mapsto u g(u)$ on a shrunken Borel strip**: if $g$ is
holomorphic on `borelStrip δ` with exponential bound $\|g(u)\| \le M e^{\sigma \|u\|}$
($M \ge 0$, $\sigma \ge 0$), then for every $\delta' < \delta$ and $\sigma' > \sigma$ there exists
$M' \ge 0$ such that $\|(u g(u))'\| \le M' e^{\sigma' \|w\|}$ on `borelStrip δ'`. -/
theorem norm_deriv_mul_id_le_on_borelStrip {g : ℂ → ℂ} {δ δ' M σ σ' : ℝ}
    (hδ' : δ' < δ) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσσ' : σ < σ')
    (hg : DifferentiableOn ℂ g (borelStrip δ))
    (hbound : ∀ u ∈ borelStrip δ, ‖g u‖ ≤ M * Real.exp (σ * ‖u‖)) :
    ∃ M' ≥ 0, ∀ w ∈ borelStrip δ',
      ‖deriv (fun u ↦ u * g u) w‖ ≤ M' * Real.exp (σ' * ‖w‖) := by
  have hrate : 0 < σ' - σ := sub_pos.mpr hσσ'
  have hσ' : 0 ≤ σ' := hσ.trans hσσ'.le
  let M₀ : ℝ := (σ' - σ)⁻¹ * M
  have hbound_ug : ∀ u ∈ borelStrip δ, ‖u * g u‖ ≤ M₀ * Real.exp (σ' * ‖u‖) := by
    intro u hu
    rw [norm_mul]
    have hu_exp : ‖u‖ ≤ (σ' - σ)⁻¹ * Real.exp ((σ' - σ) * ‖u‖) :=
      (le_inv_mul_iff₀ hrate).mpr (by linarith [Real.add_one_le_exp ((σ' - σ) * ‖u‖)])
    calc ‖u‖ * ‖g u‖
        ≤ ((σ' - σ)⁻¹ * Real.exp ((σ' - σ) * ‖u‖)) * (M * Real.exp (σ * ‖u‖)) :=
          mul_le_mul hu_exp (hbound u hu) (norm_nonneg _) (by positivity)
      _ = M₀ * Real.exp (σ' * ‖u‖) := by
          dsimp [M₀]; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hδsub : 0 < δ - δ' := sub_pos.mpr hδ'
  refine ⟨(4 / (δ - δ')) * M₀ * Real.exp (σ' * ((δ - δ') / 2)), by dsimp [M₀]; positivity, ?_⟩
  exact norm_deriv_le_on_borelStrip hδ' hσ' (differentiableOn_id.mul hg) hbound_ug

/-- **Termwise differentiation of a Borel power series on an open disk**: if
$\sum_{k=0}^\infty \frac{u^k}{k!} a_k = f(u)$ on $B(0, \delta)$ ($\delta > 0$), then
$\sum_{k=0}^\infty \frac{u^k}{k!} a_{k+1} = f'(u)$ for every $u \in B(0, \delta)$. -/
theorem hasSum_deriv_borelSeries_ball {a : ℕ → ℂ} {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ u ∈ Metric.ball (0 : ℂ) δ,
      HasSum (fun k : ℕ ↦ (u ^ k / (k.factorial : ℂ)) * a k) (f u)) :
    ∀ u ∈ Metric.ball (0 : ℂ) δ,
      HasSum (fun k : ℕ ↦ (u ^ k / (k.factorial : ℂ)) * a (k + 1)) (deriv f u) := by
  intro u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  set r : ℝ := (‖u‖ + δ) / 2
  set r₀ : ℝ := (‖u‖ + r) / 2
  have hur : ‖u‖ < r := by dsimp [r]; linarith
  have hur₀ : ‖u‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀r : r₀ < r := by dsimp [r₀]; linarith
  have hr0 : 0 < r := (norm_nonneg u).trans_lt hur
  have hr₀0 : 0 < r₀ := (norm_nonneg u).trans_lt hur₀
  have hrδ : r < δ := by dsimp [r]; linarith
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrδ
  obtain ⟨C, hC0_pos, ha_ball⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (hf (r : ℂ) hr_ball).summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hC0 : 0 ≤ C := hC0_pos.le
  have haC : ∀ k : ℕ, ‖((r : ℂ) ^ k / (k.factorial : ℂ)) * a k‖ ≤ C := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using ha_ball ⟨k, rfl⟩
  let g : ℕ → ℂ → ℂ := fun n z ↦ (z ^ n / (n.factorial : ℂ)) * a n
  let g' : ℕ → ℂ → ℂ := fun n z ↦
    if n = 0 then 0 else (z ^ (n - 1) / ((n - 1).factorial : ℂ)) * a n
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (C / r) * ((n : ℝ) * (r₀ / r) ^ (n - 1))
  have hqr : r₀ / r < 1 := (div_lt_one hr0).mpr hr₀r
  have hnorm_q : ‖r₀ / r‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
    have h2 := summable_geometric_of_lt_one (by positivity) hqr
    simpa [bound, pow_one, add_mul] using ((h1.add h2).mul_left (C / r))
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℂ) r₀ → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (a 0)
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      convert (((hasDerivAt_pow (m + 1) y).div_const ((m + 1).factorial : ℂ)).mul_const
        (a (m + 1))) using 1
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hm1, hmfac]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) r₀ → ‖g' n y‖ ≤ bound n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases n with
    | zero => simp [g', bound]
    | succ m =>
      simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hterm := haC (m + 1)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] at hterm
      have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      calc (‖y‖ ^ m / (m.factorial : ℝ)) * ‖a (m + 1)‖
          = (((m + 1 : ℕ) : ℝ) / r) * (‖y‖ / r) ^ m *
              ((r ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖a (m + 1)‖) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]
            field_simp [hr0.ne', hmfac]
        _ ≤ (((m + 1 : ℕ) : ℝ) / r) * (r₀ / r) ^ m * C := by gcongr
        _ = (C / r) * (((m + 1 : ℕ) : ℝ) * (r₀ / r) ^ m) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r₀).isPreconnected hg hg' (Metric.mem_ball_self hr₀0)
    (hf 0 (Metric.mem_ball_self hδ)).summable (by simpa [dist_zero_right] using hur₀)
  have hev : (fun z ↦ ∑' n : ℕ, g n z) =ᶠ[𝓝 u] f :=
    Eventually.mono (Metric.isOpen_ball.mem_nhds (by simpa [dist_zero_right] using hur.trans hrδ))
      fun z hz ↦ (hf z hz).tsum_eq
  have hderiv : deriv f u = ∑' n : ℕ, g' n u := (hev.hasDerivAt_iff.mp htsum).deriv
  have hs_g' : Summable (fun n : ℕ ↦ g' n u) :=
    .of_norm_bounded hbound_sum fun n ↦ hg' n u (by simpa [dist_zero_right] using hur₀)
  rw [hderiv, hs_g'.tsum_eq_zero_add]
  simp only [g', ↓reduceIte, zero_add, Nat.add_sub_cancel]
  exact ((summable_nat_add_iff 1).mpr hs_g').hasSum

/-- **Laplace integration by parts on $(0, \infty)$ for strip-holomorphic functions vanishing at
$0$**: if $g$ is holomorphic on `borelStrip δ` ($\delta > 0$) with $g(0) = 0$ and exponential
bounds $\|g(\xi)\| \le M_g e^{\sigma \xi}$ and $\|g'(\xi)\| \le M_{g'} e^{\sigma \xi}$ on
$[0, \infty)$, then for every $w \in \mathbb{C}$ with $\sigma < \mathrm{Re}\, w$,
$\int_0^\infty e^{-w \xi} g'(\xi)\,d\xi = w \int_0^\infty e^{-w \xi} g(\xi)\,d\xi$. -/
theorem integral_cexp_neg_mul_deriv_of_zero {g : ℂ → ℂ} {δ M_g M_g' σ : ℝ} {w : ℂ}
    (hδ : 0 < δ) (hg : DifferentiableOn ℂ g (borelStrip δ)) (hg0 : g 0 = 0)
    (hg_exp : ∀ ξ ≥ (0 : ℝ), ‖g (ξ : ℂ)‖ ≤ M_g * Real.exp (σ * ξ))
    (hg'_exp : ∀ ξ ≥ (0 : ℝ), ‖deriv g (ξ : ℂ)‖ ≤ M_g' * Real.exp (σ * ξ))
    (hw : σ < w.re) :
    (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * deriv g (ξ : ℂ)) =
      w * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * g (ξ : ℂ) := by
  have hint_exp : ∀ {F : ℝ → ℂ} {M : ℝ},
      AEStronglyMeasurable F (volume.restrict (Ioi 0)) →
      (∀ ξ > (0 : ℝ), ‖F ξ‖ ≤ M * Real.exp (σ * ξ)) →
      IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * F ξ) (Ioi 0) := by
    intro F M hF_meas hF_exp
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hw)) 0).const_mul M).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hF_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    calc ‖Complex.exp (-w * ξ) * F ξ‖
        = Real.exp (-w.re * ξ) * ‖F ξ‖ := by
          rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal, neg_mul]
      _ ≤ Real.exp (-w.re * ξ) * (M * Real.exp (σ * ξ)) :=
          mul_le_mul_of_nonneg_left (hF_exp ξ hξ) (Real.exp_pos _).le
      _ = M * Real.exp (-(w.re - σ) * ξ) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hg_cont : ContinuousOn (fun ξ : ℝ ↦ g (ξ : ℂ)) (Ioi 0) :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn fun ξ hξ ↦
      ofReal_mem_borelStrip hδ hξ.le
  have hg'_cont : ContinuousOn (fun ξ : ℝ ↦ deriv g (ξ : ℂ)) (Ioi 0) :=
    (hg.deriv (isOpen_borelStrip δ)).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun ξ hξ ↦ ofReal_mem_borelStrip hδ hξ.le
  have huv : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * g (ξ : ℂ)) (Ioi 0) :=
    hint_exp (hg_cont.aestronglyMeasurable measurableSet_Ioi) fun ξ hξ ↦ hg_exp ξ hξ.le
  have huv' : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * deriv g (ξ : ℂ)) (Ioi 0) :=
    hint_exp (hg'_cont.aestronglyMeasurable measurableSet_Ioi) fun ξ hξ ↦ hg'_exp ξ hξ.le
  have hu'v : IntegrableOn (fun ξ : ℝ ↦ (-w * Complex.exp (-w * ξ)) * g (ξ : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun (huv.const_mul (-w)) (fun _ _ ↦ by ring) measurableSet_Ioi
  have hzero : Tendsto (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * g (ξ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hg_at0 : ContinuousAt g ((0 : ℝ) : ℂ) :=
      hg.continuousOn.continuousAt
        ((isOpen_borelStrip δ).mem_nhds (by simpa using zero_mem_borelStrip hδ))
    have hc_g : ContinuousAt (fun ξ : ℝ ↦ g (ξ : ℂ)) (0 : ℝ) :=
      hg_at0.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
    have hc : ContinuousAt (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * g (ξ : ℂ)) 0 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (-w * ξ)).continuousAt.mul hc_g
    have hlim : Tendsto (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * g (ξ : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa [hg0] using hc.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  have hinfty : Tendsto (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * g (ξ : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ξ : ℝ ↦ M_g * Real.exp (-(w.re - σ) * ξ))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun ξ hξ ↦ ?_) ?_
    · rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
      calc Real.exp (-(w.re * ξ)) * ‖g (ξ : ℂ)‖
          ≤ Real.exp (-(w.re * ξ)) * (M_g * Real.exp (σ * ξ)) :=
            mul_le_mul_of_nonneg_left (hg_exp ξ hξ) (Real.exp_pos _).le
        _ = M_g * Real.exp (-(w.re - σ) * ξ) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · have hexp_lim : Tendsto (fun ξ : ℝ ↦ Real.exp (-(w.re - σ) * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr hw)))
      simpa using hexp_lim.const_mul M_g
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun ξ _ ↦ by
      simpa [mul_comm, mul_one] using (((hasDerivAt_id ξ).ofReal_comp.const_mul (-w)).cexp))
    (fun ξ (hξ : 0 < ξ) ↦
      (hg.differentiableAt ((isOpen_borelStrip δ).mem_nhds
        (ofReal_mem_borelStrip hδ hξ.le))).hasDerivAt.comp_ofReal)
    huv' hu'v hzero hinfty
  rw [hibp, sub_self, zero_sub]
  simp only [mul_assoc]
  rw [integral_const_mul]
  ring

/-! ### Identity Sum, Term Shift, and Borel Differentiation -/

/-- Borel--Laplace sum of the identity transform $B(w) = w$ on `laplaceHalfPlane 0`. -/
theorem borelLaplaceSumℂ_id {z : ℂ} (hz : z ∈ laplaceHalfPlane 0) :
    borelLaplaceSumℂ id z = z := by
  have hw0 : (0 : ℝ) < (z⁻¹).re := hz.2
  set σloc : ℝ := (z⁻¹).re / 2
  have hσloc : 0 < σloc := half_pos hw0
  have hibp := integral_cexp_neg_mul_deriv_of_zero (w := z⁻¹) (M_g := σloc⁻¹) (M_g' := 1)
    zero_lt_one differentiableOn_id rfl
    (fun ξ hξ ↦ by
      simpa [Complex.norm_real, Real.norm_of_nonneg hξ] using
        (le_inv_mul_iff₀ hσloc).mpr (by linarith [Real.add_one_le_exp (σloc * ξ)]))
    (fun ξ hξ ↦ by
      rw [deriv_id', norm_one, one_mul]
      exact Real.one_le_exp (mul_nonneg hσloc.le hξ))
    (by dsimp [σloc]; linarith)
  have h1 : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * deriv id (ξ : ℂ)) = z := by
    have hconst := borelLaplaceSumℂ_const 1 hz
    rw [borelLaplaceSumℂ_apply] at hconst
    have heq : (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * deriv id (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * 1 := by
      ext ξ; simp [deriv_id', div_eq_mul_inv, mul_comm]
    rw [heq]
    calc (∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * 1)
        = z * (z⁻¹ * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * 1) := by
          field_simp [hz.1]
      _ = z := by rw [hconst, mul_one]
  rw [borelLaplaceSumℂ_apply]
  have heq : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * id (ξ : ℂ)) =
      fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * (ξ : ℂ) := by
    ext ξ; simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  rw [h1] at hibp
  exact hibp.symm

/-- Term shift for `IsStripBorelRep`: shifting coefficients `c (k + 1)` corresponds to `deriv B`
on any shrunken strip `0 < δ' < δ` with the same exponential rate `σ`. -/
theorem IsStripBorelRep.shift {c : ℕ → ℂ} {B : ℂ → ℂ} {δ δ' M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) (hδ'0 : 0 < δ') (hδ' : δ' < δ) :
    ∃ M' ≥ 0, IsStripBorelRep (fun k ↦ c (k + 1)) (deriv B) δ' M' σ := by
  have hM : 0 ≤ M := h.2.1
  have hδsub : 0 < δ - δ' := sub_pos.mpr hδ'
  refine ⟨(4 / (δ - δ')) * M * Real.exp (σ * ((δ - δ') / 2)), by positivity,
    hδ'0, by positivity, h.2.2.1,
    (h.2.2.2.1.deriv (isOpen_borelStrip δ)).mono (borelStrip_mono hδ'.le),
    fun w hw ↦ hasSum_deriv_borelSeries_ball h.1 h.2.2.2.2.1 w
      (Metric.ball_subset_ball hδ'.le hw),
    norm_deriv_le_on_borelStrip hδ' h.2.2.1 h.2.2.2.1 h.2.2.2.2.2⟩

/-- Laplace shift identity: `z * borelLaplaceSumℂ (deriv B) z = borelLaplaceSumℂ B z - c 0` on
`laplaceHalfPlane σ`. -/
theorem borelLaplaceSumℂ_deriv {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) {z : ℂ} (hz : z ∈ laplaceHalfPlane σ) :
    z * borelLaplaceSumℂ (deriv B) z = borelLaplaceSumℂ B z - c 0 := by
  obtain ⟨M', _, hshift⟩ := h.shift (half_pos h.1) (half_lt_self h.1)
  have hB0 : B 0 = c 0 := by
    have hs := h.2.2.2.2.1 0 (Metric.mem_ball_self h.1)
    have h0 : HasSum (fun k : ℕ ↦ ((0 : ℂ) ^ k / (k.factorial : ℂ)) * c k) (c 0) := by
      convert hasSum_ite_eq (0 : ℕ) (c 0) using 1
      ext k; cases k <;> simp
    exact hs.unique h0
  let g : ℂ → ℂ := fun u ↦ B u - B 0
  have hg_deriv : ∀ u ∈ borelStrip δ, deriv g u = deriv B u := fun u hu ↦ by
    have ha : DifferentiableAt ℂ B u :=
      h.2.2.2.1.differentiableAt ((isOpen_borelStrip δ).mem_nhds hu)
    simp [g, (ha.hasDerivAt.sub_const (B 0)).deriv]
  have hibp := integral_cexp_neg_mul_deriv_of_zero (w := z⁻¹) (half_pos h.1)
    ((h.2.2.2.1.sub_const (B 0)).mono (borelStrip_mono (half_lt_self h.1).le)) (sub_self (B 0))
    (fun ξ hξ ↦ by
      calc ‖g (ξ : ℂ)‖ ≤ ‖B (ξ : ℂ)‖ + ‖B 0‖ := norm_sub_le _ _
        _ ≤ M * Real.exp (σ * ξ) + ‖B 0‖ * Real.exp (σ * ξ) :=
            add_le_add (h.norm_ofReal_le hξ)
              (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg h.2.2.1 hξ)))
        _ = (M + ‖B 0‖) * Real.exp (σ * ξ) := by ring)
    (fun ξ hξ ↦ by
      rw [hg_deriv (ξ : ℂ) (ofReal_mem_borelStrip h.1 hξ)]
      exact hshift.norm_ofReal_le hξ)
    hz.2
  have hL : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * g (ξ : ℂ)) =
      z * (borelLaplaceSumℂ B z - B 0) := by
    have hsub := borelLaplaceSumℂ_sub (B₂ := fun _ ↦ B 0) (M₂ := ‖B 0‖)
      h.aestronglyMeasurable_ofReal (fun _ hξ ↦ h.norm_ofReal_le hξ.le)
      continuous_const.aestronglyMeasurable
      (fun _ hξ ↦ le_mul_of_one_le_right (norm_nonneg (B 0))
        (Real.one_le_exp (mul_nonneg h.2.2.1 hξ.le)))
      hz
    rw [borelLaplaceSumℂ_const (B 0) (laplaceHalfPlane_mono h.2.2.1 hz)] at hsub
    have heq : (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * g (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * (B - (fun _ : ℂ ↦ B 0)) (ξ : ℂ) := by
      ext ξ; simp [g, div_eq_mul_inv, mul_comm]
    rw [heq, ← hsub, borelLaplaceSumℂ_apply]; field_simp [hz.1]
  have hR : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * deriv g (ξ : ℂ)) =
      z * borelLaplaceSumℂ (deriv B) z := by
    rw [borelLaplaceSumℂ_apply]
    have hset : EqOn (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * deriv g (ξ : ℂ))
        (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * deriv B (ξ : ℂ)) (Ioi 0) := by
      intro ξ hξ; dsimp only
      rw [hg_deriv (ξ : ℂ) (ofReal_mem_borelStrip h.1 hξ.le)]
      simp [div_eq_mul_inv, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hset]; field_simp [hz.1]
  rw [hR, hL] at hibp
  calc z * borelLaplaceSumℂ (deriv B) z = z⁻¹ * (z * (borelLaplaceSumℂ B z - B 0)) := hibp
    _ = borelLaplaceSumℂ B z - B 0 := by field_simp [hz.1]
    _ = borelLaplaceSumℂ B z - c 0 := by rw [hB0]

/-- Differential operator $B \mapsto (u \mapsto u B'(u))'$ corresponding to $f(z) \mapsto f'(z)$
under Borel summation. -/
noncomputable def borelDeriv (B : ℂ → ℂ) (w : ℂ) : ℂ :=
  deriv (fun u ↦ u * deriv B u) w

/-- Definitional unfolding of `borelDeriv`. -/
lemma borelDeriv_def : borelDeriv = fun B w ↦ deriv (fun u ↦ u * deriv B u) w := rfl

/-- Evaluation formula for `borelDeriv B w`. -/
@[simp, grind =]
lemma borelDeriv_apply (B : ℂ → ℂ) (w : ℂ) :
    borelDeriv B w = deriv (fun u ↦ u * deriv B u) w := rfl

/-- Closure of `IsStripBorelRep` under formal differentiation on any shrunken strip `δ' < δ` and
larger exponential rate `σ' > σ`. -/
theorem IsStripBorelRep.borelDeriv_of_lt {c : ℕ → ℂ} {B : ℂ → ℂ} {δ δ' M σ σ' : ℝ}
    (h : IsStripBorelRep c B δ M σ) (hδ'0 : 0 < δ') (hδ' : δ' < δ) (hσσ' : σ < σ') :
    ∃ M' ≥ 0, IsStripBorelRep (fun k ↦ ((k + 1 : ℂ) * c (k + 1))) (borelDeriv B) δ' M' σ' := by
  set δ₁ : ℝ := (δ' + δ) / 2
  have hδ₁0 : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ'δ₁ : δ' < δ₁ := by dsimp [δ₁]; linarith
  have hδ₁δ : δ₁ < δ := by dsimp [δ₁]; linarith
  obtain ⟨M₁, hM₁0, hshift⟩ := h.shift hδ₁0 hδ₁δ
  obtain ⟨M', hM'0, hbound⟩ := norm_deriv_mul_id_le_on_borelStrip hδ'δ₁ hM₁0 h.2.2.1
    hσσ' hshift.2.2.2.1 hshift.2.2.2.2.2
  have hdiff : DifferentiableOn ℂ (borelDeriv B) (borelStrip δ') := by
    have hd : DifferentiableOn ℂ (fun u ↦ u * deriv B u) (borelStrip δ₁) :=
      differentiableOn_id.mul hshift.2.2.2.1
    rw [show borelDeriv B = deriv (fun u ↦ u * deriv B u) from funext (borelDeriv_apply B)]
    exact (hd.deriv (isOpen_borelStrip δ₁)).mono (borelStrip_mono hδ'δ₁.le)
  let a' : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (k : ℂ) * c k
  have ha' : ∀ u ∈ Metric.ball (0 : ℂ) δ₁,
      HasSum (fun k : ℕ ↦ (u ^ k / (k.factorial : ℂ)) * a' k) (u * deriv B u) := by
    intro u hu
    have hs' : HasSum (fun k : ℕ ↦ ((u ^ (k + 1) / ((k + 1).factorial : ℂ)) * a' (k + 1)))
        (u * deriv B u) := by
      refine ((hshift.2.2.2.2.1 u hu).mul_left u).congr_fun fun k ↦ ?_
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      simp only [a', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [hk1, hkfac]
    exact (hasSum_nat_add_iff' 1).mp (by simpa [a'] using hs')
  refine ⟨M', hM'0, hδ'0, hM'0, h.2.2.1.trans hσσ'.le, hdiff, fun w hw ↦ ?_,
    fun w hw ↦ by simpa [borelDeriv_apply] using hbound w hw⟩
  rw [borelDeriv_apply]
  exact (hasSum_deriv_borelSeries_ball hδ₁0 ha' w
    (Metric.ball_subset_ball hδ'δ₁.le hw)).congr_fun fun _ ↦ by simp [a']

/-- Closure of `IsStripBorelRep` under formal differentiation with canonical rate bump `σ + 1`. -/
theorem IsStripBorelRep.borelDeriv {c : ℕ → ℂ} {B : ℂ → ℂ} {δ δ' M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) (hδ'0 : 0 < δ') (hδ' : δ' < δ) :
    ∃ M' ≥ 0, IsStripBorelRep (fun k ↦ ((k + 1 : ℂ) * c (k + 1)))
      (Asymptotics.borelDeriv B) δ' M' (σ + 1) :=
  h.borelDeriv_of_lt hδ'0 hδ' (lt_add_one σ)

/-- **Analytic differentiation theorem**: for any strip-holomorphic Borel representation `B` of
exponential type `σ`, `deriv (borelLaplaceSumℂ B) z = borelLaplaceSumℂ (borelDeriv B) z` at every
point `z ∈ laplaceHalfPlane σ`. -/
theorem deriv_borelLaplaceSumℂ {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) {z : ℂ} (hz : z ∈ laplaceHalfPlane σ) :
    deriv (borelLaplaceSumℂ B) z = borelLaplaceSumℂ (borelDeriv B) z := by
  set w : ℂ := z⁻¹
  have hw : σ < w.re := hz.2
  set σ' : ℝ := (σ + w.re) / 2
  have hσσ' : σ < σ' := by dsimp [σ']; linarith
  have hσ'w : σ' < w.re := by dsimp [σ']; linarith
  set σ₁ : ℝ := (σ' + w.re) / 2
  have hσσ₁ : σ < σ₁ := by dsimp [σ₁, σ']; linarith
  have hσ₁w : σ₁ < w.re := by dsimp [σ₁]; linarith
  set δ' : ℝ := δ / 2
  have hδ'0 : 0 < δ' := half_pos h.1
  have hδ'δ : δ' < δ := half_lt_self h.1
  obtain ⟨M₁, _, hshift⟩ := h.shift hδ'0 hδ'δ
  obtain ⟨M₂, _, hbd⟩ := h.borelDeriv_of_lt hδ'0 hδ'δ hσσ'
  have hi_B : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * B (ξ : ℂ)) (Ioi 0) :=
    (integrableOn_cexp_neg_div_mul_of_exp_bound h.aestronglyMeasurable_ofReal
      (fun _ hξ ↦ h.norm_ofReal_le hξ.le) hz).congr_fun
      (fun ξ _ ↦ by simp [w, div_eq_mul_inv, mul_comm]) measurableSet_Ioi
  let L : ℂ → ℂ := fun v ↦ ∫ ξ in Ioi (0 : ℝ), Complex.exp (-v * ξ) * B (ξ : ℂ)
  let L' : ℂ := -∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) * B (ξ : ℂ))
  have hL_deriv : HasDerivAt L L' w := by
    set ρ : ℝ := w.re - σ₁
    have hρ : 0 < ρ := sub_pos.mpr hσ₁w
    set ε : ℝ := (σ₁ - σ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let bound : ℝ → ℝ := fun ξ ↦ (M * ε⁻¹) * Real.exp (-ε * ξ)
    have hbound_int : IntegrableOn bound (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0).const_mul (M * ε⁻¹)
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun v (ξ : ℝ) ↦ Complex.exp (-v * ξ) * B (ξ : ℂ))
      (F' := fun v (ξ : ℝ) ↦ Complex.exp (-v * ξ) * (-(ξ : ℂ) * B (ξ : ℂ)))
      (Metric.ball_mem_nhds w hρ)
      (Filter.Eventually.of_forall fun _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul h.aestronglyMeasurable_ofReal)
      hi_B
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul h.aestronglyMeasurable_ofReal))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) v
        (hv : v ∈ Metric.ball w ρ) ↦ by
        have hv_re : σ₁ < v.re := by
          have := (Complex.abs_re_le_norm (v - w)).trans_lt (by simpa [dist_eq_norm] using hv)
          rw [Complex.sub_re, abs_lt] at this; dsimp [ρ] at this; linarith
        have hM0 : 0 ≤ M := h.2.1
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, neg_mul, Complex.neg_re,
          Complex.re_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg hξ.le]
        calc Real.exp (-(v.re * ξ)) * (ξ * ‖B (ξ : ℂ)‖)
            ≤ Real.exp (-(σ₁ * ξ)) * ((ε⁻¹ * Real.exp (ε * ξ)) * (M * Real.exp (σ * ξ))) := by
              gcongr
              · exact (le_inv_mul_iff₀ hε).mpr (by linarith [Real.add_one_le_exp (ε * ξ)])
              · exact h.norm_ofReal_le hξ.le
          _ = bound ξ := by
              dsimp [bound]
              calc Real.exp (-(σ₁ * ξ)) * (ε⁻¹ * Real.exp (ε * ξ) * (M * Real.exp (σ * ξ)))
                  = M * ε⁻¹ * (Real.exp (-(σ₁ * ξ)) * (Real.exp (ε * ξ) * Real.exp (σ * ξ))) := by
                    ring
                _ = M * ε⁻¹ * Real.exp (-ε * ξ) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [ε]; ring)
      hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ _ v _ ↦ by
        have hd := (((hasDerivAt_id v).mul_const (-(ξ : ℂ))).cexp.mul_const (B (ξ : ℂ)))
        refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          simp [mul_comm]) |>.congr_deriv (by
          simp only [id_eq, one_mul, neg_mul, mul_neg]; ring))
    simpa [L, L', ← integral_neg, mul_neg, neg_mul] using hdom.2
  have hcomp : HasDerivAt (fun u : ℂ ↦ u⁻¹ * L u⁻¹) ((-w ^ 2 * L w) + (w * (-w ^ 2 * L'))) z := by
    have hinv : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-w ^ 2) z := by
      simpa [w, inv_pow] using hasDerivAt_inv hz.1
    have hLcomp : HasDerivAt (fun u : ℂ ↦ L u⁻¹) (L' * (-w ^ 2)) z := hL_deriv.comp z hinv
    exact (hinv.mul hLcomp).congr_deriv (by dsimp [w]; ring)
  have hev : borelLaplaceSumℂ B =ᶠ[𝓝 z] fun u : ℂ ↦ u⁻¹ * L u⁻¹ :=
    Filter.Eventually.of_forall fun _ ↦ by
      simp only [borelLaplaceSumℂ_apply, L, div_eq_mul_inv, mul_comm _ _⁻¹, neg_mul]
  have hderiv_LHS' : deriv (borelLaplaceSumℂ B) z =
      -w ^ 2 * (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * B (ξ : ℂ)) +
      w ^ 3 * (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) * B (ξ : ℂ))) := by
    rw [(hev.symm.hasDerivAt_iff.mp hcomp).deriv]; dsimp [L, L']; ring
  have hrate : 0 < σ' - σ := sub_pos.mpr hσσ'
  have hMg1 : ∀ ξ ≥ (0 : ℝ),
      ‖(ξ : ℂ) * deriv B (ξ : ℂ)‖ ≤ ((σ' - σ)⁻¹ * M₁) * Real.exp (σ' * ξ) := by
    intro ξ hξ
    have hM₁0 : 0 ≤ M₁ := hshift.2.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ]
    have hξ_exp : ξ ≤ (σ' - σ)⁻¹ * Real.exp ((σ' - σ) * ξ) :=
      (le_inv_mul_iff₀ hrate).mpr (by linarith [Real.add_one_le_exp ((σ' - σ) * ξ)])
    calc ξ * ‖deriv B (ξ : ℂ)‖
        ≤ ((σ' - σ)⁻¹ * Real.exp ((σ' - σ) * ξ)) * (M₁ * Real.exp (σ * ξ)) :=
          mul_le_mul hξ_exp (hshift.norm_ofReal_le hξ) (norm_nonneg _)
            (by positivity)
      _ = ((σ' - σ)⁻¹ * M₁) * Real.exp (σ' * ξ) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hibp1 := integral_cexp_neg_mul_deriv_of_zero (g := fun u ↦ u * deriv B u) hδ'0
    (differentiableOn_id.mul hshift.2.2.2.1) (by simp)
    hMg1 (fun ξ hξ ↦ by simpa [borelDeriv_apply] using hbd.norm_ofReal_le hξ) hσ'w
  have hibp2 : (∫ ξ in Ioi (0 : ℝ),
        Complex.exp (-w * ξ) * (B (ξ : ℂ) + (ξ : ℂ) * deriv B (ξ : ℂ))) =
      w * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) * B (ξ : ℂ)) := by
    have hg2_diff : DifferentiableOn ℂ (fun u ↦ u * B u) (borelStrip δ') :=
      differentiableOn_id.mul (h.2.2.2.1.mono (borelStrip_mono hδ'δ.le))
    have hg2_deriv : ∀ u ∈ borelStrip δ', deriv (fun t ↦ t * B t) u = B u + u * deriv B u := by
      intro u hu
      have hB := (h.2.2.2.1.mono (borelStrip_mono hδ'δ.le)).differentiableAt
        ((isOpen_borelStrip δ').mem_nhds hu)
      have hd : HasDerivAt (fun t ↦ t * B t) (1 * B u + u * deriv B u) u :=
        (hasDerivAt_id u).mul hB.hasDerivAt
      simpa using hd.deriv
    have hM2_exp : ∀ ξ ≥ (0 : ℝ),
        ‖(ξ : ℂ) * B (ξ : ℂ)‖ ≤ ((σ' - σ)⁻¹ * M) * Real.exp (σ' * ξ) := by
      intro ξ hξ
      have hM0 : 0 ≤ M := h.2.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ]
      have hξ_exp : ξ ≤ (σ' - σ)⁻¹ * Real.exp ((σ' - σ) * ξ) :=
        (le_inv_mul_iff₀ hrate).mpr (by linarith [Real.add_one_le_exp ((σ' - σ) * ξ)])
      calc ξ * ‖B (ξ : ℂ)‖
          ≤ ((σ' - σ)⁻¹ * Real.exp ((σ' - σ) * ξ)) * (M * Real.exp (σ * ξ)) :=
            mul_le_mul hξ_exp (h.norm_ofReal_le hξ) (norm_nonneg _)
              (by positivity)
        _ = ((σ' - σ)⁻¹ * M) * Real.exp (σ' * ξ) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    have hM2'_exp : ∀ ξ ≥ (0 : ℝ), ‖deriv (fun t ↦ t * B t) (ξ : ℂ)‖ ≤
        (M + (σ' - σ)⁻¹ * M₁) * Real.exp (σ' * ξ) := by
      intro ξ hξ
      rw [hg2_deriv (ξ : ℂ) (ofReal_mem_borelStrip hδ'0 hξ)]
      calc ‖B (ξ : ℂ) + (ξ : ℂ) * deriv B (ξ : ℂ)‖
          ≤ ‖B (ξ : ℂ)‖ + ‖(ξ : ℂ) * deriv B (ξ : ℂ)‖ := norm_add_le _ _
        _ ≤ M * Real.exp (σ' * ξ) + ((σ' - σ)⁻¹ * M₁) * Real.exp (σ' * ξ) :=
            add_le_add ((h.norm_ofReal_le hξ).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσσ'.le hξ)) h.2.1)) (hMg1 ξ hξ)
        _ = (M + (σ' - σ)⁻¹ * M₁) * Real.exp (σ' * ξ) := by ring
    refine (setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ by
      rw [hg2_deriv (ξ : ℂ) (ofReal_mem_borelStrip hδ'0 hξ.le)]).symm.trans
      (integral_cexp_neg_mul_deriv_of_zero hδ'0 hg2_diff (by simp) hM2_exp hM2'_exp hσ'w)
  have hi_xB' : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-w * ξ) * ((ξ : ℂ) * deriv B (ξ : ℂ)))
      (Ioi 0) :=
    (integrableOn_cexp_neg_div_mul_of_exp_bound (B := fun u ↦ u * deriv B u)
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hshift.aestronglyMeasurable_ofReal)
      (fun _ hξ ↦ hMg1 _ hξ.le) ⟨hz.1, hσ'w⟩).congr_fun
      (fun ξ _ ↦ by simp [w, div_eq_mul_inv, mul_comm]) measurableSet_Ioi
  have h_xB' : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) * deriv B (ξ : ℂ))) =
      w * (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) * B (ξ : ℂ))) -
      (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * B (ξ : ℂ)) := by
    have hsum_int : (∫ ξ in Ioi (0 : ℝ),
          Complex.exp (-w * ξ) * (B (ξ : ℂ) + (ξ : ℂ) * deriv B (ξ : ℂ))) =
        (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * B (ξ : ℂ)) +
        (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) * deriv B (ξ : ℂ))) := by
      simp_rw [mul_add]; exact integral_add hi_B hi_xB'
    linear_combination hibp2 - hsum_int
  rw [borelLaplaceSumℂ_apply]
  have heq_w : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * borelDeriv B (ξ : ℂ)) =
      fun ξ : ℝ ↦ Complex.exp (-w * ξ) * deriv (fun u ↦ u * deriv B u) (ξ : ℂ) := by
    ext ξ; simp [borelDeriv_apply, w, div_eq_mul_inv, mul_comm]
  rw [heq_w, hderiv_LHS', hibp1, h_xB']
  dsimp [w]; ring

/-- Closure of `IsStripBorelRep` under arbitrary iterated formal differentiation. -/
theorem IsStripBorelRep.iterate_borelDeriv (i : ℕ) {p : ℂ⟦X⟧} {B : ℂ → ℂ} {δ δ' M σ σ' : ℝ}
    (h : IsStripBorelRep (fun k ↦ PowerSeries.coeff k p) B δ M σ)
    (hδ'0 : 0 < δ') (hδ' : δ' < δ) (hσσ' : σ < σ') :
    ∃ M' ≥ 0, IsStripBorelRep (fun k ↦ PowerSeries.coeff k (PowerSeries.derivative^[i] p))
      (Asymptotics.borelDeriv^[i] B) δ' M' σ' := by
  induction i generalizing p B δ δ' M σ σ' with
  | zero => exact ⟨M, h.2.1, (h.mono_strip hδ'0 hδ'.le).mono_bound le_rfl hσσ'.le⟩
  | succ i ih =>
    set δ₁ : ℝ := (δ' + δ) / 2
    set σ₁ : ℝ := (σ + σ') / 2
    have hδ₁0 : 0 < δ₁ := by dsimp [δ₁]; linarith
    have hδ'₁ : δ' < δ₁ := by dsimp [δ₁]; linarith
    have hδ₁δ : δ₁ < δ := by dsimp [δ₁]; linarith
    have hσσ₁ : σ < σ₁ := by dsimp [σ₁]; linarith
    have hσ₁σ' : σ₁ < σ' := by dsimp [σ₁]; linarith
    obtain ⟨M₁, _, hbd⟩ := h.borelDeriv_of_lt hδ₁0 hδ₁δ hσσ₁
    have hcoeff : (fun k : ℕ ↦ ((k + 1 : ℂ) * PowerSeries.coeff (k + 1) p)) =
        fun k ↦ PowerSeries.coeff k (PowerSeries.derivative p) := by
      ext k; rw [PowerSeries.coeff_derivative]; ring
    rw [hcoeff] at hbd
    obtain ⟨M₂, hM₂0, hind⟩ := ih hbd hδ'0 hδ'₁ hσ₁σ'
    refine ⟨M₂, hM₂0, ?_⟩
    simpa [Function.iterate_succ_apply] using hind

/-- Higher-order analytic differentiation theorem:
`iteratedDeriv i (borelLaplaceSumℂ B) z = borelLaplaceSumℂ (borelDeriv^[i] B) z` on
`laplaceHalfPlane σ`. -/
theorem iteratedDeriv_borelLaplaceSumℂ (i : ℕ) {p : ℂ⟦X⟧} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep (fun k ↦ PowerSeries.coeff k p) B δ M σ) {z : ℂ}
    (hz : z ∈ laplaceHalfPlane σ) :
    iteratedDeriv i (borelLaplaceSumℂ B) z = borelLaplaceSumℂ (borelDeriv^[i] B) z := by
  induction i generalizing p B δ M σ with
  | zero => simp
  | succ i ih =>
    have hw : σ < (z⁻¹).re := hz.2
    set σ₁ : ℝ := (σ + (z⁻¹).re) / 2
    have hσσ₁ : σ < σ₁ := by dsimp [σ₁]; linarith
    have hσ₁w : σ₁ < (z⁻¹).re := by dsimp [σ₁]; linarith
    obtain ⟨M₁, _, hbd⟩ := h.borelDeriv_of_lt (half_pos h.1) (half_lt_self h.1) hσσ₁
    have hcoeff : (fun k : ℕ ↦ ((k + 1 : ℂ) * PowerSeries.coeff (k + 1) p)) =
        fun k ↦ PowerSeries.coeff k (PowerSeries.derivative p) := by
      ext k; rw [PowerSeries.coeff_derivative]; ring
    rw [hcoeff] at hbd
    have hev' : deriv (borelLaplaceSumℂ B) =ᶠ[𝓝 z] borelLaplaceSumℂ (borelDeriv B) :=
      Eventually.mono ((isOpen_laplaceHalfPlane σ).mem_nhds hz) fun _ hu ↦
        deriv_borelLaplaceSumℂ h hu
    rw [iteratedDeriv_succ', hev'.iteratedDeriv_eq i, ih hbd ⟨hz.1, hσ₁w⟩]
    simp [Function.iterate_succ_apply]

/-! ### Non-Vacuity and Non-Tautology Witnesses for `IsStripBorelRep` -/

/-- Positive non-vacuity witness for `IsStripBorelRep`: Euler's divergent alternating factorial
series $c_k = (-1)^k k!$ admits the strip-holomorphic Borel representation $B(w) = (1 + w)^{-1}$
on `borelStrip (1 / 2)` with constants $M = 2$, $\sigma = 0$. -/
theorem isStripBorelRep_eulerSeries :
    IsStripBorelRep (fun k : ℕ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ))
      (fun w : ℂ ↦ (1 + w)⁻¹) (1 / 2) 2 0 := by
  have hne : ∀ w ∈ borelStrip (1 / 2 : ℝ), (1 : ℂ) + w ≠ 0 := by
    intro w hw h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hw.1]
  refine ⟨by norm_num, by norm_num, le_rfl, ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact (differentiableOn_const (1 : ℂ) |>.add differentiableOn_id).inv hne
  · rw [Metric.mem_ball, dist_zero_right] at hw
    have hgeom := hasSum_geometric_of_norm_lt_one (by rw [norm_neg]; linarith : ‖-w‖ < 1)
    rw [sub_neg_eq_add] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hfac]; rw [← mul_pow]; ring
  · rw [zero_mul, Real.exp_zero, mul_one, norm_inv]
    have hge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + w‖ := by
      have hre : (1 / 2 : ℝ) ≤ ((1 : ℂ) + w).re := by
        simp only [Complex.add_re, Complex.one_re]; linarith [hw.1]
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    calc ‖(1 : ℂ) + w‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
      _ = 2 := by norm_num

/-- Negative non-tautology witness for `IsStripBorelRep`: the super-Gevrey series
$c_k = (k!)^2$ admits no strip-holomorphic Borel representation for any $B, \delta, M, \sigma$. -/
theorem not_isStripBorelRep_factorial_sq (B : ℂ → ℂ) (δ M σ : ℝ) :
    ¬ IsStripBorelRep (fun k : ℕ ↦ ((k.factorial : ℂ) ^ 2)) B δ M σ := by
  intro h
  obtain ⟨C, _, hc⟩ := h.coeff_bound
  have hA : 0 < 2 / δ := div_pos two_pos h.1
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / δ) (C + 1))
  have hN1 : 2 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hterm : ∀ k : ℕ, (k.factorial : ℝ) ≤ C * (2 / δ) ^ k := by
    intro k
    have hk := hc k
    rw [norm_pow, Complex.norm_natCast, sq] at hk
    exact le_of_mul_le_mul_right hk (Nat.cast_pos.mpr k.factorial_pos)
  have hprod : ∀ m : ℕ, ((N + m).factorial : ℝ) ≥ (N.factorial : ℝ) * (N : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hstep : (N : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ_of_le (Nat.le_add_right N m)
      calc (N.factorial : ℝ) * ((N : ℝ) ^ m * (N : ℝ))
          = ((N.factorial : ℝ) * (N : ℝ) ^ m) * (N : ℝ) := by ring
        _ ≤ ((N + m).factorial : ℝ) * ((N + m + 1 : ℕ) : ℝ) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = ((N + m + 1 : ℕ) : ℝ) * ((N + m).factorial : ℝ) := mul_comm _ _
  have hlim : Tendsto (fun m : ℕ ↦ ((N : ℝ) / (2 / δ)) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hA).mpr hN1)
  have hpos : 0 < (N.factorial : ℝ) / (2 / δ) ^ N := by positivity
  obtain ⟨m, hm⟩ :=
    (Filter.tendsto_atTop.mp hlim ((C + 1) / ((N.factorial : ℝ) / (2 / δ) ^ N))).exists
  have hmul_ge : C + 1 ≤ ((N.factorial : ℝ) / (2 / δ) ^ N) * ((N : ℝ) / (2 / δ)) ^ m := by
    rwa [div_le_iff₀' hpos] at hm
  have hdiv_le : ((N.factorial : ℝ) / (2 / δ) ^ N) * ((N : ℝ) / (2 / δ)) ^ m ≤ C := by
    have h1 : ((N.factorial : ℝ) / (2 / δ) ^ N) * ((N : ℝ) / (2 / δ)) ^ m =
        ((N.factorial : ℝ) * (N : ℝ) ^ m) / (2 / δ) ^ (N + m) := by
      rw [div_pow (N : ℝ) (2 / δ) m, div_mul_div_comm, ← pow_add]
    rw [h1, div_le_iff₀ (by positivity)]
    exact (hprod m).trans (hterm (N + m))
  linarith

/-- Existential non-tautology witness: there exists a complex coefficient sequence admitting no
strip-holomorphic Borel representation. -/
theorem exists_not_isStripBorelRep :
    ∃ c : ℕ → ℂ, ∀ B δ M σ, ¬ IsStripBorelRep c B δ M σ :=
  ⟨fun k ↦ ((k.factorial : ℂ) ^ 2), not_isStripBorelRep_factorial_sq⟩

end StripBorelCalculus

end Asymptotics
