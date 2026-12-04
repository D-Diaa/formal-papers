module

public import PaperLib.Analysis.RotationalWaterWaves.StripBootstrap

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Principal Mode Projection and Amplitude Extraction

Extracts the leading principal eigenmode amplitude $a \in \mathbb{R}$ and proves super-$\lambda_1$
unit-box $H^1$ exponential decay for the remainder
$f(q, p) = h(q, p) - H(p; s) - a \varphi_1(p) e^{-\lambda_1 q}$:

1. $C^2(\overline{S})$ regularity and exact $2$-jet formulas for the principal eigenmode
   $(q, p) \mapsto a \varphi_1(p) e^{-\lambda_1 q}$.
2. 1D exponential ODE and sign-free two-sided Gronwall helpers.
3. Principal mode projection ODE (`exists_principal_mode_asymptotics`) yielding
   $|\alpha(q) - a e^{-\lambda_1 q}| + |\alpha'(q) + \lambda_1 a e^{-\lambda_1 q}| \le
   C e^{-\nu q}$ for any $\nu \in (\lambda_1, 2 \lambda_1)$.

## Main declarations

- `WaterWave.eigenmodeStrip`, `WaterWave.contDiffOn_two_eigenmodeStrip`,
  `WaterWave.stripJet_eigenmodeStrip`.
- `WaterWave.two_sided_gronwall_abs_le`, `WaterWave.principal_mode_ode`,
  `WaterWave.exists_principal_mode_asymptotics`.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Principal eigenmode $C^2(\overline{S})$ regularity and exact $2$-jet -/

section EigenmodeJet

/-- Exponentially decaying principal eigenmode $(q, p) \mapsto a \varphi(p) e^{-\lambda q}$ on the
unit strip. -/
noncomputable def eigenmodeStrip (lam a : ℝ) (φ : ℝ → ℝ) (q p : ℝ) : ℝ :=
  a * φ p * Real.exp (-lam * q)

@[simp] theorem eigenmodeStrip_apply (lam a : ℝ) (φ : ℝ → ℝ) (q p : ℝ) :
    eigenmodeStrip lam a φ q p = a * φ p * Real.exp (-lam * q) := rfl

/-- $C^2(\overline{S})$ regularity of `eigenmodeStrip` for any principal dispersion eigenpair. -/
theorem contDiffOn_two_eigenmodeStrip {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam : ℝ} {φ : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ) (a : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (eigenmodeStrip lam a φ)) closedUnitStrip := by
  have hφ2 : ContDiffOn ℝ 2 φ (Icc (0 : ℝ) 1) := (hpe.contDiffOn_two hω hs).1
  have h1 : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ a * φ z.2) closedUnitStrip :=
    contDiffOn_const.mul (hφ2.comp contDiff_snd.contDiffOn fun _ hz ↦ hz.2)
  have h2 : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Real.exp (-lam * z.1)) closedUnitStrip :=
    ((contDiff_const.mul contDiff_fst).exp).contDiffOn
  exact h1.mul h2

/-- Exact $2$-jet of `eigenmodeStrip` across $\overline{S}$. -/
theorem stripJet_eigenmodeStrip {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam : ℝ} {φ : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ) (a : ℝ)
    {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let Ω := vorticityPrimitive ω
    let e := eigenmodeStrip lam a φ
    stripDerivQ e q p = -lam * a * φ p * Real.exp (-lam * q) ∧
    stripDerivP e q p = a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q) ∧
    stripDerivQQ e q p = lam ^ 2 * a * φ p * Real.exp (-lam * q) ∧
    stripDerivQP e q p = -lam * a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q) ∧
    stripDerivPP e q p = a * (3 * ω p * laminarDerivProfile Ω s p ^ 2 *
        derivWithin φ (Icc (0 : ℝ) 1) p -
      lam ^ 2 * laminarDerivProfile Ω s p ^ 2 * φ p) * Real.exp (-lam * q) := by
  intro Ω e
  have hφ2 := (hpe.contDiffOn_two hω hs).2
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x))
      (-lam * Real.exp (-lam * t)) t := fun t ↦ by
    refine ((Real.hasDerivAt_exp (-lam * t)).scomp t
      ((hasDerivAt_id' t).const_mul (-lam))).congr_deriv ?_
    rw [smul_eq_mul]; ring
  have hq : ∀ q' : ℝ,
      stripDerivQ e q' p = -lam * a * φ p * Real.exp (-lam * q') := fun q' ↦ by
    rw [stripDerivQ_apply]
    have hd : HasDerivAt (fun x ↦ a * φ p * Real.exp (-lam * x))
        (-lam * a * φ p * Real.exp (-lam * q')) q' :=
      ((hexp_d q').const_mul (a * φ p)).congr_deriv (by ring)
    exact hd.deriv
  have hp_eq : ∀ q' : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1,
      stripDerivP e q' p' = a * derivWithin φ (Icc (0 : ℝ) 1) p' * Real.exp (-lam * q') := by
    intro q' p' hp'
    rw [stripDerivP_apply]
    have hd : HasDerivWithinAt (fun τ ↦ a * φ τ * Real.exp (-lam * q'))
        (a * derivWithin φ (Icc (0 : ℝ) 1) p' * Real.exp (-lam * q')) (Icc (0 : ℝ) 1) p' :=
      (((hpe.robin.hasDerivWithinAt_phi hp').const_mul a).mul_const
        (Real.exp (-lam * q'))).congr_deriv (by ring)
    exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p' hp')
  refine ⟨hq q, hp_eq q p hp, ?_, ?_, ?_⟩
  · rw [stripDerivQQ_apply]
    have hfun : (fun q' ↦ stripDerivQ e q' p) =
        fun q' ↦ -lam * a * φ p * Real.exp (-lam * q') := funext hq
    rw [hfun]
    have hd : HasDerivAt (fun q' ↦ -lam * a * φ p * Real.exp (-lam * q'))
        (lam ^ 2 * a * φ p * Real.exp (-lam * q)) q :=
      ((hexp_d q).const_mul (-lam * a * φ p)).congr_deriv (by ring)
    exact hd.deriv
  · rw [stripDerivQP_apply]
    have hfun : (fun q' ↦ stripDerivP e q' p) =
        fun q' ↦ a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q') :=
      funext fun q' ↦ hp_eq q' p hp
    rw [hfun]
    have hd : HasDerivAt (fun q' ↦ a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q'))
        (-lam * a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q)) q :=
      ((hexp_d q).const_mul (a * derivWithin φ (Icc (0 : ℝ) 1) p)).congr_deriv (by ring)
    exact hd.deriv
  · rw [stripDerivPP_apply]
    have hcongr : EqOn (fun p' ↦ stripDerivP e q p')
        (fun p' ↦ a * derivWithin φ (Icc (0 : ℝ) 1) p' * Real.exp (-lam * q))
        (Icc (0 : ℝ) 1) :=
      fun p' hp' ↦ hp_eq q p' hp'
    have hd : HasDerivWithinAt
        (fun p' ↦ a * derivWithin φ (Icc (0 : ℝ) 1) p' * Real.exp (-lam * q))
        (a * (3 * ω p * laminarDerivProfile Ω s p ^ 2 * derivWithin φ (Icc (0 : ℝ) 1) p -
          lam ^ 2 * laminarDerivProfile Ω s p ^ 2 * φ p) * Real.exp (-lam * q))
        (Icc (0 : ℝ) 1) p :=
      (((hφ2 p hp).const_mul a).mul_const (Real.exp (-lam * q))).congr_deriv (by ring)
    exact (hd.congr hcongr (hcongr hp)).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)

end EigenmodeJet

/-! ### Exponential 1D ODE and sign-free two-sided Gronwall helpers -/

section ExponentialODEHelpers

private lemma integral_exp_neg_le {c C q R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    (∫ t in q..R, C * Real.exp (-c * t)) ≤ (C / c) * Real.exp (-c * q) := by
  have hd : ∀ t ∈ uIcc q R, HasDerivAt (fun x ↦ -(C / c) * Real.exp (-c * x))
      (C * Real.exp (-c * t)) t := fun t _ ↦ by
    refine (((Real.hasDerivAt_exp (-c * t)).scomp t
      ((hasDerivAt_id' t).const_mul (-c))).const_mul (-(C / c))).congr_deriv ?_
    rw [smul_eq_mul]; field_simp [hc.ne']
  have hc_int : Continuous (fun t ↦ C * Real.exp (-c * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_int.intervalIntegrable q R)]
  have hnn : 0 ≤ (C / c) * Real.exp (-c * R) :=
    mul_nonneg (div_nonneg hC hc.le) (Real.exp_pos _).le
  linarith

private lemma abs_sub_le_of_hasDerivAt_exp {F F' : ℝ → ℝ} {Q C c : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF'_cont : Continuous F')
    (hc : 0 < c) (hC : 0 ≤ C) (hbd : ∀ t ≥ Q, |F' t| ≤ C * Real.exp (-c * t))
    {q₁ q₂ : ℝ} (hq₁ : Q ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    |F q₂ - F q₁| ≤ (C / c) * Real.exp (-c * q₁) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (hF'_cont.intervalIntegrable q₁ q₂)]
  have hnorm : |∫ t in q₁..q₂, F' t| ≤ ∫ t in q₁..q₂, |F' t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := q₁) (b := q₂)
        (f := F') hq₁₂
  have hc_rhs : Continuous (fun t ↦ C * Real.exp (-c * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hmono := intervalIntegral.integral_mono_on hq₁₂
    (hF'_cont.abs.intervalIntegrable (μ := volume) q₁ q₂)
    (hc_rhs.intervalIntegrable (μ := volume) q₁ q₂)
    fun t ht ↦ hbd t (hq₁.trans ht.1)
  exact (hnorm.trans hmono).trans (integral_exp_neg_le hc hC)

private lemma abs_le_of_hasDerivAt_exp_tendsto_zero {F F' : ℝ → ℝ} {Q C c : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF'_cont : Continuous F')
    (hF_tend : Tendsto F atTop (𝓝 0)) (hc : 0 < c) (hC : 0 ≤ C)
    (hbd : ∀ t ≥ Q, |F' t| ≤ C * Real.exp (-c * t)) {q : ℝ} (hq : Q ≤ q) :
    |F q| ≤ (C / c) * Real.exp (-c * q) := by
  have ht : Tendsto (fun R : ℝ ↦ |F R - F q|) atTop (𝓝 |0 - F q|) :=
    (hF_tend.sub tendsto_const_nhds).abs
  rw [zero_sub, abs_neg] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop q] with R hqR
  exact abs_sub_le_of_hasDerivAt_exp hF hF'_cont hc hC hbd hq hqR

private lemma exists_limit_of_hasDerivAt_exp_decay {F F' : ℝ → ℝ} {Q C c : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF'_cont : Continuous F')
    (hc : 0 < c) (hC : 0 ≤ C) (hbd : ∀ t ≥ Q, |F' t| ≤ C * Real.exp (-c * t)) :
    ∃ L : ℝ, ∀ q ≥ Q, |F q - L| ≤ (C / c) * Real.exp (-c * q) := by
  let u : ℕ → ℝ := fun n ↦ F (Q + (n : ℝ))
  have htail :
      Tendsto (fun n : ℕ ↦ (C / c) * Real.exp (-c * (Q + (n : ℝ)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -c * (Q + (n : ℝ))) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).comp
        (tendsto_atTop_add_const_left atTop Q tendsto_natCast_atTop_atTop)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul (C / c)
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, (C / c) * Real.exp (-c * (Q + (n : ℝ))) < ε :=
      htail.eventually (gt_mem_nhds hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      have h1 := abs_sub_le_of_hasDerivAt_exp hF hF'_cont hc hC hbd
        (show Q ≤ Q + (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
        (show Q + (m : ℝ) ≤ Q + (n : ℝ) by linarith [Nat.cast_le (α := ℝ).mpr hmn])
      have h2 : (C / c) * Real.exp (-c * (Q + (m : ℝ))) ≤
          (C / c) * Real.exp (-c * (Q + (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hm]))
          (div_nonneg hC hc.le)
      exact (h1.trans h2).trans_lt (hN N le_rfl)
    · have h1 := abs_sub_le_of_hasDerivAt_exp hF hF'_cont hc hC hbd
        (show Q ≤ Q + (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
        (show Q + (n : ℝ) ≤ Q + (m : ℝ) by linarith [Nat.cast_le (α := ℝ).mpr hnm])
      have h2 : (C / c) * Real.exp (-c * (Q + (n : ℝ))) ≤
          (C / c) * Real.exp (-c * (Q + (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hn]))
          (div_nonneg hC hc.le)
      exact (h1.trans h2).trans_lt (hN N le_rfl)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun q hq ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ |F q - u n|) atTop (𝓝 |F q - L|) :=
    (tendsto_const_nhds.sub hL).abs
  refine le_of_tendsto ht ?_
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (q - Q), fun n hn ↦ ?_⟩
  have hqn : q ≤ Q + (n : ℝ) := by
    have h1 : q - Q ≤ (n : ℝ) := (Nat.le_ceil (q - Q)).trans (Nat.cast_le.mpr hn)
    linarith
  rw [abs_sub_comm]
  exact abs_sub_le_of_hasDerivAt_exp hF hF'_cont hc hC hbd hq hqn

/-- Sign-free two-sided Gronwall bound from $2 \sigma |J| \le J' + C e^{-2 \nu t}$. -/
theorem two_sided_gronwall_abs_le {J J' : ℝ → ℝ} {Q σ ν C : ℝ}
    (hJ : ∀ t, HasDerivAt J (J' t) t) (hJ'_cont : Continuous J')
    (hJ_tend : Tendsto J atTop (𝓝 0))
    (hQ : 0 ≤ Q) (hσ : 0 < σ) (hσν : σ < ν) (hC : 0 ≤ C)
    (hineq : ∀ t ≥ Q, 2 * σ * |J t| ≤ J' t + C * Real.exp (-2 * ν * t)) :
    ∃ C_J > 0, ∀ q ≥ Q, |J q| ≤ C_J * Real.exp (-2 * σ * q) := by
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have h1_pos : 0 < 2 * (ν + σ) := by linarith
  have h2_pos : 0 < 2 * (ν - σ) := by linarith
  have hupper : ∀ q ≥ Q, J q ≤ (C / (2 * (ν + σ))) * Real.exp (-2 * σ * q) := by
    intro q hq
    let G : ℝ → ℝ := fun t ↦ Real.exp (-2 * σ * t) * J t
    let G' : ℝ → ℝ := fun t ↦ Real.exp (-2 * σ * t) * (J' t - 2 * σ * J t)
    have hGd : ∀ t, HasDerivAt G (G' t) t := fun t ↦ by
      have he :
          HasDerivAt (fun x ↦ Real.exp (-2 * σ * x)) (-2 * σ * Real.exp (-2 * σ * t)) t := by
        refine ((Real.hasDerivAt_exp (-2 * σ * t)).scomp t
          ((hasDerivAt_id' t).const_mul (-2 * σ))).congr_deriv ?_
        rw [smul_eq_mul]; ring
      exact (he.fun_mul (hJ t)).congr_deriv (by dsimp only [G']; ring)
    have hG'_cont : Continuous G' :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hJ'_cont.sub (continuous_const.mul hJ_cont))
    have hG_tend : Tendsto G atTop (𝓝 0) := by
      have he : Tendsto (fun t ↦ Real.exp (-2 * σ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa [G, zero_mul] using he.mul hJ_tend
    have hstep : ∀ R ≥ q,
        G q ≤ G R + (C / (2 * (ν + σ))) * Real.exp (-2 * (ν + σ) * q) := by
      intro R hqR
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hGd t)
        (hG'_cont.intervalIntegrable q R)
      have hc_l : Continuous (fun t ↦ -(C * Real.exp (-(2 * (ν + σ)) * t))) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).neg
      have hmono := intervalIntegral.integral_mono_on hqR
        (hc_l.intervalIntegrable (μ := volume) q R)
        (hG'_cont.intervalIntegrable (μ := volume) q R) fun t ht ↦ by
        have hi := hineq t (hq.trans ht.1)
        have hj_le : 2 * σ * J t ≤ 2 * σ * |J t| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        have hdiff : -C * Real.exp (-2 * ν * t) ≤ J' t - 2 * σ * J t := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-2 * σ * t)).le
        have hexp : Real.exp (-2 * σ * t) * (-C * Real.exp (-2 * ν * t)) =
            -(C * Real.exp (-(2 * (ν + σ)) * t)) := by
          rw [show Real.exp (-2 * σ * t) * (-C * Real.exp (-2 * ν * t)) =
            -(C * (Real.exp (-2 * σ * t) * Real.exp (-2 * ν * t))) by ring, ← Real.exp_add,
            show -2 * σ * t + -2 * ν * t = -(2 * (ν + σ)) * t by ring]
        dsimp only [G']; linarith
      rw [intervalIntegral.integral_neg] at hmono
      have hint_le := integral_exp_neg_le (q := q) (R := R) h1_pos hC
      rw [show -(2 * (ν + σ)) * q = -2 * (ν + σ) * q by ring] at hint_le
      linarith
    have hGq_le : G q ≤ (C / (2 * (ν + σ))) * Real.exp (-2 * (ν + σ) * q) := by
      have ht : Tendsto (fun R ↦ G R + (C / (2 * (ν + σ))) * Real.exp (-2 * (ν + σ) * q))
          atTop (𝓝 (0 + (C / (2 * (ν + σ))) * Real.exp (-2 * (ν + σ) * q))) :=
        hG_tend.add tendsto_const_nhds
      rw [zero_add] at ht
      exact ge_of_tendsto ht (by filter_upwards [eventually_ge_atTop q] with R hR; exact hstep R hR)
    have hmul := mul_le_mul_of_nonneg_left hGq_le (Real.exp_pos (2 * σ * q)).le
    have hlhs : Real.exp (2 * σ * q) * G q = J q := by
      dsimp only [G]
      rw [← mul_assoc, ← Real.exp_add, show 2 * σ * q + -2 * σ * q = 0 by ring,
        Real.exp_zero, one_mul]
    have hrhs : Real.exp (2 * σ * q) * ((C / (2 * (ν + σ))) * Real.exp (-2 * (ν + σ) * q)) =
        (C / (2 * (ν + σ))) * Real.exp (-2 * ν * q) := by
      rw [show Real.exp (2 * σ * q) * ((C / (2 * (ν + σ))) * Real.exp (-2 * (ν + σ) * q)) =
        (C / (2 * (ν + σ))) * (Real.exp (2 * σ * q) * Real.exp (-2 * (ν + σ) * q)) by ring,
        ← Real.exp_add, show 2 * σ * q + -2 * (ν + σ) * q = -2 * ν * q by ring]
    have hexp_mon : Real.exp (-2 * ν * q) ≤ Real.exp (-2 * σ * q) :=
      Real.exp_le_exp.mpr (by nlinarith [hQ.trans hq])
    have hfin := mul_le_mul_of_nonneg_left hexp_mon (div_nonneg hC h1_pos.le)
    linarith
  let C₂ : ℝ := Real.exp (2 * σ * Q) * |J Q| +
    (C / (2 * (ν - σ))) * Real.exp (-2 * (ν - σ) * Q) + 1
  have hlower : ∀ q ≥ Q, -C₂ * Real.exp (-2 * σ * q) ≤ J q := by
    intro q hq
    let G : ℝ → ℝ := fun t ↦ Real.exp (2 * σ * t) * J t
    let G' : ℝ → ℝ := fun t ↦ Real.exp (2 * σ * t) * (J' t + 2 * σ * J t)
    have hGd : ∀ t, HasDerivAt G (G' t) t := fun t ↦ by
      have he :
          HasDerivAt (fun x ↦ Real.exp (2 * σ * x)) (2 * σ * Real.exp (2 * σ * t)) t := by
        refine ((Real.hasDerivAt_exp (2 * σ * t)).scomp t
          ((hasDerivAt_id' t).const_mul (2 * σ))).congr_deriv ?_
        rw [smul_eq_mul]; ring
      exact (he.fun_mul (hJ t)).congr_deriv (by dsimp only [G']; ring)
    have hG'_cont : Continuous G' :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hJ'_cont.add (continuous_const.mul hJ_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hGd t)
      (hG'_cont.intervalIntegrable Q q)
    have hc_l : Continuous (fun t ↦ -(C * Real.exp (-(2 * (ν - σ)) * t))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).neg
    have hmono := intervalIntegral.integral_mono_on hq
      (hc_l.intervalIntegrable (μ := volume) Q q)
      (hG'_cont.intervalIntegrable (μ := volume) Q q) fun t ht ↦ by
      have hi := hineq t ht.1
      have hj_le : 2 * σ * (-J t) ≤ 2 * σ * |J t| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      have hdiff : -C * Real.exp (-2 * ν * t) ≤ J' t + 2 * σ * J t := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (2 * σ * t)).le
      have hexp : Real.exp (2 * σ * t) * (-C * Real.exp (-2 * ν * t)) =
          -(C * Real.exp (-(2 * (ν - σ)) * t)) := by
        rw [show Real.exp (2 * σ * t) * (-C * Real.exp (-2 * ν * t)) =
          -(C * (Real.exp (2 * σ * t) * Real.exp (-2 * ν * t))) by ring, ← Real.exp_add,
          show 2 * σ * t + -2 * ν * t = -(2 * (ν - σ)) * t by ring]
      dsimp only [G']; linarith
    rw [intervalIntegral.integral_neg] at hmono
    have hint_le := integral_exp_neg_le (q := Q) (R := q) h2_pos hC
    rw [show -(2 * (ν - σ)) * Q = -2 * (ν - σ) * Q by ring] at hint_le
    have hGQ_ge : -Real.exp (2 * σ * Q) * |J Q| ≤ G Q := by
      dsimp only [G]
      have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (J Q)) (Real.exp_pos (2 * σ * Q)).le
      linarith
    have hGq_ge : -C₂ ≤ G q := by dsimp only [C₂]; linarith
    have hmul := mul_le_mul_of_nonneg_left hGq_ge (Real.exp_pos (-2 * σ * q)).le
    have hrhs : Real.exp (-2 * σ * q) * G q = J q := by
      dsimp only [G]
      rw [← mul_assoc, ← Real.exp_add, show -2 * σ * q + 2 * σ * q = 0 by ring,
        Real.exp_zero, one_mul]
    linarith
  let C_J : ℝ := max (C / (2 * (ν + σ))) C₂
  have hCJ_pos : 0 < C_J := lt_of_lt_of_le (by dsimp only [C₂]; positivity) (le_max_right _ _)
  refine ⟨C_J, hCJ_pos, fun q hq ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hlower q hq
    have h2 : C₂ * Real.exp (-2 * σ * q) ≤ C_J * Real.exp (-2 * σ * q) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    linarith
  · exact (hupper q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end ExponentialODEHelpers

/-! ### Principal mode projection ODE and spectral-gap orthogonal remainder decay -/

section PrincipalModeProjection

/-- Exact differential identities for the principal-mode projection $\alpha(q)$ of $w = h - H$. -/
theorem principal_mode_ode {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    let Ω := vorticityPrimitive ω
    let N₁ := ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p
    let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
    let α : ℝ → ℝ :=
      fun q ↦ N₁⁻¹ * ∫ p in (0 : ℝ)..1, w q p * φ p / laminarDerivProfile Ω s p
    let α' : ℝ → ℝ := fun q ↦
      N₁⁻¹ * ∫ p in (0 : ℝ)..1, stripDerivQ h q p * φ p / laminarDerivProfile Ω s p
    let g₁ : ℝ → ℝ := fun q ↦ N₁⁻¹ * ∫ p in (0 : ℝ)..1, djFlux1 Ω s h q p * φ p
    let g₂ : ℝ → ℝ := fun q ↦
      N₁⁻¹ * ∫ p in (0 : ℝ)..1, djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p
    (∀ q : ℝ, HasDerivAt α (α' q) q) ∧
    (∀ q : ℝ, α' q - g₁ q = N₁⁻¹ * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p) ∧
    (∀ q : ℝ, HasDerivAt (fun q' ↦ α' q' - g₁ q') (lam ^ 2 * α q - g₂ q) q) := by
  intro Ω N₁ w α α' g₁ g₂
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hcw := hcd_w.continuousOn
  have hcwq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
  have hφ_s : ContinuousOn (fun z : ℝ × ℝ ↦ φ z.2) closedUnitStrip :=
    hpe.robin.continuousOn_phi.comp continuousOn_snd fun _ hz ↦ hz.2
  have hHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2
  have hHp_ne : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
    fun _ hz ↦ (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne'
  obtain ⟨hcF1, hcF2, _, _, hcA, hcB, hcAq, hcBp⟩ := continuousOn_djFluxes hω hs hh
  have hα_deriv : ∀ q : ℝ, HasDerivAt α (α' q) q := fun q ↦ by
    have hd := hasDerivAt_intervalIntegral_p
      (F := fun q' p' ↦ w q' p' * φ p' / laminarDerivProfile Ω s p')
      (Fq := fun q' p' ↦ stripDerivQ h q' p' * φ p' / laminarDerivProfile Ω s p')
      ((hcw.mul hφ_s).div hHp_s hHp_ne) ((hcwq.mul hφ_s).div hHp_s hHp_ne)
      (fun q' p' hp' ↦ by
        have hwq := hasDerivAt_q_of_contDiffOn_one (hcd_w.of_le one_le_two) hp' (q := q')
        rw [(stripJet_sub_laminar hω hs hcd_h hp').1] at hwq
        exact (hwq.mul_const (φ p')).div_const (laminarDerivProfile Ω s p')) q
    exact hd.const_mul N₁⁻¹
  have hα'g₁ :
      ∀ q : ℝ, α' q - g₁ q =
        N₁⁻¹ * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p := fun q ↦ by
    dsimp only [α', g₁]
    rw [← mul_sub]
    congr 1
    have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry F) closedUnitStrip →
        ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
      hF.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩
    have hc1 : ContinuousOn (fun p ↦ stripDerivQ h q p * φ p / laminarDerivProfile Ω s p)
        (Icc (0 : ℝ) 1) :=
      ((hslice_c hcwq).mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    have hc2 : ContinuousOn (fun p ↦ djFlux1 Ω s h q p * φ p) (Icc (0 : ℝ) 1) :=
      (hslice_c hcF1).mul hpe.robin.continuousOn_phi
    rw [← intervalIntegral.integral_sub
      (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    have heq := djDivA_eq (Ω := Ω) (s := s) (h := h) (q := q) (p := p)
      (hh.stripDerivP_ne_zero hp) (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    calc stripDerivQ h q p * φ p / laminarDerivProfile Ω s p - djFlux1 Ω s h q p * φ p
        = (stripDerivQ h q p / laminarDerivProfile Ω s p - djFlux1 Ω s h q p) * φ p := by ring
      _ = djDivA h q p * φ p := by rw [heq]
  have h2nd :
      ∀ q : ℝ, HasDerivAt (fun q' ↦ α' q' - g₁ q') (lam ^ 2 * α q - g₂ q) q := by
    intro q
    have hfun : (fun q' ↦ α' q' - g₁ q') =
        fun q' ↦ N₁⁻¹ * ∫ p in (0 : ℝ)..1, djDivA h q' p * φ p := funext hα'g₁
    rw [hfun]
    have hd := (hasDerivAt_intervalIntegral_p
      (F := fun q' p' ↦ djDivA h q' p' * φ p')
      (Fq := fun q' p' ↦ djDivAQ h q' p' * φ p')
      (hcA.mul hφ_s) (hcAq.mul hφ_s)
      (fun q' p' hp' ↦
        (hasDerivAt_djDivA_q hh hp' (q := q')).mul_const (φ p')) q).const_mul N₁⁻¹
    refine hd.congr_deriv ?_
    have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry F) closedUnitStrip →
        ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
      hF.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩
    have hc_bp : ContinuousOn (fun p ↦ djDivBP ω h q p * φ p) (Icc (0 : ℝ) 1) :=
      (hslice_c hcBp).mul hpe.robin.continuousOn_phi
    have hc_b : ContinuousOn (fun p ↦ djDivB Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p)
        (Icc (0 : ℝ) 1) :=
      (hslice_c hcB).mul hpe.robin.continuousOn_derivWithin
    have hibp : (∫ p in (0 : ℝ)..1, (djDivBP ω h q p * φ p +
          djDivB Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p)) = w q 1 * φ 1 := by
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one
        (fun p hp ↦ (hasDerivWithinAt_djDivB_p hω hs hh hp (q := q)).mul
          (hpe.robin.hasDerivWithinAt_phi hp))
        (hc_bp.add hc_b)
      dsimp only [Pi.mul_apply] at hftc
      rw [hpe.robin.2.2.1, mul_zero, sub_zero, djDivB_top_eq hs hbern hh q] at hftc
      exact hftc
    rw [intervalIntegral.integral_add
      (hc_bp.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc_b.intervalIntegrable_of_Icc (μ := volume) zero_le_one)] at hibp
    have hAq_neg : (∫ p in (0 : ℝ)..1, djDivAQ h q p * φ p) =
        -(∫ p in (0 : ℝ)..1, djDivBP ω h q p * φ p) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [uIcc_of_le zero_le_one] at hp
      have h0 := djDivAQ_add_djDivBP_eq_zero hω hh (q := q) hp
      have h1 : (djDivAQ h q p + djDivBP ω h q p) * φ p = 0 := by rw [h0, zero_mul]
      linarith
    have hB_split :
        (∫ p in (0 : ℝ)..1, djDivB Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p) =
        (∫ p in (0 : ℝ)..1, derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p *
            derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3) -
          (∫ p in (0 : ℝ)..1, djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p) := by
      have hw_slice := contDiffOn_slice_p_of_contDiffOn_one (hcd_w.of_le one_le_two) q
      have hwp_c := hw_slice.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      have hc_l : ContinuousOn
          (fun p ↦ derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p *
            derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3)
          (Icc (0 : ℝ) 1) :=
        (hwp_c.mul hpe.robin.continuousOn_derivWithin).div (hHp_cont.pow 3) fun p hp ↦
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne'
      have hc_r : ContinuousOn (fun p ↦ djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p)
          (Icc (0 : ℝ) 1) :=
        (hslice_c hcF2).mul hpe.robin.continuousOn_derivWithin
      rw [← intervalIntegral.integral_sub
        (hc_l.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc_r.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [uIcc_of_le zero_le_one] at hp
      have hdw : derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p =
          stripDerivP h q p - laminarDerivProfile Ω s p := by
        rw [← stripDerivP_apply]; exact (stripJet_sub_laminar hω hs hcd_h hp).2.1
      rw [hdw, ← djDivB_eq (hh.stripDerivP_ne_zero hp)
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne']
      ring
    have hphi_ibp := integral_deriv_mul_phi_div_cube hΩ hs hpe
      (contDiffOn_slice_p_of_contDiffOn_one (hcd_w.of_le one_le_two) q)
      (by dsimp only [w]; rw [hh.bot_zero q, laminarStripHeight_apply,
        laminarHeightProfile_zero, sub_self])
    dsimp only [α, g₂]
    have hmid : (∫ p in (0 : ℝ)..1, djDivAQ h q p * φ p) =
        lam ^ 2 * (∫ p in (0 : ℝ)..1, w q p * φ p / laminarDerivProfile Ω s p) -
          (∫ p in (0 : ℝ)..1, djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p) := by
      linarith
    rw [hmid]; ring
  exact ⟨hα_deriv, hα'g₁, h2nd⟩

/-- Step 6a: **Principal mode projection asymptotics**: for any $\nu \in (\lambda_1, 2 \lambda_1)$,
there exist $a \in \mathbb{R}$, $C_\alpha > 0$, $Q_\alpha \ge 0$ such that
$|\alpha(q) - a e^{-\lambda_1 q}| + |\alpha'(q) + \lambda_1 a e^{-\lambda_1 q}| \le
C_\alpha e^{-\nu q}$ for all $q \ge Q_\alpha$. -/
theorem exists_principal_mode_asymptotics {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    {ν : ℝ} (hν_gt : lam < ν) (hν_lt : ν < 2 * lam) :
    let Ω := vorticityPrimitive ω
    let N₁ := ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p
    let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
    let α : ℝ → ℝ :=
      fun q ↦ N₁⁻¹ * ∫ p in (0 : ℝ)..1, w q p * φ p / laminarDerivProfile Ω s p
    let α' : ℝ → ℝ := fun q ↦
      N₁⁻¹ * ∫ p in (0 : ℝ)..1, stripDerivQ h q p * φ p / laminarDerivProfile Ω s p
    ∃ a C_α Q_α : ℝ, 0 < C_α ∧ 0 ≤ Q_α ∧ ∀ q ≥ Q_α,
      |α q - a * Real.exp (-lam * q)| ≤ C_α * Real.exp (-ν * q) ∧
      |α' q + lam * a * Real.exp (-lam * q)| ≤ C_α * Real.exp (-ν * q) := by
  intro Ω N₁ w α α'
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hlam_pos : 0 < lam := hpe.lam_pos
  have hN₁_pos : 0 < N₁ := hpe.robin.pos_weighted_sq_integral hΩ hs
  let g₁ : ℝ → ℝ := fun q ↦ N₁⁻¹ * ∫ p in (0 : ℝ)..1, djFlux1 Ω s h q p * φ p
  let g₂ : ℝ → ℝ := fun q ↦
    N₁⁻¹ * ∫ p in (0 : ℝ)..1, djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p
  obtain ⟨hα_d, _, h2nd⟩ := principal_mode_ode hω hs hbern hpe hh
  let μ : ℝ := ν / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  have hμ_lt : μ < lam := by dsimp only [μ]; linarith
  obtain ⟨Cμ, Qμ, hCμ_pos, hQμ_nn, hdec_c1, _⟩ :=
    exists_sub_lam_exp_decay hω hs hdisp hbern hpe hh htop_lim hμ_pos hμ_lt
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let mH : ℝ := laminarDerivProfile Ω s pmin
  have hmH_pos : 0 < mH := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  obtain ⟨Mφ0, hMφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpe.robin.continuousOn_phi
  obtain ⟨Mφ1, hMφ1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hpe.robin.continuousOn_derivWithin
  let Mφ : ℝ := max 1 (max Mφ0 Mφ1)
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_bd :
      ∀ p ∈ Icc (0 : ℝ) 1, |φ p| ≤ Mφ ∧ |derivWithin φ (Icc (0 : ℝ) 1) p| ≤ Mφ :=
    fun p hp ↦ ⟨(hMφ0 p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hMφ1 p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨hcF1, hcF2, _, _, _, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hφ_s : ContinuousOn (fun z : ℝ × ℝ ↦ φ z.2) closedUnitStrip :=
    hpe.robin.continuousOn_phi.comp continuousOn_snd fun _ hz ↦ hz.2
  have hφ'_s :
      ContinuousOn (fun z : ℝ × ℝ ↦ derivWithin φ (Icc (0 : ℝ) 1) z.2) closedUnitStrip :=
    hpe.robin.continuousOn_derivWithin.comp continuousOn_snd fun _ hz ↦ hz.2
  have hg₁_cont : Continuous g₁ := by
    rw [continuous_iff_continuousAt]
    intro q₀
    have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc := (continuousOn_intervalIntegral_p_of_eq
      (F := fun q p ↦ djFlux1 Ω s h q p * φ p) ((hcF1.mul hφ_s).mono hsub)
      (fun _ _ ↦ by
        simp only [Pi.mul_apply, Function.uncurry_apply_pair]; rfl)).const_mul N₁⁻¹
    exact (hc q₀ ⟨by linarith, by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hg₂_cont : Continuous g₂ := by
    rw [continuous_iff_continuousAt]
    intro q₀
    have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc := (continuousOn_intervalIntegral_p_of_eq
      (F := fun q p ↦ djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p)
      ((hcF2.mul hφ'_s).mono hsub)
      (fun _ _ ↦ by
        simp only [Pi.mul_apply, Function.uncurry_apply_pair]; rfl)).const_mul N₁⁻¹
    exact (hc q₀ ⟨by linarith, by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  let C_g : ℝ := N₁⁻¹ * (2 * C_F * Cμ ^ 2 * Mφ)
  have hCg_pos : 0 < C_g := by positivity
  have hg_bd : ∀ q ≥ Qμ,
      |g₁ q| ≤ C_g * Real.exp (-ν * q) ∧ |g₂ q| ≤ C_g * Real.exp (-ν * q) := by
    intro q hq
    have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry F) closedUnitStrip →
        ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
      hF.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩
    have h2μ : -2 * μ * q = -ν * q := by dsimp only [μ]; ring
    have hexp_sq : (Cμ * Real.exp (-μ * q)) ^ 2 = Cμ ^ 2 * Real.exp (-ν * q) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; dsimp only [μ]; ring
    constructor
    · dsimp only [g₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN₁_pos)]
      have hnorm : |∫ p in (0 : ℝ)..1, djFlux1 Ω s h q p * φ p| ≤
          ∫ p in (0 : ℝ)..1, |djFlux1 Ω s h q p * φ p| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
            (f := fun p ↦ djFlux1 Ω s h q p * φ p) zero_le_one
      have hc_abs : ContinuousOn (fun p ↦ |djFlux1 Ω s h q p * φ p|) (Icc (0 : ℝ) 1) :=
        ((hslice_c hcF1).mul hpe.robin.continuousOn_phi).abs
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (intervalIntegrable_const (c := 2 * C_F * Cμ ^ 2 * Mφ * Real.exp (-ν * q)))
        fun p hp ↦ by
          have hd := hdec_c1 q hq p hp
          have hf := (hCF q p hp).1
          have hwq2 : stripDerivQ h q p ^ 2 ≤ Cμ ^ 2 * Real.exp (-ν * q) := by
            rw [← sq_abs, ← hexp_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd.2.1 2
          have hwp2 : (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 ≤
              Cμ ^ 2 * Real.exp (-ν * q) := by
            rw [← sq_abs, ← hexp_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd.2.2 2
          have hfl : |djFlux1 Ω s h q p| ≤ 2 * C_F * Cμ ^ 2 * Real.exp (-ν * q) := by
            have h1 := mul_le_mul_of_nonneg_left (add_le_add hwq2 hwp2) hCF_pos.le
            linarith
          rw [abs_mul]
          have hm := mul_le_mul hfl (hφ_bd p hp).1 (abs_nonneg _) (by positivity)
          linarith
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
      have h1 := mul_le_mul_of_nonneg_left (hnorm.trans hmono) (inv_pos.mpr hN₁_pos).le
      dsimp only [C_g]; linarith
    · dsimp only [g₂]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN₁_pos)]
      have hnorm :
          |∫ p in (0 : ℝ)..1, djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p| ≤
          ∫ p in (0 : ℝ)..1, |djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
            (f := fun p ↦ djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p) zero_le_one
      have hc_abs :
          ContinuousOn (fun p ↦ |djFlux2 Ω s h q p * derivWithin φ (Icc (0 : ℝ) 1) p|)
            (Icc (0 : ℝ) 1) :=
        ((hslice_c hcF2).mul hpe.robin.continuousOn_derivWithin).abs
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (intervalIntegrable_const (c := 2 * C_F * Cμ ^ 2 * Mφ * Real.exp (-ν * q)))
        fun p hp ↦ by
          have hd := hdec_c1 q hq p hp
          have hf := (hCF q p hp).2.1
          have hwq2 : stripDerivQ h q p ^ 2 ≤ Cμ ^ 2 * Real.exp (-ν * q) := by
            rw [← sq_abs, ← hexp_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd.2.1 2
          have hwp2 : (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 ≤
              Cμ ^ 2 * Real.exp (-ν * q) := by
            rw [← sq_abs, ← hexp_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd.2.2 2
          have hfl : |djFlux2 Ω s h q p| ≤ 2 * C_F * Cμ ^ 2 * Real.exp (-ν * q) := by
            have h1 := mul_le_mul_of_nonneg_left (add_le_add hwq2 hwp2) hCF_pos.le
            linarith
          rw [abs_mul]
          have hm := mul_le_mul hfl (hφ_bd p hp).2 (abs_nonneg _) (by positivity)
          linarith
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
      have h1 := mul_le_mul_of_nonneg_left (hnorm.trans hmono) (inv_pos.mpr hN₁_pos).le
      dsimp only [C_g]; linarith
  let C_α0 : ℝ := N₁⁻¹ * (Cμ * Mφ / mH)
  have hCα0_pos : 0 < C_α0 := by positivity
  have hα_bd : ∀ q ≥ Qμ,
      |α q| ≤ C_α0 * Real.exp (-μ * q) ∧ |α' q| ≤ C_α0 * Real.exp (-μ * q) := by
    intro q hq
    have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry F) closedUnitStrip →
        ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
      hF.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩
    have hcwq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
    constructor
    · dsimp only [α]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN₁_pos)]
      have hnorm : |∫ p in (0 : ℝ)..1, w q p * φ p / laminarDerivProfile Ω s p| ≤
          ∫ p in (0 : ℝ)..1, |w q p * φ p / laminarDerivProfile Ω s p| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
            (f := fun p ↦ w q p * φ p / laminarDerivProfile Ω s p) zero_le_one
      have hc_abs :
          ContinuousOn (fun p ↦ |w q p * φ p / laminarDerivProfile Ω s p|) (Icc (0 : ℝ) 1) :=
        (((hslice_c hcd_w.continuousOn).mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
          (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').abs
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (intervalIntegrable_const (c := Cμ * Mφ / mH * Real.exp (-μ * q))) fun p hp ↦ by
          have hd := (hdec_c1 q hq p hp).1
          have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
          rw [abs_div, abs_mul, abs_of_pos hHp_p]
          have hnum : |w q p| * |φ p| ≤ Cμ * Real.exp (-μ * q) * Mφ :=
            mul_le_mul hd (hφ_bd p hp).1 (abs_nonneg _) (by positivity)
          have hdiv := div_le_div₀ (by positivity) hnum hmH_pos (hpmin hp)
          linarith [show Cμ * Real.exp (-μ * q) * Mφ / mH =
            Cμ * Mφ / mH * Real.exp (-μ * q) by ring]
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
      have h1 := mul_le_mul_of_nonneg_left (hnorm.trans hmono) (inv_pos.mpr hN₁_pos).le
      dsimp only [C_α0]; linarith
    · dsimp only [α']
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN₁_pos)]
      have hnorm :
          |∫ p in (0 : ℝ)..1, stripDerivQ h q p * φ p / laminarDerivProfile Ω s p| ≤
          ∫ p in (0 : ℝ)..1, |stripDerivQ h q p * φ p / laminarDerivProfile Ω s p| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
            (f := fun p ↦ stripDerivQ h q p * φ p / laminarDerivProfile Ω s p) zero_le_one
      have hc_abs :
          ContinuousOn (fun p ↦ |stripDerivQ h q p * φ p / laminarDerivProfile Ω s p|)
            (Icc (0 : ℝ) 1) :=
        (((hslice_c hcwq).mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
          (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').abs
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (intervalIntegrable_const (c := Cμ * Mφ / mH * Real.exp (-μ * q))) fun p hp ↦ by
          have hd := (hdec_c1 q hq p hp).2.1
          have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
          rw [abs_div, abs_mul, abs_of_pos hHp_p]
          have hnum : |stripDerivQ h q p| * |φ p| ≤ Cμ * Real.exp (-μ * q) * Mφ :=
            mul_le_mul hd (hφ_bd p hp).1 (abs_nonneg _) (by positivity)
          have hdiv := div_le_div₀ (by positivity) hnum hmH_pos (hpmin hp)
          linarith [show Cμ * Real.exp (-μ * q) * Mφ / mH =
            Cμ * Mφ / mH * Real.exp (-μ * q) by ring]
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
      have h1 := mul_le_mul_of_nonneg_left (hnorm.trans hmono) (inv_pos.mpr hN₁_pos).le
      dsimp only [C_α0]; linarith
  -- Characteristic combinations p₊ = (α' - g₁) + lam α and p₋ = (α' - g₁) - lam α
  let pP : ℝ → ℝ := fun q ↦ (α' q - g₁ q) + lam * α q
  let pM : ℝ → ℝ := fun q ↦ (α' q - g₁ q) - lam * α q
  let FP : ℝ → ℝ := fun q ↦ Real.exp (-lam * q) * pP q
  let FP' : ℝ → ℝ := fun q ↦ Real.exp (-lam * q) * (lam * g₁ q - g₂ q)
  let FM : ℝ → ℝ := fun q ↦ Real.exp (lam * q) * pM q
  let FM' : ℝ → ℝ := fun q ↦ -Real.exp (lam * q) * (lam * g₁ q + g₂ q)
  have hFP_d : ∀ q, HasDerivAt FP (FP' q) q := fun q ↦ by
    have he : HasDerivAt (fun x ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * q)) q := by
      refine ((Real.hasDerivAt_exp (-lam * q)).scomp q
        ((hasDerivAt_id' q).const_mul (-lam))).congr_deriv ?_
      rw [smul_eq_mul]; ring
    have hp : HasDerivAt pP ((lam ^ 2 * α q - g₂ q) + lam * α' q) q :=
      (h2nd q).fun_add ((hα_d q).const_mul lam)
    exact (he.fun_mul hp).congr_deriv (by dsimp only [pP, FP']; ring)
  have hFM_d : ∀ q, HasDerivAt FM (FM' q) q := fun q ↦ by
    have he : HasDerivAt (fun x ↦ Real.exp (lam * x)) (lam * Real.exp (lam * q)) q := by
      refine ((Real.hasDerivAt_exp (lam * q)).scomp q
        ((hasDerivAt_id' q).const_mul lam)).congr_deriv ?_
      rw [smul_eq_mul]; ring
    have hp : HasDerivAt pM ((lam ^ 2 * α q - g₂ q) - lam * α' q) q :=
      (h2nd q).fun_sub ((hα_d q).const_mul lam)
    exact (he.fun_mul hp).congr_deriv (by dsimp only [pM, FM']; ring)
  have hFP'_cont : Continuous FP' :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hg₁_cont).sub hg₂_cont)
  have hFM'_cont : Continuous FM' :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.mul
      ((continuous_const.mul hg₁_cont).add hg₂_cont)
  have hFP_tend : Tendsto FP atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun q ↦
      ((1 + lam) * C_α0 + C_g) * Real.exp (-lam * q)) ?_ ?_
    · filter_upwards [eventually_ge_atTop Qμ] with q hq
      rw [Real.norm_eq_abs]
      dsimp only [FP, pP]
      rw [abs_mul, abs_of_pos (Real.exp_pos (-lam * q))]
      have ha := hα_bd q hq
      have hg := hg_bd q hq
      have hq_nn : 0 ≤ q := hQμ_nn.trans hq
      have heμ : Real.exp (-μ * q) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have heν : Real.exp (-ν * q) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hp_le : |(α' q - g₁ q) + lam * α q| ≤ (1 + lam) * C_α0 + C_g := by
        have h1 := abs_add_le (α' q - g₁ q) (lam * α q)
        have h2 := abs_sub (α' q) (g₁ q)
        rw [abs_mul, abs_of_pos hlam_pos] at h1
        have ha1 : |α q| ≤ C_α0 := by nlinarith only [ha.1, heμ, hCα0_pos]
        have ha2 : |α' q| ≤ C_α0 := by nlinarith only [ha.2, heμ, hCα0_pos]
        have hg1 : |g₁ q| ≤ C_g := by nlinarith only [hg.1, heν, hCg_pos]
        nlinarith only [h1, h2, ha1, ha2, hg1, hlam_pos]
      have hm := mul_le_mul_of_nonneg_left hp_le (Real.exp_pos (-lam * q)).le
      linarith
    · simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_pos))).const_mul
        ((1 + lam) * C_α0 + C_g)
  have hFP'_bd : ∀ t ≥ Qμ, |FP' t| ≤ ((lam + 1) * C_g) * Real.exp (-(ν + lam) * t) := by
    intro t ht
    dsimp only [FP']
    rw [abs_mul, abs_of_pos (Real.exp_pos (-lam * t))]
    have hg := hg_bd t ht
    have h1 := abs_sub (lam * g₁ t) (g₂ t)
    rw [abs_mul, abs_of_pos hlam_pos] at h1
    have h2 : |lam * g₁ t - g₂ t| ≤ (lam + 1) * C_g * Real.exp (-ν * t) := by
      nlinarith [hg.1, hg.2, hlam_pos]
    have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-lam * t)).le
    have hexp : Real.exp (-lam * t) * ((lam + 1) * C_g * Real.exp (-ν * t)) =
        ((lam + 1) * C_g) * Real.exp (-(ν + lam) * t) := by
      rw [show Real.exp (-lam * t) * ((lam + 1) * C_g * Real.exp (-ν * t)) =
        ((lam + 1) * C_g) * (Real.exp (-lam * t) * Real.exp (-ν * t)) by ring, ← Real.exp_add,
        show -lam * t + -ν * t = -(ν + lam) * t by ring]
    linarith
  have hFM'_bd : ∀ t ≥ Qμ, |FM' t| ≤ ((lam + 1) * C_g) * Real.exp (-(ν - lam) * t) := by
    intro t ht
    dsimp only [FM']
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (lam * t))]
    have hg := hg_bd t ht
    have h1 := abs_add_le (lam * g₁ t) (g₂ t)
    rw [abs_mul, abs_of_pos hlam_pos] at h1
    have h2 : |lam * g₁ t + g₂ t| ≤ (lam + 1) * C_g * Real.exp (-ν * t) := by
      nlinarith [hg.1, hg.2, hlam_pos]
    have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (lam * t)).le
    have hexp : Real.exp (lam * t) * ((lam + 1) * C_g * Real.exp (-ν * t)) =
        ((lam + 1) * C_g) * Real.exp (-(ν - lam) * t) := by
      rw [show Real.exp (lam * t) * ((lam + 1) * C_g * Real.exp (-ν * t)) =
        ((lam + 1) * C_g) * (Real.exp (lam * t) * Real.exp (-ν * t)) by ring, ← Real.exp_add,
        show lam * t + -ν * t = -(ν - lam) * t by ring]
    linarith
  have hpP_bd : ∀ q ≥ Qμ, |pP q| ≤ ((lam + 1) * C_g / (ν + lam)) * Real.exp (-ν * q) := by
    intro q hq
    have h1 := abs_le_of_hasDerivAt_exp_tendsto_zero hFP_d hFP'_cont hFP_tend
      (by linarith : 0 < ν + lam) (by positivity) hFP'_bd hq
    dsimp only [FP] at h1
    rw [abs_mul, abs_of_pos (Real.exp_pos (-lam * q))] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * q)).le
    have hlhs : Real.exp (lam * q) * (Real.exp (-lam * q) * |pP q|) = |pP q| := by
      rw [← mul_assoc, ← Real.exp_add, show lam * q + -lam * q = 0 by ring,
        Real.exp_zero, one_mul]
    have hrhs : Real.exp (lam * q) * (((lam + 1) * C_g / (ν + lam)) *
        Real.exp (-(ν + lam) * q)) = ((lam + 1) * C_g / (ν + lam)) * Real.exp (-ν * q) := by
      rw [show Real.exp (lam * q) * (((lam + 1) * C_g / (ν + lam)) * Real.exp (-(ν + lam) * q)) =
        ((lam + 1) * C_g / (ν + lam)) * (Real.exp (lam * q) * Real.exp (-(ν + lam) * q)) by ring,
        ← Real.exp_add, show lam * q + -(ν + lam) * q = -ν * q by ring]
    linarith
  obtain ⟨L, hL⟩ := exists_limit_of_hasDerivAt_exp_decay hFM_d hFM'_cont
    (sub_pos.mpr hν_gt) (by positivity) hFM'_bd
  have hpM_bd : ∀ q ≥ Qμ,
      |pM q - L * Real.exp (-lam * q)| ≤ ((lam + 1) * C_g / (ν - lam)) * Real.exp (-ν * q) := by
    intro q hq
    have h1 := hL q hq
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * q)).le
    have hlhs : Real.exp (-lam * q) * |FM q - L| = |pM q - L * Real.exp (-lam * q)| := by
      calc Real.exp (-lam * q) * |FM q - L|
          = |Real.exp (-lam * q)| * |FM q - L| := by rw [abs_of_pos (Real.exp_pos _)]
        _ = |Real.exp (-lam * q) * (FM q - L)| := (abs_mul _ _).symm
        _ = |pM q - L * Real.exp (-lam * q)| := by
            congr 1; dsimp only [FM]
            rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -lam * q + lam * q = 0 by ring,
              Real.exp_zero, one_mul, mul_comm L]
    have hrhs : Real.exp (-lam * q) * (((lam + 1) * C_g / (ν - lam)) *
        Real.exp (-(ν - lam) * q)) = ((lam + 1) * C_g / (ν - lam)) * Real.exp (-ν * q) := by
      rw [show Real.exp (-lam * q) * (((lam + 1) * C_g / (ν - lam)) * Real.exp (-(ν - lam) * q)) =
        ((lam + 1) * C_g / (ν - lam)) * (Real.exp (-lam * q) * Real.exp (-(ν - lam) * q)) by ring,
        ← Real.exp_add, show -lam * q + -(ν - lam) * q = -ν * q by ring]
    linarith
  let a : ℝ := -L / (2 * lam)
  let K1 : ℝ := (lam + 1) * C_g / (ν + lam)
  let K2 : ℝ := (lam + 1) * C_g / (ν - lam)
  let C_α : ℝ := (K1 + K2) / (2 * lam) + (K1 + K2) / 2 + C_g
  have hCα_pos : 0 < C_α := by
    have hK1 : 0 < K1 := div_pos (by positivity) (by linarith)
    have hK2 : 0 < K2 := div_pos (by positivity) (sub_pos.mpr hν_gt)
    dsimp only [C_α]; positivity
  refine ⟨a, C_α, Qμ, hCα_pos, hQμ_nn, fun q hq ↦ ?_⟩
  have hP := hpP_bd q hq
  have hM := hpM_bd q hq
  have hg := (hg_bd q hq).1
  have hK1_nn : 0 ≤ K1 := div_nonneg (by positivity) (by linarith)
  have hK2_nn : 0 ≤ K2 := div_nonneg (by positivity) (sub_pos.mpr hν_gt).le
  constructor
  · have hid : α q - a * Real.exp (-lam * q) =
        (pP q - (pM q - L * Real.exp (-lam * q))) / (2 * lam) := by
      dsimp only [pP, pM, a]; field_simp [hlam_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * lam)]
    have htri := abs_sub (pP q) (pM q - L * Real.exp (-lam * q))
    have hnum : |pP q - (pM q - L * Real.exp (-lam * q))| ≤ (K1 + K2) * Real.exp (-ν * q) := by
      dsimp only [K1, K2] at *; linarith
    have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ 2 * lam by positivity)
    rw [mul_div_right_comm] at hdiv
    have hle : (K1 + K2) / (2 * lam) ≤ C_α := by dsimp only [C_α]; linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  · have hid : α' q + lam * a * Real.exp (-lam * q) =
        (pP q + (pM q - L * Real.exp (-lam * q))) / 2 + g₁ q := by
      dsimp only [pP, pM, a]; field_simp [hlam_pos.ne']; ring
    rw [hid]
    have htri1 := abs_add_le ((pP q + (pM q - L * Real.exp (-lam * q))) / 2) (g₁ q)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1
    have htri2 := abs_add_le (pP q) (pM q - L * Real.exp (-lam * q))
    have hdiv : |pP q + (pM q - L * Real.exp (-lam * q))| / 2 ≤
        ((K1 + K2) / 2) * Real.exp (-ν * q) := by
      have hnum : |pP q + (pM q - L * Real.exp (-lam * q))| ≤
          (K1 + K2) * Real.exp (-ν * q) := by dsimp only [K1, K2] at *; linarith
      have hd := div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_div_right_comm] at hd; exact hd
    have hle : (K1 + K2) / 2 + C_g ≤ C_α := by
      dsimp only [C_α]
      have h0 : 0 ≤ (K1 + K2) / (2 * lam) := div_nonneg (by linarith) (by positivity)
      linarith
    have hsum : ((K1 + K2) / 2) * Real.exp (-ν * q) + C_g * Real.exp (-ν * q) ≤
        C_α * Real.exp (-ν * q) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    linarith


end PrincipalModeProjection

end WaterWave
