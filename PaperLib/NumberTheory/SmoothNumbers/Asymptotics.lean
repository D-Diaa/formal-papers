module

public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import PaperLib.NumberTheory.SmoothNumbers.Rankin

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dickman Two-Sided Bounds and Smooth Counting Asymptotics

This module develops asymptotic and extremal analytic properties of the Dickman--de Bruijn function
$\rho$ and $y$-smooth integer counts $\Psi(x, x^{1 / u})$:
* Hildebrand's auxiliary function `dickmanSigmaMinus` ($\sigma_-(u) := u \rho(u)$), its integral
  formula $\sigma_-(u) = \int_{u - 1}^u \rho(t)\,\mathrm{d}t$ for $u \ge 1$, strict antitonicity on
  $[1, \infty)$, global `1`-Lipschitz continuity of `dickmanRho`, the elementary Dickman lower bound
  $\rho(u) \ge c (e / (2 u \log u))^u$ ($u \ge 2$), and de Bruijn's upper bound
  $\rho(u) \le C (e^3 / (u \log u))^u$ ($u \ge 2$);
* Buchstab's greatest-prime-factor identity `Nat.card_smoothUpToReal_eq_add_sum_Ioc` for
  `Nat.smoothUpToReal`, the uniform quantitative Dickman--de Bruijn asymptotic
  $|\Psi(x, x^{1 / u}) - x \rho(u)| \le C_U x / \log x$ on compact $u \in [1, U]$, and the fixed-$u$
  limit $\Psi(x, x^{1 / u}) / x \to \rho(u)$ as $x \to \infty$.

## Main declarations

- `dickmanSigmaMinus`, `dickmanSigmaMinus_eq_integral`, `strictAntiOn_dickmanSigmaMinus`,
  `abs_dickmanRho_sub_le`: Hildebrand's $\sigma_-(u) = u \rho(u)$ and global `1`-Lipschitz
  continuity of `dickmanRho`
- `exists_dickmanRho_ge_rpow_div_mul_log`, `exists_dickmanRho_le_rpow_div_mul_log`: two-sided
  elementary de Bruijn bounds on `dickmanRho` for $u \ge 2$
- `Nat.card_smoothUpToReal_eq_add_sum_Ioc`,
  `Nat.exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le`,
  `Nat.tendsto_card_smoothUpToReal_div_atTop`,
  `Nat.tendsto_card_filter_smoothNumbers_div_atTop`: Buchstab greatest-prime-factor identity and
  smooth counting asymptotics
-/

@[expose] public section

open Filter Finset MeasureTheory intervalIntegral
open scoped Topology

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

/-! ### Hildebrand's Auxiliary Function `σ_-(u) = u ρ(u)` and Global `1`-Lipschitz Continuity -/

section DickmanSigmaMinusAndLipschitz

/-- Hildebrand's auxiliary Dickman function $\sigma_-(u) := u \rho(u)$. -/
noncomputable def dickmanSigmaMinus (u : ℝ) : ℝ :=
  u * dickmanRho u

/-- Explicit formula for `dickmanSigmaMinus`. -/
theorem dickmanSigmaMinus_def (u : ℝ) : dickmanSigmaMinus u = u * dickmanRho u :=
  rfl

@[simp, grind =]
theorem dickmanSigmaMinus_zero : dickmanSigmaMinus 0 = 0 := by
  simp [dickmanSigmaMinus]

@[simp, grind =]
theorem dickmanSigmaMinus_one : dickmanSigmaMinus 1 = 1 := by
  simp [dickmanSigmaMinus]

/-- For $u > 0$, `dickmanSigmaMinus u > 0`. -/
theorem dickmanSigmaMinus_pos {u : ℝ} (hu : 0 < u) : 0 < dickmanSigmaMinus u :=
  mul_pos hu (dickmanRho_pos u)

/-- For $u \ge 0$, `dickmanSigmaMinus u ≥ 0`. -/
theorem dickmanSigmaMinus_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ dickmanSigmaMinus u :=
  mul_nonneg hu (dickmanRho_nonneg u)

/-- `dickmanSigmaMinus` is continuous on $\mathbb{R}$. -/
theorem continuous_dickmanSigmaMinus : Continuous dickmanSigmaMinus :=
  continuous_id.mul continuous_dickmanRho

/-- For $u \ge 1$, $\sigma_-(u) = \int_{u - 1}^u \rho(t)\,\mathrm{d}t$. -/
theorem dickmanSigmaMinus_eq_integral {u : ℝ} (hu : 1 ≤ u) :
    dickmanSigmaMinus u = ∫ t in (u - 1)..u, dickmanRho t :=
  mul_dickmanRho_eq_integral hu

/-- `dickmanSigmaMinus` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_dickmanSigmaMinus : StrictAntiOn dickmanSigmaMinus (Set.Ici 1) := by
  intro a ha b hb hab
  rw [dickmanSigmaMinus_eq_integral ha, dickmanSigmaMinus_eq_integral hb]
  have hca : ∫ s in (0 : ℝ)..1, dickmanRho (s + (a - 1)) = ∫ t in (a - 1)..a, dickmanRho t := by
    simp
  have hcb : ∫ s in (0 : ℝ)..1, dickmanRho (s + (b - 1)) = ∫ t in (b - 1)..b, dickmanRho t := by
    simp
  rw [← hca, ← hcb]
  have hdiff : (∫ s in (0 : ℝ)..1, dickmanRho (s + (a - 1))) -
      ∫ s in (0 : ℝ)..1, dickmanRho (s + (b - 1)) =
      ∫ s in (0 : ℝ)..1, (dickmanRho (s + (a - 1)) - dickmanRho (s + (b - 1))) :=
    (intervalIntegral.integral_sub
      ((continuous_dickmanRho.comp (continuous_id.add continuous_const)).intervalIntegrable
        (μ := volume) _ _)
      ((continuous_dickmanRho.comp (continuous_id.add continuous_const)).intervalIntegrable
        (μ := volume) _ _)).symm
  have hpos : 0 < ∫ s in (0 : ℝ)..1, (dickmanRho (s + (a - 1)) - dickmanRho (s + (b - 1))) := by
    refine intervalIntegral.integral_pos zero_lt_one
      ((continuous_dickmanRho.comp (continuous_id.add continuous_const)).sub
        (continuous_dickmanRho.comp (continuous_id.add continuous_const))).continuousOn
      (fun s _ ↦ sub_nonneg.mpr (antitone_dickmanRho (by linarith)))
      ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [add_sub_cancel]
    exact sub_pos.mpr (strictAntiOn_dickmanRho ha hb hab)
  linarith

/-- `dickmanSigmaMinus` is antitone on $[1, \infty)$. -/
theorem antitoneOn_dickmanSigmaMinus : AntitoneOn dickmanSigmaMinus (Set.Ici 1) :=
  strictAntiOn_dickmanSigmaMinus.antitoneOn

/-- For every real $u$, `dickmanSigmaMinus u ≤ 1`. -/
theorem dickmanSigmaMinus_le_one (u : ℝ) : dickmanSigmaMinus u ≤ 1 := by
  by_cases hu1 : 1 ≤ u
  · simpa using antitoneOn_dickmanSigmaMinus (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu1) hu1
  · push Not at hu1
    by_cases hu0 : u ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hu0 (dickmanRho_nonneg u)).trans zero_le_one
    · rw [dickmanSigmaMinus_def, dickmanRho_of_le_one hu1.le, mul_one]; exact hu1.le

/-- Global `1`-Lipschitz bound on the Dickman--de Bruijn function:
$|\rho(a) - \rho(b)| \le |a - b|$ for all $a, b \in \mathbb{R}$. -/
theorem abs_dickmanRho_sub_le (a b : ℝ) : |dickmanRho a - dickmanRho b| ≤ |a - b| := by
  suffices hmono : ∀ x y : ℝ, x ≤ y → dickmanRho x - dickmanRho y ≤ y - x by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (antitone_dickmanRho hab)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hmono a b hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (antitone_dickmanRho hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hmono b a hba
  intro x y hxy
  by_cases hy1 : y ≤ 1
  · rw [dickmanRho_of_le_one (hxy.trans hy1), dickmanRho_of_le_one hy1]; linarith
  · push Not at hy1
    have h1_le : ∀ z w : ℝ, 1 ≤ z → z ≤ w → dickmanRho z - dickmanRho w ≤ w - z := by
      intro z w hz1 hzw
      have hz0 : 0 < z := zero_lt_one.trans_le hz1
      have hw0 : 0 < w := hz0.trans_le hzw
      rw [dickmanRho_eq_one_sub_integral hz1, dickmanRho_eq_one_sub_integral (hz1.trans hzw)]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_dickmanRho_sub_one_div zero_lt_one hz0)
        (intervalIntegrable_dickmanRho_sub_one_div hz0 hw0)
      have hbound : ∫ t in z..w, dickmanRho (t - 1) / t ≤ ∫ _t in z..w, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hzw (intervalIntegrable_dickmanRho_sub_one_div hz0 hw0)
          intervalIntegrable_const fun t ht ↦
            (div_le_one (zero_lt_one.trans_le (hz1.trans ht.1))).mpr
              ((dickmanRho_le_one _).trans (hz1.trans ht.1))
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hbound
      linarith
    by_cases hx1 : 1 ≤ x
    · exact h1_le x y hx1 hxy
    · push Not at hx1
      rw [dickmanRho_of_le_one hx1.le, ← dickmanRho_one]
      linarith [h1_le 1 y le_rfl hy1.le]

end DickmanSigmaMinusAndLipschitz

/-! ### Elementary Two-Sided de Bruijn Bounds on `dickmanRho` -/

section DickmanTwoSidedBounds

private lemma integral_exp_mul_zero_one {L : ℝ} (hL : 0 < L) :
    ∫ s in (0 : ℝ)..1, Real.exp (s * L) = (Real.exp L - 1) / L := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp (x * L) / L) (Real.exp (s * L)) s := fun s _ ↦ by
    convert ((hasDerivAt_id' s).mul_const L).exp.div_const L using 1
    field_simp [hL.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
  simp [sub_div]

private noncomputable def dickmanLowerExp (t : ℝ) : ℝ :=
  t * Real.log (2 * t * Real.log t) - t

private noncomputable def dickmanLowerDeriv (t : ℝ) : ℝ :=
  Real.log (2 * t * Real.log t) + (Real.log t)⁻¹

private lemma hasDerivAt_dickmanLowerExp {t : ℝ} (ht : 1 < t) :
    HasDerivAt dickmanLowerExp (dickmanLowerDeriv t) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hinner_pos : 0 < 2 * t * Real.log t := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.log x) (2 * Real.log t + 2) t := by
    convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).mul (Real.hasDerivAt_log ht0.ne') using 1
    field_simp [ht0.ne']
  refine (((hasDerivAt_id' t).mul (hinner.log hinner_pos.ne')).sub
    (hasDerivAt_id' t)).congr_deriv ?_
  dsimp [dickmanLowerDeriv]; field_simp [ht0.ne', hlog_pos.ne']; ring

private lemma monotoneOn_dickmanLowerDeriv :
    MonotoneOn dickmanLowerDeriv (Set.Ici (Real.exp 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have ha0 : 0 < a := (zero_lt_one.trans he1).trans_le ha
  have hb0 : 0 < b := (zero_lt_one.trans he1).trans_le hb
  have hla1 : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hlb1 : 1 ≤ Real.log b := hla1.trans hlab
  have hlog2a : Real.log (2 * a * Real.log a) =
      Real.log 2 + Real.log a + Real.log (Real.log a) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero ha0.ne']
  have hlog2b : Real.log (2 * b * Real.log b) =
      Real.log 2 + Real.log b + Real.log (Real.log b) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero hb0.ne']
  have hll : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (zero_lt_one.trans_le hla1) hlab
  have hdiff : (Real.log b + (Real.log b)⁻¹) - (Real.log a + (Real.log a)⁻¹) =
      (Real.log b - Real.log a) * (1 - 1 / (Real.log a * Real.log b)) := by
    have hla_ne : Real.log a ≠ 0 := (zero_lt_one.trans_le hla1).ne'
    have hlb_ne : Real.log b ≠ 0 := (zero_lt_one.trans_le hlb1).ne'
    field_simp [hla_ne, hlb_ne]; ring
  have hfac : 0 ≤ 1 - 1 / (Real.log a * Real.log b) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hla1 hlb1) (by positivity))
  dsimp [dickmanLowerDeriv]; linarith [mul_nonneg (sub_nonneg.mpr hlab) hfac]

private lemma integral_exp_neg_dickmanLowerExp_gt {u : ℝ} (hu : 9 ≤ u) :
    u * Real.exp (-dickmanLowerExp u) < ∫ t in (u - 1)..u, Real.exp (-dickmanLowerExp t) := by
  have he_lt_3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  set w : ℝ := u - 1
  have hw8 : 8 ≤ w := by dsimp [w]; linarith
  have hw_pos : 0 < w := by linarith
  have hlog8 : 3 * Real.log 2 = Real.log 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  set y : ℝ := Real.log w
  have hy_lo : (2.079 : ℝ) < y := by
    have := Real.log_le_log (by norm_num) hw8; linarith [Real.log_two_gt_d9]
  have hy_pos : 0 < y := by linarith
  have hlogy_le : Real.log y ≤ y / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (half_pos hy_pos)
    rw [Real.log_div hy_pos.ne' two_ne_zero] at h; linarith
  set L : ℝ := Real.log (2 * w * y)
  have h2wy_pos : 0 < 2 * w * y := by positivity
  have hL_eq : L = Real.log 2 + y + Real.log y := by
    dsimp [L]; rw [Real.log_mul (by positivity) hy_pos.ne', Real.log_mul two_ne_zero hw_pos.ne']
  have hL_pos : 0 < L := Real.log_pos (by nlinarith)
  have hL_gt : u < (Real.exp L - 1) / L := by
    rw [lt_div_iff₀ hL_pos, Real.exp_log h2wy_pos]
    have hL_ub : L ≤ (3 / 2) * y + 2 * Real.log 2 - 1 := by linarith
    have huw : u = w + 1 := by dsimp [w]; ring
    rw [huw]
    have hprod := mul_le_mul_of_nonneg_left hL_ub (by linarith : 0 ≤ w + 1)
    nlinarith [Real.log_two_lt_d9]
  let G : ℝ → ℝ := fun x ↦ Real.exp (-dickmanLowerExp (max 2 x))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun x ↦ ?_))
    exact (hasDerivAt_dickmanLowerExp
      (lt_of_lt_of_le one_lt_two (le_max_left 2 x))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hcomp : ∫ s in (0 : ℝ)..1, G (u - s) =
      ∫ t in (u - 1)..u, Real.exp (-dickmanLowerExp t) := by
    have hc : ∫ s in (0 : ℝ)..1, G (u - s) = ∫ t in (u - 1)..u, G t := by
      simp [intervalIntegral.integral_comp_sub_left G u (a := 0) (b := 1)]
    rw [hc]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
  rw [← hcomp]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-dickmanLowerExp u) * Real.exp (s * L) ≤ G (u - s) := by
    rintro s ⟨hs0, hs1⟩
    simp only [G, max_eq_right (by linarith : 2 ≤ u - s)]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hcont : ContinuousOn dickmanLowerExp (Set.Icc (u - s) u) := fun x hx ↦
        (hasDerivAt_dickmanLowerExp (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo (u - s) u,
          HasDerivAt dickmanLowerExp (dickmanLowerDeriv x) x := fun x hx ↦
        hasDerivAt_dickmanLowerExp (by linarith [hx.1])
      obtain ⟨ξ, ⟨hξ1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope dickmanLowerExp dickmanLowerDeriv
        (by linarith : u - s < u) hcont hdiff
      rw [show u - (u - s) = s by ring, eq_div_iff hs_pos.ne'] at hslope
      have hξ_ge := monotoneOn_dickmanLowerDeriv (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith)) (by linarith : u - 1 ≤ ξ)
      have hL_le : L ≤ dickmanLowerDeriv (u - 1) := by
        dsimp [dickmanLowerDeriv, L, w, y]
        linarith [inv_pos.mpr (Real.log_pos (by linarith : 1 < u - 1))]
      nlinarith
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-dickmanLowerExp u) * Real.exp (s * L)) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul
      _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ G (u - s)) volume 0 1 :=
    (hG_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_zero_one hL_pos] at hmono_int
  nlinarith [mul_lt_mul_of_pos_left hL_gt (Real.exp_pos (-dickmanLowerExp u))]

/-- **Dickman lower bound**: there exists an absolute constant $c > 0$ such that for every
$u \ge 2$,
$$c \left(\frac{e}{2 u \log u}\right)^u \le \rho(u).$$ -/
theorem exists_dickmanRho_ge_rpow_div_mul_log :
    ∃ c > 0, ∀ u : ℝ, 2 ≤ u →
      c * (Real.exp 1 / (2 * u * Real.log u)) ^ u ≤ dickmanRho u := by
  let G : ℝ → ℝ := fun u ↦ Real.exp (-dickmanLowerExp (max 2 u))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun u ↦ ?_))
    exact (hasDerivAt_dickmanLowerExp
      (lt_of_lt_of_le one_lt_two (le_max_left 2 u))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hG_pos : ∀ u : ℝ, 0 < G u := fun _ ↦ Real.exp_pos _
  have hrat_cont : Continuous (fun u : ℝ ↦ dickmanRho u / G u) :=
    continuous_dickmanRho.div hG_cont fun u ↦ (hG_pos u).ne'
  obtain ⟨u_min, _, hu_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (2 : ℝ) ≤ 9)) hrat_cont.continuousOn
  set c₁ : ℝ := dickmanRho u_min / G u_min
  have hc₁_pos : 0 < c₁ := div_pos (dickmanRho_pos u_min) (hG_pos u_min)
  set c : ℝ := c₁ / 2
  have hc_pos : 0 < c := half_pos hc₁_pos
  refine ⟨c, hc_pos, fun U hU2 ↦ ?_⟩
  have hrpow : (Real.exp 1 / (2 * U * Real.log U)) ^ U = G U := by
    have hU0 : 0 < U := by linarith
    have hlog : 0 < Real.log U := Real.log_pos (by linarith)
    have hden : 0 < 2 * U * Real.log U := by positivity
    rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos 1) hden),
      Real.log_div (Real.exp_pos 1).ne' hden.ne', Real.log_exp]
    simp only [G, max_eq_right hU2, dickmanLowerExp]; congr 1; ring
  rw [hrpow]
  have hbase : ∀ u ∈ Set.Icc (2 : ℝ) 9, c * G u < dickmanRho u := fun u hu ↦
    (lt_div_iff₀ (hG_pos u)).mp ((half_lt_self hc₁_pos).trans_le (hu_min hu))
  by_cases hU9 : U ≤ 9
  · exact (hbase U ⟨hU2, hU9⟩).le
  · push Not at hU9
    by_contra hbad; push Not at hbad
    let T : Set ℝ := Set.Icc 2 U ∩ {u : ℝ | dickmanRho u ≤ c * G u}
    obtain ⟨u₀, ⟨⟨hu₀2, hu₀U⟩, hu₀_le⟩, hu₀_min⟩ :=
      (isCompact_Icc.inter_right
        (isClosed_le continuous_dickmanRho (continuous_const.mul hG_cont))).exists_isMinOn
        ⟨U, ⟨hU2, le_rfl⟩, hbad.le⟩ continuous_id.continuousOn
    have hu₀_le' : dickmanRho u₀ ≤ c * G u₀ := hu₀_le
    have hu₀_gt9 : 9 < u₀ := by
      by_contra hle9; push Not at hle9
      exact (hbase u₀ ⟨hu₀2, hle9⟩).not_ge hu₀_le'
    have hIco : ∀ t ∈ Set.Ico (u₀ - 1) u₀, c * G t ≤ dickmanRho t := by
      rintro t ⟨ht1, ht2⟩
      by_contra hlt; push Not at hlt
      have htT : t ∈ T := ⟨⟨by linarith, ht2.le.trans hu₀U⟩, hlt.le⟩
      exact ht2.not_ge (hu₀_min htT)
    have hprev : ∀ t ∈ Set.Icc (u₀ - 1) u₀, c * G t ≤ dickmanRho t := by
      rw [← closure_Ico (by linarith : u₀ - 1 ≠ u₀)]
      exact isClosed_le (continuous_const.mul hG_cont) continuous_dickmanRho
        |>.closure_subset_iff.mpr hIco
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ c * G t) volume (u₀ - 1) u₀ :=
      (continuous_const.mul hG_cont).intervalIntegrable _ _
    have hint_ge := intervalIntegral.integral_mono_on (by linarith) hint1
      (continuous_dickmanRho.intervalIntegrable (μ := volume) _ _) hprev
    have hG_Icc : ∫ t in (u₀ - 1)..u₀, G t =
        ∫ t in (u₀ - 1)..u₀, Real.exp (-dickmanLowerExp t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
    have hstrict := integral_exp_neg_dickmanLowerExp_gt hu₀_gt9.le
    have hG_u0 : G u₀ = Real.exp (-dickmanLowerExp u₀) := by
      simp [G, max_eq_right (by linarith : 2 ≤ u₀)]
    rw [← hG_Icc, ← hG_u0] at hstrict
    rw [intervalIntegral.integral_const_mul,
      ← mul_dickmanRho_eq_integral (by linarith : 1 ≤ u₀)] at hint_ge
    have : c * (u₀ * G u₀) < u₀ * dickmanRho u₀ :=
      (mul_lt_mul_of_pos_left hstrict hc_pos).trans_le hint_ge
    nlinarith

private noncomputable def dickmanUpperExp (t : ℝ) : ℝ :=
  t * Real.log (t * Real.log t) - 3 * t

private noncomputable def dickmanUpperDeriv (t : ℝ) : ℝ :=
  Real.log (t * Real.log t) + (Real.log t)⁻¹ - 2

private lemma hasDerivAt_dickmanUpperExp {t : ℝ} (ht : 1 < t) :
    HasDerivAt dickmanUpperExp (dickmanUpperDeriv t) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hinner_pos : 0 < t * Real.log t := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
    convert (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne') using 1
    field_simp [ht0.ne']
  refine (((hasDerivAt_id' t).mul (hinner.log hinner_pos.ne')).sub
    ((hasDerivAt_id' t).const_mul (3 : ℝ))).congr_deriv ?_
  dsimp [dickmanUpperDeriv]; field_simp [ht0.ne', hlog_pos.ne']; ring

private lemma integral_exp_neg_dickmanUpperExp_lt {u : ℝ} (hu : 16 ≤ u) :
    ∫ t in (u - 1)..u, Real.exp (-dickmanUpperExp t) < u * Real.exp (-dickmanUpperExp u) := by
  have he_gt_2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog16 : 4 * Real.log 2 = Real.log 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlogu_gt_e : Real.exp 1 < Real.log u := by
    have := Real.log_le_log (by norm_num) hu
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hlogu_pos : 0 < Real.log u := (Real.exp_pos 1).trans hlogu_gt_e
  have hll_gt_1 : 1 < Real.log (Real.log u) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) hlogu_gt_e
  set L : ℝ := Real.log (u * Real.log u / Real.exp 1)
  have hu_pos : 0 < u := by linarith
  have hL_eq : L = Real.log u + Real.log (Real.log u) - 1 := by
    dsimp [L]
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul hu_pos.ne' hlogu_pos.ne', Real.log_exp]
  have hL_gt_logu : Real.log u < L := by linarith
  have hL_pos : 0 < L := hlogu_pos.trans hL_gt_logu
  let G : ℝ → ℝ := fun x ↦ Real.exp (-dickmanUpperExp (max 2 x))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun x ↦ ?_))
    exact (hasDerivAt_dickmanUpperExp
      (lt_of_lt_of_le one_lt_two (le_max_left 2 x))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hcomp : ∫ s in (0 : ℝ)..1, G (u - s) =
      ∫ t in (u - 1)..u, Real.exp (-dickmanUpperExp t) := by
    have hc : ∫ s in (0 : ℝ)..1, G (u - s) = ∫ t in (u - 1)..u, G t := by
      simp [intervalIntegral.integral_comp_sub_left G u (a := 0) (b := 1)]
    rw [hc]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
  rw [← hcomp]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      G (u - s) ≤ Real.exp (-dickmanUpperExp u) * Real.exp (s * L) := by
    rintro s ⟨hs0, hs1⟩
    simp only [G, max_eq_right (by linarith : 2 ≤ u - s)]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hcont : ContinuousOn dickmanUpperExp (Set.Icc (u - s) u) := fun x hx ↦
        (hasDerivAt_dickmanUpperExp (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo (u - s) u,
          HasDerivAt dickmanUpperExp (dickmanUpperDeriv x) x := fun x hx ↦
        hasDerivAt_dickmanUpperExp (by linarith [hx.1])
      obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope dickmanUpperExp dickmanUpperDeriv
        (by linarith : u - s < u) hcont hdiff
      rw [show u - (u - s) = s by ring, eq_div_iff hs_pos.ne'] at hslope
      have hξ_ge_e : Real.exp 1 ≤ ξ := by linarith [Real.exp_one_lt_d9]
      have hlξ_ge1 : 1 ≤ Real.log ξ := by simpa using Real.log_le_log (Real.exp_pos 1) hξ_ge_e
      have hinv_le : (Real.log ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlξ_ge1
      have hlξ_le : Real.log ξ ≤ Real.log u := Real.log_le_log (by linarith) hξ2.le
      have hllξ_le : Real.log (Real.log ξ) ≤ Real.log (Real.log u) :=
        Real.log_le_log (zero_lt_one.trans_le hlξ_ge1) hlξ_le
      have hderiv_le : dickmanUpperDeriv ξ ≤ L := by
        dsimp [dickmanUpperDeriv]
        rw [Real.log_mul (by linarith) (zero_lt_one.trans_le hlξ_ge1).ne', hL_eq]; linarith
      nlinarith
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ G (u - s)) volume 0 1 :=
    (hG_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-dickmanUpperExp u) * Real.exp (s * L)) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul
      _).intervalIntegrable _ _
  have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_zero_one hL_pos] at hmono_int
  have hdiv_lt : (Real.exp L - 1) / L < u := by
    rw [div_lt_iff₀ hL_pos, Real.exp_log (by positivity : 0 < u * Real.log u / Real.exp 1)]
    have h1 := _root_.div_lt_self
      (by positivity : 0 < u * Real.log u) (by linarith : 1 < Real.exp 1)
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left hdiv_lt (Real.exp_pos (-dickmanUpperExp u))]

/-- **De Bruijn upper bound on `dickmanRho`**: there exists an absolute constant $C > 0$ such that
for every $u \ge 2$,
$$\rho(u) \le C \left(\frac{e^3}{u \log u}\right)^u.$$ -/
theorem exists_dickmanRho_le_rpow_div_mul_log :
    ∃ C > 0, ∀ u : ℝ, 2 ≤ u →
      dickmanRho u ≤ C * (Real.exp 3 / (u * Real.log u)) ^ u := by
  let G : ℝ → ℝ := fun u ↦ Real.exp (-dickmanUpperExp (max 2 u))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun u ↦ ?_))
    exact (hasDerivAt_dickmanUpperExp
      (lt_of_lt_of_le one_lt_two (le_max_left 2 u))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hG_pos : ∀ u : ℝ, 0 < G u := fun _ ↦ Real.exp_pos _
  have hrat_cont : Continuous (fun u : ℝ ↦ dickmanRho u / G u) :=
    continuous_dickmanRho.div hG_cont fun u ↦ (hG_pos u).ne'
  obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (2 : ℝ) ≤ 16)) hrat_cont.continuousOn
  set C₁ : ℝ := dickmanRho u_max / G u_max
  have hC₁_pos : 0 < C₁ := div_pos (dickmanRho_pos u_max) (hG_pos u_max)
  set C : ℝ := 2 * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun U hU2 ↦ ?_⟩
  have hrpow : (Real.exp 3 / (U * Real.log U)) ^ U = G U := by
    have hU0 : 0 < U := by linarith
    have hlog : 0 < Real.log U := Real.log_pos (by linarith)
    have hden : 0 < U * Real.log U := by positivity
    rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos 3) hden),
      Real.log_div (Real.exp_pos 3).ne' hden.ne', Real.log_exp]
    simp only [G, max_eq_right hU2, dickmanUpperExp]; congr 1; ring
  rw [hrpow]
  have hbase : ∀ u ∈ Set.Icc (2 : ℝ) 16, dickmanRho u < C * G u := fun u hu ↦ by
    have hle : dickmanRho u / G u ≤ C₁ := hu_max hu
    exact (div_lt_iff₀ (hG_pos u)).mp (hle.trans_lt (by linarith))
  by_cases hU16 : U ≤ 16
  · exact (hbase U ⟨hU2, hU16⟩).le
  · push Not at hU16
    by_contra hbad; push Not at hbad
    let T : Set ℝ := Set.Icc 2 U ∩ {u : ℝ | C * G u ≤ dickmanRho u}
    obtain ⟨u₀, ⟨⟨hu₀2, hu₀U⟩, hu₀_ge⟩, hu₀_min⟩ :=
      (isCompact_Icc.inter_right
        (isClosed_le (continuous_const.mul hG_cont) continuous_dickmanRho)).exists_isMinOn
        ⟨U, ⟨hU2, le_rfl⟩, hbad.le⟩ continuous_id.continuousOn
    have hu₀_ge' : C * G u₀ ≤ dickmanRho u₀ := hu₀_ge
    have hu₀_gt16 : 16 < u₀ := by
      by_contra hle16; push Not at hle16
      exact (hbase u₀ ⟨hu₀2, hle16⟩).not_ge hu₀_ge'
    have hIco : ∀ t ∈ Set.Ico (u₀ - 1) u₀, dickmanRho t ≤ C * G t := by
      rintro t ⟨ht1, ht2⟩
      by_contra hgt; push Not at hgt
      have htT : t ∈ T := ⟨⟨by linarith, ht2.le.trans hu₀U⟩, hgt.le⟩
      exact ht2.not_ge (hu₀_min htT)
    have hprev : ∀ t ∈ Set.Icc (u₀ - 1) u₀, dickmanRho t ≤ C * G t := by
      rw [← closure_Ico (by linarith : u₀ - 1 ≠ u₀)]
      exact isClosed_le continuous_dickmanRho (continuous_const.mul hG_cont)
        |>.closure_subset_iff.mpr hIco
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ C * G t) volume (u₀ - 1) u₀ :=
      (continuous_const.mul hG_cont).intervalIntegrable _ _
    have hint_le := intervalIntegral.integral_mono_on (by linarith)
      (continuous_dickmanRho.intervalIntegrable (μ := volume) _ _) hint2 hprev
    have hG_Icc : ∫ t in (u₀ - 1)..u₀, G t =
        ∫ t in (u₀ - 1)..u₀, Real.exp (-dickmanUpperExp t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
    have hstrict := integral_exp_neg_dickmanUpperExp_lt hu₀_gt16.le
    have hG_u0 : G u₀ = Real.exp (-dickmanUpperExp u₀) := by
      simp [G, max_eq_right (by linarith : 2 ≤ u₀)]
    rw [← hG_Icc, ← hG_u0] at hstrict
    rw [intervalIntegral.integral_const_mul,
      ← mul_dickmanRho_eq_integral (by linarith : 1 ≤ u₀)] at hint_le
    have : u₀ * dickmanRho u₀ < C * (u₀ * G u₀) :=
      hint_le.trans_lt (mul_lt_mul_of_pos_left hstrict hC_pos)
    nlinarith

end DickmanTwoSidedBounds

/-! ### Buchstab Greatest-Prime-Factor Identity and Smooth Counting Asymptotics -/

section SmoothCountingAsymptotics

namespace Nat

/-- **Buchstab greatest-prime-factor identity for `Nat.smoothUpToReal`**: for $x \in \mathbb{R}$
and $1 \le y \le z$, classifying integers in $\mathcal{S}(x, z) \setminus \mathcal{S}(x, y)$ by
their greatest prime factor $p \in (\lfloor y \rfloor_+, \lfloor z \rfloor_+]$ yields
$$|\mathcal{S}(x, z)| = |\mathcal{S}(x, y)|
  + \sum_{\substack{y < p \le z \\ p\text{ prime}}} |\mathcal{S}(x / p, p)|.$$ -/
theorem card_smoothUpToReal_eq_add_sum_Ioc (x : ℝ) {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    (Nat.smoothUpToReal x z).card =
      (Nat.smoothUpToReal x y).card +
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (Nat.smoothUpToReal (x / p) p).card := by
  have hz1 : 1 ≤ z := hy.trans hyz
  have hsub : Nat.smoothUpToReal x y ⊆ Nat.smoothUpToReal x z := fun n hn ↦ by
    rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hy] at hn
    exact (Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hz1).mpr ⟨hn.1, hn.2.1, hn.2.2.trans hyz⟩
  rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
  congr 1
  set P := (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
  have hpart : Nat.smoothUpToReal x z \ Nat.smoothUpToReal x y =
      P.biUnion (fun p ↦ (Nat.smoothUpToReal (x / p) p).image (p * ·)) := by
    ext n
    simp only [Finset.mem_sdiff, Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hz1,
      Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hy, Finset.mem_biUnion, Finset.mem_image, P,
      Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, hnx, hnz⟩, hnoty⟩
      have hy_lt : y < (n.maxPrimeFac : ℝ) := by
        by_contra hle; push Not at hle; exact hnoty ⟨hn1, hnx, hle⟩
      have hn_gt1 : 1 < n := by
        by_contra hle1; have h1 : n = 1 := by omega
        subst h1; simp at hy_lt; linarith
      set p := n.maxPrimeFac
      have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn_gt1
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      have hp_dvd : p ∣ n := Nat.maxPrimeFac_dvd
      refine ⟨p, ⟨⟨(Nat.floor_lt (zero_le_one.trans hy)).mpr hy_lt,
        (Nat.le_floor_iff (zero_le_one.trans hz1)).mpr hnz⟩, hp_prime⟩, n / p, ?_,
        Nat.mul_div_cancel' hp_dvd⟩
      rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by exact_mod_cast hp_prime.one_lt.le)]
      have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn1 hp_dvd) hp_prime.pos
      have hmul_eq : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hp_dvd
      refine ⟨hdiv_pos, (le_div_iff₀ hp_pos).mpr (by linarith), ?_⟩
      exact_mod_cast (show (n / p).maxPrimeFac ≤ p by
        by_cases hm1 : n / p = 1
        · rw [hm1]; simp [hp_prime.one_lt.le]
        · exact Nat.le_maxPrimeFac (by omega) (Nat.prime_maxPrimeFac_of_one_lt (by omega))
            (dvd_trans Nat.maxPrimeFac_dvd (Nat.div_dvd_of_dvd hp_dvd)))
    · rintro ⟨p, ⟨⟨hyp, hpz⟩, hp_prime⟩, m, hm, rfl⟩
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hp1] at hm
      rcases hm with ⟨hm1, hmx, hmp⟩
      have hgpf : (p * m).maxPrimeFac = p := by
        rw [Nat.maxPrimeFac_mul hp_prime.ne_zero (by omega), hp_prime.maxPrimeFac_eq_self]
        exact max_eq_left (by exact_mod_cast hmp)
      have hpmx : ((p * m : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul]; exact (le_div_iff₀' hp_pos).mp hmx
      have hyp' : y < (p : ℝ) := (Nat.floor_lt (zero_le_one.trans hy)).mp hyp
      have hpz' : (p : ℝ) ≤ z := (Nat.le_floor_iff (zero_le_one.trans hz1)).mp hpz
      refine ⟨⟨Nat.mul_pos hp_prime.pos hm1, hpmx, ?_⟩, fun h ↦ ?_⟩
      · rw [hgpf]; exact hpz'
      · have hle := h.2.2; rw [hgpf] at hle; linarith
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p hp ↦ Finset.card_image_of_injective _ ?_
    exact mul_right_injective₀ (Finset.mem_filter.mp hp).2.ne_zero
  · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ n hn
    rcases Finset.mem_image.mp (hs₁ hn) with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp (hs₂ hn) with ⟨m₂, hm₂, heq⟩
    have hp₁_pr := (Finset.mem_filter.mp hp₁).2
    have hp₂_pr := (Finset.mem_filter.mp hp₂).2
    rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by exact_mod_cast hp₁_pr.one_lt.le)] at hm₁
    rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by exact_mod_cast hp₂_pr.one_lt.le)] at hm₂
    have hg1 : (p₁ * m₁).maxPrimeFac = p₁ := by
      rw [Nat.maxPrimeFac_mul hp₁_pr.ne_zero (by omega), hp₁_pr.maxPrimeFac_eq_self]
      exact max_eq_left (by exact_mod_cast hm₁.2.2)
    have hg2 : (p₂ * m₂).maxPrimeFac = p₂ := by
      rw [Nat.maxPrimeFac_mul hp₂_pr.ne_zero (by omega), hp₂_pr.maxPrimeFac_eq_self]
      exact max_eq_left (by exact_mod_cast hm₂.2.2)
    exact False.elim (hne (hg1.symm.trans ((congrArg Nat.maxPrimeFac heq.symm).trans hg2)))

private lemma primeCounting_floor_le_six_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 6 * x / Real.log x := by
  have hx1 : 1 < x := one_lt_two.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlog_sqrt : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  have hsqrt_le : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlogx]
    have hsq : 0 < √x := Real.sqrt_pos.mpr hx0
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [hlog_sqrt] at h1
    have h3 : √x * Real.log x ≤ √x * (2 * √x) := mul_le_mul_of_nonneg_left (by linarith) hsq.le
    rwa [← mul_assoc, mul_comm √x 2, mul_assoc, Real.mul_self_sqrt hx0.le] at h3
  have hterm1 : Real.log 4 * x / Real.log √x ≤ 4 * x / Real.log x := by
    rw [hlog_sqrt, div_div_eq_mul_div, show Real.log 4 * x * 2 = (2 * Real.log 4) * x by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0.le) hlogx.le
  have hsum : 4 * x / Real.log x + 2 * x / Real.log x = 6 * x / Real.log x := by ring
  linarith

private lemma sum_Ioc_filter_prime_inv_eq_sub {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a := by
  rw [EulerProduct.mertensSecondSum_eq b, EulerProduct.mertensSecondSum_eq a]
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hab), hp.2⟩
  rw [← Finset.sum_sdiff hsub]
  have heq : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hnot⟩
      exact ⟨⟨by_contra fun hle ↦ hnot ⟨by omega, hp⟩, hpb⟩, hp⟩
    · rintro ⟨⟨hap, hpb⟩, hp⟩
      exact ⟨⟨hpb, hp⟩, fun h ↦ by omega⟩
  rw [heq]; ring

private lemma abs_sum_Ioc_prime_inv_sub_log_div_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      30 / Real.log a := by
  have hb : 2 ≤ b := ha.trans hab
  have hla : 0 < Real.log a := Real.log_pos (one_lt_two.trans_le ha)
  have hlb : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  rw [sum_Ioc_filter_prime_inv_eq_sub hab]
  have h1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le ha
  have h2 := (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hb).trans
    (div_le_div_of_nonneg_left (by norm_num) hla hlb)
  have hid : (EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a) -
      (Real.log (Real.log b) - Real.log (Real.log a)) =
      (EulerProduct.mertensSecondSum b - Real.log (Real.log b) -
        EulerProduct.meisselMertensConstant) -
      (EulerProduct.mertensSecondSum a - Real.log (Real.log a) -
        EulerProduct.meisselMertensConstant) := by ring
  rw [hid]
  linarith [abs_sub_le_add_abs
    (EulerProduct.mertensSecondSum b - Real.log (Real.log b) - EulerProduct.meisselMertensConstant)
    (EulerProduct.mertensSecondSum a - Real.log (Real.log a) - EulerProduct.meisselMertensConstant),
    show 15 / Real.log a + 15 / Real.log a = 30 / Real.log a by ring]

private lemma abs_card_smoothUpToReal_sub_le_of_le_two {u x : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2)
    (hx : 2 ≤ x) :
    |((Nat.smoothUpToReal x (x ^ (1 / u))).card : ℝ) - x * dickmanRho u| ≤
      70 * x / Real.log x := by
  have hx1 : 1 < x := one_lt_two.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  by_cases hsmall : x < Real.exp 4
  · have hlog_le : Real.log x ≤ 4 := by simpa using Real.log_le_log hx0 hsmall.le
    have hcard_le : ((Nat.smoothUpToReal x (x ^ (1 / u))).card : ℝ) ≤ x := by
      calc ((Nat.smoothUpToReal x (x ^ (1 / u))).card : ℝ)
          ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ x := by simp [Nat.floor_le hx0.le]
    have hcard_nn : 0 ≤ ((Nat.smoothUpToReal x (x ^ (1 / u))).card : ℝ) := by positivity
    have hrho_nn : 0 ≤ x * dickmanRho u := mul_nonneg hx0.le (dickmanRho_nonneg u)
    have hrho_le : x * dickmanRho u ≤ x := mul_le_of_le_one_right hx0.le (dickmanRho_le_one u)
    have habs : |((Nat.smoothUpToReal x (x ^ (1 / u))).card : ℝ) - x * dickmanRho u| ≤ x :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine habs.trans ?_
    rw [le_div_iff₀ hlogx]; nlinarith
  · push Not at hsmall
    have hlogx4 : 4 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 4) hsmall
    set y : ℝ := x ^ (1 / u)
    have hy_ge2 : 2 ≤ y := by
      have hexp2 : Real.exp 2 ≤ y := by
        dsimp [y]; rw [Real.rpow_def_of_pos hx0]
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, le_div_iff₀ (zero_lt_one.trans_le hu1)]; nlinarith
      linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]
    have hyx : y ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (div_le_one_of_le₀ hu1 (by positivity))
    have hbuch := Nat.card_smoothUpToReal_eq_add_sum_Ioc x (by linarith) hyx
    have hall : (Nat.smoothUpToReal x x).card = ⌊x⌋₊ := by
      have heq : Nat.smoothUpToReal x x = Finset.Icc 1 ⌊x⌋₊ := by
        ext n; simp only [Nat.mem_smoothUpToReal, Finset.mem_Icc, and_iff_left_iff_imp]
        rintro ⟨hn1, hnx⟩ p hp
        exact (Nat.cast_le.mpr
          ((Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnx)).trans
          (Nat.floor_le hx0.le)
      rw [heq, Nat.card_Icc]; omega
    have hinner : ∀ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
        (Nat.smoothUpToReal (x / p) p).card = ⌊x / (p : ℝ)⌋₊ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      have hyp : y < (p : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hpI).1
      have hxp_le_p : x / (p : ℝ) ≤ (p : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hp_pr.pos)]
        have hy2 : x ≤ y ^ (2 : ℝ) := by
          dsimp [y]; rw [← Real.rpow_mul hx0.le, one_div_mul_eq_div]
          conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1.le
            ((one_le_div (zero_lt_one.trans_le hu1)).mpr hu2)
        have hp2 : y ^ (2 : ℝ) < (p : ℝ) * (p : ℝ) := by rw [Real.rpow_two]; nlinarith
        linarith
      have heq : Nat.smoothUpToReal (x / p) p = Finset.Icc 1 ⌊x / (p : ℝ)⌋₊ := by
        ext m; simp only [Nat.mem_smoothUpToReal, Finset.mem_Icc, and_iff_left_iff_imp]
        rintro ⟨hm1, hmx⟩ q hq
        exact (Nat.cast_le.mpr
          ((Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hq)).trans hmx)).trans
          ((Nat.floor_le (div_nonneg hx0.le (Nat.cast_nonneg p))).trans hxp_le_p)
      rw [heq, Nat.card_Icc]; omega
    rw [hall, Finset.sum_congr rfl hinner] at hbuch
    set P := (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime
    have hcast : ((Nat.smoothUpToReal x y).card : ℝ) =
        (⌊x⌋₊ : ℝ) - ∑ p ∈ P, (⌊x / (p : ℝ)⌋₊ : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hbuch; push_cast at this; linarith
    have hfloor_sum : |(∑ p ∈ P, (⌊x / (p : ℝ)⌋₊ : ℝ)) - x * ∑ p ∈ P, (1 / (p : ℝ))| ≤
        6 * x / Real.log x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsub : P ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦
        Nat.mem_primesLE.mpr
          ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
      calc |∑ p ∈ P, ((⌊x / (p : ℝ)⌋₊ : ℝ) - x * (1 / (p : ℝ)))|
          ≤ ∑ p ∈ P, |(⌊x / (p : ℝ)⌋₊ : ℝ) - x * (1 / (p : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
            have hnn : 0 ≤ x / (p : ℝ) := div_nonneg hx0.le (Nat.cast_nonneg p)
            rw [← div_eq_mul_one_div]
            exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (x / (p : ℝ))],
              by linarith [Nat.floor_le hnn]⟩
        _ = (P.card : ℝ) := by simp
        _ ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by rw [Nat.primesLE_card_eq_primeCounting]
        _ ≤ 6 * x / Real.log x := primeCounting_floor_le_six_mul_div_log hx
    have hlogy : Real.log y = Real.log x / u := by dsimp [y]; rw [Real.log_rpow hx0]; ring
    have hlog_log : Real.log (Real.log x) - Real.log (Real.log y) = Real.log u := by
      rw [hlogy, Real.log_div hlogx.ne' (zero_lt_one.trans_le hu1).ne']; ring
    have hmert := abs_sum_Ioc_prime_inv_sub_log_div_le hy_ge2 hyx
    rw [hlog_log, hlogy] at hmert
    have hmert' : |(∑ p ∈ P, (1 / (p : ℝ))) - Real.log u| ≤ 60 / Real.log x :=
      hmert.trans (by
        rw [div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hlogx.le)
    have h3 : |x * ((∑ p ∈ P, (1 / (p : ℝ))) - Real.log u)| ≤ 60 * x / Real.log x := by
      rw [abs_mul, abs_of_pos hx0]
      exact (mul_le_mul_of_nonneg_left hmert' hx0.le).trans_eq (by ring)
    have hx_floor : |(⌊x⌋₊ : ℝ) - x| ≤ x / Real.log x := by
      have h1 : |(⌊x⌋₊ : ℝ) - x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx0.le]⟩
      exact h1.trans ((one_le_div hlogx).mpr (by linarith [Real.log_le_sub_one_of_pos hx0]))
    rw [hcast, dickmanRho_eq_one_sub_log hu1 hu2]
    set A₁ : ℝ := (⌊x⌋₊ : ℝ) - x
    set A₂ : ℝ := (∑ p ∈ P, (⌊x / (p : ℝ)⌋₊ : ℝ)) - x * ∑ p ∈ P, (1 / (p : ℝ))
    set A₃ : ℝ := x * ((∑ p ∈ P, (1 / (p : ℝ))) - Real.log u)
    rw [show ((⌊x⌋₊ : ℝ) - ∑ p ∈ P, (⌊x / (p : ℝ)⌋₊ : ℝ)) - x * (1 - Real.log u) =
      A₁ - A₂ - A₃ by dsimp [A₁, A₂, A₃]; ring]
    have htri : |A₁ - A₂ - A₃| ≤ |A₁ - A₂| + |A₃| := abs_sub_le_add_abs (A₁ - A₂) A₃
    have htri12 : |A₁ - A₂| ≤ |A₁| + |A₂| := abs_sub_le_add_abs A₁ A₂
    have hsum70 : x / Real.log x + 6 * x / Real.log x + 60 * x / Real.log x ≤
        70 * x / Real.log x := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hlogx.le
    linarith

private lemma abs_sum_Ioc_dickmanRho_sub_integral_le {b u x : ℝ}
    (hb2 : 2 ≤ b) (hbu : b ≤ u) (hx : 2 ≤ x) (hlogx : 4 * u ≤ Real.log x) :
    |(∑ p ∈ (Finset.Ioc ⌊x ^ (1 / u)⌋₊ ⌊x ^ (1 / b)⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) -
        ∫ t in b..u, dickmanRho (t - 1) / t| ≤
      80 * u ^ 2 / Real.log x := by
  have hu2 : 2 ≤ u := hb2.trans hbu
  have hu_pos : 0 < u := by linarith
  have hb_pos : 0 < b := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx1 : 1 < x := one_lt_two.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rcases eq_or_lt_of_le hbu with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    have hemp : (Finset.Ioc ⌊x ^ (1 / b)⌋₊ ⌊x ^ (1 / b)⌋₊).filter Nat.Prime = ∅ := by simp
    rw [hemp]; simp only [Finset.sum_empty, sub_self, abs_zero]; positivity
  set N : ℕ := ⌈Real.log x⌉₊
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlogx_pos).ne'
  have hN_real : Real.log x ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos_r : (0 : ℝ) < N := by positivity
  let s : ℕ → ℝ := fun j ↦ b + (j : ℝ) * (u - b) / (N : ℝ)
  have hs0 : s 0 = b := by simp [s]
  have hs_mono : Monotone s := fun i j hij ↦ by dsimp [s]; gcongr
  have hsN : s N = u := by dsimp [s]; field_simp [hN_pos_r.ne']; ring
  have hs_step : ∀ j : ℕ, s (j + 1) - s j = (u - b) / (N : ℝ) := fun j ↦ by
    dsimp [s]; push_cast; ring
  have hs_ge_b : ∀ j ≤ N, b ≤ s j := fun j _ ↦ hs0 ▸ hs_mono (Nat.zero_le j)
  have hs_le_u : ∀ j ≤ N, s j ≤ u := fun j hj ↦ hsN ▸ hs_mono hj
  let z : ℕ → ℝ := fun j ↦ x ^ (1 / s j)
  have hz_anti : ∀ i j, i ≤ j → j ≤ N → z j ≤ z i := fun i j hij hjN ↦
    Real.rpow_le_rpow_of_exponent_le hx1.le
      (one_div_le_one_div_of_le (hb_pos.trans_le (hs_ge_b i (hij.trans hjN))) (hs_mono hij))
  have hz_ge2 : ∀ j ≤ N, 2 ≤ z j := fun j hjN ↦ by
    have hsj_pos : 0 < s j := hb_pos.trans_le (hs_ge_b j hjN)
    have hlog_zj : 4 ≤ Real.log x / s j :=
      (le_div_iff₀ hsj_pos).mpr (by nlinarith [hs_le_u j hjN])
    have hexp4 : Real.exp 4 ≤ z j := by
      dsimp [z]; rw [Real.rpow_def_of_pos hx0]
      exact Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv, mul_comm] using hlog_zj)
    linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  let P_bin : ℕ → Finset ℕ := fun j ↦ (Finset.Ioc ⌊z (j + 1)⌋₊ ⌊z j⌋₊).filter Nat.Prime
  have hsum_part : (∑ p ∈ (Finset.Ioc ⌊z N⌋₊ ⌊z 0⌋₊).filter Nat.Prime,
        (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) =
      ∑ j ∈ Finset.range N, ∑ p ∈ P_bin j,
        (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1) := by
    have htel : ∀ m ≤ N,
        (∑ p ∈ (Finset.Ioc ⌊z m⌋₊ ⌊z 0⌋₊).filter Nat.Prime,
            (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) =
          ∑ j ∈ Finset.range m, ∑ p ∈ P_bin j,
            (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        have hle1 := Nat.floor_mono (hz_anti m (m + 1) (Nat.le_succ m) hm)
        have hle2 := Nat.floor_mono (hz_anti 0 m (Nat.zero_le m) (Nat.le_of_succ_le hm))
        have hunion : Finset.Ioc ⌊z (m + 1)⌋₊ ⌊z 0⌋₊ =
            Finset.Ioc ⌊z m⌋₊ ⌊z 0⌋₊ ∪ Finset.Ioc ⌊z (m + 1)⌋₊ ⌊z m⌋₊ := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj : Disjoint ((Finset.Ioc ⌊z m⌋₊ ⌊z 0⌋₊).filter Nat.Prime) (P_bin m) := by
          rw [Finset.disjoint_left]; intro n hn1 hn2
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1).1
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1).2
          omega
        rw [hunion, Finset.filter_union, Finset.sum_union hdisj]
    exact htel N le_rfl
  have hz0 : z 0 = x ^ (1 / b) := by simp [z, hs0]
  have hzN : z N = x ^ (1 / u) := by simp [z, hsN]
  rw [← hz0, ← hzN, hsum_part]
  let w : ℕ → ℝ := fun j ↦ dickmanRho (s j - 1)
  have hbin_approx : |∑ j ∈ Finset.range N, ∑ p ∈ P_bin j,
        (1 / (p : ℝ)) * (dickmanRho (Real.log x / Real.log (p : ℝ) - 1) - w j)| ≤
      ((u - b) / (N : ℝ)) * ∑ j ∈ Finset.range N, ∑ p ∈ P_bin j, (1 / (p : ℝ)) := by
    calc |∑ j ∈ Finset.range N, ∑ p ∈ P_bin j,
            (1 / (p : ℝ)) * (dickmanRho (Real.log x / Real.log (p : ℝ) - 1) - w j)|
        ≤ ∑ j ∈ Finset.range N, ∑ p ∈ P_bin j,
            |(1 / (p : ℝ)) * (dickmanRho (Real.log x / Real.log (p : ℝ) - 1) - w j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j ∈ Finset.range N, ∑ p ∈ P_bin j, (1 / (p : ℝ)) * ((u - b) / (N : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun p hp ↦ ?_
          have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
          rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
          have hp_gt : z (j + 1) < (p : ℝ) :=
            (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hpI).1
          have hp_le : (p : ℝ) ≤ z j :=
            (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hpI).2
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
          have hsj_pos : 0 < s j := hb_pos.trans_le (hs_ge_b j (by omega))
          have hsj1_pos : 0 < s (j + 1) := hb_pos.trans_le (hs_ge_b (j + 1) hjN)
          have hlog_gt : Real.log x / s (j + 1) < Real.log (p : ℝ) := by
            have h := Real.log_lt_log (by positivity) hp_gt
            dsimp [z] at h; rw [Real.log_rpow hx0] at h; simpa [div_eq_mul_inv, mul_comm] using h
          have hlog_le : Real.log (p : ℝ) ≤ Real.log x / s j := by
            have h := Real.log_le_log hp_pos hp_le
            dsimp [z] at h; rw [Real.log_rpow hx0] at h; simpa [div_eq_mul_inv, mul_comm] using h
          have hrat_lo : s j ≤ Real.log x / Real.log (p : ℝ) :=
            (le_div_iff₀ hlogp_pos).mpr ((le_div_iff₀' hsj_pos).mp hlog_le)
          have hrat_hi : Real.log x / Real.log (p : ℝ) ≤ s (j + 1) :=
            (div_le_iff₀ hlogp_pos).mpr ((div_lt_iff₀' hsj1_pos).mp hlog_gt).le
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hp_pos)]
          exact mul_le_mul_of_nonneg_left
            ((abs_dickmanRho_sub_le _ _).trans
              (by rw [abs_of_nonneg (by linarith)]; linarith [hs_step j]))
            (by positivity)
      _ = ((u - b) / (N : ℝ)) * ∑ j ∈ Finset.range N, ∑ p ∈ P_bin j, (1 / (p : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have htot_inv_eq : (∑ j ∈ Finset.range N, ∑ p ∈ P_bin j, (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum (z 0) - EulerProduct.mertensSecondSum (z N) := by
    have htel : ∀ m ≤ N, (∑ j ∈ Finset.range m, ∑ p ∈ P_bin j, (1 / (p : ℝ))) =
        EulerProduct.mertensSecondSum (z 0) - EulerProduct.mertensSecondSum (z m) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
          sum_Ioc_filter_prime_inv_eq_sub (hz_anti m (m + 1) (Nat.le_succ m) hm)]
        ring
    exact htel N le_rfl
  have htot_inv_le : (∑ j ∈ Finset.range N, ∑ p ∈ P_bin j, (1 / (p : ℝ))) ≤ u + 8 := by
    have hmert := abs_sum_Ioc_prime_inv_sub_log_div_le (hz_ge2 N le_rfl)
      (hz_anti 0 N (Nat.zero_le N) le_rfl)
    rw [sum_Ioc_filter_prime_inv_eq_sub (hz_anti 0 N (Nat.zero_le N) le_rfl),
      ← htot_inv_eq] at hmert
    have hlz0 : Real.log (z 0) = Real.log x / b := by rw [hz0, Real.log_rpow hx0]; ring
    have hlzN : Real.log (z N) = Real.log x / u := by rw [hzN, Real.log_rpow hx0]; ring
    have hll : Real.log (Real.log (z 0)) - Real.log (Real.log (z N)) = Real.log (u / b) := by
      rw [hlz0, hlzN, Real.log_div hlogx_pos.ne' hb_pos.ne',
        Real.log_div hlogx_pos.ne' hu_pos.ne', Real.log_div hu_pos.ne' hb_pos.ne']; ring
    rw [hll, hlzN] at hmert
    have hlog_ub : Real.log (u / b) ≤ u := by
      have : u / b ≤ u := _root_.div_le_self hu_pos.le (by linarith)
      have hlog_raw := Real.log_le_sub_one_of_pos (_root_.div_pos hu_pos hb_pos)
      linarith
    have h30 : 30 / (Real.log x / u) ≤ 8 := by
      rw [div_div_eq_mul_div, div_le_iff₀ hlogx_pos]; nlinarith
    linarith [(abs_le.mp hmert).2]
  have herr1 : |∑ j ∈ Finset.range N, ∑ p ∈ P_bin j,
        (1 / (p : ℝ)) * (dickmanRho (Real.log x / Real.log (p : ℝ) - 1) - w j)| ≤
      5 * u ^ 2 / Real.log x := by
    refine hbin_approx.trans ?_
    have h1 : (u - b) / (N : ℝ) ≤ u / Real.log x :=
      (div_le_div_of_nonneg_right (by linarith) hN_pos_r.le).trans
        (div_le_div_of_nonneg_left hu_pos.le hlogx_pos hN_real)
    calc ((u - b) / (N : ℝ)) * (∑ j ∈ Finset.range N, ∑ p ∈ P_bin j, (1 / (p : ℝ)))
        ≤ (u / Real.log x) * (5 * u) :=
          mul_le_mul h1 (htot_inv_le.trans (by linarith))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 5 * u ^ 2 / Real.log x := by ring
  let E : ℕ → ℝ := fun j ↦ EulerProduct.mertensSecondSum (z j) -
    Real.log (Real.log (z j)) - EulerProduct.meisselMertensConstant
  have hE_le : ∀ j ≤ N, |E j| ≤ 15 * u / Real.log x := fun j hjN ↦ by
    have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (hz_ge2 j hjN)
    have hlzj : Real.log (z j) = Real.log x / s j := by dsimp [z]; rw [Real.log_rpow hx0]; ring
    rw [hlzj, div_div_eq_mul_div] at hm
    change |EulerProduct.mertensSecondSum (z j) - Real.log (Real.log (z j)) -
      EulerProduct.meisselMertensConstant| ≤ 15 * u / Real.log x
    rw [hlzj]
    exact hm.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs_le_u j hjN) (by norm_num)) hlogx_pos.le)
  have hbin_mert : ∀ j < N, (∑ p ∈ P_bin j, (1 / (p : ℝ))) =
      (Real.log (s (j + 1)) - Real.log (s j)) + (E j - E (j + 1)) := fun j hj ↦ by
    rw [sum_Ioc_filter_prime_inv_eq_sub (hz_anti j (j + 1) (Nat.le_succ j) hj)]
    have hlzj : Real.log (z j) = Real.log x / s j := by dsimp [z]; rw [Real.log_rpow hx0]; ring
    have hlzj1 : Real.log (z (j + 1)) = Real.log x / s (j + 1) := by
      dsimp [z]; rw [Real.log_rpow hx0]; ring
    have hsj_pos : 0 < s j := hb_pos.trans_le (hs_ge_b j (by omega))
    have hsj1_pos : 0 < s (j + 1) := hb_pos.trans_le (hs_ge_b (j + 1) hj)
    dsimp [E]
    rw [hlzj, hlzj1, Real.log_div hlogx_pos.ne' hsj_pos.ne',
      Real.log_div hlogx_pos.ne' hsj1_pos.ne']
    ring
  have hsbp : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), w j * (E j - E (j + 1)) =
      w 0 * E 0 - w m * E (m + 1) +
        ∑ j ∈ Finset.range m, (w (j + 1) - w j) * E (j + 1) := by
    intro m; induction m with
    | zero => simp; ring
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have herr2 : |∑ j ∈ Finset.range N, w j * (E j - E (j + 1))| ≤ 30 * u ^ 2 / Real.log x := by
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hw_le1 : ∀ k, |w k| ≤ 1 := fun k ↦ by
      rw [abs_of_nonneg (dickmanRho_nonneg _)]; exact dickmanRho_le_one _
    have hterm0 : |w 0 * E 0| ≤ 15 * u / Real.log x := by
      rw [abs_mul]; exact (mul_le_mul (hw_le1 0) (hE_le 0 (Nat.zero_le _))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htermN : |w m * E (m + 1)| ≤ 15 * u / Real.log x := by
      rw [abs_mul]; exact (mul_le_mul (hw_le1 m) (hE_le (m + 1) (by omega))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsum_diff : |∑ j ∈ Finset.range m, (w (j + 1) - w j) * E (j + 1)| ≤
        15 * u ^ 2 / Real.log x := by
      calc |∑ j ∈ Finset.range m, (w (j + 1) - w j) * E (j + 1)|
          ≤ ∑ j ∈ Finset.range m, |(w (j + 1) - w j) * E (j + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range m, ((u - b) / (N : ℝ)) * (15 * u / Real.log x) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j + 1 ≤ N := by have := Finset.mem_range.mp hj; omega
            rw [abs_mul]
            refine mul_le_mul ?_ (hE_le (j + 1) hjN) (abs_nonneg _) (by positivity)
            exact (abs_dickmanRho_sub_le _ _).trans (by
              rw [show s (j + 1) - 1 - (s j - 1) = s (j + 1) - s j by ring, hs_step j,
                abs_of_nonneg (by positivity)])
        _ = (m : ℝ) * ((u - b) / (N : ℝ)) * (15 * u / Real.log x) := by simp [mul_assoc]
        _ ≤ u * (15 * u / Real.log x) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
            calc (m : ℝ) * ((u - b) / (N : ℝ))
                ≤ (N : ℝ) * ((u - b) / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hm_le (by positivity)
              _ = u - b := mul_div_cancel₀ _ hN_pos_r.ne'
              _ ≤ u := by linarith
        _ = 15 * u ^ 2 / Real.log x := by ring
    rw [hm_eq, hsbp m]
    have htri : |w 0 * E 0 - w m * E (m + 1) +
        ∑ j ∈ Finset.range m, (w (j + 1) - w j) * E (j + 1)| ≤
        |w 0 * E 0 - w m * E (m + 1)| +
          |∑ j ∈ Finset.range m, (w (j + 1) - w j) * E (j + 1)| :=
      abs_add_le _ _
    have htri0 : |w 0 * E 0 - w m * E (m + 1)| ≤ |w 0 * E 0| + |w m * E (m + 1)| :=
      abs_sub_le_add_abs _ _
    have hu_sq : 30 * u / Real.log x ≤ 15 * u ^ 2 / Real.log x :=
      div_le_div_of_nonneg_right (by nlinarith) hlogx_pos.le
    have hsum30 : 15 * u ^ 2 / Real.log x + 15 * u ^ 2 / Real.log x = 30 * u ^ 2 / Real.log x := by
      ring
    have hadd30 : 15 * u / Real.log x + 15 * u / Real.log x = 30 * u / Real.log x := by ring
    linarith
  have hint_part : ∫ t in b..u, dickmanRho (t - 1) / t =
      ∑ j ∈ Finset.range N, ∫ t in s j..s (j + 1), dickmanRho (t - 1) / t := by
    have htel : ∀ m ≤ N, ∫ t in b..s m, dickmanRho (t - 1) / t =
        ∑ j ∈ Finset.range m, ∫ t in s j..s (j + 1), dickmanRho (t - 1) / t := by
      intro m hm; induction m with
      | zero => simp [hs0]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_dickmanRho_sub_one_div hb_pos
            (hb_pos.trans_le (hs_ge_b m (by omega))))
          (intervalIntegrable_dickmanRho_sub_one_div (hb_pos.trans_le (hs_ge_b m (by omega)))
            (hb_pos.trans_le (hs_ge_b (m + 1) hm)))).symm
    rw [← hsN]; exact htel N le_rfl
  have herr3 : |(∑ j ∈ Finset.range N, w j * (Real.log (s (j + 1)) - Real.log (s j))) -
        ∫ t in b..u, dickmanRho (t - 1) / t| ≤ u ^ 2 / Real.log x := by
    rw [hint_part, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range N,
            (w j * (Real.log (s (j + 1)) - Real.log (s j)) -
              ∫ t in s j..s (j + 1), dickmanRho (t - 1) / t)|
        ≤ ∑ j ∈ Finset.range N,
            |w j * (Real.log (s (j + 1)) - Real.log (s j)) -
              ∫ t in s j..s (j + 1), dickmanRho (t - 1) / t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, ((u - b) / (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : j + 1 ≤ N := Finset.mem_range.mp hj
          have hsj_pos : 0 < s j := hb_pos.trans_le (hs_ge_b j (by omega))
          have hsj1_pos : 0 < s (j + 1) := hb_pos.trans_le (hs_ge_b (j + 1) hj1)
          have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (s j) (s (j + 1)) :=
            (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
              rw [Set.uIcc_of_le (hs_mono (Nat.le_succ j))] at ht
              exact (hsj_pos.trans_le ht.1).ne').intervalIntegrable
          have hlog_int : Real.log (s (j + 1)) - Real.log (s j) = ∫ t in s j..s (j + 1), t⁻¹ :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
              rw [Set.uIcc_of_le (hs_mono (Nat.le_succ j))] at ht
              exact Real.hasDerivAt_log (hsj_pos.trans_le ht.1).ne') hinv_int).symm
          rw [hlog_int, ← intervalIntegral.integral_const_mul]
          have hint1 : IntervalIntegrable (fun t : ℝ ↦ w j * t⁻¹) volume (s j) (s (j + 1)) :=
            hinv_int.const_mul (w j)
          have hint2 := intervalIntegrable_dickmanRho_sub_one_div hsj_pos hsj1_pos
          rw [← intervalIntegral.integral_sub hint1 hint2]
          calc |∫ t in s j..s (j + 1), (w j * t⁻¹ - dickmanRho (t - 1) / t)|
              ≤ ∫ t in s j..s (j + 1), |w j * t⁻¹ - dickmanRho (t - 1) / t| :=
                intervalIntegral.abs_integral_le_integral_abs (hs_mono (Nat.le_succ j))
            _ ≤ ∫ _t in s j..s (j + 1), ((u - b) / (N : ℝ)) := by
                refine intervalIntegral.integral_mono_on (hs_mono (Nat.le_succ j))
                  ((hint1.sub hint2).abs) intervalIntegrable_const fun t ht ↦ ?_
                have ht_pos : 0 < t := hsj_pos.trans_le ht.1
                have ht_ge1 : 1 ≤ t := (by linarith [hs_ge_b j (by omega)] : 1 ≤ s j).trans ht.1
                rw [show w j * t⁻¹ - dickmanRho (t - 1) / t =
                  (w j - dickmanRho (t - 1)) / t by ring, abs_div, abs_of_pos ht_pos]
                calc |w j - dickmanRho (t - 1)| / t
                    ≤ |w j - dickmanRho (t - 1)| := _root_.div_le_self (abs_nonneg _) ht_ge1
                  _ ≤ |s j - 1 - (t - 1)| := abs_dickmanRho_sub_le _ _
                  _ = t - s j := by
                      rw [show s j - 1 - (t - 1) = -(t - s j) by ring, abs_neg,
                        abs_of_nonneg (sub_nonneg.mpr ht.1)]
                  _ ≤ (u - b) / (N : ℝ) := by linarith [ht.2, hs_step j]
            _ = ((u - b) / (N : ℝ)) ^ 2 := by
                simp only [intervalIntegral.integral_const, smul_eq_mul, hs_step j, sq]
      _ = (u - b) ^ 2 / (N : ℝ) := by simp; field_simp [hN_pos_r.ne']
      _ ≤ u ^ 2 / Real.log x :=
          (div_le_div_of_nonneg_right (by nlinarith) hN_pos_r.le).trans
            (div_le_div_of_nonneg_left (sq_nonneg u) hlogx_pos hN_real)
  have h1 : ∀ j ∈ Finset.range N,
      (∑ p ∈ P_bin j, (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) =
        (∑ p ∈ P_bin j, (1 / (p : ℝ)) *
          (dickmanRho (Real.log x / Real.log (p : ℝ) - 1) - w j)) +
        w j * ((Real.log (s (j + 1)) - Real.log (s j)) + (E j - E (j + 1))) := fun j hj ↦ by
    rw [← hbin_mert j (Finset.mem_range.mp hj), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j ∈ Finset.range N,
        w j * ((Real.log (s (j + 1)) - Real.log (s j)) + (E j - E (j + 1)))) =
      (∑ j ∈ Finset.range N, w j * (Real.log (s (j + 1)) - Real.log (s j))) +
      (∑ j ∈ Finset.range N, w j * (E j - E (j + 1))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2]
  set S₁ := ∑ j ∈ Finset.range N, ∑ p ∈ P_bin j,
    (1 / (p : ℝ)) * (dickmanRho (Real.log x / Real.log (p : ℝ) - 1) - w j)
  set S₂ := ∑ j ∈ Finset.range N, w j * (E j - E (j + 1))
  set S₃ := (∑ j ∈ Finset.range N, w j * (Real.log (s (j + 1)) - Real.log (s j))) -
    ∫ t in b..u, dickmanRho (t - 1) / t
  rw [show S₁ + ((∑ j ∈ Finset.range N, w j * (Real.log (s (j + 1)) - Real.log (s j))) + S₂) -
      ∫ t in b..u, dickmanRho (t - 1) / t = S₁ + S₂ + S₃ by dsimp [S₃]; ring]
  have htri : |S₁ + S₂ + S₃| ≤ |S₁ + S₂| + |S₃| := abs_add_le (S₁ + S₂) S₃
  have htri12 : |S₁ + S₂| ≤ |S₁| + |S₂| := abs_add_le S₁ S₂
  have hsum80 : 5 * u ^ 2 / Real.log x + 30 * u ^ 2 / Real.log x + u ^ 2 / Real.log x ≤
      80 * u ^ 2 / Real.log x := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogx_pos.le
  linarith

private lemma exists_abs_card_smoothUpToReal_stage (k : ℕ) :
    ∃ C > 0, ∀ u ∈ Set.Icc (1 : ℝ) (k + 1 : ℝ), ∀ x : ℝ, 2 ≤ x →
      |((smoothUpToReal x (x ^ (1 / u))).card : ℝ) - x * dickmanRho u| ≤
        C * x / Real.log x := by
  induction k with
  | zero =>
    refine ⟨70, by norm_num, fun u hu x hx ↦ ?_⟩
    exact abs_card_smoothUpToReal_sub_le_of_le_two hu.1 (by norm_num at hu; linarith) hx
  | succ k ih =>
    rcases k with _ | m
    · refine ⟨70, by norm_num, fun u hu x hx ↦ ?_⟩
      exact abs_card_smoothUpToReal_sub_le_of_le_two hu.1 (by norm_num at hu; exact hu.2) hx
    · obtain ⟨C₀, hC₀_pos, hIH⟩ := ih
      set B : ℝ := ((m + 2 : ℕ) : ℝ)
      have hB_eq : ((m + 1 : ℕ) : ℝ) + 1 = B := by dsimp [B]; push_cast; ring
      have hB_ge2 : 2 ≤ B := by dsimp [B]; exact_mod_cast (by omega : 2 ≤ m + 2)
      set C₁ : ℝ := C₀ + 2 * C₀ * (B + 9) + 80 * (B + 1) ^ 2 + 4 * (B + 1)
      refine ⟨C₁, by positivity, fun u hu x hx ↦ ?_⟩
      have hu1 : 1 ≤ u := hu.1
      have huB1 : u ≤ B + 1 := by
        have h2 := hu.2; push_cast [B] at h2 ⊢; linarith
      by_cases huB : u ≤ B
      · have hC_le : C₀ ≤ C₁ := by
          have : 0 ≤ 2 * C₀ * (B + 9) + 80 * (B + 1) ^ 2 + 4 * (B + 1) := by positivity
          dsimp [C₁]; linarith
        refine (hIH u ⟨hu1, by rw [hB_eq]; exact huB⟩ x hx).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (by linarith))
            (Real.log_pos (one_lt_two.trans_le hx)).le)
      · push Not at huB
        have hx1 : 1 < x := one_lt_two.trans_le hx
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
        by_cases hsmall : Real.log x < 4 * (B + 1)
        · have hcard_le : ((smoothUpToReal x (x ^ (1 / u))).card : ℝ) ≤ x := by
            calc ((smoothUpToReal x (x ^ (1 / u))).card : ℝ)
                ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              _ ≤ x := by simp [Nat.floor_le hx0.le]
          have hcard_nn : 0 ≤ ((smoothUpToReal x (x ^ (1 / u))).card : ℝ) := by positivity
          have habs : |((smoothUpToReal x (x ^ (1 / u))).card : ℝ) - x * dickmanRho u| ≤ x :=
            abs_le.mpr ⟨by linarith [mul_le_of_le_one_right hx0.le (dickmanRho_le_one u)],
              by linarith [mul_nonneg hx0.le (dickmanRho_nonneg u)]⟩
          refine habs.trans ((le_div_iff₀ hlogx_pos).mpr ?_)
          have hC_ge : 4 * (B + 1) ≤ C₁ := by
            have : 0 ≤ C₀ + 2 * C₀ * (B + 9) + 80 * (B + 1) ^ 2 := by positivity
            dsimp [C₁]; linarith
          nlinarith
        · push Not at hsmall
          set y : ℝ := x ^ (1 / u)
          set z : ℝ := x ^ (1 / B)
          have hy_ge2 : 2 ≤ y := by
            have hexp4 : Real.exp 4 ≤ y := by
              dsimp [y]; rw [Real.rpow_def_of_pos hx0]; apply Real.exp_le_exp.mpr
              have : 4 ≤ Real.log x / u := (le_div_iff₀ (by linarith)).mpr (by linarith)
              simpa [div_eq_mul_inv, mul_comm] using this
            linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
          have hyz : y ≤ z := Real.rpow_le_rpow_of_exponent_le hx1.le
            (one_div_le_one_div_of_le (by linarith) huB.le)
          have hbuch := card_smoothUpToReal_eq_add_sum_Ioc x (by linarith) hyz
          set P := (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
          have hcast : ((smoothUpToReal x y).card : ℝ) =
              ((smoothUpToReal x z).card : ℝ) -
                ∑ p ∈ P, ((smoothUpToReal (x / p) p).card : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hbuch; push_cast at this; linarith
          have hB_ih : |((smoothUpToReal x z).card : ℝ) - x * dickmanRho B| ≤
              C₀ * x / Real.log x :=
            hIH B ⟨by linarith, by rw [hB_eq]⟩ x hx
          have hp_ih : ∀ p ∈ P,
              |((smoothUpToReal (x / p) p).card : ℝ) -
                  (x / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)| ≤
                2 * C₀ * (x / (p : ℝ)) / Real.log x := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
            have hyp : y < (p : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hpI).1
            have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hpI).2
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
            have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
            have hlogp_le : Real.log (p : ℝ) ≤ Real.log x / B := by
              have h := Real.log_le_log hp_pos hpz; dsimp [z] at h
              rw [Real.log_rpow hx0, one_div_mul_eq_div] at h; exact h
            have hlogp_gt : Real.log x / u < Real.log (p : ℝ) := by
              have h := Real.log_lt_log (by linarith) hyp; dsimp [y] at h
              rw [Real.log_rpow hx0, one_div_mul_eq_div] at h; exact h
            set vp : ℝ := Real.log x / Real.log (p : ℝ) - 1
            have hvp_lo : 1 ≤ vp := by
              have : B ≤ Real.log x / Real.log (p : ℝ) :=
                (le_div_iff₀ hlogp_pos).mpr ((le_div_iff₀' (by linarith)).mp hlogp_le)
              dsimp [vp]; linarith
            have hvp_hi : vp ≤ (m + 1 : ℕ) + 1 := by
              have : Real.log x / Real.log (p : ℝ) < u :=
                (div_lt_iff₀ hlogp_pos).mpr ((div_lt_iff₀' (by linarith)).mp hlogp_gt)
              rw [hB_eq]; dsimp [vp]; linarith
            have hxp_ge : x ^ (1 / 2 : ℝ) ≤ x / (p : ℝ) := by
              have hp_le_sqrt : (p : ℝ) ≤ x ^ (1 / 2 : ℝ) := hpz.trans
                (Real.rpow_le_rpow_of_exponent_le hx1.le (one_div_le_one_div_of_le two_pos hB_ge2))
              rw [le_div_iff₀ hp_pos]
              calc x ^ (1 / 2 : ℝ) * (p : ℝ)
                  ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_left hp_le_sqrt (by positivity)
                _ = x := by rw [← Real.rpow_add hx0]; norm_num
            have hxp_ge2 : 2 ≤ x / (p : ℝ) := by
              have hexp4 : Real.exp 4 ≤ x ^ (1 / 2 : ℝ) := by
                rw [Real.rpow_def_of_pos hx0]; exact Real.exp_le_exp.mpr (by linarith)
              linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
            have hrpow_p : (x / (p : ℝ)) ^ (1 / vp) = (p : ℝ) := by
              have hxp_pos : 0 < x / (p : ℝ) := by linarith
              have hvp_pos : 0 < vp := zero_lt_one.trans_le hvp_lo
              rw [Real.rpow_def_of_pos hxp_pos, Real.log_div hx0.ne' hp_pos.ne']
              have hlog_sub_ne : Real.log x - Real.log (p : ℝ) ≠ 0 := by
                have hle : Real.log (p : ℝ) ≤ Real.log x / 2 :=
                  hlogp_le.trans (div_le_div_of_nonneg_left hlogx_pos.le two_pos hB_ge2)
                linarith
              have hvp_eq : vp = (Real.log x - Real.log (p : ℝ)) / Real.log (p : ℝ) := by
                dsimp [vp]; field_simp [hlogp_pos.ne']
              have : (Real.log x - Real.log (p : ℝ)) * (1 / vp) = Real.log (p : ℝ) := by
                rw [hvp_eq, one_div_div]
                field_simp [hlog_sub_ne]
              rw [this, Real.exp_log hp_pos]
            have hstep := hIH vp ⟨hvp_lo, hvp_hi⟩ (x / (p : ℝ)) hxp_ge2
            rw [hrpow_p] at hstep
            have hlog_xp_ge : Real.log x / 2 ≤ Real.log (x / (p : ℝ)) := by
              have h := Real.log_le_log (by positivity) hxp_ge
              rw [Real.log_rpow hx0] at h; linarith
            exact hstep.trans ((div_le_div_of_nonneg_left (by positivity)
              (half_pos hlogx_pos) hlog_xp_ge).trans_eq (by ring))
          have hP_inv_le : (∑ p ∈ P, (1 / (p : ℝ))) ≤ B + 9 := by
            have hm := abs_sum_Ioc_prime_inv_sub_log_div_le hy_ge2 hyz
            have hlz : Real.log z = Real.log x / B := by dsimp [z]; rw [Real.log_rpow hx0]; ring
            have hly : Real.log y = Real.log x / u := by dsimp [y]; rw [Real.log_rpow hx0]; ring
            have hll : Real.log (Real.log z) - Real.log (Real.log y) = Real.log (u / B) := by
              rw [hlz, hly, Real.log_div hlogx_pos.ne' (by linarith),
                Real.log_div hlogx_pos.ne' (by linarith), Real.log_div (by linarith) (by linarith)]
              ring
            rw [hll, hly] at hm
            have h1 : Real.log (u / B) ≤ B + 1 := by
              have : u / B ≤ B + 1 := (_root_.div_le_self (by linarith) (by linarith)).trans huB1
              have hlog_raw := Real.log_le_sub_one_of_pos
                (_root_.div_pos (zero_lt_one.trans_le hu1) (zero_lt_two.trans_le hB_ge2))
              linarith
            have h2 : 30 / (Real.log x / u) ≤ 8 := by
              rw [div_div_eq_mul_div, div_le_iff₀ hlogx_pos]; nlinarith
            linarith [(abs_le.mp hm).2]
          have hsum_ih : |(∑ p ∈ P, ((smoothUpToReal (x / p) p).card : ℝ)) -
                x * ∑ p ∈ P, (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)| ≤
              2 * C₀ * (B + 9) * x / Real.log x := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            calc |∑ p ∈ P, (((smoothUpToReal (x / p) p).card : ℝ) -
                    x * ((1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)))|
                ≤ ∑ p ∈ P, |((smoothUpToReal (x / p) p).card : ℝ) -
                    (x / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
                    rw [show x * ((1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) =
                      (x / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1) by ring])
              _ ≤ ∑ p ∈ P, (2 * C₀ * x / Real.log x) * (1 / (p : ℝ)) :=
                  Finset.sum_le_sum fun p hp ↦ (hp_ih p hp).trans_eq (by ring)
              _ = (2 * C₀ * x / Real.log x) * ∑ p ∈ P, (1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * C₀ * (B + 9) * x / Real.log x :=
                  (mul_le_mul_of_nonneg_left hP_inv_le (by positivity)).trans_eq (by ring)
          have hrho_diff : dickmanRho B - dickmanRho u = ∫ t in B..u, dickmanRho (t - 1) / t := by
            rw [dickmanRho_eq_one_sub_integral (by linarith : 1 ≤ B),
              dickmanRho_eq_one_sub_integral hu1]
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_dickmanRho_sub_one_div zero_lt_one (zero_lt_two.trans_le hB_ge2))
              (intervalIntegrable_dickmanRho_sub_one_div
                (zero_lt_two.trans_le hB_ge2) (zero_lt_one.trans_le hu1))
            linarith
          have hriem := abs_sum_Ioc_dickmanRho_sub_integral_le hB_ge2 huB.le hx
            (by linarith : 4 * u ≤ Real.log x)
          have hriem_x : |x * (∑ p ∈ P, (1 / (p : ℝ)) *
                dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) -
              x * (dickmanRho B - dickmanRho u)| ≤ 80 * (B + 1) ^ 2 * x / Real.log x := by
            rw [hrho_diff, ← mul_sub, abs_mul, abs_of_pos hx0]
            have hu_sq : u ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
            have h1 : 80 * u ^ 2 / Real.log x ≤ 80 * (B + 1) ^ 2 / Real.log x :=
              div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
            calc x * |(∑ p ∈ P, (1 / (p : ℝ)) *
                    dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) -
                  ∫ t in B..u, dickmanRho (t - 1) / t|
                ≤ x * (80 * u ^ 2 / Real.log x) := mul_le_mul_of_nonneg_left hriem hx0.le
              _ ≤ x * (80 * (B + 1) ^ 2 / Real.log x) := mul_le_mul_of_nonneg_left h1 hx0.le
              _ = 80 * (B + 1) ^ 2 * x / Real.log x := by ring
          rw [hcast]
          set D₁ := ((smoothUpToReal x z).card : ℝ) - x * dickmanRho B
          set D₂ := (∑ p ∈ P, ((smoothUpToReal (x / p) p).card : ℝ)) -
            x * ∑ p ∈ P, (1 / (p : ℝ)) * dickmanRho (Real.log x / Real.log (p : ℝ) - 1)
          set D₃ := x * (∑ p ∈ P, (1 / (p : ℝ)) *
            dickmanRho (Real.log x / Real.log (p : ℝ) - 1)) - x * (dickmanRho B - dickmanRho u)
          rw [show (((smoothUpToReal x z).card : ℝ) -
                ∑ p ∈ P, ((smoothUpToReal (x / p) p).card : ℝ)) - x * dickmanRho u =
              D₁ - D₂ - D₃ by dsimp [D₁, D₂, D₃]; ring]
          have htri : |D₁ - D₂ - D₃| ≤ |D₁ - D₂| + |D₃| := abs_sub_le_add_abs (D₁ - D₂) D₃
          have htri12 : |D₁ - D₂| ≤ |D₁| + |D₂| := abs_sub_le_add_abs D₁ D₂
          have hC1_eq : (C₀ + 2 * C₀ * (B + 9) + 80 * (B + 1) ^ 2) * x / Real.log x ≤
              C₁ * x / Real.log x := by
            have : 0 ≤ 4 * (B + 1) := by positivity
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) hx0.le) hlogx_pos.le
          have hadd : C₀ * x / Real.log x + 2 * C₀ * (B + 9) * x / Real.log x +
              80 * (B + 1) ^ 2 * x / Real.log x =
              (C₀ + 2 * C₀ * (B + 9) + 80 * (B + 1) ^ 2) * x / Real.log x := by ring
          linarith

/-- **Quantitative Dickman--de Bruijn smooth counting theorem**: for every $U \in \mathbb{R}$,
there exists $C > 0$ such that uniformly for all $u \in [1, U]$ and $x \ge 2$,
$$\bigl||\mathcal{S}(x, x^{1 / u})| - x \rho(u)\bigr| \le \frac{C x}{\log x}.$$ -/
theorem exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le (U : ℝ) :
    ∃ C > 0, ∀ u ∈ Set.Icc 1 U, ∀ x : ℝ, 2 ≤ x →
      |((smoothUpToReal x (x ^ (1 / u))).card : ℝ) - x * dickmanRho u| ≤
        C * x / Real.log x := by
  obtain ⟨C, hC_pos, hstage⟩ := exists_abs_card_smoothUpToReal_stage ⌈U⌉₊
  exact ⟨C, hC_pos, fun u hu x hx ↦ hstage u ⟨hu.1, by linarith [hu.2, Nat.le_ceil U]⟩ x hx⟩

/-- **Smooth number counting asymptotic** for `Nat.smoothUpToReal`:
for every fixed $u \ge 1$, $|\mathcal{S}(x, x^{1 / u})| / x \to \rho(u)$ as $x \to \infty$. -/
theorem tendsto_card_smoothUpToReal_div_atTop {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (fun x : ℝ ↦ ((smoothUpToReal x (x ^ (1 / u))).card : ℝ) / x)
      atTop (𝓝 (dickmanRho u)) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le u
  have hsub : Tendsto (fun x : ℝ ↦
      ((smoothUpToReal x (x ^ (1 / u))).card : ℝ) / x - dickmanRho u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ C / Real.log x) ?_
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have heq : ((smoothUpToReal x (x ^ (1 / u))).card : ℝ) / x - dickmanRho u =
        (((smoothUpToReal x (x ^ (1 / u))).card : ℝ) - x * dickmanRho u) / x := by
      field_simp [hx0.ne']
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    exact (hbound u ⟨hu, le_rfl⟩ x hx).trans_eq (by ring)
  simpa using hsub.add_const (dickmanRho u)

/-- **Smooth number counting asymptotic** in terms of `Nat.smoothNumbers`: for every fixed
$u \ge 1$,
$$\frac{\bigl|\{n \in [1, \lfloor x \rfloor_+] :
    n \in \mathcal{S}(\lfloor x^{1 / u} \rfloor_+ + 1)\}\bigr|}{x} \longrightarrow \rho(u)$$
as $x \to \infty$. -/
theorem tendsto_card_filter_smoothNumbers_div_atTop {u : ℝ} (hu : 1 ≤ u) :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (· ∈ Nat.smoothNumbers (⌊x ^ (1 / u)⌋₊ + 1))).card : ℝ) / x)
      atTop (𝓝 (dickmanRho u)) := by
  refine (tendsto_card_smoothUpToReal_div_atTop hu).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [smoothUpToReal_eq_smoothNumbersUpTo (Real.rpow_nonneg hx0 _)]
  congr 3
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_smoothNumbersUpTo]
  exact ⟨fun ⟨hnx, hmem⟩ ↦
      ⟨⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hmem), hnx⟩, hmem⟩,
    fun ⟨⟨_, hnx⟩, hmem⟩ ↦ ⟨hnx, hmem⟩⟩

end Nat

end SmoothCountingAsymptotics
