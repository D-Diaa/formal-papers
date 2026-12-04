module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# The $(1, 1)$ Fox–Wright Hypergeometric Function

Develops the specialized $(1, 1)$ Fox–Wright generalized hypergeometric series
$${}_1\Psi_1\!\left[\begin{matrix} (a, \alpha) \\ (b, \beta) \end{matrix} \;\middle|\; z\right]
  = \sum_{k=0}^{\infty}
    \frac{\Gamma(a + \alpha k)}{\Gamma(b + \beta k)} \frac{z^k}{k!}$$
introduced by E. M. Wright (1935) and C. Fox (1961), together with Schwarz reflection symmetry,
exponential reduction ${}_1\Psi_1[(a, \alpha); (a, \alpha) \mid z] = e^z$, Stirling asymptotics
for linearly shifted Gamma factors, global entirety on $\mathbb{C}$ when $\alpha > 0$,
$\beta > 0$, and $\beta - \alpha > -1$ (following A. A. Kilbas, M. Saigo, and J. J. Trujillo,
*Fract. Calc. Appl. Anal.* 5(4), 437–460, 2002), and divergence on the critical boundary
$\beta - \alpha = -1$.

## Main declarations

* `Complex.foxWright11Coeff`, `Complex.foxWright11`, `Complex.foxWright11Coeff_zero`,
  `Complex.foxWright11_zero`, `Complex.foxWright11Coeff_ofReal`, `Complex.star_foxWright11Coeff`,
  `Complex.star_foxWright11`, `Complex.star_foxWright11_ofReal`, `Complex.foxWright11_self_eq_exp`,
  `Complex.foxWright11_self_eq_exp_of_re_pos`: $(1, 1)$ Fox–Wright coefficient sequence, power
  series, origin evaluation, conjugation symmetry, real-parameter reduction, and exponential
  reduction.
* `Complex.exists_abs_log_norm_Gamma_linear_sub_le`,
  `Complex.exists_norm_foxWright11Coeff_mul_pow_le_geometric`,
  `Complex.summable_norm_foxWright11`, `Complex.summable_foxWright11`,
  `Complex.hasSum_foxWright11`, `Complex.hasFPowerSeriesOnBall_foxWright11`,
  `Complex.analyticOnNhd_foxWright11`, `Complex.differentiable_foxWright11`:
  Stirling asymptotics, uniform geometric bounds on disks, absolute convergence, global power
  series of infinite radius, analyticity, and complex differentiability on $\mathbb{C}$.
* `Complex.foxWright11Coeff_one_two_one_one`,
  `Complex.not_summable_foxWright11Coeff_boundary_of_norm_ge`,
  `Complex.not_summable_foxWright11Coeff_boundary`: central-binomial specialization at
  $(a, \alpha) = (1, 2)$, $(b, \beta) = (1, 1)$ showing failure of unconditional (absolute)
  summability for $|z| \ge 1/4$ (and divergence at $z = 1/4$) on the critical boundary
  $\beta - \alpha = -1$.
-/

public section

open Filter Set
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Specialized `(1, 1)` Fox–Wright Series -/

/-- Degree-`k` Taylor coefficient of the $(1, 1)$ Fox–Wright function:
$\frac{\Gamma(a + \alpha k)}{\Gamma(b + \beta k)\, k!}$. -/
noncomputable def foxWright11Coeff (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) : ℂ :=
  (Gamma (a + (α : ℂ) * (k : ℂ)) / Gamma (b + (β : ℂ) * (k : ℂ))) / (k.factorial : ℂ)

/-- Unapplied unfolding of `Complex.foxWright11Coeff`. -/
theorem foxWright11Coeff_def (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11Coeff a α b β = fun k : ℕ ↦
      (Gamma (a + (α : ℂ) * (k : ℂ)) / Gamma (b + (β : ℂ) * (k : ℂ))) / (k.factorial : ℂ) := by
  rfl

/-- Termwise formula for `Complex.foxWright11Coeff`. -/
theorem foxWright11Coeff_apply (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) :
    foxWright11Coeff a α b β k =
      (Gamma (a + (α : ℂ) * (k : ℂ)) / Gamma (b + (β : ℂ) * (k : ℂ))) / (k.factorial : ℂ) := by
  rfl

/-- Constant term of `Complex.foxWright11Coeff` at `k = 0`. -/
@[simp, grind =]
theorem foxWright11Coeff_zero (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11Coeff a α b β 0 = Gamma a / Gamma b := by
  simp [foxWright11Coeff_apply]

/-- The $(1, 1)$ Fox–Wright function
${}_1\Psi_1[(a, \alpha); (b, \beta) \mid z] =
\sum_{k=0}^\infty \frac{\Gamma(a + \alpha k)}{\Gamma(b + \beta k)} \frac{z^k}{k!}$. -/
noncomputable def foxWright11 (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, foxWright11Coeff a α b β k * z ^ k

/-- Unapplied unfolding of `Complex.foxWright11`. -/
theorem foxWright11_def (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11 a α b β = fun z : ℂ ↦ ∑' k : ℕ, foxWright11Coeff a α b β k * z ^ k := by
  rfl

/-- Series evaluation formula for `Complex.foxWright11`. -/
theorem foxWright11_apply (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) :
    foxWright11 a α b β z = ∑' k : ℕ, foxWright11Coeff a α b β k * z ^ k := by
  rfl

/-- Origin value ${}_1\Psi_1[(a, \alpha); (b, \beta) \mid 0] = \Gamma(a) / \Gamma(b)$. -/
@[simp, grind =]
theorem foxWright11_zero (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11 a α b β 0 = Gamma a / Gamma b := by
  rw [foxWright11_apply, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- Real-parameter formula for `Complex.foxWright11Coeff` in terms of `Real.Gamma`. -/
theorem foxWright11Coeff_ofReal (a α b β : ℝ) (k : ℕ) :
    foxWright11Coeff (a : ℂ) α (b : ℂ) β k =
      ((Real.Gamma (a + α * k) / Real.Gamma (b + β * k) / k.factorial : ℝ) : ℂ) := by
  rw [foxWright11Coeff_apply,
    show (a : ℂ) + (α : ℂ) * (k : ℂ) = ((a + α * k : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + (β : ℂ) * (k : ℂ) = ((b + β * k : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal, Gamma_ofReal]
  push_cast
  rfl

/-- Complex conjugation of `Complex.foxWright11Coeff` conjugates the shift parameters while
preserving the real scaling parameters. -/
theorem star_foxWright11Coeff (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) :
    star (foxWright11Coeff a α b β k) = foxWright11Coeff (star a) α (star b) β k := by
  simp only [foxWright11Coeff_apply, Complex.star_def, map_div₀, map_natCast,
    ← Gamma_conj, map_add, map_mul, conj_ofReal]

/-- Complex conjugation identity for `Complex.foxWright11`. -/
theorem star_foxWright11 (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) :
    star (foxWright11 a α b β z) = foxWright11 (star a) α (star b) β (star z) := by
  rw [foxWright11_apply, foxWright11_apply, Complex.star_def, conj_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_mul, map_pow, ← Complex.star_def, star_foxWright11Coeff]

/-- Schwarz reflection symmetry for `Complex.foxWright11` with real parameters. -/
theorem star_foxWright11_ofReal (a α b β : ℝ) (z : ℂ) :
    star (foxWright11 (a : ℂ) α (b : ℂ) β z) = foxWright11 (a : ℂ) α (b : ℂ) β (star z) := by
  rw [star_foxWright11, Complex.star_def, conj_ofReal, conj_ofReal, ← Complex.star_def]

/-- Exponential reduction ${}_1\Psi_1[(a, \alpha); (a, \alpha) \mid z] = e^z$ whenever
$a + \alpha k$ avoids all nonpositive integers. -/
theorem foxWright11_self_eq_exp {a : ℂ} {α : ℝ}
    (ha : ∀ k m : ℕ, a + (α : ℂ) * (k : ℂ) ≠ -(m : ℂ)) (z : ℂ) :
    foxWright11 a α a α z = exp z := by
  rw [foxWright11_apply, exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k ↦ ?_
  have hΓ : Gamma (a + (α : ℂ) * (k : ℂ)) ≠ 0 := Gamma_ne_zero (ha k)
  rw [foxWright11Coeff_apply, div_self hΓ, div_mul_eq_mul_div, one_mul]

/-- Exponential reduction ${}_1\Psi_1[(a, \alpha); (a, \alpha) \mid z] = e^z$ for
$\mathrm{Re}(a) > 0$ and $\alpha \ge 0$. -/
theorem foxWright11_self_eq_exp_of_re_pos {a : ℂ} {α : ℝ} (ha : 0 < a.re) (hα : 0 ≤ α)
    (z : ℂ) : foxWright11 a α a α z = exp z := by
  refine foxWright11_self_eq_exp (fun k m h ↦ ?_) z
  have hre := congrArg re h
  simp only [add_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero, sub_zero,
    neg_re] at hre
  have hk : 0 ≤ α * (k : ℝ) := mul_nonneg hα (Nat.cast_nonneg k)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-! ### Stirling Asymptotics and Global Entirety -/

/-- Bounded remainder in Stirling's asymptotic expansion for $\log \|\Gamma(c + \gamma k)\|$ as
$k \to \infty$ for $c \in \mathbb{C}$ and $\gamma > 0$:
$$\log \|\Gamma(c + \gamma k)\| = \gamma k \log k + (\gamma \log \gamma - \gamma) k
  + \bigl(\mathrm{Re}(c) - \tfrac{1}{2}\bigr) \log k + O(1).$$ -/
theorem exists_abs_log_norm_Gamma_linear_sub_le (c : ℂ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : ℕ in atTop,
      0 < (c + (γ : ℂ) * (k : ℂ)).re ∧
      |Real.log ‖Gamma (c + (γ : ℂ) * (k : ℂ))‖ -
        (γ * (k : ℝ) * Real.log (k : ℝ) + (γ * Real.log γ - γ) * (k : ℝ) +
          (c.re - 1 / 2) * Real.log (k : ℝ))| ≤ M := by
  let M : ℝ :=
    2 + 4 * ‖c‖ + Real.pi * ‖c‖ + |(c.re - 1 / 2) * Real.log γ - c.re| +
      |Real.log (2 * Real.pi) / 2|
  have hM : 0 ≤ M := by positivity
  refine ⟨M, hM, ?_⟩
  have hgk : Tendsto (fun k : ℕ ↦ γ * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop' hγ
  filter_upwards [eventually_ge_atTop 1,
    hgk.eventually_ge_atTop (2 * ‖c‖ + |c.re - 1 / 2| + 2)] with k hk1 hlarge
  set s : ℂ := c + (γ : ℂ) * (k : ℂ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hgk_pos : 0 < γ * (k : ℝ) := mul_pos hγ hk_pos
  have hs_re_eq : s.re = c.re + γ * (k : ℝ) := by simp [s]
  have hs_im_eq : s.im = c.im := by simp [s]
  have hc_re_ge : -‖c‖ ≤ c.re := neg_le_of_abs_le (abs_re_le_norm c)
  have hs_re_pos : 0 < s.re := by linarith [abs_nonneg (c.re - 1 / 2)]
  refine ⟨hs_re_pos, ?_⟩
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re_pos
  have hs_norm_ge_half : γ * (k : ℝ) / 2 ≤ ‖s‖ := by
    have hre_le : s.re ≤ ‖s‖ := re_le_norm s
    linarith [abs_nonneg (c.re - 1 / 2)]
  have hs_norm_ge_one : 1 ≤ ‖s‖ := by
    have hre_le : s.re ≤ ‖s‖ := re_le_norm s
    linarith [norm_nonneg c, abs_nonneg (c.re - 1 / 2)]
  have hs_norm_pos : 0 < ‖s‖ := by linarith
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hs_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖s‖ ≤ 2 := div_le_of_le_mul₀ hs_norm_pos.le zero_le_two (by linarith)
  have hnorm_gk : ‖(γ : ℂ) * (k : ℂ)‖ = γ * (k : ℝ) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hγ.le, norm_natCast]
  have hnorm_upper : ‖s‖ - γ * (k : ℝ) ≤ ‖c‖ := by
    have h := norm_add_le c ((γ : ℂ) * (k : ℂ))
    rw [hnorm_gk] at h
    linarith
  have hnorm_lower : γ * (k : ℝ) - ‖s‖ ≤ ‖c‖ := by
    have h := norm_sub_le s c
    rw [show s - c = (γ : ℂ) * (k : ℂ) from add_sub_cancel_left _ _, hnorm_gk] at h
    linarith
  have hlog_upper : Real.log ‖s‖ - Real.log (γ * (k : ℝ)) ≤ 2 * ‖c‖ / (γ * (k : ℝ)) := by
    rw [← Real.log_div hs_norm_pos.ne' hgk_pos.ne']
    calc Real.log (‖s‖ / (γ * (k : ℝ)))
        ≤ ‖s‖ / (γ * (k : ℝ)) - 1 := Real.log_le_sub_one_of_pos (div_pos hs_norm_pos hgk_pos)
      _ = (‖s‖ - γ * (k : ℝ)) / (γ * (k : ℝ)) := by field_simp [hgk_pos.ne']
      _ ≤ ‖c‖ / (γ * (k : ℝ)) := div_le_div_of_nonneg_right hnorm_upper hgk_pos.le
      _ ≤ 2 * ‖c‖ / (γ * (k : ℝ)) := by gcongr; linarith [norm_nonneg c]
  have hlog_lower : Real.log (γ * (k : ℝ)) - Real.log ‖s‖ ≤ 2 * ‖c‖ / (γ * (k : ℝ)) := by
    rw [← Real.log_div hgk_pos.ne' hs_norm_pos.ne']
    calc Real.log (γ * (k : ℝ) / ‖s‖)
        ≤ γ * (k : ℝ) / ‖s‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hgk_pos hs_norm_pos)
      _ = (γ * (k : ℝ) - ‖s‖) / ‖s‖ := by field_simp [hs_norm_pos.ne']
      _ ≤ ‖c‖ / ‖s‖ := div_le_div_of_nonneg_right hnorm_lower hs_norm_pos.le
      _ ≤ ‖c‖ / (γ * (k : ℝ) / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg c) (half_pos hgk_pos) hs_norm_ge_half
      _ = 2 * ‖c‖ / (γ * (k : ℝ)) := by ring
  have hlog_abs : |Real.log ‖s‖ - Real.log (γ * (k : ℝ))| ≤ 2 * ‖c‖ / (γ * (k : ℝ)) :=
    abs_sub_le_iff.mpr ⟨hlog_upper, hlog_lower⟩
  have hre_abs : |s.re - 1 / 2| ≤ 2 * (γ * (k : ℝ)) := by
    rw [hs_re_eq, show c.re + γ * (k : ℝ) - 1 / 2 = γ * (k : ℝ) + (c.re - 1 / 2) by ring]
    calc |γ * (k : ℝ) + (c.re - 1 / 2)|
        ≤ |γ * (k : ℝ)| + |c.re - 1 / 2| := abs_add_le _ _
      _ = γ * (k : ℝ) + |c.re - 1 / 2| := by rw [abs_of_pos hgk_pos]
      _ ≤ 2 * (γ * (k : ℝ)) := by linarith [norm_nonneg c]
  have hprod_abs :
      |(s.re - 1 / 2) * (Real.log ‖s‖ - Real.log (γ * (k : ℝ)))| ≤ 4 * ‖c‖ := by
    rw [abs_mul]
    calc |s.re - 1 / 2| * |Real.log ‖s‖ - Real.log (γ * (k : ℝ))|
        ≤ (2 * (γ * (k : ℝ))) * (2 * ‖c‖ / (γ * (k : ℝ))) :=
          mul_le_mul hre_abs hlog_abs (abs_nonneg _) (by positivity)
      _ = 4 * ‖c‖ := by field_simp [hgk_pos.ne']; ring
  have him_abs : |s.im * s.arg| ≤ Real.pi * ‖c‖ := by
    rw [hs_im_eq, abs_mul, mul_comm]
    exact mul_le_mul (abs_arg_le_pi s) (abs_im_le_norm c) (abs_nonneg _) Real.pi_nonneg
  have hlog_gk : Real.log (γ * (k : ℝ)) = Real.log γ + Real.log (k : ℝ) :=
    Real.log_mul hγ.ne' hk_pos.ne'
  have hexpand :
      (s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2 -
        (γ * (k : ℝ) * Real.log (k : ℝ) + (γ * Real.log γ - γ) * (k : ℝ) +
          (c.re - 1 / 2) * Real.log (k : ℝ)) =
      (s.re - 1 / 2) * (Real.log ‖s‖ - Real.log (γ * (k : ℝ))) - s.im * s.arg +
        ((c.re - 1 / 2) * Real.log γ - c.re) + Real.log (2 * Real.pi) / 2 := by
    rw [hs_re_eq, hlog_gk]
    ring
  have hst_abs :
      |Real.log ‖Gamma s‖ -
        ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2)| ≤ 2 :=
    hst.trans herr
  have hconst1 := le_abs_self ((c.re - 1 / 2) * Real.log γ - c.re)
  have hconst2 := neg_le_abs ((c.re - 1 / 2) * Real.log γ - c.re)
  have hconst3 := le_abs_self (Real.log (2 * Real.pi) / 2)
  have hconst4 := neg_le_abs (Real.log (2 * Real.pi) / 2)
  rw [abs_le] at hst_abs hprod_abs him_abs ⊢
  dsimp only [M]
  constructor <;> linarith

private lemma eventually_norm_foxWright11Coeff_mul_pow_le_one
    {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) {S : ℝ} (hS : 0 < S) :
    ∀ᶠ k : ℕ in atTop, ‖foxWright11Coeff a α b β k‖ * S ^ k ≤ 1 := by
  obtain ⟨Ma, _, hMa⟩ := exists_abs_log_norm_Gamma_linear_sub_le a hα
  obtain ⟨Mb, _, hMb⟩ := exists_abs_log_norm_Gamma_linear_sub_le b hβ
  obtain ⟨Mf, _, hMf⟩ := exists_abs_log_norm_Gamma_linear_sub_le 1 (γ := 1) zero_lt_one
  let δ : ℝ := 1 + β - α
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let B₁ : ℝ := (α * Real.log α - α) - (β * Real.log β - β) + 1 + Real.log S
  let B₂ : ℝ := (a.re - 1 / 2) - (b.re - 1 / 2) - 1 / 2
  let B₀ : ℝ := Ma + Mb + Mf
  have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hMa, hMb, hMf,
    hlog_atTop.eventually_ge_atTop (max 1 (3 * (|B₁| + 1) / δ)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (max (3 * (|B₂| + 1) / δ) (3 * (|B₀| + 1) / δ))] with
    k hk1 ha_k hb_k hf_k hlog_ge hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog_ge_one : 1 ≤ Real.log (k : ℝ) := le_of_max_le_left hlog_ge
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have ha_pos : 0 < ‖Gamma (a + (α : ℂ) * (k : ℂ))‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos ha_k.1)
  have hb_pos : 0 < ‖Gamma (b + (β : ℂ) * (k : ℂ))‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hb_k.1)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hSk_pos : 0 < S ^ k := pow_pos hS k
  have hnorm_eq :
      ‖foxWright11Coeff a α b β k‖ * S ^ k =
        (‖Gamma (a + (α : ℂ) * (k : ℂ))‖ / ‖Gamma (b + (β : ℂ) * (k : ℂ))‖) /
          (k.factorial : ℝ) * S ^ k := by
    rw [foxWright11Coeff_apply, norm_div, norm_div, norm_natCast]
  have hterm_pos : 0 < ‖foxWright11Coeff a α b β k‖ * S ^ k := by rw [hnorm_eq]; positivity
  have hlog_term :
      Real.log (‖foxWright11Coeff a α b β k‖ * S ^ k) =
        Real.log ‖Gamma (a + (α : ℂ) * (k : ℂ))‖ -
          Real.log ‖Gamma (b + (β : ℂ) * (k : ℂ))‖ -
          Real.log (k.factorial : ℝ) + (k : ℝ) * Real.log S := by
    rw [hnorm_eq, Real.log_mul (by positivity) hSk_pos.ne',
      Real.log_div (by positivity) hfac_pos.ne',
      Real.log_div ha_pos.ne' hb_pos.ne', Real.log_pow]
  have ha_upper :
      Real.log ‖Gamma (a + (α : ℂ) * (k : ℂ))‖ ≤
        α * (k : ℝ) * Real.log (k : ℝ) + (α * Real.log α - α) * (k : ℝ) +
          (a.re - 1 / 2) * Real.log (k : ℝ) + Ma := by
    linarith [(abs_le.mp ha_k.2).2]
  have hb_lower :
      β * (k : ℝ) * Real.log (k : ℝ) + (β * Real.log β - β) * (k : ℝ) +
          (b.re - 1 / 2) * Real.log (k : ℝ) - Mb ≤
        Real.log ‖Gamma (b + (β : ℂ) * (k : ℂ))‖ := by
    linarith [(abs_le.mp hb_k.2).1]
  have hf_lower :
      (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2) * Real.log (k : ℝ) - Mf ≤
        Real.log (k.factorial : ℝ) := by
    have hf2 := (abs_le.mp hf_k.2).1
    have hGfac : ‖Gamma (1 + ((1 : ℝ) : ℂ) * (k : ℂ))‖ = (k.factorial : ℝ) := by
      rw [ofReal_one, one_mul, add_comm, Gamma_nat_eq_factorial, norm_natCast]
    rw [hGfac, Real.log_one, mul_zero, zero_sub, one_re] at hf2
    linarith
  have hsum_combine :
      Real.log (‖foxWright11Coeff a α b β k‖ * S ^ k) ≤
        -δ * (k : ℝ) * Real.log (k : ℝ) + B₁ * (k : ℝ) + B₂ * Real.log (k : ℝ) + B₀ := by
    dsimp only [δ, B₁, B₂, B₀]
    linarith
  have hpiece1 : B₁ * (k : ℝ) ≤ (δ / 3) * (k : ℝ) * Real.log (k : ℝ) := by
    have hmul : 3 * (|B₁| + 1) ≤ Real.log (k : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (le_of_max_le_right hlog_ge)
    have hB1 : B₁ ≤ |B₁| := le_abs_self B₁
    nlinarith
  have hpiece2 : B₂ * Real.log (k : ℝ) ≤ (δ / 3) * (k : ℝ) * Real.log (k : ℝ) := by
    have hmul : 3 * (|B₂| + 1) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp (le_of_max_le_left hk_ge)
    have hB2 : B₂ ≤ |B₂| := le_abs_self B₂
    nlinarith
  have hpiece3 : B₀ ≤ (δ / 3) * (k : ℝ) * Real.log (k : ℝ) := by
    have hmul : 3 * (|B₀| + 1) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp (le_of_max_le_right hk_ge)
    have hB0 : B₀ ≤ |B₀| := le_abs_self B₀
    have hk_le_klog : δ * (k : ℝ) ≤ δ * (k : ℝ) * Real.log (k : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlog_ge_one
    nlinarith
  have hlog_nonpos : Real.log (‖foxWright11Coeff a α b β k‖ * S ^ k) ≤ 0 := by linarith
  rw [← Real.exp_log hterm_pos, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr hlog_nonpos

/-- Uniform geometric majorization of the $(1, 1)$ Fox–Wright terms on every disk of radius
$R \ge 0$ when $\alpha > 0$, $\beta > 0$, and $\beta - \alpha > -1$. -/
theorem exists_norm_foxWright11Coeff_mul_pow_le_geometric
    {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ k : ℕ, ‖foxWright11Coeff a α b β k‖ * R ^ k ≤ C * (1 / 2 : ℝ) ^ k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_norm_foxWright11Coeff_mul_pow_le_one (a := a) (b := b) hα hβ hΔ
      (S := 2 * R + 1) (by positivity))
  let C : ℝ := 1 + ∑ m ∈ Finset.range N, ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m
  refine ⟨C, fun k ↦ ?_⟩
  have h2R : ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k ≤ C := by
    by_cases hk : k < N
    · have hle : ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k ≤
          ∑ m ∈ Finset.range N, ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m :=
        Finset.single_le_sum (f := fun m : ℕ ↦ ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)
      dsimp only [C]
      linarith
    · have hpow : (2 * R) ^ k ≤ (2 * R + 1) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k
          ≤ ‖foxWright11Coeff a α b β k‖ * (2 * R + 1) ^ k :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ 1 := hN k (le_of_not_gt hk)
        _ ≤ C := by dsimp only [C]; linarith
  calc ‖foxWright11Coeff a α b β k‖ * R ^ k
      = (‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k) * (1 / 2 : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]
        ring_nf
    _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h2R (by positivity)

/-- Norm-summability of the $(1, 1)$ Fox–Wright series for $\alpha > 0$, $\beta > 0$, and
$\beta - \alpha > -1$. -/
theorem summable_norm_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖foxWright11Coeff a α b β k * z ^ k‖ := by
  obtain ⟨C, hC⟩ :=
    exists_norm_foxWright11Coeff_mul_pow_le_geometric (a := a) (b := b) hα hβ hΔ (norm_nonneg z)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_geometric_two.mul_left C)
  rw [norm_mul, norm_pow]
  exact hC k

/-- Summability of the $(1, 1)$ Fox–Wright series for $\alpha > 0$, $\beta > 0$, and
$\beta - \alpha > -1$. -/
theorem summable_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) (z : ℂ) :
    Summable fun k : ℕ ↦ foxWright11Coeff a α b β k * z ^ k :=
  (summable_norm_foxWright11 hα hβ hΔ z).of_norm

/-- Unconditional series convergence of `Complex.foxWright11` on $\mathbb{C}$ for $\alpha > 0$,
$\beta > 0$, and $\beta - \alpha > -1$. -/
theorem hasSum_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) (z : ℂ) :
    HasSum (fun k : ℕ ↦ foxWright11Coeff a α b β k * z ^ k) (foxWright11 a α b β z) :=
  (summable_foxWright11 hα hβ hΔ z).hasSum

/-- Global formal power-series representation of `Complex.foxWright11` with infinite radius for
$\alpha > 0$, $\beta > 0$, and $\beta - \alpha > -1$. -/
theorem hasFPowerSeriesOnBall_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) :
    HasFPowerSeriesOnBall (foxWright11 a α b β)
      (FormalMultilinearSeries.ofScalars ℂ (foxWright11Coeff a α b β)) 0 ⊤ := by
  let P := FormalMultilinearSeries.ofScalars ℂ (foxWright11Coeff a α b β)
  have hrad : P.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (summable_norm_foxWright11 (a := a) (b := b) hα hβ hΔ (r.1 : ℂ)).congr fun k ↦ ?_
    dsimp only [P]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg r.2]
    rfl
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  refine (hasSum_foxWright11 hα hβ hΔ y).congr_fun fun k ↦ ?_
  simp [mul_comm]

/-- Entire analyticity of `Complex.foxWright11` on $\mathbb{C}$ for $\alpha > 0$, $\beta > 0$, and
$\beta - \alpha > -1$. -/
theorem analyticOnNhd_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) :
    AnalyticOnNhd ℂ (foxWright11 a α b β) univ :=
  fun _ _ ↦ (hasFPowerSeriesOnBall_foxWright11 hα hβ hΔ).analyticAt_of_mem (by simp)

/-- Complex differentiability of `Complex.foxWright11` across $\mathbb{C}$ for $\alpha > 0$,
$\beta > 0$, and $\beta - \alpha > -1$. -/
theorem differentiable_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) :
    Differentiable ℂ (foxWright11 a α b β) :=
  fun z ↦ (analyticOnNhd_foxWright11 hα hβ hΔ z (mem_univ z)).differentiableAt

/-! ### Critical-Boundary Divergence at `β - α = -1` -/

private lemma four_pow_mul_sq_factorial_le (k : ℕ) :
    4 ^ k * k.factorial * k.factorial ≤ (2 * k + 1) * (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    calc 4 ^ (k + 1) * (k + 1).factorial * (k + 1).factorial
        = (4 * (k + 1) * (k + 1)) * (4 ^ k * k.factorial * k.factorial) := by
          rw [pow_succ', Nat.factorial_succ]; ring
      _ ≤ (4 * (k + 1) * (k + 1)) * ((2 * k + 1) * (2 * k).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ ((2 * (k + 1) + 1) * (2 * k + 2)) * ((2 * k + 1) * (2 * k).factorial) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2 * (k + 1) + 1) * (2 * (k + 1)).factorial := by
          rw [h2k]; ring

/-- Central-binomial evaluation of `Complex.foxWright11Coeff` at the critical-boundary parameters
$(a, \alpha) = (1, 2)$ and $(b, \beta) = (1, 1)$, where $\beta - \alpha = -1$. -/
theorem foxWright11Coeff_one_two_one_one (k : ℕ) :
    foxWright11Coeff 1 2 1 1 k = ((2 * k).choose k : ℂ) := by
  rw [foxWright11Coeff_apply,
    show (1 : ℂ) + ((2 : ℝ) : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring,
    show (1 : ℂ) + ((1 : ℝ) : ℂ) * (k : ℂ) = (k : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  have hchoose_nat : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
    rwa [show 2 * k - k = k by omega] at h
  have hchoose : ((2 * k).choose k : ℂ) * (k.factorial : ℂ) * (k.factorial : ℂ) =
      ((2 * k).factorial : ℂ) := by exact_mod_cast hchoose_nat
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff hfac_ne, div_eq_iff hfac_ne]
  exact hchoose.symm

/-- Failure of unconditional (equivalently, absolute) summability of the critical-boundary
Fox–Wright series ${}_1\Psi_1[(1, 2); (1, 1) \mid z]$ at every $z \in \mathbb{C}$ with
$\|z\| \ge 1/4$, establishing sharpness of the entirety condition $\beta - \alpha > -1$. -/
theorem not_summable_foxWright11Coeff_boundary_of_norm_ge {z : ℂ} (hz : (4⁻¹ : ℝ) ≤ ‖z‖) :
    ¬ Summable fun k : ℕ ↦ foxWright11Coeff 1 2 1 1 k * z ^ k := by
  intro hsum
  have hnorm : Summable fun k : ℕ ↦ ‖foxWright11Coeff 1 2 1 1 k * z ^ k‖ := hsum.norm
  have hharm : Summable fun k : ℕ ↦ (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hnorm
    rw [foxWright11Coeff_one_two_one_one, norm_mul, norm_natCast, norm_pow]
    have hpow : (4⁻¹ : ℝ) ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by positivity) hz k
    have hbinom : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      have hnat := four_pow_mul_sq_factorial_le k
      have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
      rw [show 2 * k - k = k by omega] at hchoose
      rw [← hchoose] at hnat
      have hfac_pos : 0 < k.factorial * k.factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
      have hmul_le : 4 ^ k * (k.factorial * k.factorial) ≤
          ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial) := by
        calc 4 ^ k * (k.factorial * k.factorial)
            = 4 ^ k * k.factorial * k.factorial := by ring
          _ ≤ (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := hnat
          _ = ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial) := by ring
      exact_mod_cast Nat.le_of_mul_le_mul_right hmul_le hfac_pos
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h2kpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    calc (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))
        ≤ 1 / (2 * (k : ℝ) + 1) := by gcongr; push_cast; linarith
      _ ≤ ((2 * k).choose k : ℝ) * (4⁻¹ : ℝ) ^ k := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2kpos h4pos]
          linarith
      _ ≤ ((2 * k).choose k : ℝ) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hinv : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := by
    refine (hharm.mul_left 2).congr fun k ↦ ?_
    field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- Divergence of the critical-boundary Fox–Wright series ${}_1\Psi_1[(1, 2); (1, 1) \mid z]$ at
the radius endpoint $z = 1/4$. -/
theorem not_summable_foxWright11Coeff_boundary :
    ¬ Summable fun k : ℕ ↦ foxWright11Coeff 1 2 1 1 k * (4⁻¹ : ℂ) ^ k := by
  refine not_summable_foxWright11Coeff_boundary_of_norm_ge ?_
  norm_num

end Complex
