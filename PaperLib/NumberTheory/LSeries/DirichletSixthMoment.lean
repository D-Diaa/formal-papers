module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Sixth Moments of Dirichlet $L$-Functions and $\zeta(s)$ on the Line $\mathrm{Re}(s) = 7/12$

Formalizes Meurman's uniform sixth-moment pillar for Dirichlet $L$-functions on the vertical line
$\mathrm{Re}(s) = 7/12$ (Meurman 1986; extending Ivić 1985 for $\zeta(s)$), its specialization to
the Riemann zeta function, dyadic weighted third-moment and unweighted third-moment corollaries,
unconditional sixth-moment bounds in the half-plane of absolute convergence $\sigma > 1$, and
sharpness counterexamples showing that neither the lower height cutoff $T \ge 1$ nor the avoidance
of the pole $\sigma = 1$ can be omitted.

## Main declarations

- **Canonical `megatheorem` (`DirichletCharacter`)**:
  `PaperLib.DirichletCharacter.exists_integral_norm_LFunction_seven_twelfths_pow_six_le`
  (Meurman 1986:
  for every $\varepsilon > 0$, there exist $\delta, C > 0$ such that for all $q \ge 1$,
  $\chi \bmod q$, $N > 1$, $T \ge 1$ with $q \le N^\delta$,
  $\int_{-T}^T \|L(\chi, 7/12 + it)\|^6\,dt \le C T (N T)^\varepsilon$).
- **`@[megatheorem_corollary]` consequences**:
  - `PaperLib.Complex.exists_integral_norm_riemannZeta_seven_twelfths_pow_six_le`: Ivić's
    sixth-moment
    estimate $\int_{-T}^T \|\zeta(7/12 + it)\|^6\,dt \le C T^{1 + \varepsilon}$ deduced at
    $q = 1$, $\chi = 1$, $N = 2$.
  - `PaperLib.DirichletCharacter.exists_integral_norm_LFunction_seven_twelfths_pow_three_le` and
    `PaperLib.Complex.exists_integral_norm_riemannZeta_seven_twelfths_pow_three_le`: unweighted
    third-moment
    bounds on $[-T, T]$.
  - `PaperLib.Complex.exists_integral_norm_riemannZeta_seven_twelfths_pow_three_div_le`: dyadic
    weighted
    third-moment bound $\int_{-T}^T \|\zeta(7/12 + it)\|^3 / (1 + |t|)\,dt \le C T^\varepsilon$.
- **Unmarked theorems (under standard Lean axioms)**:
  - `PaperLib.DirichletCharacter.norm_LFunction_le_of_one_lt_re`,
    `PaperLib.DirichletCharacter.integral_norm_LFunction_pow_six_le_of_one_lt`, and
    `PaperLib.Complex.integral_norm_riemannZeta_pow_six_le_of_one_lt`: unconditional pointwise and
    sixth-moment bounds in the half-plane $\sigma > 1$.
  - `PaperLib.Complex.not_exists_integral_norm_riemannZeta_two_pow_six_le_rpow_all_pos`:
    sharpness of the
    cutoff $T \ge 1$ (no bound $C T^{1 + \varepsilon}$ holds for all $T > 0$ when $\varepsilon > 0$,
    already on the convergent line $\sigma = 2$).
  - `PaperLib.Complex.not_exists_uniform_sixth_moment_riemannZeta_Ioc_one_two`: failure of uniform
    sixth-moment boundedness on $[-1, 1]$ across $\sigma \in (1, 2]$ due to the pole at $s = 1$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real Interval

/-! ### Unconditional sixth-moment bounds in the half-plane $\sigma > 1$ (standard Lean axioms only)
-/

namespace PaperLib.Complex

open _root_.Complex

private lemma tsum_nat_add_one_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + (σ - 1)⁻¹ := by
  have hsumm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    (summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow (p := -σ)).mpr (by linarith))
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ ↦ x ^ (-σ)) 1
    (fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le zero_lt_one (by simpa using hx)) hxy (by linarith))
    (by simpa using integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one)
    (fun t ht ↦ Real.rpow_nonneg (zero_lt_one.trans (by simpa using ht)).le _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show -(1 : ℝ) / (-σ + 1) = (σ - 1)⁻¹ by
      rw [inv_eq_one_div]
      field_simp [show -σ + 1 ≠ 0 by linarith, show σ - 1 ≠ 0 by linarith]; ring] at htail
  rw [hsumm.tsum_eq_zero_add]; simp only [zero_add, Nat.cast_one, Real.one_rpow]; linarith

private lemma re_add_mul_I_ne_one {σ : ℝ} (hσ : σ ≠ 1) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I ≠ 1 :=
  fun h ↦ hσ (by simpa using congrArg _root_.Complex.re h)

private lemma continuous_norm_riemannZeta_vertical {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖) :=
  continuous_norm.comp (continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_riemannZeta (re_add_mul_I_ne_one hσ t)).continuousAt.comp
      (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) (by fun_prop))

end PaperLib.Complex

namespace PaperLib.DirichletCharacter

open _root_.Complex _root_.DirichletCharacter

private lemma continuous_norm_LFunction_vertical {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous (fun t : ℝ ↦ ‖_root_.DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖) :=
  continuous_norm.comp (continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_LFunction χ _
      (Or.inl (PaperLib.Complex.re_add_mul_I_ne_one hσ t))).continuousAt.comp
        (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) (by fun_prop))

/-- Unconditional Dirichlet-series upper bound $\|L(\chi, s)\| \le 1 + (\mathrm{Re}(s) - 1)^{-1}$
for every Dirichlet character $\chi$ modulo $q \ge 1$ and every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1$. -/
theorem norm_LFunction_le_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖LFunction χ s‖ ≤ 1 + (s.re - 1)⁻¹ := by
  rw [LFunction_eq_LSeries χ hs]
  have hsumm : Summable (fun n : ℕ ↦ ‖LSeries.term (χ ·) s n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_re (fun _ _ ↦ χ.norm_le_one _) hs).norm
  refine ((norm_tsum_le_tsum_norm hsumm).trans_eq (by
    rw [hsumm.tsum_eq_zero_add]; simp [LSeries.term_zero])).trans ((Summable.tsum_le_tsum
      (fun n ↦ by
        rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
          _root_.Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Real.rpow_neg (by positivity),
          inv_eq_one_div]
        exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity))
    ((summable_nat_add_iff 1).mpr hsumm)
    ((summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)))).trans
    (PaperLib.Complex.tsum_nat_add_one_rpow_neg_le hs))

/-- Unconditional sixth-moment bound in the half-plane of absolute convergence $\sigma > 1$:
for every modulus $q \ge 1$, character $\chi \bmod q$, abscissa $\sigma > 1$, and height $T \ge 0$,
$\int_{-T}^T \|L(\chi, \sigma + it)\|^6\,dt \le 2 T (1 + (\sigma - 1)^{-1})^6$. -/
theorem integral_norm_LFunction_pow_six_le_of_one_lt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ T : ℝ} (hσ : 1 < σ) (hT : 0 ≤ T) :
    (∫ t in (-T)..T, ‖LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤
      2 * T * (1 + (σ - 1)⁻¹) ^ 6 := by
  have hcont := (continuous_norm_LFunction_vertical χ hσ.ne').pow 6
  have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (g := fun _ ↦ (1 + (σ - 1)⁻¹) ^ 6) fun t _ ↦ by
      have hsre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      have hbd := norm_LFunction_le_of_one_lt_re χ (s := (σ : ℂ) + (t : ℂ) * I)
        (by rw [hsre]; exact hσ)
      rw [hsre] at hbd
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 6
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle.trans_eq (by ring)

end PaperLib.DirichletCharacter

namespace PaperLib.Complex

open _root_.Complex

/-- Unconditional sixth-moment bound for $\zeta(s)$ in the half-plane $\sigma > 1$:
$\int_{-T}^T \|\zeta(\sigma + it)\|^6\,dt \le 2 T (1 + (\sigma - 1)^{-1})^6$ for all $\sigma > 1$
and $T \ge 0$. -/
theorem integral_norm_riemannZeta_pow_six_le_of_one_lt {σ T : ℝ} (hσ : 1 < σ) (hT : 0 ≤ T) :
    (∫ t in (-T)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤
      2 * T * (1 + (σ - 1)⁻¹) ^ 6 := by
  have h := PaperLib.DirichletCharacter.integral_norm_LFunction_pow_six_le_of_one_lt
    (1 : DirichletCharacter ℂ 1) hσ hT
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

/-! ### Sharpness counterexamples (standard Lean axioms only) -/

/-- Sharpness of the lower height cutoff $T \ge 1$: for every $\varepsilon > 0$, no constant
$C \in \mathbb{R}$ can satisfy $\int_{-T}^T \|\zeta(2 + it)\|^6\,dt \le C T^{1 + \varepsilon}$ for
all $T > 0$, because $\zeta(2) = \pi^2 / 6 \ne 0$ makes the integral asymptotic to
$2 |\zeta(2)|^6 T \gg T^{1 + \varepsilon}$ as $T \to 0^+$. -/
theorem not_exists_integral_norm_riemannZeta_two_pow_six_le_rpow_all_pos {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C : ℝ, ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤ C * T ^ (1 + ε) := by
  rintro ⟨C, hC⟩
  have hne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  set m : ℝ := ‖riemannZeta 2‖ ^ 6 / 2
  have hm : 0 < m := by positivity
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ^ 6
  have hf_cont : Continuous f :=
    (continuous_norm_riemannZeta_vertical (by norm_num : (2 : ℝ) ≠ 1)).pow 6
  have hf0 : f 0 = 2 * m := by
    dsimp [f, m]
    rw [zero_mul, add_zero]; ring
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), m < f t :=
    hf_cont.continuousAt.eventually (lt_mem_nhds (by linarith [hm, hf0]))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  set K : ℝ := max C 1
  have hK : 0 < K := by positivity
  set T : ℝ := min (δ / 2) ((m / K) ^ (1 / ε) / 2)
  have hT_pos : 0 < T := lt_min (by positivity) (by positivity)
  have hT_lt_δ : T < δ := (min_le_left _ _).trans_lt (by linarith)
  have hT_lt_pow : T < (m / K) ^ (1 / ε) :=
    (min_le_right _ _).trans_lt (div_two_lt_of_pos (by positivity))
  have hlow : 2 * m * T ≤ ∫ t in (-T)..T, f t := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
      (continuous_const.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
      (f := fun _ ↦ m) fun t ht ↦ (hball (by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr ⟨ht.1, ht.2⟩).trans_lt hT_lt_δ)).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hT_eps : T ^ ε < m / K := by
    have h1 := Real.rpow_lt_rpow hT_pos.le hT_lt_pow hε
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
  have hup : C * T ^ (1 + ε) < 2 * m * T := by
    have h1 : C * T ^ (1 + ε) ≤ K * T * T ^ ε := by
      rw [Real.rpow_add hT_pos, Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) hT_pos.le) (by positivity)
    have h2 : K * T * T ^ ε < K * T * (m / K) :=
      mul_lt_mul_of_pos_left hT_eps (mul_pos hK hT_pos)
    have h3 : K * T * (m / K) = m * T := by field_simp [hK.ne']
    linarith [mul_pos hm hT_pos]
  linarith [hC T hT_pos]

/-- Failure of uniform sixth-moment boundedness near the pole $s = 1$: no constant $C$
satisfies $\int_{-1}^1 \|\zeta(\sigma + it)\|^6\,dt \le C$ uniformly for $\sigma \in (1, 2]$. -/
theorem not_exists_uniform_sixth_moment_riemannZeta_Ioc_one_two :
    ¬ ∃ C : ℝ, ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (∫ t in (-1 : ℝ)..1, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤ C := by
  rintro ⟨C, hC⟩
  have hpole : Tendsto (fun z : ℂ ↦ (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) :=
    riemannZeta_residue_one
  have hnhds : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (1 / 2 : ℝ) < ‖(z - 1) * riemannZeta z‖ :=
    (continuous_norm.continuousAt.tendsto.comp hpole).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  set K : ℝ := max C 1
  have hK : 0 < K := by positivity
  set δ : ℝ := min (min (r / 4) 1) (((2 : ℝ) ^ 11 * K)⁻¹ ^ (1 / 5 : ℝ) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_r : 2 * δ < r := by
    have h1 : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  set σ : ℝ := 1 + δ
  have hσ_mem : σ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 6
  have hf_cont : Continuous f :=
    (continuous_norm_riemannZeta_vertical (by linarith : σ ≠ 1)).pow 6
  have hsub : ∫ t in (-δ)..δ, f t ≤ ∫ t in (-1 : ℝ)..1, f t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-1) (-δ)) (hf_cont.intervalIntegrable (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-1) δ) (hf_cont.intervalIntegrable δ 1)
    have hn1 : 0 ≤ ∫ t in (-1 : ℝ)..(-δ), f t :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith : (-1 : ℝ) ≤ -δ)
        fun _ _ ↦ by positivity
    have hn2 : 0 ≤ ∫ t in δ..1, f t :=
      intervalIntegral.integral_nonneg (μ := volume) hδ_le_one fun _ _ ↦ by positivity
    linarith
  have hpt : ∀ t ∈ Set.Icc (-δ) δ, ((4 * δ)⁻¹) ^ 6 ≤ f t := fun t ht ↦ by
    set z : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hz_sub : z - 1 = (δ : ℂ) + (t : ℂ) * I := by
      dsimp [z, σ]; push_cast; ring
    have hnorm_le : ‖z - 1‖ ≤ 2 * δ := by
      rw [hz_sub]
      calc ‖(δ : ℂ) + (t : ℂ) * I‖ ≤ ‖(δ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = δ + |t| := by
          rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hδ_pos.le, Real.norm_eq_abs]
        _ ≤ 2 * δ := by linarith [abs_le.mpr ht]
    have hz_ne : z ≠ 1 := re_add_mul_I_ne_one (by linarith) t
    have hdist : dist z 1 < r := by
      rw [dist_eq_norm]; linarith
    have hres : (1 / 2 : ℝ) ≤ ‖z - 1‖ * ‖riemannZeta z‖ := by
      simpa [norm_mul] using (hball hdist hz_ne).le
    have hnorm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hzeta_ge : (4 * δ)⁻¹ ≤ ‖riemannZeta z‖ := by
      rw [show (4 * δ)⁻¹ = (1 / 2 : ℝ) / (2 * δ) by field_simp [hδ_pos.ne']; ring]
      exact (div_le_div_of_nonneg_left (by norm_num) hnorm_pos hnorm_le).trans
        ((div_le_iff₀' hnorm_pos).mpr hres)
    exact pow_le_pow_left₀ (by positivity) hzeta_ge 6
  have hlow : 2 * δ * ((4 * δ)⁻¹) ^ 6 ≤ ∫ t in (-δ)..δ, f t := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -δ ≤ δ)
      (continuous_const.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
      (f := fun _ ↦ ((4 * δ)⁻¹) ^ 6) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hδ5 : δ ^ 5 < ((2 : ℝ) ^ 11 * K)⁻¹ := by
    have hlt : δ < (((2 : ℝ) ^ 11 * K)⁻¹) ^ (1 / 5 : ℝ) :=
      (min_le_right _ _).trans_lt (div_two_lt_of_pos (by positivity))
    have hpow := pow_lt_pow_left₀ hlt hδ_pos.le (by norm_num : 5 ≠ 0)
    rwa [← Real.rpow_natCast (((2 : ℝ) ^ 11 * K)⁻¹ ^ (1 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by positivity),
      show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
  have hgt : K < 2 * δ * ((4 * δ)⁻¹) ^ 6 := by
    have hrew : 2 * δ * ((4 * δ)⁻¹) ^ 6 = ((2 : ℝ) ^ 11 * δ ^ 5)⁻¹ := by
      field_simp [hδ_pos.ne']; ring
    rw [hrew]
    have hmul : (2 : ℝ) ^ 11 * δ ^ 5 < K⁻¹ := by
      calc (2 : ℝ) ^ 11 * δ ^ 5 < (2 : ℝ) ^ 11 * ((2 : ℝ) ^ 11 * K)⁻¹ :=
            mul_lt_mul_of_pos_left hδ5 (by positivity)
        _ = K⁻¹ := by field_simp [hK.ne']
    exact (lt_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 11 * δ ^ 5) hK).mp hmul
  linarith [hC σ hσ_mem, le_max_left C 1]

end PaperLib.Complex

/-! ### Meurman's uniform sixth-moment megatheorem on $\mathrm{Re}(s) = 7/12$ and corollaries -/

namespace PaperLib.DirichletCharacter

open _root_.Complex _root_.DirichletCharacter

/-- **Meurman's Uniform Sixth-Moment Theorem on $\mathrm{Re}(s) = 7/12$** (Meurman 1986).
For every $\varepsilon > 0$, there exist $\delta > 0$ and $C > 0$ such that for every modulus
$q \ge 1$, every Dirichlet character $\chi$ modulo $q$, and all real $N > 1$ and $T \ge 1$
satisfying $q \le N^\delta$,
$$\int_{-T}^T \|L(\chi, 7 / 12 + it)\|^6\,dt \le C\,T\,(N T)^\varepsilon.$$
Published proof: T. Meurman, *A generalization of Atkinson's formula to $L$-functions*, Acta Arith.
47 (1986), 351–370 (building on A. Ivić, *The Riemann Zeta-Function*, Wiley, 1985, Eq. (8.80)).
-/
megatheorem exists_integral_norm_LFunction_seven_twelfths_pow_six_le
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N T : ℝ),
        1 < N → 1 ≤ T → (q : ℝ) ≤ N ^ δ →
          (∫ t in (-T)..T,
            ‖_root_.DirichletCharacter.LFunction χ ((7 / 12 : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤
            C * T * (N * T) ^ ε

/-- Uniform unweighted third-moment bound on $\mathrm{Re}(s) = 7/12$ for Dirichlet $L$-functions
with small modulus $q \le N^\delta$, deduced from Meurman's sixth-moment theorem via AM–GM. -/
@[megatheorem_corollary]
theorem exists_integral_norm_LFunction_seven_twelfths_pow_three_le
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N T : ℝ),
        1 < N → 1 ≤ T → (q : ℝ) ≤ N ^ δ →
          (∫ t in (-T)..T,
            ‖_root_.DirichletCharacter.LFunction χ ((7 / 12 : ℂ) + (t : ℂ) * I)‖ ^ 3) ≤
            C * T * (N * T) ^ ε := by
  obtain ⟨δ, hδ, C6, hC6, h6⟩ := exists_integral_norm_LFunction_seven_twelfths_pow_six_le hε
  refine ⟨δ, hδ, (C6 + 2) / 2, by positivity, fun q _ χ N T hN hT hq ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ ‖LFunction χ ((7 / 12 : ℂ) + (t : ℂ) * I)‖
  have hf : Continuous f := by
    simpa using continuous_norm_LFunction_vertical χ (σ := 7 / 12) (by norm_num)
  have hf6 : Continuous (fun t ↦ f t ^ 6) := hf.pow 6
  have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    ((hf.pow 3).intervalIntegrable _ _)
    (((hf6.add continuous_const).div_const 2).intervalIntegrable _ _)
    (f := fun t ↦ f t ^ 3) (g := fun t ↦ (f t ^ 6 + 1) / 2)
    fun t _ ↦ by nlinarith [sq_nonneg (f t ^ 3 - 1)]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hf6.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hle
  have hbound := h6 q χ N T hN hT hq
  have hNT : 1 ≤ (N * T) ^ ε := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hN.le hT) hε.le
  nlinarith

end PaperLib.DirichletCharacter

namespace PaperLib.Complex

open _root_.Complex

private lemma integral_sub_symm_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    {a b R : ℝ} (ha : -R ≤ a) (hb : b ≤ R) : (∫ t in a..b, f t) ≤ ∫ t in (-R)..R, f t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-R) a) (hf.intervalIntegrable a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-R) b) (hf.intervalIntegrable b R)
  have := intervalIntegral.integral_nonneg (μ := volume) ha fun t _ ↦ hf0 t
  have := intervalIntegral.integral_nonneg (μ := volume) hb fun t _ ↦ hf0 t; linarith

private lemma integral_dyadic_decomp {g : ℝ → ℝ} (hg : Continuous g) (S : ℝ) (K : ℕ) :
    ∫ t in (-((2 : ℝ) ^ K * S))..((2 : ℝ) ^ K * S), g t = (∫ t in (-S)..S, g t) +
      ∑ k ∈ Finset.range K, ((∫ t in (-((2 : ℝ) ^ (k + 1) * S))..(-((2 : ℝ) ^ k * S)), g t) +
        (∫ t in ((2 : ℝ) ^ k * S)..((2 : ℝ) ^ (k + 1) * S), g t)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-((2 : ℝ) ^ (K + 1) * S)) (-((2 : ℝ) ^ K * S)))
      (hg.intervalIntegrable (-((2 : ℝ) ^ K * S)) ((2 : ℝ) ^ K * S))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-((2 : ℝ) ^ (K + 1) * S)) ((2 : ℝ) ^ K * S))
      (hg.intervalIntegrable ((2 : ℝ) ^ K * S) ((2 : ℝ) ^ (K + 1) * S)); linarith

private lemma integral_pow_three_div_dyadic_block {f : ℝ → ℝ} {a b R A : ℝ}
    (hf : Continuous f) (hab : a ≤ b) (hR : 0 < R) (hA : 0 < A) (hlen : b - a = R)
    (ha : -(2 * R) ≤ a) (hb : b ≤ 2 * R) (habs : ∀ t ∈ Set.Icc a b, R ≤ 1 + |t|) :
    ∫ t in a..b, f t ^ 3 / (1 + |t|) ≤
      ((∫ t in (-(2 * R))..(2 * R), f t ^ 6) + R * A ^ 2) / (2 * A * R) := by
  have hf6 : Continuous (fun t ↦ f t ^ 6) := hf.pow 6
  have hle := intervalIntegral.integral_mono_on (μ := volume) hab
    (((hf.pow 3).div (by fun_prop) fun _ ↦ by positivity).intervalIntegrable a b)
    (((hf6.add continuous_const).div_const _).intervalIntegrable a b)
    (f := fun t ↦ f t ^ 3 / (1 + |t|)) (g := fun t ↦ (f t ^ 6 + A ^ 2) / (2 * A * R)) fun t ht ↦ by
      have hf3 : f t ^ 3 ≤ (f t ^ 6 + A ^ 2) / (2 * A) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (f t ^ 3 - A)])
      exact (div_le_div₀ (by positivity) hf3 hR (habs t ht)).trans_eq (by rw [div_div])
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (hf6.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, hlen] at hle
  have hsub := integral_sub_symm_le hf6 (fun _ ↦ by positivity) ha hb; exact hle.trans (by gcongr)

private lemma exists_pow_two_between {T : ℝ} (hT : 1 ≤ T) :
    ∃ K : ℕ, T ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 2 * T := by
  set m : ℕ := ⌊Real.log T / Real.log 2⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : ∀ n : ℕ, Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := fun n ↦ by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  refine ⟨m + 1, ?_, ?_⟩
  · have hlt : Real.log T / Real.log 2 < ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 := Real.exp_le_exp.mpr ((div_lt_iff₀ hlog2).mp hlt).le
    rwa [Real.exp_log (by linarith), hexp] at h2
  · have h2 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp
      (Nat.floor_le (div_nonneg (Real.log_nonneg hT) hlog2.le)))
    rw [Real.exp_log (by linarith), hexp] at h2; rw [pow_succ']; linarith

/-- **Ivić's Sixth-Moment Theorem for $\zeta(7/12 + it)$** (Ivić 1985, Eq. (8.80)), deduced as the
$q = 1, \chi = 1, N = 2$ specialization of
`PaperLib.DirichletCharacter.exists_integral_norm_LFunction_seven_twelfths_pow_six_le`:
for every $\varepsilon > 0$, there exists $C > 0$ such that for all $T \ge 1$,
$\int_{-T}^T \|\zeta(7/12 + it)\|^6\,dt \le C T^{1 + \varepsilon}$. -/
@[megatheorem_corollary]
theorem exists_integral_norm_riemannZeta_seven_twelfths_pow_six_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, ‖riemannZeta ((7 / 12 : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤
        C * T ^ (1 + ε) := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ :=
    PaperLib.DirichletCharacter.exists_integral_norm_LFunction_seven_twelfths_pow_six_le hε
  refine ⟨C * (2 : ℝ) ^ ε, by positivity, fun T hT ↦ ?_⟩
  have h1 := hbound 1 (1 : DirichletCharacter ℂ 1) 2 T (by norm_num) hT
    (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hδ.le)
  rw [_root_.DirichletCharacter.LFunction_modOne_eq] at h1
  exact h1.trans_eq (by
    rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_add (by linarith), Real.rpow_one]
    ring)

/-- Unweighted third-moment bound $\int_{-T}^T \|\zeta(7/12 + it)\|^3\,dt \le C T^{1 + \varepsilon}$
for all $T \ge 1$, deduced from `exists_integral_norm_riemannZeta_seven_twelfths_pow_six_le`. -/
@[megatheorem_corollary]
theorem exists_integral_norm_riemannZeta_seven_twelfths_pow_three_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, ‖riemannZeta ((7 / 12 : ℂ) + (t : ℂ) * I)‖ ^ 3) ≤
        C * T ^ (1 + ε) := by
  obtain ⟨δ, hδ, C, hC, h3⟩ :=
    PaperLib.DirichletCharacter.exists_integral_norm_LFunction_seven_twelfths_pow_three_le hε
  refine ⟨C * (2 : ℝ) ^ ε, by positivity, fun T hT ↦ ?_⟩
  have h1 := h3 1 (1 : DirichletCharacter ℂ 1) 2 T (by norm_num) hT
    (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hδ.le)
  rw [_root_.DirichletCharacter.LFunction_modOne_eq] at h1
  exact h1.trans_eq (by
    rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_add (by linarith), Real.rpow_one]
    ring)

/-- Dyadic weighted third-moment bound on $\mathrm{Re}(s) = 7/12$:
for every $\varepsilon > 0$, there exists $C > 0$ such that for all $T \ge 1$,
$\int_{-T}^T \|\zeta(7/12 + it)\|^3 / (1 + |t|)\,dt \le C T^\varepsilon$. -/
@[megatheorem_corollary]
theorem exists_integral_norm_riemannZeta_seven_twelfths_pow_three_div_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, ‖riemannZeta ((7 / 12 : ℂ) + (t : ℂ) * I)‖ ^ 3 / (1 + |t|)) ≤
        C * T ^ ε := by
  obtain ⟨C6, hC6, hbound⟩ := exists_integral_norm_riemannZeta_seven_twelfths_pow_six_le hε
  set r : ℝ := (2 : ℝ) ^ (ε / 2)
  have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr_gt
  set B : ℝ := 2 * C6 * (2 : ℝ) ^ (1 + ε) + 1
  set C : ℝ := (C6 + 2) / 2 + B * (r / (r - 1)) * (2 : ℝ) ^ (ε / 2)
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((7 / 12 : ℂ) + (t : ℂ) * I)‖
  have hf : Continuous f := by
    simpa using continuous_norm_riemannZeta_vertical (σ := 7 / 12) (by norm_num)
  have hf6 : Continuous (fun t ↦ f t ^ 6) := hf.pow 6
  let g : ℝ → ℝ := fun t ↦ f t ^ 3 / (1 + |t|)
  have hg : Continuous g := (hf.pow 3).div (by fun_prop) fun _ ↦ by positivity
  obtain ⟨K, hT_le_pow, hpow_le_twoT⟩ := exists_pow_two_between hT
  have hr_pow : ∀ n : ℕ, r ^ n = ((2 : ℝ) ^ n) ^ (ε / 2) := fun n ↦ by
    dsimp [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (ε / 2)) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hcore : ∫ t in (-1 : ℝ)..1, g t ≤ (C6 + 2) / 2 := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hg.intervalIntegrable _ _) (((hf6.add continuous_const).div_const _).intervalIntegrable _ _)
      (g := fun t ↦ (f t ^ 6 + 1) / 2) fun t _ ↦ (div_le_self (by positivity)
        (by linarith [abs_nonneg t])).trans (by nlinarith [sq_nonneg (f t ^ 3 - 1)])
    have h6_1 := hbound 1 le_rfl; rw [Real.one_rpow, mul_one] at h6_1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf6.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul] at hle; linarith
  have hblock : ∀ k : ℕ, (∫ t in (-(2 : ℝ) ^ (k + 1))..(-(2 : ℝ) ^ k), g t) +
      (∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t) ≤ B * r ^ k := fun k ↦ by
    set R : ℝ := (2 : ℝ) ^ k; have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hR : 0 < R := by positivity
    set A : ℝ := R ^ (ε / 2); have hA : 0 < A := Real.rpow_pos_of_pos hR _
    have hAsq : A ^ 2 = R ^ ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; congr 1; ring
    have hneg := integral_pow_three_div_dyadic_block hf (by linarith : -(2 * R) ≤ -R) hR hA
      (by ring) le_rfl (by linarith) fun t ht ↦ by
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    have hpos := integral_pow_three_div_dyadic_block hf (by linarith : R ≤ 2 * R) hR hA
      (by ring) (by linarith) le_rfl fun t ht ↦ by
        rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
    rw [show (2 : ℝ) ^ (k + 1) = 2 * R by rw [pow_succ'] ]
    have h6b := hbound (2 * R) (by linarith)
    calc _ ≤ (2 * (C6 * (2 * R) ^ (1 + ε)) + 2 * (R * A ^ 2)) / (2 * A * R) := by
          refine (add_le_add hneg hpos).trans ?_; rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 * B * (R * A ^ 2)) / (2 * A * R) := by
          rw [Real.mul_rpow (by norm_num) hR.le, Real.rpow_add hR, Real.rpow_one, hAsq]
          gcongr; have : 0 ≤ C6 * (2 : ℝ) ^ (1 + ε) * (R * R ^ ε) := by positivity
          dsimp [B]; nlinarith
      _ = B * r ^ k := by rw [hr_pow k]; dsimp [A, R]; field_simp [hA.ne', hR.ne']
  have hsum : ∑ k ∈ Finset.range K, ((∫ t in (-(2 : ℝ) ^ (k + 1))..(-(2 : ℝ) ^ k), g t) +
        (∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t)) ≤
      B * (r / (r - 1)) * (2 : ℝ) ^ (ε / 2) * T ^ (ε / 2) := by
    have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ (r / (r - 1)) * (2 * T) ^ (ε / 2) := by
      rw [geom_sum_eq hr_gt.ne']
      refine (show (r ^ K - 1) / (r - 1) ≤ (r / (r - 1)) * r ^ K by
        rw [div_mul_eq_mul_div]; gcongr
        exact (sub_le_self _ zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hr_gt.le)).trans (by rw [hr_pow K]; gcongr)
    exact ((Finset.sum_le_sum fun k _ ↦ hblock k).trans_eq (Finset.mul_sum ..).symm).trans
      ((by gcongr : _ ≤ B * ((r / (r - 1)) * (2 * T) ^ (ε / 2))).trans_eq
        (by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring))
  calc ∫ t in (-T)..T, g t ≤ ∫ t in (-(2 : ℝ) ^ K)..((2 : ℝ) ^ K), g t :=
        integral_sub_symm_le hg (fun _ ↦ by positivity) (by linarith) hT_le_pow
    _ = _ := by simpa only [mul_one] using integral_dyadic_decomp hg 1 K
    _ ≤ (C6 + 2) / 2 + B * (r / (r - 1)) * (2 : ℝ) ^ (ε / 2) * T ^ (ε / 2) := add_le_add hcore hsum
    _ ≤ C * T ^ ε := by
        have := Real.one_le_rpow hT hε.le
        have := Real.rpow_le_rpow_of_exponent_le hT (by linarith : ε / 2 ≤ ε)
        have : 0 ≤ (C6 + 2) / 2 := by positivity
        have : 0 ≤ B * (r / (r - 1)) * (2 : ℝ) ^ (ε / 2) := by positivity
        dsimp [C]; nlinarith

end PaperLib.Complex
