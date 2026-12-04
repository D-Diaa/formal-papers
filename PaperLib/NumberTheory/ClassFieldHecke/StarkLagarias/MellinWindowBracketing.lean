module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.MellinKernel
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.LogIntegralAbel

import Mathlib.Analysis.Fourier.Inversion

/-!
# Lagarias–Odlyzko Mellin Window Bracketing, Pair-Weight Shells, and Parameter Balancing

This module establishes the Lagarias–Odlyzko unsmoothed-to-smoothed window bracketing,
compactly supported `pairWeight` / `pairKernel` Mellin moments and logarithmic shell bounds,
and minimax balancing of the smoothing scale $\Delta = \exp(-\frac{1}{2}\sqrt{\log x / n})$,
combining with `LogIntegralAbel` to convert smoothed explicit-formula estimates into effective
prime-counting bounds for `loMellinPi`, proved unconditionally under standard Lean axioms:

1. **Unsmoothed-to-smoothed trapezoidal window bracketing**:
   continuous ramps `loMellinLowerWindow` and `loMellinUpperWindow`, two-sided sandwiching of
   `loMellinTheta`, short-shell bracketing gap bounds, quantitative transfer from smoothed main
   terms (with and without a Stark exceptional zero $\beta_0 \in (0, 1)$) to unsmoothed
   `loMellinTheta`, and dyadic logarithmic shell telescoping.
2. **Smoothed `pairWeight` / `pairKernel` moments, plateau existence, and shell bounds**:
   continuity and endpoint vanishing of `pairWeight ω₁ 4 4 m₂`, exact Mellin/Laplace moment
   identity $\int_X^{2X} e^{\sigma u} W(u)\,du = \mathrm{Re}\,K(\sigma)$ via Fourier inversion,
   unit normalization at $\sigma = 1$, central plateau existence $[U_1, U_2] \subseteq [X, 2X]$,
   finite-shell reduction of `loMellinPairSum`, lower and upper shell bounds for `loMellinTheta`,
   multi-shell dyadic summation, and the pole-minus-Siegel-zero gap for `pairKernel`.
3. **Lagarias–Odlyzko smoothing parameter balancing and end-to-end $\pi_c(x)$ bridge**:
   exact balance $\Delta x = x^{1 - 1 / (4 n \log(1 / \Delta))}$ at `loMellinOptDelta`, global
   minimax optimality over $\delta \in (0, 1)$, monotonicity of $t\,\Delta_{\mathrm{opt}}(n, t)$
   for $16 n \log t \ge 1$, and end-to-end conversion from `loMellinOptDelta`-scale Chebyshev
   bounds to `loMellinPi` bounds (both without and with a Stark exceptional zero).
4. **Concrete witnesses and fixed-width smoothing sharpness**:
   explicit evaluations of `loMellinOptDelta`, `loMellinLowerWindow`, `loMellinUpperWindow`, and
   `loMellinPairSum`, plus proof that `loMellinOptDelta n x * x < \delta_0 * x` for every fixed
   $\delta_0 \in (0, 1)$ once $\log x > 4 n (\log(1 / \delta_0))^2$.

## Main declarations

- `NumberField.StarkLagarias.loMellinLowerWindow`,
  `NumberField.StarkLagarias.loMellinUpperWindow`,
  `NumberField.StarkLagarias.loMellinPairSum`,
  `NumberField.StarkLagarias.loMellinOptDelta`:
  trapezoidal bracketing windows, smoothed `pairWeight` prime-norm sum, and optimal smoothing
  scale $\Delta = \exp(-\frac{1}{2}\sqrt{\log x / n})$.
- `NumberField.StarkLagarias.loMellin_smoothed_theta_sandwich`,
  `NumberField.StarkLagarias.loMellin_upper_sub_lower_le_theta_shell`,
  `NumberField.StarkLagarias.loMellin_abs_theta_sub_le_of_smoothed_bounds`,
  `NumberField.StarkLagarias.loMellin_abs_theta_sub_exc_le_of_smoothed_bounds`:
  two-sided window sandwiching and quantitative smoothed-to-unsmoothed error transfer.
- `NumberField.StarkLagarias.loMellin_integral_exp_beta_mul_pairWeight`,
  `NumberField.StarkLagarias.loMellin_exists_pairWeight_plateau`,
  `NumberField.StarkLagarias.loMellin_theta_shell_ge_pairSum`,
  `NumberField.StarkLagarias.loMellin_theta_shell_le_pairSum_of_plateau`,
  `NumberField.StarkLagarias.loMellin_dyadic_theta_ge_sum_pairSum`:
  exact `pairWeight` Mellin moments, central plateau, and logarithmic/dyadic shell bounds.
- `NumberField.StarkLagarias.loMellin_optDelta_balance_eq`,
  `NumberField.StarkLagarias.loMellin_optDelta_minimax`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_of_optDelta_bound`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_exc_of_optDelta_bound`:
  Lagarias–Odlyzko parameter balancing and end-to-end smoothed-scale prime-counting bounds.

## References

- J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*, in
  *Algebraic Number Fields* (Durham Symposium, 1975), Academic Press, London, 1977, pp. 409–464.
- H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, New York, 2000, Chapters 17–20.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set TauCeti.LFunctions
open scoped BigOperators FourierTransform Interval Topology

namespace NumberField.StarkLagarias

/-! ### Part 1: Trapezoidal Bracketing Windows and Unsmoothed-to-Smoothed Transfer -/

/-- Lagarias–Odlyzko lower continuous trapezoidal window ramping linearly from $1$ to $0$ on
$[X - \Delta, X]$. -/
def loMellinLowerWindow (X Δ u : ℝ) : ℝ :=
  max 0 (min 1 ((X - u) / Δ))

/-- Lagarias–Odlyzko upper continuous trapezoidal window ramping linearly from $1$ to $0$ on
$[X, X + \Delta]$. -/
def loMellinUpperWindow (X Δ u : ℝ) : ℝ :=
  max 0 (min 1 ((X + Δ - u) / Δ))

/-- Smoothed prime-norm sum weighted by `pairWeight ω₁ 4 4 m₂ (log n)`. -/
def loMellinPairSum (c : ℕ → ℝ) (ω₁ : ℝ) (m₂ : ℕ) : ℝ :=
  ∑' n : ℕ, c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ))

/-- Optimal Lagarias–Odlyzko smoothing parameter $\Delta = \exp(-\frac{1}{2}\sqrt{\log x / n})$. -/
def loMellinOptDelta (n x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x / n))

/-- Definitional expansion of `loMellinLowerWindow`. -/
theorem loMellin_lowerWindow_def (X Δ u : ℝ) :
    loMellinLowerWindow X Δ u = max 0 (min 1 ((X - u) / Δ)) :=
  rfl

/-- Definitional expansion of `loMellinUpperWindow`. -/
theorem loMellin_upperWindow_def (X Δ u : ℝ) :
    loMellinUpperWindow X Δ u = max 0 (min 1 ((X + Δ - u) / Δ)) :=
  rfl

/-- Definitional expansion of `loMellinPairSum`. -/
theorem loMellin_pairSum_def (c : ℕ → ℝ) (ω₁ : ℝ) (m₂ : ℕ) :
    loMellinPairSum c ω₁ m₂ =
      ∑' n : ℕ, c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)) :=
  rfl

/-- Exact horizontal translation identity `loMellinUpperWindow X Δ u =
loMellinLowerWindow (X + Δ) Δ u`. -/
theorem loMellin_upperWindow_eq_lowerWindow_add (X Δ u : ℝ) :
    loMellinUpperWindow X Δ u = loMellinLowerWindow (X + Δ) Δ u :=
  rfl

/-- Vanishing of `loMellinLowerWindow X Δ` at the right ramp endpoint $u = X$. -/
@[simp]
theorem loMellin_lowerWindow_self (X Δ : ℝ) :
    loMellinLowerWindow X Δ X = 0 := by
  simp [loMellinLowerWindow]

/-- Vanishing of `loMellinUpperWindow X Δ` at the right ramp endpoint $u = X + \Delta$. -/
@[simp]
theorem loMellin_upperWindow_add_self (X Δ : ℝ) :
    loMellinUpperWindow X Δ (X + Δ) = 0 := by
  simp [loMellinUpperWindow]

/-- Nonnegativity of `loMellinLowerWindow`. -/
theorem loMellin_lowerWindow_nonneg (X Δ u : ℝ) : 0 ≤ loMellinLowerWindow X Δ u :=
  le_max_left _ _

/-- Unit upper bound `loMellinLowerWindow X Δ u ≤ 1`. -/
theorem loMellin_lowerWindow_le_one (X Δ u : ℝ) : loMellinLowerWindow X Δ u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Nonnegativity of `loMellinUpperWindow`. -/
theorem loMellin_upperWindow_nonneg (X Δ u : ℝ) : 0 ≤ loMellinUpperWindow X Δ u :=
  le_max_left _ _

/-- Unit upper bound `loMellinUpperWindow X Δ u ≤ 1`. -/
theorem loMellin_upperWindow_le_one (X Δ u : ℝ) : loMellinUpperWindow X Δ u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Pointwise dominance `loMellinLowerWindow X Δ u ≤ loMellinUpperWindow X Δ u` for $\Delta > 0$. -/
theorem loMellin_lowerWindow_le_upperWindow {X Δ u : ℝ} (hΔ : 0 < Δ) :
    loMellinLowerWindow X Δ u ≤ loMellinUpperWindow X Δ u := by
  unfold loMellinLowerWindow loMellinUpperWindow
  have hdiv : (X - u) / Δ ≤ (X + Δ - u) / Δ :=
    div_le_div_of_nonneg_right (by linarith) hΔ.le
  exact max_le_max le_rfl (min_le_min le_rfl hdiv)

/-- Continuity of `loMellinLowerWindow X Δ`. -/
theorem loMellin_continuous_lowerWindow (X Δ : ℝ) :
    Continuous (loMellinLowerWindow X Δ) := by
  unfold loMellinLowerWindow
  exact continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const Δ))

/-- Continuity of `loMellinUpperWindow X Δ`. -/
theorem loMellin_continuous_upperWindow (X Δ : ℝ) :
    Continuous (loMellinUpperWindow X Δ) := by
  unfold loMellinUpperWindow
  exact continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const Δ))

/-- Vanishing of `loMellinLowerWindow X Δ u` for $u \ge X$ when $\Delta > 0$. -/
theorem loMellin_lowerWindow_eq_zero_of_ge {X Δ u : ℝ} (hΔ : 0 < Δ) (hu : X ≤ u) :
    loMellinLowerWindow X Δ u = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le))

/-- Plateau value `loMellinLowerWindow X Δ u = 1` for $u \le X - \Delta$ when $\Delta > 0$. -/
theorem loMellin_lowerWindow_eq_one_of_le {X Δ u : ℝ} (hΔ : 0 < Δ) (hu : u ≤ X - Δ) :
    loMellinLowerWindow X Δ u = 1 := by
  unfold loMellinLowerWindow
  rw [min_eq_left ((one_le_div hΔ).mpr (by linarith)), max_eq_right zero_le_one]

/-- Plateau value `loMellinUpperWindow X Δ u = 1` for $u \le X$ when $\Delta > 0$. -/
theorem loMellin_upperWindow_eq_one_of_le {X Δ u : ℝ} (hΔ : 0 < Δ) (hu : u ≤ X) :
    loMellinUpperWindow X Δ u = 1 := by
  unfold loMellinUpperWindow
  rw [min_eq_left ((one_le_div hΔ).mpr (by linarith)), max_eq_right zero_le_one]

/-- Vanishing of `loMellinUpperWindow X Δ u` for $u \ge X + \Delta$ when $\Delta > 0$. -/
theorem loMellin_upperWindow_eq_zero_of_ge {X Δ u : ℝ} (hΔ : 0 < Δ) (hu : X + Δ ≤ u) :
    loMellinUpperWindow X Δ u = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le))

/-- **Two-sided unsmoothed-to-smoothed window sandwich** for $\theta_c(x)$ ($2 \le x$,
$\Delta > 0$). -/
theorem loMellin_smoothed_theta_sandwich {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {x Δ : ℝ} (hx : 2 ≤ x) (hΔ : 0 < Δ) :
    (∑ n ∈ Finset.Icc 2 (Nat.floor x),
        c n * Real.log (n : ℝ) * loMellinLowerWindow (Real.log x) Δ (Real.log (n : ℝ))) ≤
      loMellinTheta c x ∧
    loMellinTheta c x ≤
      ∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp Δ)),
        c n * Real.log (n : ℝ) * loMellinUpperWindow (Real.log x) Δ (Real.log (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [loMellin_theta_def]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnn : 0 ≤ c n * Real.log (n : ℝ) :=
      mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    exact (mul_le_mul_of_nonneg_left (loMellin_lowerWindow_le_one _ _ _) hnn).trans_eq (mul_one _)
  · rw [loMellin_theta_def]
    have hx_le : x ≤ x * Real.exp Δ := le_mul_of_one_le_right (by linarith) (Real.one_le_exp hΔ.le)
    have hsub : Finset.Icc 2 (Nat.floor x) ⊆ Finset.Icc 2 (Nat.floor (x * Real.exp Δ)) :=
      Finset.Icc_subset_Icc_right (Nat.floor_le_floor hx_le)
    have hsum_le : ∑ n ∈ Finset.Icc 2 (Nat.floor x), c n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 2 (Nat.floor x),
          c n * Real.log (n : ℝ) * loMellinUpperWindow (Real.log x) Δ (Real.log (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnx : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
      have hlog_le : Real.log (n : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnx
      rw [loMellin_upperWindow_eq_one_of_le hΔ hlog_le, mul_one]
    rw [hsum_le]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    exact mul_nonneg
      (mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      (loMellin_upperWindow_nonneg _ _ _)

/-- Bracketing gap bound: the difference between the upper and lower smoothed sums is bounded by the
short logarithmic shell $\theta_c(x e^\Delta) - \theta_c(x e^{-\Delta})$. -/
theorem loMellin_upper_sub_lower_le_theta_shell {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {x Δ : ℝ} (hΔ : 0 < Δ) (hx : 2 ≤ x * Real.exp (-Δ)) :
    (∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp Δ)),
        c n * Real.log (n : ℝ) * loMellinUpperWindow (Real.log x) Δ (Real.log (n : ℝ))) -
      (∑ n ∈ Finset.Icc 2 (Nat.floor x),
        c n * Real.log (n : ℝ) * loMellinLowerWindow (Real.log x) Δ (Real.log (n : ℝ))) ≤
      loMellinTheta c (x * Real.exp Δ) - loMellinTheta c (x * Real.exp (-Δ)) := by
  have hx_pos : 0 < x := by
    have hexp_pos : 0 < Real.exp (-Δ) := Real.exp_pos _
    nlinarith
  have h1 : x * Real.exp (-Δ) ≤ x :=
    mul_le_of_le_one_right hx_pos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hlow_ge : loMellinTheta c (x * Real.exp (-Δ)) ≤
      ∑ n ∈ Finset.Icc 2 (Nat.floor x),
        c n * Real.log (n : ℝ) * loMellinLowerWindow (Real.log x) Δ (Real.log (n : ℝ)) := by
    rw [loMellin_theta_def]
    have hsub : Finset.Icc 2 (Nat.floor (x * Real.exp (-Δ))) ⊆ Finset.Icc 2 (Nat.floor x) :=
      Finset.Icc_subset_Icc_right (Nat.floor_le_floor h1)
    have heq : ∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp (-Δ))), c n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp (-Δ))),
          c n * Real.log (n : ℝ) * loMellinLowerWindow (Real.log x) Δ (Real.log (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnb : (n : ℝ) ≤ x * Real.exp (-Δ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
      have hlog_le : Real.log (n : ℝ) ≤ Real.log x - Δ := by
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnb
        rw [Real.log_mul hx_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
        linarith
      rw [loMellin_lowerWindow_eq_one_of_le hΔ hlog_le, mul_one]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    exact mul_nonneg
      (mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      (loMellin_lowerWindow_nonneg _ _ _)
  have hupp_le : ∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp Δ)),
        c n * Real.log (n : ℝ) * loMellinUpperWindow (Real.log x) Δ (Real.log (n : ℝ)) ≤
      loMellinTheta c (x * Real.exp Δ) := by
    rw [loMellin_theta_def]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnn : 0 ≤ c n * Real.log (n : ℝ) :=
      mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    exact (mul_le_mul_of_nonneg_left (loMellin_upperWindow_le_one _ _ _) hnn).trans_eq (mul_one _)
  linarith

/-- Linear upper bound $e^\Delta - 1 \le 2 \Delta$ for $0 \le \Delta \le 1$. -/
theorem loMellin_exp_sub_one_le_two_mul {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    Real.exp Δ - 1 ≤ 2 * Δ := by
  let g : ℝ → ℝ := fun y ↦ Real.exp y - 1 - 2 * y
  let g' : ℝ → ℝ := fun y ↦ Real.exp y - 2
  have hg_der : ∀ y : ℝ, HasDerivAt g (g' y) y := by
    intro y
    have hd := (Real.hasDerivAt_exp y).sub_const 1
    have hd2 := (hasDerivAt_id' y).const_mul 2
    refine (hd.sub hd2).congr_deriv ?_
    dsimp only [g']
    ring
  have hg_cont : Continuous g :=
    ((Real.continuous_exp.sub continuous_const).sub (continuous_const.mul continuous_id))
  have hg1_neg : g 1 ≤ 0 := by
    dsimp only [g]
    linarith [Real.exp_one_lt_d9]
  have hg_le : g Δ ≤ 0 := by
    rcases le_or_gt Δ (Real.log 2) with hle | hgt
    · rcases eq_or_lt_of_le hΔ0 with rfl | hpos
      · simp [g]
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hpos hg_cont.continuousOn
          fun y _ ↦ hg_der y
        have hexp_lt : Real.exp ξ < 2 := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hξ_mem.2 hle)
        have hg'_np : g' ξ ≤ 0 := by
          dsimp only [g']
          linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg (hξ_eq ▸ hg'_np) hpos.le
        rw [sub_zero, div_mul_cancel₀ _ hpos.ne'] at hmul
        have hg0 : g 0 = 0 := by simp [g]
        linarith
    · rcases eq_or_lt_of_le hΔ1 with rfl | hlt1
      · exact hg1_neg
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt1 hg_cont.continuousOn
          fun y _ ↦ hg_der y
        have hexp_gt : 2 < Real.exp ξ := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_lt_exp.mpr (lt_trans hgt hξ_mem.1)
        have hpos1 : 0 < 1 - Δ := by linarith
        have hg'_nn : 0 ≤ g' ξ := by
          dsimp only [g']
          linarith
        have hmul := mul_nonneg (hξ_eq ▸ hg'_nn) hpos1.le
        rw [div_mul_cancel₀ _ hpos1.ne'] at hmul
        linarith
  dsimp only [g] at hg_le
  linarith

/-- Linear upper bound $1 - e^{-\Delta} \le \Delta$ for all $\Delta \in \mathbb{R}$. -/
theorem loMellin_one_sub_exp_neg_le (Δ : ℝ) :
    1 - Real.exp (-Δ) ≤ Δ := by
  linarith [Real.add_one_le_exp (-Δ)]

/-- Mean-value Lipschitz bound $0 \le (b^\beta - a^\beta)/\beta \le b - a$ for $1 \le a \le b$ and
$0 < \beta < 1$. -/
private lemma rpow_div_sub_le_sub {a b β : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ (b ^ β - a ^ β) / β ∧ (b ^ β - a ^ β) / β ≤ b - a := by
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) hab hβ0.le)) hβ0.le, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let F : ℝ → ℝ := fun y ↦ y ^ β / β
  let F' : ℝ → ℝ := fun y ↦ y ^ (β - 1)
  have hcont : ContinuousOn F (Set.Icc a b) := by
    intro y hy
    have hid0 : id y ≠ 0 := by
      change y ≠ 0
      linarith [hy.1]
    exact ((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hid0)).div_const β).continuousWithinAt
  have hder : ∀ y ∈ Set.Ioo a b, HasDerivAt F (F' y) y := by
    intro y hy
    exact ((Real.hasDerivAt_rpow_const (x := y) (p := β)
      (Or.inl (by linarith [hy.1]))).div_const β).congr_deriv (mul_div_cancel_left₀ _ hβ0.ne')
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope F F' hlt hcont hder
  have hF'_le : F' ξ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hξ_mem.1]) (by linarith)
  have hpos : 0 < b - a := by linarith
  have hmul := mul_le_mul_of_nonneg_right (hξ_eq ▸ hF'_le) hpos.le
  rw [div_mul_cancel₀ _ hpos.ne', one_mul] at hmul
  dsimp only [F] at hmul
  rwa [sub_div]

/-- **Quantitative smoothed-to-unsmoothed Chebyshev transfer (with Stark exceptional zero)**:
given error $E$ on the lower and upper trapezoidal sums at $x e^{-\Delta}$ and $x e^\Delta$
($x \ge e$, $0 < \Delta \le 1$, $\delta \ge 0$, $\beta_0 \in (0, 1)$), the sharp sum $\theta_c(x)$
satisfies $|\theta_c(x) - (\delta(x - 2) - \eta(x^{\beta_0} - 2^{\beta_0})/\beta_0)| \le
2(\delta + |\eta|)\Delta x + E$. -/
theorem loMellin_abs_theta_sub_exc_le_of_smoothed_bounds {c : ℕ → ℝ}
    (hc : ∀ n, 2 ≤ n → 0 ≤ c n) {x Δ δ η β₀ E : ℝ}
    (hx : Real.exp 1 ≤ x) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hδ : 0 ≤ δ)
    (hβ0 : 0 < β₀) (hβ1 : β₀ < 1)
    (hlow : |(∑ n ∈ Finset.Icc 2 (Nat.floor x),
        c n * Real.log (n : ℝ) * loMellinLowerWindow (Real.log x) Δ (Real.log (n : ℝ))) -
      (δ * (x * Real.exp (-Δ) - 2) -
        η * ((x * Real.exp (-Δ)) ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E)
    (hupp : |(∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp Δ)),
        c n * Real.log (n : ℝ) * loMellinUpperWindow (Real.log x) Δ (Real.log (n : ℝ))) -
      (δ * (x * Real.exp Δ - 2) -
        η * ((x * Real.exp Δ) ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E) :
    |loMellinTheta c x - (δ * (x - 2) - η * (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤
      2 * (δ + |η|) * Δ * x + E := by
  have hx2 : 2 ≤ x := by linarith [Real.exp_one_gt_d9]
  have hx_pos : 0 < x := by linarith
  obtain ⟨hS_low, hS_upp⟩ := loMellin_smoothed_theta_sandwich hc hx2 hΔ0
  have hxe_ge1 : 1 ≤ x * Real.exp (-Δ) := by
    have h1 : Real.exp 1 * Real.exp (-1) ≤ x * Real.exp (-Δ) :=
      mul_le_mul hx (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hx_pos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    exact h1
  have hxe_le_x : x * Real.exp (-Δ) ≤ x :=
    mul_le_of_le_one_right hx_pos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hx_le_xe : x ≤ x * Real.exp Δ :=
    le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hΔ0.le)
  have hd_low : x - x * Real.exp (-Δ) ≤ Δ * x := by
    have h := mul_le_mul_of_nonneg_left (loMellin_one_sub_exp_neg_le Δ) hx_pos.le
    linarith
  have hd_upp : x * Real.exp Δ - x ≤ 2 * Δ * x := by
    have h := mul_le_mul_of_nonneg_left (loMellin_exp_sub_one_le_two_mul hΔ0.le hΔ1) hx_pos.le
    linarith
  obtain ⟨hr1_nn, hr1_le⟩ := rpow_div_sub_le_sub hxe_ge1 hxe_le_x hβ0 hβ1
  obtain ⟨hr2_nn, hr2_le⟩ := rpow_div_sub_le_sub (hxe_ge1.trans hxe_le_x) hx_le_xe hβ0 hβ1
  have heta1 : |η * ((x ^ β₀ - (2 : ℝ) ^ β₀) / β₀ -
      ((x * Real.exp (-Δ)) ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ |η| * (Δ * x) := by
    have hsub : (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀ - ((x * Real.exp (-Δ)) ^ β₀ - (2 : ℝ) ^ β₀) / β₀ =
        (x ^ β₀ - (x * Real.exp (-Δ)) ^ β₀) / β₀ := by ring
    rw [hsub, abs_mul, abs_of_nonneg hr1_nn]
    exact mul_le_mul_of_nonneg_left (hr1_le.trans hd_low) (abs_nonneg η)
  have heta2 : |η * (((x * Real.exp Δ) ^ β₀ - (2 : ℝ) ^ β₀) / β₀ -
      (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ |η| * (2 * Δ * x) := by
    have hsub : ((x * Real.exp Δ) ^ β₀ - (2 : ℝ) ^ β₀) / β₀ - (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀ =
        ((x * Real.exp Δ) ^ β₀ - x ^ β₀) / β₀ := by ring
    rw [hsub, abs_mul, abs_of_nonneg hr2_nn]
    exact mul_le_mul_of_nonneg_left (hr2_le.trans hd_upp) (abs_nonneg η)
  have hlow_l := (abs_le.mp hlow).1
  have hupp_r := (abs_le.mp hupp).2
  have heta1_l := (abs_le.mp heta1).1
  have heta2_l := (abs_le.mp heta2).1
  have hmul_dx : 0 ≤ (δ + |η|) * Δ * x := by positivity
  have hmul_d1 : δ * (x - x * Real.exp (-Δ)) ≤ δ * (Δ * x) :=
    mul_le_mul_of_nonneg_left hd_low hδ
  have hmul_d2 : δ * (x * Real.exp Δ - x) ≤ δ * (2 * Δ * x) :=
    mul_le_mul_of_nonneg_left hd_upp hδ
  have hd_sub1 : δ * (x - 2) - δ * (x * Real.exp (-Δ) - 2) = δ * (x - x * Real.exp (-Δ)) := by
    ring
  have hd_sub2 : δ * (x * Real.exp Δ - 2) - δ * (x - 2) = δ * (x * Real.exp Δ - x) := by
    ring
  have hdist1 : δ * (Δ * x) + |η| * (Δ * x) = (δ + |η|) * Δ * x := by ring
  have hdist2 : δ * (2 * Δ * x) + |η| * (2 * Δ * x) = 2 * (δ + |η|) * Δ * x := by ring
  rw [abs_le]
  have hrew1 : η * (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀ -
      η * ((x * Real.exp (-Δ)) ^ β₀ - (2 : ℝ) ^ β₀) / β₀ =
      η * ((x ^ β₀ - (2 : ℝ) ^ β₀) / β₀ -
        ((x * Real.exp (-Δ)) ^ β₀ - (2 : ℝ) ^ β₀) / β₀) := by ring
  have hrew2 : η * ((x * Real.exp Δ) ^ β₀ - (2 : ℝ) ^ β₀) / β₀ -
      η * (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀ =
      η * (((x * Real.exp Δ) ^ β₀ - (2 : ℝ) ^ β₀) / β₀ -
        (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Quantitative smoothed-to-unsmoothed Chebyshev transfer (without exceptional zero)**:
given error $E$ on the lower and upper trapezoidal sums at $x e^{-\Delta}$ and $x e^\Delta$
($x \ge 2$, $0 < \Delta \le 1$, $\delta \ge 0$), we have
$|\theta_c(x) - \delta(x - 2)| \le 2 \delta \Delta x + E$. -/
theorem loMellin_abs_theta_sub_le_of_smoothed_bounds {c : ℕ → ℝ}
    (hc : ∀ n, 2 ≤ n → 0 ≤ c n) {x Δ δ E : ℝ}
    (hx : 2 ≤ x) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hδ : 0 ≤ δ)
    (hlow : |(∑ n ∈ Finset.Icc 2 (Nat.floor x),
        c n * Real.log (n : ℝ) * loMellinLowerWindow (Real.log x) Δ (Real.log (n : ℝ))) -
      δ * (x * Real.exp (-Δ) - 2)| ≤ E)
    (hupp : |(∑ n ∈ Finset.Icc 2 (Nat.floor (x * Real.exp Δ)),
        c n * Real.log (n : ℝ) * loMellinUpperWindow (Real.log x) Δ (Real.log (n : ℝ))) -
      δ * (x * Real.exp Δ - 2)| ≤ E) :
    |loMellinTheta c x - δ * (x - 2)| ≤ 2 * δ * Δ * x + E := by
  have hx_pos : 0 < x := by linarith
  obtain ⟨hS_low, hS_upp⟩ := loMellin_smoothed_theta_sandwich hc hx hΔ0
  have hd_low : δ * (x - x * Real.exp (-Δ)) ≤ δ * (Δ * x) :=
    mul_le_mul_of_nonneg_left
      (by
        have h := mul_le_mul_of_nonneg_left (loMellin_one_sub_exp_neg_le Δ) hx_pos.le
        linarith)
      hδ
  have hd_upp : δ * (x * Real.exp Δ - x) ≤ δ * (2 * Δ * x) :=
    mul_le_mul_of_nonneg_left
      (by
        have h := mul_le_mul_of_nonneg_left (loMellin_exp_sub_one_le_two_mul hΔ0.le hΔ1) hx_pos.le
        linarith)
      hδ
  have hmul_dx : 0 ≤ δ * (Δ * x) := by positivity
  have hlow_l := (abs_le.mp hlow).1
  have hupp_r := (abs_le.mp hupp).2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Dyadic logarithmic shell telescoping identity:
$\sum_{k = 0}^{K - 1} (\theta_c(\exp(2^{k + 1} X_0)) - \theta_c(\exp(2^k X_0))) =
\theta_c(\exp(2^K X_0)) - \theta_c(\exp X_0)$. -/
theorem loMellin_dyadic_theta_shells_eq (c : ℕ → ℝ) (X₀ : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        (loMellinTheta c (Real.exp ((2 : ℝ) ^ (k + 1) * X₀)) -
          loMellinTheta c (Real.exp ((2 : ℝ) ^ k * X₀))) =
      loMellinTheta c (Real.exp ((2 : ℝ) ^ K * X₀)) - loMellinTheta c (Real.exp X₀) := by
  induction K with
  | zero => simp
  | succ _ ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-! ### Part 2: `pairWeight` Continuity, Mellin Moments, Central Plateau, and Shell Bounds -/

/-- For the identically zero weight, `loMellinPairSum (fun _ ↦ 0) ω₁ m₂ = 0`. -/
@[simp]
theorem loMellin_pairSum_zero_weight (ω₁ : ℝ) (m₂ : ℕ) :
    loMellinPairSum (fun _ ↦ 0) ω₁ m₂ = 0 := by
  simp [loMellinPairSum]

private lemma pairWeight_eq_zero_outside_shell {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) {u : ℝ}
    (hu : u ∉ Set.Icc (4 * ω₁ + 4 * (m₂ : ℝ)) (2 * (4 * ω₁ + 4 * (m₂ : ℝ)))) :
    pairWeight ω₁ 4 4 m₂ u = 0 := by
  apply pairWeight_eq_zero_of_notMem hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂
  intro hm
  apply hu
  push_cast at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Continuity of `pairWeight ω₁ 4 4 m₂` for $\omega_1 > 0$ and $m_2 \ge 1$. -/
theorem loMellin_continuous_pairWeight {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    Continuous (pairWeight ω₁ 4 4 m₂) := by
  have hω₂ : (0 : ℝ) < 4 := by norm_num
  have hm₁ : 2 ≤ 4 := by decide
  let k : ℝ → ℂ := fun w ↦
    pairKernel ω₁ 4 4 m₂ (((1 : ℝ) : ℂ) + (((-2 * Real.pi) * w : ℝ) : ℂ) * I)
  have hk_int : Integrable k :=
    (integrable_pairKernel_vertical hω₁ hω₂ (m₂ := m₂) hm₁ 1).comp_mul_left' (by positivity)
  have hFinv_eq : ∀ u : ℝ, (Real.exp u * pairWeight ω₁ 4 4 m₂ u : ℝ) = (𝓕⁻ k u).re := by
    intro u
    rw [Real.fourierInv_eq']
    let g : ℝ → ℂ := fun t ↦
      pairKernel ω₁ 4 4 m₂ (((1 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.exp (-((t : ℂ) * I) * (u : ℂ))
    have hrew : (fun w : ℝ ↦ Complex.exp (((2 * Real.pi * inner ℝ w u : ℝ) : ℂ) * I) • k w) =
        fun w : ℝ ↦ g ((-2 * Real.pi) * w) := by
      funext w
      dsimp only [k, g]
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hexp : Complex.exp (((2 * Real.pi * (u * w) : ℝ) : ℂ) * I) =
          Complex.exp (-((((-2 * Real.pi) * w : ℝ) : ℂ) * I) * (u : ℂ)) := by
        congr 1
        push_cast
        ring
      rw [hexp, mul_comm]
    rw [hrew, Measure.integral_comp_mul_left g (-2 * Real.pi)]
    have habs : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul]
    have hm := congrArg (fun z : ℂ ↦ (Real.exp u : ℂ) * z)
      (pairWeight_eq_mellin_integral hω₁ hω₂ hm₁ hm₂ 1 u)
    have hrhs : (Real.exp u : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ 4 4 m₂ (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
          Complex.exp (-(((1 : ℝ) : ℂ) + (t : ℂ) * I) * (u : ℂ))) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, g t := by
      rw [mul_left_comm, ← integral_const_mul]
      congr 1
      · push_cast
        rfl
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]
        have hexp : (Real.exp u : ℂ) *
            Complex.exp (-(((1 : ℝ) : ℂ) + (t : ℂ) * I) * (u : ℂ)) =
            Complex.exp (-((t : ℂ) * I) * (u : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc (Real.exp u : ℂ) *
              (pairKernel ω₁ 4 4 m₂ (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
                Complex.exp (-(((1 : ℝ) : ℂ) + (t : ℂ) * I) * (u : ℂ)))
            = pairKernel ω₁ 4 4 m₂ (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
                ((Real.exp u : ℂ) *
                  Complex.exp (-(((1 : ℝ) : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by ring
          _ = _ := by rw [hexp]
    rw [← hrhs, ← hm, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hF_cont : Continuous (𝓕 k) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hk_int
  have hFinv_cont : Continuous (𝓕⁻ k) := by
    rw [funext (Real.fourierInv_eq_fourier_neg k)]
    exact hF_cont.comp continuous_neg
  have hcont_prod : Continuous (fun u : ℝ ↦ Real.exp u * pairWeight ω₁ 4 4 m₂ u) := by
    rw [funext hFinv_eq]
    exact Complex.continuous_re.comp hFinv_cont
  have hrw : pairWeight ω₁ 4 4 m₂ =
      fun u : ℝ ↦ Real.exp (-u) * (Real.exp u * pairWeight ω₁ 4 4 m₂ u) := by
    funext u
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hrw]
  exact (Real.continuous_exp.comp continuous_neg).mul hcont_prod

/-- Left-endpoint boundary vanishing `pairWeight ω₁ 4 4 m₂ X = 0` at $X = 4 \omega_1 + 4 m_2$. -/
theorem loMellin_pairWeight_left_endpoint_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    pairWeight ω₁ 4 4 m₂ (4 * ω₁ + 4 * (m₂ : ℝ)) = 0 := by
  let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  have hcont := (loMellin_continuous_pairWeight hω₁ hm₂).continuousAt (x := X)
  have htend : Tendsto (fun k : ℕ ↦ X - 1 / ((k : ℝ) + 1)) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero_seq : (fun k : ℕ ↦ pairWeight ω₁ 4 4 m₂ (X - 1 / ((k : ℝ) + 1))) = fun _ ↦ 0 := by
    funext k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact pairWeight_eq_zero_outside_shell hω₁ m₂ (fun hm ↦ by linarith [hm.1])
  have hlim := hcont.tendsto.comp htend
  rw [Function.comp_def, hzero_seq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Right-endpoint boundary vanishing `pairWeight ω₁ 4 4 m₂ (2 * X) = 0` at
$X = 4 \omega_1 + 4 m_2$. -/
theorem loMellin_pairWeight_right_endpoint_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    pairWeight ω₁ 4 4 m₂ (2 * (4 * ω₁ + 4 * (m₂ : ℝ))) = 0 := by
  let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  have hcont := (loMellin_continuous_pairWeight hω₁ hm₂).continuousAt (x := 2 * X)
  have htend : Tendsto (fun k : ℕ ↦ 2 * X + 1 / ((k : ℝ) + 1)) atTop (𝓝 (2 * X)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero_seq :
      (fun k : ℕ ↦ pairWeight ω₁ 4 4 m₂ (2 * X + 1 / ((k : ℝ) + 1))) = fun _ ↦ 0 := by
    funext k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact pairWeight_eq_zero_outside_shell hω₁ m₂ (fun hm ↦ by linarith [hm.2])
  have hlim := hcont.tendsto.comp htend
  rw [Function.comp_def, hzero_seq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Exact Mellin/Laplace moment identity on $[X, 2X]$ for any real $\sigma \in \mathbb{R}$:
$\int_X^{2X} e^{\sigma u}\,\mathrm{pairWeight}(u)\,du =
\mathrm{Re}\,\mathrm{pairKernel}(\sigma)$. -/
theorem loMellin_integral_exp_beta_mul_pairWeight {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ}
    (hm₂ : 1 ≤ m₂) (σ : ℝ) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∫ u in X..(2 * X), Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u =
      (pairKernel ω₁ 4 4 m₂ (σ : ℂ)).re := by
  intro X
  have hω₂ : (0 : ℝ) < 4 := by norm_num
  have hm₁ : 2 ≤ 4 := by decide
  let k : ℝ → ℂ := fun w ↦
    pairKernel ω₁ 4 4 m₂ ((σ : ℂ) + (((-2 * Real.pi) * w : ℝ) : ℂ) * I)
  have hk_cont : Continuous k :=
    (differentiable_pairKernel hω₁ hω₂ 4 m₂).continuous.comp
      (continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const))
  have hk_int : Integrable k :=
    (integrable_pairKernel_vertical hω₁ hω₂ (m₂ := m₂) hm₁ σ).comp_mul_left' (by positivity)
  have hFinv_eq : ∀ u : ℝ, 𝓕⁻ k u =
      ((Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u : ℝ) : ℂ) := by
    intro u
    rw [Real.fourierInv_eq']
    let g : ℝ → ℂ := fun t ↦
      pairKernel ω₁ 4 4 m₂ ((σ : ℂ) + (t : ℂ) * I) * Complex.exp (-((t : ℂ) * I) * (u : ℂ))
    have hrew : (fun w : ℝ ↦ Complex.exp (((2 * Real.pi * inner ℝ w u : ℝ) : ℂ) * I) • k w) =
        fun w : ℝ ↦ g ((-2 * Real.pi) * w) := by
      funext w
      dsimp only [k, g]
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hexp : Complex.exp (((2 * Real.pi * (u * w) : ℝ) : ℂ) * I) =
          Complex.exp (-((((-2 * Real.pi) * w : ℝ) : ℂ) * I) * (u : ℂ)) := by
        congr 1
        push_cast
        ring
      rw [hexp, mul_comm]
    rw [hrew, Measure.integral_comp_mul_left g (-2 * Real.pi)]
    have habs : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul]
    have hm := congrArg (fun z : ℂ ↦ (Real.exp (σ * u) : ℂ) * z)
      (pairWeight_eq_mellin_integral hω₁ hω₂ hm₁ hm₂ σ u)
    have hrhs_m : (Real.exp (σ * u) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ 4 4 m₂ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ))) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, g x := by
      rw [mul_left_comm, ← integral_const_mul]
      congr 1
      · push_cast
        rfl
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]
        have hexp : (Real.exp (σ * u) : ℂ) *
            Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ)) =
            Complex.exp (-((t : ℂ) * I) * (u : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc (Real.exp (σ * u) : ℂ) *
              (pairKernel ω₁ 4 4 m₂ ((σ : ℂ) + (t : ℂ) * I) *
                Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ)))
            = pairKernel ω₁ 4 4 m₂ ((σ : ℂ) + (t : ℂ) * I) *
                ((Real.exp (σ * u) : ℂ) *
                  Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by ring
          _ = _ := by rw [hexp]
    rw [← hrhs_m, ← hm, Complex.ofReal_mul]
  have hFinv_int : Integrable (𝓕⁻ k) := by
    rw [funext hFinv_eq]
    let M : ℝ := Real.exp (|σ - 1| * (2 * X)) * ω₁⁻¹
    have hdom : Integrable ((Set.Icc X (2 * X)).indicator (fun _ : ℝ ↦ M)) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hcont_c : Continuous (fun u : ℝ ↦
        ((Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (loMellin_continuous_pairWeight hω₁ hm₂))
    refine hdom.mono' hcont_c.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pairWeight_nonneg hω₁ hω₂ 4 m₂ u))]
    by_cases hu : u ∈ Set.Icc X (2 * X)
    · rw [Set.indicator_of_mem hu]
      have hpw := pairWeight_le hω₁ hω₂ (m₁ := 4) (m₂ := m₂) (by decide) hm₂ u
      have hu0 : 0 ≤ u := by
        have hX0 : 0 ≤ X := by
          dsimp only [X]
          positivity
        linarith [hu.1]
      have hexp_le : Real.exp ((σ - 1) * u) ≤ Real.exp (|σ - 1| * (2 * X)) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) hu0).trans
          (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)))
      calc Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u
          ≤ Real.exp (σ * u) * (ω₁⁻¹ * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le
        _ = Real.exp ((σ - 1) * u) * ω₁⁻¹ := by
            have he : Real.exp (σ * u) * Real.exp (-u) = Real.exp ((σ - 1) * u) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc Real.exp (σ * u) * (ω₁⁻¹ * Real.exp (-u))
                = (Real.exp (σ * u) * Real.exp (-u)) * ω₁⁻¹ := by ring
              _ = Real.exp ((σ - 1) * u) * ω₁⁻¹ := by rw [he]
        _ ≤ M := mul_le_mul_of_nonneg_right hexp_le (by positivity)
    · rw [Set.indicator_of_notMem hu, pairWeight_eq_zero_outside_shell hω₁ m₂ hu, mul_zero]
  have hFk_int : Integrable (𝓕 k) := by
    have hFk_eq : 𝓕 k = fun u : ℝ ↦ 𝓕⁻ k (-u) := by
      funext u
      simpa using (Real.fourierInv_eq_fourier_neg k (-u)).symm
    rw [hFk_eq]
    exact hFinv_int.comp_neg
  have hinv := congrFun (hk_cont.fourier_fourierInv_eq hk_int hFk_int) 0
  rw [Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hinv
  have hk0 : k 0 = pairKernel ω₁ 4 4 m₂ (σ : ℂ) := by simp [k]
  rw [hk0] at hinv
  have hre := congrArg Complex.re hinv
  have hint_re : (∫ v : ℝ, 𝓕⁻ k v).re =
      ∫ u : ℝ, Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u := by
    simp_rw [hFinv_eq]
    exact (congrArg Complex.re
      (integral_ofReal (f := fun v : ℝ ↦ Real.exp (σ * v) * pairWeight ω₁ 4 4 m₂ v))).trans
      (Complex.ofReal_re _)
  rw [hint_re] at hre
  have hle : X ≤ 2 * X := by
    dsimp only [X]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hsupp : ∫ u : ℝ, Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u =
      ∫ u in X..(2 * X), Real.exp (σ * u) * pairWeight ω₁ 4 4 m₂ u := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [pairWeight_eq_zero_outside_shell hω₁ m₂ hu, mul_zero]
  linarith

/-- Unit Mellin normalization at $\sigma = 1$:
$\int_X^{2X} e^u\,\mathrm{pairWeight}(u)\,du = 1$. -/
theorem loMellin_integral_exp_mul_pairWeight {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∫ u in X..(2 * X), Real.exp u * pairWeight ω₁ 4 4 m₂ u = 1 := by
  simpa [one_mul, pairKernel_one] using loMellin_integral_exp_beta_mul_pairWeight hω₁ hm₂ 1

/-- Continuity and unit Mellin mass yield a nontrivial plateau $[U_1, U_2] \subseteq [X, 2X]$ on
which $\mathrm{pairWeight}(u) \ge (2 X)^{-1} e^{-u}$. -/
theorem loMellin_exists_pairWeight_plateau {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∃ U₁ U₂ : ℝ, X ≤ U₁ ∧ U₁ < U₂ ∧ U₂ ≤ 2 * X ∧
      ∀ u ∈ Set.Icc U₁ U₂, (2 * X)⁻¹ * Real.exp (-u) ≤ pairWeight ω₁ 4 4 m₂ u := by
  intro X
  have hX_pos : 0 < X := by
    dsimp only [X]
    positivity
  let g : ℝ → ℝ := fun u ↦ Real.exp u * pairWeight ω₁ 4 4 m₂ u
  have hg_cont : Continuous g :=
    Real.continuous_exp.mul (loMellin_continuous_pairWeight hω₁ hm₂)
  have hX_le_2X : X ≤ 2 * X := by linarith
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hX_le_2X) hg_cont.continuousOn
  have hg_u₀_ge : X⁻¹ ≤ g u₀ := by
    have hint : ∫ u in X..(2 * X), g u = 1 := loMellin_integral_exp_mul_pairWeight hω₁ hm₂
    have hmono : ∫ u in X..(2 * X), g u ≤ ∫ _u in X..(2 * X), g u₀ :=
      intervalIntegral.integral_mono_on hX_le_2X (hg_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun u hu ↦ hu₀_max hu
    rw [hint, intervalIntegral.integral_const, smul_eq_mul, show 2 * X - X = X by ring] at hmono
    exact (inv_le_iff_one_le_mul₀ hX_pos).mpr (by linarith)
  have hhalf_lt : (2 * X)⁻¹ < g u₀ :=
    (inv_strictAnti₀ hX_pos (by linarith)).trans_le hg_u₀_ge
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hg_cont) u₀ hhalf_lt
  let r : ℝ := min (δ / 2) (X / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hX_pos)
  have hpw_of_dist : ∀ u : ℝ, dist u u₀ < δ →
      (2 * X)⁻¹ * Real.exp (-u) ≤ pairWeight ω₁ 4 4 m₂ u := by
    intro u hd
    have hmul := mul_le_mul_of_nonneg_right (hball hd).le (Real.exp_pos (-u)).le
    have hrw : g u * Real.exp (-u) = pairWeight ω₁ 4 4 m₂ u := by
      dsimp only [g]
      calc Real.exp u * pairWeight ω₁ 4 4 m₂ u * Real.exp (-u)
          = (Real.exp u * Real.exp (-u)) * pairWeight ω₁ 4 4 m₂ u := by ring
        _ = pairWeight ω₁ 4 4 m₂ u := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hrw] at hmul
  by_cases hleft : u₀ + r ≤ 2 * X
  · refine ⟨u₀, u₀ + r, hu₀_mem.1, by linarith, hleft, fun u hu ↦ hpw_of_dist u ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2, min_le_left (δ / 2) (X / 2)]
  · push Not at hleft
    have hright : X ≤ u₀ - r := by linarith [min_le_right (δ / 2) (X / 2)]
    refine ⟨u₀ - r, u₀, hright, by linarith, hu₀_mem.2, fun u hu ↦ hpw_of_dist u ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
    linarith [hu.1, min_le_left (δ / 2) (X / 2)]

/-- Pole-minus-Siegel-zero gap for `pairKernel ω₁ 4 4 m₂` at real $\beta \in (0, 1)$. -/
theorem loMellin_one_sub_re_pairKernel_four_ge {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ)
    {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    0 < (pairKernel ω₁ 4 4 m₂ (β : ℂ)).re ∧
      min (1 / 2 : ℝ) (X * (1 - β) / 2) ≤ 1 - (pairKernel ω₁ 4 4 m₂ (β : ℂ)).re := by
  intro X
  refine ⟨pairKernel_ofReal_re_pos hω₁ (by norm_num) 4 m₂ β, ?_⟩
  have h := one_sub_re_pairKernel_ge hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hβ1
  have hXeq : ((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4 = X := by
    dsimp only [X]
    push_cast
    ring
  rwa [hXeq] at h

private lemma pairWeight_term_eq_zero_of_notMem (c : ℕ → ℝ) {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    {m₂ : ℕ} (hm₂ : 1 ≤ m₂) {n : ℕ}
    (hn : n ∉ Finset.Ioc (Nat.floor (Real.exp (4 * ω₁ + 4 * (m₂ : ℝ))))
      (Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ)))))) :
    c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)) = 0 := by
  let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  change n ∉ Finset.Ioc (Nat.floor (Real.exp X)) (Nat.floor (Real.exp (2 * X))) at hn
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hle | hgt
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | _
    · simp
    have hn_le_exp : (n : ℝ) ≤ Real.exp X :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos X).le)
    have hlog_le : Real.log (n : ℝ) ≤ X := by
      rw [← Real.log_exp X]
      exact Real.log_le_log (by exact_mod_cast hn_pos) hn_le_exp
    rcases eq_or_lt_of_le hlog_le with heq | hlt
    · rw [heq, loMellin_pairWeight_left_endpoint_zero hω₁ hm₂, mul_zero]
    · rw [pairWeight_eq_zero_outside_shell hω₁ m₂ (fun hm ↦ by linarith [hm.1]), mul_zero]
  · have hle_n : Nat.floor (Real.exp (2 * X)) + 1 ≤ n := hgt
    have hcast : (Nat.floor (Real.exp (2 * X)) : ℝ) + 1 ≤ (n : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hle_n
    have hexp_lt : Real.exp (2 * X) < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le hcast
    have hlog_gt : 2 * X < Real.log (n : ℝ) := by
      rw [← Real.log_exp (2 * X)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [pairWeight_eq_zero_outside_shell hω₁ m₂ (fun hm ↦ by linarith [hm.2]), mul_zero]

/-- Unconditional summability of the `pairWeight`-smoothed prime-norm series for any $c : \mathbb{N}
\to \mathbb{R}$, $\omega_1 > 0$, and $m_2 \ge 1$. -/
theorem loMellin_summable_pairWeight_term (c : ℕ → ℝ) {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    Summable (fun n : ℕ ↦ c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ))) :=
  summable_of_ne_finset_zero fun _ hn ↦ pairWeight_term_eq_zero_of_notMem c hω₁ hm₂ hn

/-- Exact finite-shell reduction of `loMellinPairSum`: every summand outside
$(\lfloor e^X \rfloor, \lfloor e^{2X} \rfloor]$ vanishes identically. -/
theorem loMellin_pairSum_eq_sum_Ioc (c : ℕ → ℝ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ}
    (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    loMellinPairSum c ω₁ m₂ =
      ∑ n ∈ Finset.Ioc (Nat.floor (Real.exp X)) (Nat.floor (Real.exp (2 * X))),
        c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)) := by
  intro X
  rw [loMellinPairSum]
  exact tsum_eq_sum fun _ hn ↦ pairWeight_term_eq_zero_of_notMem c hω₁ hm₂ hn

/-- Nonnegativity of `loMellinPairSum c ω₁ m₂` when $c(n) \ge 0$ for all $n \ge 2$. -/
theorem loMellin_pairSum_nonneg {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    0 ≤ loMellinPairSum c ω₁ m₂ := by
  rw [loMellin_pairSum_eq_sum_Ioc c hω₁ hm₂]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hX_ge4 : 4 ≤ 4 * ω₁ + 4 * (m₂ : ℝ) := by
    have hm2 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
    linarith
  have hexp_ge2 : 2 ≤ Real.exp (4 * ω₁ + 4 * (m₂ : ℝ)) := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp (4 * ω₁ + 4 * (m₂ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hf_ge2 : 2 ≤ Nat.floor (Real.exp (4 * ω₁ + 4 * (m₂ : ℝ))) :=
    (Nat.le_floor_iff (by positivity)).mpr hexp_ge2
  have hn_gt := (Finset.mem_Ioc.mp hn).1
  have hn2 : 2 ≤ n := by omega
  exact mul_nonneg
    (mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
    (pairWeight_nonneg hω₁ (by norm_num) 4 m₂ _)

/-- **Lower bound on $\theta_c(e^{2X}) - \theta_c(e^X)$ from `loMellinPairSum`**:
$\omega_1 e^X\,\mathrm{pairSum}(c, \omega_1, m_2) \le \theta_c(e^{2X}) - \theta_c(e^X)$. -/
theorem loMellin_theta_shell_ge_pairSum {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ω₁ * Real.exp X * loMellinPairSum c ω₁ m₂ ≤
      loMellinTheta c (Real.exp (2 * X)) - loMellinTheta c (Real.exp X) := by
  intro X
  have hX_ge4 : 4 ≤ X := by
    have hm2_ge1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
    dsimp only [X]
    linarith
  have hexpX_ge2 : 2 ≤ Real.exp X := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp X := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp_le : Real.exp X ≤ Real.exp (2 * X) := Real.exp_le_exp.mpr (by linarith)
  rw [loMellin_pairSum_eq_sum_Ioc c hω₁ hm₂,
    loMellin_theta_shell_eq_sum_Ioc c hexpX_ge2 hexp_le, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn_gt_fl : Nat.floor (Real.exp X) < n := (Finset.mem_Ioc.mp hn).1
  have hf_ge2 : 2 ≤ Nat.floor (Real.exp X) := (Nat.le_floor_iff (by positivity)).mpr hexpX_ge2
  have hn2 : 2 ≤ n := by omega
  have hexp_lt_n : Real.exp X < (n : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn_gt_fl)
  have hX_lt_log : X < Real.log (n : ℝ) := by
    rw [← Real.log_exp X]
    exact Real.log_lt_log (Real.exp_pos X) hexp_lt_n
  have hpw_le : pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)) ≤ ω₁⁻¹ * Real.exp (-X) := by
    have h1 := pairWeight_le hω₁ (by norm_num : (0 : ℝ) < 4) (m₁ := 4) (m₂ := m₂)
      (by decide) hm₂ (Real.log (n : ℝ))
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have hcn_nn : 0 ≤ c n * Real.log (n : ℝ) :=
    mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  calc ω₁ * Real.exp X * (c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)))
      ≤ ω₁ * Real.exp X * (c n * Real.log (n : ℝ) * (ω₁⁻¹ * Real.exp (-X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw_le hcn_nn) (by positivity)
    _ = c n * Real.log (n : ℝ) * ((ω₁ * ω₁⁻¹) * (Real.exp X * Real.exp (-X))) := by ring
    _ = c n * Real.log (n : ℝ) := by
        rw [mul_inv_cancel₀ hω₁.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          one_mul, mul_one]

/-- **Multi-shell dyadic lower bound on $\theta_c(\exp(2^K X)) - \theta_c(\exp X)$** from rescaled
`loMellinPairSum` shells $(2^k \omega_1, 2^k m_2)$. -/
theorem loMellin_dyadic_theta_ge_sum_pairSum {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (K : ℕ) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∑ k ∈ Finset.range K,
        (2 : ℝ) ^ k * ω₁ * Real.exp ((2 : ℝ) ^ k * X) *
          loMellinPairSum c ((2 : ℝ) ^ k * ω₁) (2 ^ k * m₂) ≤
      loMellinTheta c (Real.exp ((2 : ℝ) ^ K * X)) - loMellinTheta c (Real.exp X) := by
  intro X
  rw [← loMellin_dyadic_theta_shells_eq c X K]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hωk : 0 < (2 : ℝ) ^ k * ω₁ := by positivity
  have hmk : 1 ≤ 2 ^ k * m₂ := Nat.mul_le_mul (Nat.one_le_two_pow) hm₂
  have hsh := loMellin_theta_shell_ge_pairSum hc hωk hmk
  have hXk : 4 * ((2 : ℝ) ^ k * ω₁) + 4 * ((2 ^ k * m₂ : ℕ) : ℝ) = (2 : ℝ) ^ k * X := by
    dsimp only [X]
    push_cast
    ring
  have h2Xk : 2 * ((2 : ℝ) ^ k * X) = (2 : ℝ) ^ (k + 1) * X := by ring
  dsimp only at hsh
  rwa [hXk, h2Xk] at hsh

/-- **Upper bound on $\theta_c(e^{U_2}) - \theta_c(e^{U_1})$ on any plateau subinterval**
$[U_1, U_2] \subseteq [X, 2X]$ where $\mathrm{pairWeight}(u) \ge \kappa e^{-u}$ ($\kappa > 0$). -/
theorem loMellin_theta_shell_le_pairSum_of_plateau {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {ω₁ U₁ U₂ κ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (hκ : 0 < κ)
    (hU₁ : 4 * ω₁ + 4 * (m₂ : ℝ) ≤ U₁) (hU : U₁ ≤ U₂)
    (hU₂ : U₂ ≤ 2 * (4 * ω₁ + 4 * (m₂ : ℝ)))
    (hplat : ∀ u ∈ Set.Icc U₁ U₂, κ * Real.exp (-u) ≤ pairWeight ω₁ 4 4 m₂ u) :
    loMellinTheta c (Real.exp U₂) - loMellinTheta c (Real.exp U₁) ≤
      κ⁻¹ * Real.exp U₂ * loMellinPairSum c ω₁ m₂ := by
  let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  have hX_ge4 : 4 ≤ X := by
    have hm2_ge1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
    dsimp only [X]
    linarith
  have hexpU₁_ge2 : 2 ≤ Real.exp U₁ := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp U₁ := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [loMellin_pairSum_eq_sum_Ioc c hω₁ hm₂,
    loMellin_theta_shell_eq_sum_Ioc c hexpU₁_ge2 (Real.exp_le_exp.mpr hU), Finset.mul_sum]
  have hsub : Finset.Ioc (Nat.floor (Real.exp U₁)) (Nat.floor (Real.exp U₂)) ⊆
      Finset.Ioc (Nat.floor (Real.exp X)) (Nat.floor (Real.exp (2 * X))) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨lt_of_le_of_lt (Nat.floor_le_floor (Real.exp_le_exp.mpr hU₁)) hn.1,
      hn.2.trans (Nat.floor_le_floor (Real.exp_le_exp.mpr hU₂))⟩
  have hstep : ∑ n ∈ Finset.Ioc (Nat.floor (Real.exp U₁)) (Nat.floor (Real.exp U₂)),
        c n * Real.log (n : ℝ) ≤
      ∑ n ∈ Finset.Ioc (Nat.floor (Real.exp U₁)) (Nat.floor (Real.exp U₂)),
        κ⁻¹ * Real.exp U₂ *
          (c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ))) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.mp hn
    have hf_ge2 : 2 ≤ Nat.floor (Real.exp U₁) :=
      (Nat.le_floor_iff (by positivity)).mpr hexpU₁_ge2
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_lt : Real.exp U₁ < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn_gt)
    have hn_le_exp : (n : ℝ) ≤ Real.exp U₂ :=
      (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (Real.exp_pos U₂).le)
    have hlog_mem : Real.log (n : ℝ) ∈ Set.Icc U₁ U₂ := by
      refine ⟨?_, ?_⟩
      · rw [← Real.log_exp U₁]
        exact (Real.log_lt_log (Real.exp_pos U₁) hexp_lt).le
      · rw [← Real.log_exp U₂]
        exact Real.log_le_log hn_pos hn_le_exp
    have hpw_ge : κ * Real.exp (-U₂) ≤ pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [hlog_mem.2])) hκ.le).trans
        (hplat (Real.log (n : ℝ)) hlog_mem)
    have hcn_nn : 0 ≤ c n * Real.log (n : ℝ) :=
      mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    calc c n * Real.log (n : ℝ)
        = κ⁻¹ * Real.exp U₂ * (c n * Real.log (n : ℝ) * (κ * Real.exp (-U₂))) := by
            have he : Real.exp U₂ * Real.exp (-U₂) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc c n * Real.log (n : ℝ)
                = (κ⁻¹ * κ) * (Real.exp U₂ * Real.exp (-U₂)) * (c n * Real.log (n : ℝ)) := by
                    rw [inv_mul_cancel₀ hκ.ne', he, one_mul, one_mul]
              _ = _ := by ring
      _ ≤ κ⁻¹ * Real.exp U₂ *
            (c n * Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw_ge hcn_nn) (by positivity)
  refine hstep.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ?_)
  have hn_gt : Nat.floor (Real.exp X) < n := (Finset.mem_Ioc.mp hn).1
  have hexpX_ge2 : 2 ≤ Real.exp X := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp X := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hf_ge2 : 2 ≤ Nat.floor (Real.exp X) :=
    (Nat.le_floor_iff (by positivity)).mpr hexpX_ge2
  have hn2 : 2 ≤ n := by omega
  have hcn_nn : 0 ≤ c n * Real.log (n : ℝ) :=
    mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have hpw_nn := pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ (Real.log (n : ℝ))
  positivity

/-- Unconditional existence of a nontrivial logarithmic subshell $[U_1, U_2] \subseteq [X, 2X]$
on which $\theta_c(e^{U_2}) - \theta_c(e^{U_1}) \le 2 X e^{2 X}\,\mathrm{pairSum}(c, \omega_1,
m_2)$. -/
theorem loMellin_exists_theta_shell_le_pairSum {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∃ U₁ U₂ : ℝ, X ≤ U₁ ∧ U₁ < U₂ ∧ U₂ ≤ 2 * X ∧
      loMellinTheta c (Real.exp U₂) - loMellinTheta c (Real.exp U₁) ≤
        2 * X * Real.exp (2 * X) * loMellinPairSum c ω₁ m₂ := by
  intro X
  have hX_pos : 0 < X := by
    dsimp only [X]
    positivity
  obtain ⟨U₁, U₂, hU₁, hU, hU₂, hplat⟩ := loMellin_exists_pairWeight_plateau hω₁ hm₂
  refine ⟨U₁, U₂, hU₁, hU, hU₂, ?_⟩
  have hsh := loMellin_theta_shell_le_pairSum_of_plateau hc hω₁ hm₂
    (show 0 < (2 * X)⁻¹ by positivity) hU₁ hU.le hU₂ hplat
  rw [inv_inv] at hsh
  have hps_nn := loMellin_pairSum_nonneg hc hω₁ hm₂
  refine hsh.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU₂) (by positivity)) hps_nn

/-! ### Part 3: Lagarias–Odlyzko Parameter Balancing and End-to-End $\pi_c(x)$ Bridge -/

/-- Definitional expansion of `loMellinOptDelta`. -/
theorem loMellin_optDelta_def (n x : ℝ) :
    loMellinOptDelta n x = Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x / n)) :=
  rfl

/-- Strict range $0 < \Delta < 1$ of `loMellinOptDelta n x` for $n > 0$ and $x > 1$. -/
theorem loMellin_optDelta_mem_Ioo {n x : ℝ} (hn : 0 < n) (hx : 1 < x) :
    0 < loMellinOptDelta n x ∧ loMellinOptDelta n x < 1 := by
  rw [loMellin_optDelta_def]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have hsq_pos : 0 < Real.sqrt (Real.log x / n) :=
    Real.sqrt_pos.mpr (div_pos (Real.log_pos hx) hn)
  linarith

/-- Logarithm $\log \Delta = -\frac{1}{2}\sqrt{\log x / n}$ of `loMellinOptDelta`. -/
@[scoped simp]
theorem loMellin_log_optDelta (n x : ℝ) :
    Real.log (loMellinOptDelta n x) = -(1 / 2 : ℝ) * Real.sqrt (Real.log x / n) := by
  rw [loMellin_optDelta_def, Real.log_exp]

/-- Logarithmic height $\log(1 / \Delta) = \frac{1}{2}\sqrt{\log x / n}$. -/
theorem loMellin_log_inv_optDelta (n x : ℝ) :
    Real.log (1 / loMellinOptDelta n x) = (1 / 2 : ℝ) * Real.sqrt (Real.log x / n) := by
  simp [one_div, Real.log_inv]

/-- **Exact Lagarias–Odlyzko balance identity**: at $\Delta = \exp(-\frac{1}{2}\sqrt{\log x / n})$,
the smoothing error $\Delta x$ and the zero-free-region error $x^{1 - 1 / (4 n \log(1 / \Delta))}$
coincide identically, summing to $2 x \exp(-\frac{1}{2}\sqrt{\log x / n})$. -/
theorem loMellin_optDelta_balance_eq {n x : ℝ} (hn : 0 < n) (hx : 1 < x) :
    loMellinOptDelta n x * x =
        x ^ (1 - 1 / (4 * n * Real.log (1 / loMellinOptDelta n x))) ∧
      loMellinOptDelta n x * x +
        x ^ (1 - 1 / (4 * n * Real.log (1 / loMellinOptDelta n x))) =
        2 * x * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x / n)) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  let s : ℝ := Real.sqrt (Real.log x / n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hlog_pos hn)
  have hs_sq : s ^ 2 = Real.log x / n := Real.sq_sqrt (div_pos hlog_pos hn).le
  have hrpow : x ^ (1 - 1 / (4 * n * Real.log (1 / loMellinOptDelta n x))) =
      loMellinOptDelta n x * x := by
    rw [loMellin_log_inv_optDelta, Real.rpow_def_of_pos hx_pos, loMellin_optDelta_def]
    have hlogx_eq : Real.log x = n * s ^ 2 := by
      rw [hs_sq, mul_div_cancel₀ _ hn.ne']
    have hdiv : Real.log x / (4 * n * ((1 / 2 : ℝ) * s)) = (1 / 2 : ℝ) * s := by
      rw [hlogx_eq]
      field_simp [hn.ne', hs_pos.ne']
      ring
    have hexp_arg : Real.log x * (1 - 1 / (4 * n * ((1 / 2 : ℝ) * s))) =
        -(1 / 2 : ℝ) * s + Real.log x := by
      calc Real.log x * (1 - 1 / (4 * n * ((1 / 2 : ℝ) * s)))
          = Real.log x - Real.log x / (4 * n * ((1 / 2 : ℝ) * s)) := by ring
        _ = Real.log x - (1 / 2 : ℝ) * s := by rw [hdiv]
        _ = -(1 / 2 : ℝ) * s + Real.log x := by ring
    dsimp only [s] at hexp_arg
    rw [hexp_arg, Real.exp_add, Real.exp_log hx_pos]
  refine ⟨hrpow.symm, ?_⟩
  rw [hrpow, loMellin_optDelta_def]
  ring

/-- **Global minimax optimality of `loMellinOptDelta`** over all $\delta \in (0, 1)$. -/
theorem loMellin_optDelta_minimax {n x δ : ℝ} (hn : 0 < n) (hx : 1 < x)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    x * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x / n)) ≤
      max (δ * x) (x ^ (1 - 1 / (4 * n * Real.log (1 / δ)))) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  let a : ℝ := Real.log (1 / δ)
  have ha_pos : 0 < a := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let b : ℝ := Real.log x / (4 * n * a)
  let c : ℝ := (1 / 2 : ℝ) * Real.sqrt (Real.log x / n)
  have hneg_c : -c = -(1 / 2 : ℝ) * Real.sqrt (Real.log x / n) := by
    dsimp only [c]
    ring
  have hab_eq : a * b = c ^ 2 := by
    dsimp only [b, c]
    rw [mul_pow, Real.sq_sqrt (div_pos hlogx_pos hn).le]
    field_simp [hn.ne', ha_pos.ne']
    ring
  have hmin_le : min a b ≤ c := by
    by_contra hgt
    push Not at hgt
    have hc_lt_a : c < a := lt_of_lt_of_le hgt (min_le_left a b)
    have hc_lt_b : c < b := lt_of_lt_of_le hgt (min_le_right a b)
    have hc_nn : 0 ≤ c := by
      dsimp only [c]
      positivity
    nlinarith
  rcases le_total a b with hab | hba
  · have ha_le_c : a ≤ c := by rwa [min_eq_left hab] at hmin_le
    have hδ_eq : δ = Real.exp (-a) := by
      dsimp only [a]
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    have hle1 : x * Real.exp (-c) ≤ δ * x := by
      rw [mul_comm δ x, hδ_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_pos.le
    rw [hneg_c] at hle1
    exact hle1.trans (le_max_left _ _)
  · have hb_le_c : b ≤ c := by rwa [min_eq_right hba] at hmin_le
    have hrpow_eq : x ^ (1 - 1 / (4 * n * Real.log (1 / δ))) = x * Real.exp (-b) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have harg : Real.log x * (1 - 1 / (4 * n * Real.log (1 / δ))) = Real.log x + (-b) := by
        dsimp only [b, a]
        ring
      rw [harg, Real.exp_add, Real.exp_log hx_pos]
    have hle2 : x * Real.exp (-c) ≤ x ^ (1 - 1 / (4 * n * Real.log (1 / δ))) := by
      rw [hrpow_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_pos.le
    rw [hneg_c] at hle2
    exact hle2.trans (le_max_right _ _)

/-- Monotonicity of the Lagarias–Odlyzko remainder scale $t \mapsto t\,\Delta_{\mathrm{opt}}(n, t)$
for $1 < t_1 \le t_2$ once $16 n \log t_1 \ge 1$. -/
theorem loMellin_mul_optDelta_mono {n t₁ t₂ : ℝ} (hn : 0 < n) (ht₁ : 1 < t₁)
    (ht : t₁ ≤ t₂) (hlog : 1 ≤ 16 * n * Real.log t₁) :
    t₁ * loMellinOptDelta n t₁ ≤ t₂ * loMellinOptDelta n t₂ := by
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂_pos : 0 < t₂ := by linarith
  let u₁ : ℝ := Real.log t₁
  let u₂ : ℝ := Real.log t₂
  have hu₁_pos : 0 < u₁ := Real.log_pos ht₁
  have hu_le : u₁ ≤ u₂ := Real.log_le_log ht₁_pos ht
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu_le
  have hexp1 : t₁ * loMellinOptDelta n t₁ = Real.exp (u₁ - (1 / 2 : ℝ) * Real.sqrt (u₁ / n)) := by
    rw [loMellin_optDelta_def, sub_eq_add_neg, Real.exp_add, Real.exp_log ht₁_pos]
    congr 2
    ring
  have hexp2 : t₂ * loMellinOptDelta n t₂ = Real.exp (u₂ - (1 / 2 : ℝ) * Real.sqrt (u₂ / n)) := by
    rw [loMellin_optDelta_def, sub_eq_add_neg, Real.exp_add, Real.exp_log ht₂_pos]
    congr 2
    ring
  rw [hexp1, hexp2]
  apply Real.exp_le_exp.mpr
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hprod_ge1 : 1 ≤ 4 * (Real.sqrt u₁ * Real.sqrt n) := by
    have hsq : 1 ≤ (4 * (Real.sqrt u₁ * Real.sqrt n)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hu₁_pos.le, Real.sq_sqrt hn.le]
      dsimp only [u₁]
      linarith
    have hnn : 0 ≤ 4 * (Real.sqrt u₁ * Real.sqrt n) := by positivity
    nlinarith
  have hdiv_le : (1 / 2 : ℝ) / Real.sqrt n ≤ Real.sqrt u₂ + Real.sqrt u₁ := by
    have h1 : (1 / 2 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt u₁ := by
      rw [div_le_iff₀ hsqn_pos]
      linarith
    have h2 : Real.sqrt u₁ ≤ Real.sqrt u₂ := Real.sqrt_le_sqrt hu_le
    linarith
  have hdiff_nn : 0 ≤ Real.sqrt u₂ - Real.sqrt u₁ := sub_nonneg.mpr (Real.sqrt_le_sqrt hu_le)
  have hmul := mul_le_mul_of_nonneg_left hdiv_le hdiff_nn
  have hrhs_eq : (Real.sqrt u₂ - Real.sqrt u₁) * (Real.sqrt u₂ + Real.sqrt u₁) = u₂ - u₁ := by
    calc (Real.sqrt u₂ - Real.sqrt u₁) * (Real.sqrt u₂ + Real.sqrt u₁)
        = (Real.sqrt u₂) ^ 2 - (Real.sqrt u₁) ^ 2 := by ring
      _ = u₂ - u₁ := by rw [Real.sq_sqrt hu₂_pos.le, Real.sq_sqrt hu₁_pos.le]
  have hlhs_eq : (Real.sqrt u₂ - Real.sqrt u₁) * ((1 / 2 : ℝ) / Real.sqrt n) =
      (1 / 2 : ℝ) * (Real.sqrt (u₂ / n) - Real.sqrt (u₁ / n)) := by
    rw [Real.sqrt_div hu₂_pos.le n, Real.sqrt_div hu₁_pos.le n]
    ring
  linarith

/-- **End-to-end effective prime-counting bridge (with Stark exceptional zero)**:
if $|\theta_c(t) - (\delta(t - 2) - \eta(t^{\beta_0} - 2^{\beta_0})/\beta_0)| \le B t$ on
$[2, \sqrt{x}]$ and $\le C_0 t\,\Delta_{\mathrm{opt}}(n, t)$ on $[\sqrt{x}, x]$ ($x \ge e^4$,
$n \ge 1$, $B, C_0 \ge 0$), then
$|\pi_c(x) - (\delta\,\mathrm{li}(x) - \eta\,\mathrm{li}_{\beta_0}(x))| \le
2 C_0 x\,\Delta_{\mathrm{opt}}(n, x) / \log x + 4 B \sqrt{x} / \log x$. -/
theorem loMellin_abs_pi_sub_li_exc_of_optDelta_bound (c : ℕ → ℝ) (δ η β₀ B C₀ n : ℝ)
    (hβ₀ : 0 < β₀) (hβ₁ : β₀ < 1) {x : ℝ} (hx : Real.exp 4 ≤ x) (hn : 1 ≤ n)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x),
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤
        C₀ * (t * loMellinOptDelta n t)) :
    |loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x)| ≤
      2 * (C₀ * (x * loMellinOptDelta n x)) / Real.log x +
        4 * B * Real.sqrt x / Real.log x := by
  have he4_gt4 : (4 : ℝ) < Real.exp 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have he4_pow : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4_pow] at h4
    linarith
  have hlogx_ge4 : 4 ≤ Real.log x := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) hx
  have hsq_ge2 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  refine loMellin_abs_pi_sub_li_exc_le_sqrt_div_log c δ η β₀ B
    (C₀ * (x * loMellinOptDelta n x)) hβ₀ hβ₁ hx hB hlow fun t ht ↦ ?_
  have ht_gt1 : 1 < t := by linarith [ht.1]
  have hlogt_ge2 : 2 ≤ Real.log t := by
    have hl := Real.log_le_log (by positivity) ht.1
    rw [Real.log_sqrt (by linarith)] at hl
    linarith
  have h16 : 1 ≤ 16 * n * Real.log t := by nlinarith
  exact (hhigh t ht).trans
    (mul_le_mul_of_nonneg_left
      (loMellin_mul_optDelta_mono (by linarith) ht_gt1 ht.2 h16) hC₀)

/-- **End-to-end effective prime-counting bridge (without exceptional zero)**:
if $|\theta_c(t) - \delta(t - 2)| \le B t$ on $[2, \sqrt{x}]$ and
$\le C_0 t\,\Delta_{\mathrm{opt}}(n, t)$ on $[\sqrt{x}, x]$ ($x \ge e^4$, $n \ge 1$,
$B, C_0 \ge 0$), then
$|\pi_c(x) - \delta\,\mathrm{li}(x)| \le
2 C_0 x\,\Delta_{\mathrm{opt}}(n, x) / \log x + 4 B \sqrt{x} / \log x$. -/
theorem loMellin_abs_pi_sub_li_of_optDelta_bound (c : ℕ → ℝ) (δ B C₀ n : ℝ)
    {x : ℝ} (hx : Real.exp 4 ≤ x) (hn : 1 ≤ n) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x), |loMellinTheta c t - δ * (t - 2)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta c t - δ * (t - 2)| ≤ C₀ * (t * loMellinOptDelta n t)) :
    |loMellinPi c x - δ * loMellinLi x| ≤
      2 * (C₀ * (x * loMellinOptDelta n x)) / Real.log x +
        4 * B * Real.sqrt x / Real.log x := by
  have h := loMellin_abs_pi_sub_li_exc_of_optDelta_bound c δ 0 (1 / 2) B C₀ n
    (by norm_num) (by norm_num) hx hn hB hC₀ (by simpa using hlow) (by simpa using hhigh)
  simpa using h

/-! ### Part 4: Concrete Witnesses and Fixed-Width Smoothing Sharpness -/

/-- Concrete witness 1: at $n = 1$ and $x = e^4$, `loMellinOptDelta 1 (e^4) = e^{-1}`. -/
@[simp]
theorem loMellin_optDelta_one_exp_four :
    loMellinOptDelta 1 (Real.exp 4) = Real.exp (-1) := by
  rw [loMellin_optDelta_def, Real.log_exp, div_one,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete witness 2: midpoint evaluation `loMellinLowerWindow X Δ (X - Δ / 2) = 1 / 2` for
$\Delta > 0$. -/
theorem loMellin_lowerWindow_midpoint (X : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    loMellinLowerWindow X Δ (X - Δ / 2) = 1 / 2 := by
  unfold loMellinLowerWindow
  have hdiv : (X - (X - Δ / 2)) / Δ = 1 / 2 := by
    field_simp [hΔ.ne']
    ring
  rw [hdiv, min_eq_right (by norm_num), max_eq_right (by norm_num)]

/-- Concrete witness 3: midpoint evaluation `loMellinUpperWindow X Δ (X + Δ / 2) = 1 / 2` for
$\Delta > 0$. -/
theorem loMellin_upperWindow_midpoint (X : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    loMellinUpperWindow X Δ (X + Δ / 2) = 1 / 2 := by
  unfold loMellinUpperWindow
  have hdiv : (X + Δ - (X + Δ / 2)) / Δ = 1 / 2 := by
    field_simp [hΔ.ne']
    ring
  rw [hdiv, min_eq_right (by norm_num), max_eq_right (by norm_num)]

/-- **Sharpness of variable smoothing vs. any fixed width $\delta_0 \in (0, 1)$**:
whenever $\log x > 4 n (\log(1 / \delta_0))^2$ ($n > 0$, $x > 1$), the balanced smoothing scale
satisfies $\Delta_{\mathrm{opt}}(n, x) < \delta_0$ and
$\Delta_{\mathrm{opt}}(n, x)\,x < \delta_0 x$. -/
theorem loMellin_optDelta_lt_const_of_log_gt {n x δ₀ : ℝ} (hn : 0 < n) (hx : 1 < x)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hlog : 4 * n * (Real.log (1 / δ₀)) ^ 2 < Real.log x) :
    loMellinOptDelta n x < δ₀ ∧ loMellinOptDelta n x * x < δ₀ * x := by
  have hx_pos : 0 < x := by linarith
  let a : ℝ := Real.log (1 / δ₀)
  have ha_pos : 0 < a := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hdiv_gt : (2 * a) ^ 2 < Real.log x / n := by
    rw [lt_div_iff₀ hn]
    dsimp only [a]
    linarith
  have h2a_lt_sqrt : 2 * a < Real.sqrt (Real.log x / n) := by
    by_contra hle
    push Not at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (div_pos (Real.log_pos hx) hn).le] at hsq
    linarith
  have hδ_eq : δ₀ = Real.exp (-a) := by
    dsimp only [a]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have hlt : loMellinOptDelta n x < δ₀ := by
    rw [loMellin_optDelta_def, hδ_eq]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact ⟨hlt, mul_lt_mul_of_pos_right hlt hx_pos⟩

end NumberField.StarkLagarias

end
