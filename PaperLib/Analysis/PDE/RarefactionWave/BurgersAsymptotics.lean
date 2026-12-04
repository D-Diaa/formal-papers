module

public import PaperLib.Analysis.PDE.RarefactionWave.BurgersDecay

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Large-Time Decay Corollaries and Asymptotic Convergence for Smooth Burgers Rarefaction Waves

This module derives $(1 + t)$-decay corollaries (both fixed-parameter and uniform
$\varepsilon \tilde{w} \le 1$ forms, together with the explicit algebraic decay envelopes
`burgersDecayA`, `burgersDecayB`, `burgersDecayAInfty`, `burgersDecayBInfty`), proves sharpness of
the smallness condition $\varepsilon \tilde{w} \le 1$ at $t = 0$, establishes $L^2(\mathbb{R})$
membership of the initial profile minus the Riemann step for $q > 3/4$ (and quantitative $L^p$
membership for $p > 1/(2q - 1)$), and proves uniform asymptotic convergence of the smooth Burgers
rarefaction wave and its spatial derivative to the centered rarefaction wave as $t \to +\infty$.

## Main declarations

* `PaperLib.PDE.burgersDecayA`, `PaperLib.PDE.burgersDecayB`,
  `PaperLib.PDE.burgersDecayAInfty`, `PaperLib.PDE.burgersDecayBInfty`:
  explicit algebraic decay envelopes governing the $L^r$ ($1 \le r < \infty$) and $L^\infty$
  norms of $\partial_x^3 w$ and $\partial_x^4 w$.
* `PaperLib.PDE.exists_integral_rpow_deriv_smoothBurgersRarefaction_x_one_add_le`,
  `PaperLib.PDE.exists_integral_rpow_deriv_smoothBurgersRarefaction_t_one_add_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_one_add_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_one_add_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_one_add_le`:
  fixed-parameter $(1 + t)$-decay corollaries in $L^r(\mathbb{R})$.
* `PaperLib.PDE.exists_integral_rpow_deriv_smoothBurgersRarefaction_x_min_le`,
  `PaperLib.PDE.exists_integral_rpow_deriv_smoothBurgersRarefaction_t_min_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_min_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_min_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_min_le`:
  uniform $(1 + t)$ $L^r$-decay bounds under $\varepsilon \tilde{w} \le 1$ matching the explicit
  `min` envelopes (`burgersDecayA`, `burgersDecayB`).
* `PaperLib.PDE.exists_abs_deriv_smoothBurgersRarefaction_x_min_le`,
  `PaperLib.PDE.exists_abs_deriv_smoothBurgersRarefaction_t_min_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_min_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_min_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_min_le`:
  uniform $(1 + t)$ $L^\infty$-decay bounds under $\varepsilon \tilde{w} \le 1$ matching
  `burgersDecayAInfty` and `burgersDecayBInfty`.
* `PaperLib.PDE.not_exists_const_iSup_deriv_smoothBurgersRarefaction_zero_unconditional`:
  sharpness counterexample showing that no parameter-independent constant exists at $t = 0$
  without a smallness bound on $\varepsilon \tilde{w}$.
* `PaperLib.PDE.memLp_smoothBurgersInit_sub_step`,
  `PaperLib.PDE.memLp_two_smoothBurgersInit_sub_step`:
  canonical $L^p(\mathbb{R})$ and $L^2(\mathbb{R})$ membership of the smooth initial profile minus
  the Riemann step function.
* `PaperLib.PDE.tendsto_iSup_abs_smoothBurgersRarefaction_sub_centered`,
  `PaperLib.PDE.tendsto_iSup_abs_deriv_smoothBurgersRarefaction_sub_centered`:
  uniform asymptotic convergence of $w(t, \cdot)$ and $\partial_x w(t, \cdot)$ to the centered
  Burgers rarefaction wave as $t \to +\infty$.
-/

open Filter Set Topology MeasureTheory

namespace PaperLib.PDE

public section

/-! ### 1. Algebraic decay envelopes for higher derivatives -/

/-- Algebraic decay envelope $a(t, \varepsilon, \tilde{w})$ for the $r$-th power of the
$L^r(\mathbb{R})$ norm of $\partial_x^3 w(t)$. -/
@[expose] noncomputable def burgersDecayA (r q t ε wHalf : ℝ) : ℝ :=
  ε ^ (3 * r) * wHalf ^ r * (1 + ε * wHalf * t) ^ (1 - 4 * r) +
    ε ^ (2 * (r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(r - 1) / q) *
      t ^ (-1 - (r - 1) * (1 + 1 / q)) +
    ε ^ ((2 * r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(2 * r - 1) / (2 * q)) *
      t ^ (-r - (2 * r - 1) / (2 * q))

/-- Algebraic decay envelope $b(t, \varepsilon, \tilde{w})$ for the $r$-th power of the
$L^r(\mathbb{R})$ norm of $\partial_x^4 w(t)$. -/
@[expose] noncomputable def burgersDecayB (r q t ε wHalf : ℝ) : ℝ :=
  ε ^ (3 * r) * wHalf ^ r * (1 + ε * wHalf * t) ^ (1 - 5 * r) +
    ε ^ ((3 * r - 2) * (1 - 1 / (2 * q))) * wHalf ^ (-(3 * r - 2) / (2 * q)) *
      t ^ (-r * (1 + 3 / (2 * q)) + 1 / q) +
    ε ^ ((3 * r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(3 * r - 1) / (2 * q)) *
      t ^ (-r - (3 * r - 1) / (2 * q))

/-- $L^\infty$ algebraic decay envelope for $\partial_x^3 w(t)$. -/
@[expose] noncomputable def burgersDecayAInfty (q t ε wHalf : ℝ) : ℝ :=
  ε ^ (3 : ℝ) * wHalf * (1 + ε * wHalf * t) ^ (-4 : ℝ) +
    ε ^ (2 * (1 - 1 / (2 * q))) * wHalf ^ (-1 / q) * t ^ (-1 - 1 / q)

/-- $L^\infty$ algebraic decay envelope for $\partial_x^4 w(t)$. -/
@[expose] noncomputable def burgersDecayBInfty (q t ε wHalf : ℝ) : ℝ :=
  ε ^ (3 : ℝ) * wHalf * (1 + ε * wHalf * t) ^ (-5 : ℝ) +
    ε ^ (3 * (1 - 1 / (2 * q))) * wHalf ^ (-3 / (2 * q)) * t ^ (-1 - 3 / (2 * q))

lemma burgersDecayA_def (r q t ε wHalf : ℝ) :
    burgersDecayA r q t ε wHalf =
      ε ^ (3 * r) * wHalf ^ r * (1 + ε * wHalf * t) ^ (1 - 4 * r) +
        ε ^ (2 * (r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(r - 1) / q) *
          t ^ (-1 - (r - 1) * (1 + 1 / q)) +
        ε ^ ((2 * r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(2 * r - 1) / (2 * q)) *
          t ^ (-r - (2 * r - 1) / (2 * q)) := rfl

lemma burgersDecayB_def (r q t ε wHalf : ℝ) :
    burgersDecayB r q t ε wHalf =
      ε ^ (3 * r) * wHalf ^ r * (1 + ε * wHalf * t) ^ (1 - 5 * r) +
        ε ^ ((3 * r - 2) * (1 - 1 / (2 * q))) * wHalf ^ (-(3 * r - 2) / (2 * q)) *
          t ^ (-r * (1 + 3 / (2 * q)) + 1 / q) +
        ε ^ ((3 * r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(3 * r - 1) / (2 * q)) *
          t ^ (-r - (3 * r - 1) / (2 * q)) := rfl

lemma burgersDecayAInfty_def (q t ε wHalf : ℝ) :
    burgersDecayAInfty q t ε wHalf =
      ε ^ (3 : ℝ) * wHalf * (1 + ε * wHalf * t) ^ (-4 : ℝ) +
        ε ^ (2 * (1 - 1 / (2 * q))) * wHalf ^ (-1 / q) * t ^ (-1 - 1 / q) := rfl

lemma burgersDecayBInfty_def (q t ε wHalf : ℝ) :
    burgersDecayBInfty q t ε wHalf =
      ε ^ (3 : ℝ) * wHalf * (1 + ε * wHalf * t) ^ (-5 : ℝ) +
        ε ^ (3 * (1 - 1 / (2 * q))) * wHalf ^ (-3 / (2 * q)) * t ^ (-1 - 3 / (2 * q)) := rfl

@[simp] lemma burgersDecayAInfty_one_one (q : ℝ) :
    burgersDecayAInfty q 1 1 1 = 2 ^ (-4 : ℝ) + 1 := by
  simp [burgersDecayAInfty_def]; norm_num

@[simp] lemma burgersDecayBInfty_one_one (q : ℝ) :
    burgersDecayBInfty q 1 1 1 = 2 ^ (-5 : ℝ) + 1 := by
  simp [burgersDecayBInfty_def]; norm_num

/-- Strict positivity of `burgersDecayA` for `t > 0`, `ε > 0`, `wHalf > 0`. -/
theorem burgersDecayA_pos (r q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hw : 0 < wHalf) : 0 < burgersDecayA r q t ε wHalf := by
  rw [burgersDecayA_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  positivity

/-- Strict positivity of `burgersDecayB` for `t > 0`, `ε > 0`, `wHalf > 0`. -/
theorem burgersDecayB_pos (r q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hw : 0 < wHalf) : 0 < burgersDecayB r q t ε wHalf := by
  rw [burgersDecayB_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  positivity

/-- Strict positivity of `burgersDecayAInfty` for `t > 0`, `ε > 0`, `wHalf > 0`. -/
theorem burgersDecayAInfty_pos (q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hw : 0 < wHalf) : 0 < burgersDecayAInfty q t ε wHalf := by
  rw [burgersDecayAInfty_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  positivity

/-- Strict positivity of `burgersDecayBInfty` for `t > 0`, `ε > 0`, `wHalf > 0`. -/
theorem burgersDecayBInfty_pos (q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hw : 0 < wHalf) : 0 < burgersDecayBInfty q t ε wHalf := by
  rw [burgersDecayBInfty_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  positivity

lemma third_term_le_burgersDecayA (r q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hw : 0 < wHalf) :
    ε ^ ((2 * r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(2 * r - 1) / (2 * q)) *
      t ^ (-r - (2 * r - 1) / (2 * q)) ≤ burgersDecayA r q t ε wHalf := by
  rw [burgersDecayA_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  have hnn : 0 ≤ ε ^ (3 * r) * wHalf ^ r * (1 + ε * wHalf * t) ^ (1 - 4 * r) +
      ε ^ (2 * (r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(r - 1) / q) *
        t ^ (-1 - (r - 1) * (1 + 1 / q)) := by positivity
  linarith

lemma third_term_le_burgersDecayB (r q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hw : 0 < wHalf) :
    ε ^ ((3 * r - 1) * (1 - 1 / (2 * q))) * wHalf ^ (-(3 * r - 1) / (2 * q)) *
      t ^ (-r - (3 * r - 1) / (2 * q)) ≤ burgersDecayB r q t ε wHalf := by
  rw [burgersDecayB_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  have hnn : 0 ≤ ε ^ (3 * r) * wHalf ^ r * (1 + ε * wHalf * t) ^ (1 - 5 * r) +
      ε ^ ((3 * r - 2) * (1 - 1 / (2 * q))) * wHalf ^ (-(3 * r - 2) / (2 * q)) *
        t ^ (-r * (1 + 3 / (2 * q)) + 1 / q) := by positivity
  linarith

lemma second_term_le_burgersDecayAInfty (q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hw : 0 < wHalf) :
    ε ^ (2 * (1 - 1 / (2 * q))) * wHalf ^ (-1 / q) * t ^ (-1 - 1 / q) ≤
      burgersDecayAInfty q t ε wHalf := by
  rw [burgersDecayAInfty_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  have hnn : 0 ≤ ε ^ (3 : ℝ) * wHalf * (1 + ε * wHalf * t) ^ (-4 : ℝ) := by positivity
  linarith

lemma second_term_le_burgersDecayBInfty (q : ℝ) {t ε wHalf : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hw : 0 < wHalf) :
    ε ^ (3 * (1 - 1 / (2 * q))) * wHalf ^ (-3 / (2 * q)) * t ^ (-1 - 3 / (2 * q)) ≤
      burgersDecayBInfty q t ε wHalf := by
  rw [burgersDecayBInfty_def]
  have h1 : 0 < 1 + ε * wHalf * t := by positivity
  have hnn : 0 ≤ ε ^ (3 : ℝ) * wHalf * (1 + ε * wHalf * t) ^ (-5 : ℝ) := by positivity
  linarith

/-! ### 2. Scaling helpers and `(1 + t)` decay corollaries ($L^r$ and $L^\infty$) -/

private lemma rpow_one_add_mul_le_min {K t γ : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (hγ : 0 ≤ γ) :
    (1 + K * t) ^ (-γ) ≤ (min 1 K) ^ (-γ) * (1 + t) ^ (-γ) := by
  have hm : 0 < min 1 K := lt_min zero_lt_one hK
  have hle : min 1 K * (1 + t) ≤ 1 + K * t := by
    have h1 : min 1 K ≤ 1 := min_le_left 1 K
    have h2 : min 1 K ≤ K := min_le_right 1 K
    nlinarith
  rw [← Real.mul_rpow hm.le (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

private lemma one_add_mul_rpow_neg_le_of_le_one {lam t γ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ht : 0 ≤ t) (hγ : 0 ≤ γ) :
    (1 + lam * t) ^ (-γ) ≤ lam ^ (-γ) * (1 + t) ^ (-γ) := by
  rw [← Real.mul_rpow hlam0.le (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)

private lemma scale_min_from_one_add_mul {Q C ε wHalf t a b γ : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hw : 0 < wHalf) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hsmall : ε * wHalf ≤ 1)
    (hQ : Q ≤ C * ε ^ a * wHalf ^ b * (1 + ε * wHalf * t) ^ (-γ)) :
    Q ≤ C * min (ε ^ a * wHalf ^ b) (ε ^ (a - γ) * wHalf ^ (b - γ) * (1 + t) ^ (-γ)) := by
  have hprod_nn : 0 ≤ ε * wHalf * t := by positivity
  have h1 : (1 + ε * wHalf * t) ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h2 := one_add_mul_rpow_neg_le_of_le_one (by positivity) hsmall ht hγ
  rw [mul_min_of_nonneg _ _ hC.le]
  refine le_min ?_ ?_
  · calc Q ≤ C * ε ^ a * wHalf ^ b * (1 + ε * wHalf * t) ^ (-γ) := hQ
      _ ≤ C * ε ^ a * wHalf ^ b * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * (ε ^ a * wHalf ^ b) := by ring
  · have hcancel : ε ^ a * wHalf ^ b * (ε * wHalf) ^ (-γ) = ε ^ (a - γ) * wHalf ^ (b - γ) := by
      rw [Real.mul_rpow hε.le hw.le]
      calc ε ^ a * wHalf ^ b * (ε ^ (-γ) * wHalf ^ (-γ))
           = (ε ^ a * ε ^ (-γ)) * (wHalf ^ b * wHalf ^ (-γ)) := by ring
        _ = ε ^ (a + -γ) * wHalf ^ (b + -γ) := by rw [← Real.rpow_add hε, ← Real.rpow_add hw]
        _ = ε ^ (a - γ) * wHalf ^ (b - γ) := by simp only [sub_eq_add_neg]
    calc Q ≤ C * ε ^ a * wHalf ^ b * (1 + ε * wHalf * t) ^ (-γ) := hQ
      _ ≤ C * ε ^ a * wHalf ^ b * ((ε * wHalf) ^ (-γ) * (1 + t) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * (ε ^ a * wHalf ^ b * (ε * wHalf) ^ (-γ)) * (1 + t) ^ (-γ) := by ring
      _ = C * (ε ^ (a - γ) * wHalf ^ (b - γ) * (1 + t) ^ (-γ)) := by rw [hcancel]; ring

/-- `(1 + t)` decay corollary for `∂_x w` under fixed `(ε, wMinus, wPlus)`. -/
theorem exists_integral_rpow_deriv_smoothBurgersRarefaction_x_one_add_le
    {q r ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * (1 + t) ^ (-(r - 1)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le hq hr
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  refine ⟨C₀ * ε ^ (r - 1) * wH ^ r * (min 1 (ε * wH)) ^ (-(r - 1)), by positivity, fun t ht ↦ ?_⟩
  have hs := rpow_one_add_mul_le_min (K := ε * wH) (t := t) (γ := r - 1) (by positivity) ht
    (by linarith)
  calc ∫ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r
      ≤ C₀ * ε ^ (r - 1) * wH ^ r * (1 + ε * wH * t) ^ (-(r - 1)) := hbd hε hw ht
    _ ≤ C₀ * ε ^ (r - 1) * wH ^ r * ((min 1 (ε * wH)) ^ (-(r - 1)) * (1 + t) ^ (-(r - 1))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- `(1 + t)` decay corollary for `∂_t w` under fixed `(ε, wMinus, wPlus)` for `t > 0`. -/
theorem exists_integral_rpow_deriv_smoothBurgersRarefaction_t_one_add_le
    {q r ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ∃ C > 0, ∀ t > 0,
      ∫ x : ℝ, |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r ≤
        C * (1 + t) ^ (-(r - 1)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_t_le hq hr
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  have hMnn : 0 ≤ max |wMinus| |wPlus| := le_trans (abs_nonneg wMinus) (le_max_left _ _)
  let C := C₀ * ((max |wMinus| |wPlus|) ^ r + 1) * ε ^ (r - 1) * wH ^ r *
    (min 1 (ε * wH)) ^ (-(r - 1))
  refine ⟨C, by dsimp [C]; positivity, fun t ht ↦ ?_⟩
  have hs := rpow_one_add_mul_le_min (K := ε * wH) (t := t) (γ := r - 1) (by positivity) ht.le
    (by linarith)
  have hMle : (max |wMinus| |wPlus|) ^ r ≤ (max |wMinus| |wPlus|) ^ r + 1 := by linarith
  calc ∫ x : ℝ, |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r
      ≤ C₀ * (max |wMinus| |wPlus|) ^ r * ε ^ (r - 1) * wH ^ r *
          (1 + ε * wH * t) ^ (-(r - 1)) := hbd hε hw ht
    _ ≤ C₀ * ((max |wMinus| |wPlus|) ^ r + 1) * ε ^ (r - 1) * wH ^ r *
          ((min 1 (ε * wH)) ^ (-(r - 1)) * (1 + t) ^ (-(r - 1))) := by
        have h1 : C₀ * (max |wMinus| |wPlus|) ^ r * ε ^ (r - 1) * wH ^ r ≤
            C₀ * ((max |wMinus| |wPlus|) ^ r + 1) * ε ^ (r - 1) * wH ^ r := by gcongr
        exact mul_le_mul h1 hs (by positivity) (by positivity)
    _ = C * (1 + t) ^ (-(r - 1)) := by dsimp [C]; ring

/-- `(1 + t)` decay corollary for `∂_x^2 w` under fixed `(ε, wMinus, wPlus)`. -/
theorem exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_one_add_le
    {q r ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * (1 + t) ^ (-(r + (r - 1) / (2 * q))) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_le hq hr
  let wH := (wPlus - wMinus) / 2; let γ := r + (r - 1) / (2 * q)
  have hwH : 0 < wH := by dsimp [wH]; linarith
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have hq0 : 0 < q := by linarith
    have hr1 : 0 ≤ r - 1 := by linarith
    positivity
  refine ⟨C₀ * ε ^ (2 * r - 1) * wH ^ r * (min 1 (ε * wH)) ^ (-γ), by positivity, fun t ht ↦ ?_⟩
  have hs := rpow_one_add_mul_le_min (K := ε * wH) (t := t) (γ := γ) (by positivity) ht hγ
  calc ∫ x : ℝ, |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r
      ≤ C₀ * ε ^ (2 * r - 1) * wH ^ r * (1 + ε * wH * t) ^ (-γ) := hbd hε hw ht
    _ ≤ C₀ * ε ^ (2 * r - 1) * wH ^ r * ((min 1 (ε * wH)) ^ (-γ) * (1 + t) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- `(1 + t)` decay corollary for `∂_x^3 w` under fixed `(ε, wMinus, wPlus)`. -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_one_add_le
    {q r ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * (1 + t) ^ (-(r + (2 * r - 1) / (2 * q))) := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_le hq hr
  let wH := (wPlus - wMinus) / 2; let γ := r + (2 * r - 1) / (2 * q)
  have hwH : 0 < wH := by dsimp [wH]; linarith
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have hq0 : 0 < q := by linarith
    have hr2 : 0 ≤ 2 * r - 1 := by linarith
    positivity
  refine ⟨C₀ * ε ^ (3 * r - 1) * wH ^ r * (min 1 (ε * wH)) ^ (-γ), by positivity, fun t ht ↦ ?_⟩
  have hs := rpow_one_add_mul_le_min (K := ε * wH) (t := t) (γ := γ) (by positivity) ht hγ
  calc ∫ x : ℝ, |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r
      ≤ C₀ * ε ^ (3 * r - 1) * wH ^ r * (1 + ε * wH * t) ^ (-γ) := hbd hε hw ht
    _ ≤ C₀ * ε ^ (3 * r - 1) * wH ^ r * ((min 1 (ε * wH)) ^ (-γ) * (1 + t) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- `(1 + t)` decay corollary for `∂_x^4 w` under fixed `(ε, wMinus, wPlus)`. -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_one_add_le
    {q r ε wMinus wPlus : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) (hε : 0 < ε) (hw : wMinus < wPlus) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * (1 + t) ^ (-(r + (3 * r - 1) / (2 * q))) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_le hq hr
  let wH := (wPlus - wMinus) / 2; let γ := r + (3 * r - 1) / (2 * q)
  have hwH : 0 < wH := by dsimp [wH]; linarith
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have hq0 : 0 < q := by linarith
    have hr3 : 0 ≤ 3 * r - 1 := by linarith
    positivity
  refine ⟨C₀ * ε ^ (4 * r - 1) * wH ^ r * (min 1 (ε * wH)) ^ (-γ), by positivity, fun t ht ↦ ?_⟩
  have hs := rpow_one_add_mul_le_min (K := ε * wH) (t := t) (γ := γ) (by positivity) ht hγ
  calc ∫ x : ℝ, |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r
      ≤ C₀ * ε ^ (4 * r - 1) * wH ^ r * (1 + ε * wH * t) ^ (-γ) := hbd hε hw ht
    _ ≤ C₀ * ε ^ (4 * r - 1) * wH ^ r * ((min 1 (ε * wH)) ^ (-γ) * (1 + t) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- Uniform `(1 + t)` $L^r$ decay bound for `∂_x w` under `ε * ((wPlus - wMinus) / 2) ≤ 1`,
with constant depending only on `(q, r)`. -/
theorem exists_integral_rpow_deriv_smoothBurgersRarefaction_x_min_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * min (ε ^ (r - 1) * ((wPlus - wMinus) / 2) ^ r)
          (((wPlus - wMinus) / 2) * (1 + t) ^ (1 - r)) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le hq hr
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall ↦ ?_⟩
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have h := scale_min_from_one_add_mul hC hε hwH ht (by linarith) hsmall (hbd hε hw ht)
  simpa [sub_self, Real.rpow_zero, one_mul, show r - (r - 1) = 1 by ring, Real.rpow_one,
    show -(r - 1) = 1 - r by ring] using h

/-- Uniform `(1 + t)` $L^r$ decay bound for `∂_t w` under `ε * ((wPlus - wMinus) / 2) ≤ 1` for
`t > 0`, with constant depending only on `(q, r)`. -/
theorem exists_integral_rpow_deriv_smoothBurgersRarefaction_t_min_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 < t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r ≤
        C * (max |wMinus| |wPlus|) ^ r *
          min (ε ^ (r - 1) * ((wPlus - wMinus) / 2) ^ r)
            (((wPlus - wMinus) / 2) * (1 + t) ^ (1 - r)) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_t_le hq hr
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall ↦ ?_⟩
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hMnn : 0 ≤ max |wMinus| |wPlus| := le_trans (abs_nonneg wMinus) (le_max_left _ _)
  rcases eq_or_lt_of_le hMnn with hM0 | hMpos
  · have hM0' : max |wMinus| |wPlus| = 0 := hM0.symm
    have h0 : (max |wMinus| |wPlus|) ^ r = 0 := by rw [hM0', Real.zero_rpow (by linarith)]
    have hle := hbd hε hw ht
    rw [h0, mul_zero, zero_mul, zero_mul, zero_mul] at hle
    rwa [h0, mul_zero, zero_mul]
  · have h := scale_min_from_one_add_mul (C := C * (max |wMinus| |wPlus|) ^ r)
      (by positivity) hε hwH ht.le (by linarith) hsmall (hbd hε hw ht)
    simpa [sub_self, Real.rpow_zero, one_mul, show r - (r - 1) = 1 by ring, Real.rpow_one,
      show -(r - 1) = 1 - r by ring] using h

/-- Uniform `(1 + t)` $L^r$ decay bound for `∂_x^2 w` under `ε * ((wPlus - wMinus) / 2) ≤ 1`,
with constant depending only on `(q, r)`. -/
theorem exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_min_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * min (ε ^ (2 * r - 1) * ((wPlus - wMinus) / 2) ^ r)
          (ε ^ ((r - 1) * (1 - 1 / (2 * q))) * ((wPlus - wMinus) / 2) ^ (-(r - 1) / (2 * q)) *
            (1 + t) ^ (-r - (r - 1) / (2 * q))) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_le hq hr
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hγ : 0 ≤ r + (r - 1) / (2 * q) := by
    have : 0 ≤ r - 1 := by linarith
    positivity
  have h := scale_min_from_one_add_mul hC hε hwH ht hγ hsmall (hbd hε hw ht)
  have he1 : 2 * r - 1 - (r + (r - 1) / (2 * q)) = (r - 1) * (1 - 1 / (2 * q)) := by ring
  have he2 : r - (r + (r - 1) / (2 * q)) = -(r - 1) / (2 * q) := by ring
  have he3 : -(r + (r - 1) / (2 * q)) = -r - (r - 1) / (2 * q) := by ring
  rwa [he1, he2, he3] at h

/-- Uniform `(1 + t)` $L^r$ decay bound for `∂_x^3 w` in terms of `burgersDecayA` under
`ε * ((wPlus - wMinus) / 2) ≤ 1`, with constant depending only on `(q, r)`. -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_min_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * min (ε ^ (3 * r - 1) * ((wPlus - wMinus) / 2) ^ r)
          (burgersDecayA r q (1 + t) ε ((wPlus - wMinus) / 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_le hq hr
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hγ : 0 ≤ r + (2 * r - 1) / (2 * q) := by
    have : 0 ≤ 2 * r - 1 := by linarith
    positivity
  have h := scale_min_from_one_add_mul hC hε hwH ht hγ hsmall (hbd hε hw ht)
  have he1 : 3 * r - 1 - (r + (2 * r - 1) / (2 * q)) = (2 * r - 1) * (1 - 1 / (2 * q)) := by ring
  have he2 : r - (r + (2 * r - 1) / (2 * q)) = -(2 * r - 1) / (2 * q) := by ring
  have he3 : -(r + (2 * r - 1) / (2 * q)) = -r - (2 * r - 1) / (2 * q) := by ring
  rw [he1, he2, he3] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (third_term_le_burgersDecayA r q (by linarith) hε hwH)) hC.le)

/-- Uniform `(1 + t)` $L^r$ decay bound for `∂_x^4 w` in terms of `burgersDecayB` under
`ε * ((wPlus - wMinus) / 2) ≤ 1`, with constant depending only on `(q, r)`. -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_min_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * min (ε ^ (4 * r - 1) * ((wPlus - wMinus) / 2) ^ r)
          (burgersDecayB r q (1 + t) ε ((wPlus - wMinus) / 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_le hq hr
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hγ : 0 ≤ r + (3 * r - 1) / (2 * q) := by
    have : 0 ≤ 3 * r - 1 := by linarith
    positivity
  have h := scale_min_from_one_add_mul hC hε hwH ht hγ hsmall (hbd hε hw ht)
  have he1 : 4 * r - 1 - (r + (3 * r - 1) / (2 * q)) = (3 * r - 1) * (1 - 1 / (2 * q)) := by ring
  have he2 : r - (r + (3 * r - 1) / (2 * q)) = -(3 * r - 1) / (2 * q) := by ring
  have he3 : -(r + (3 * r - 1) / (2 * q)) = -r - (3 * r - 1) / (2 * q) := by ring
  rw [he1, he2, he3] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (third_term_le_burgersDecayB r q (by linarith) hε hwH)) hC.le)

/-- Uniform `(1 + t)` $L^\infty$ decay bound for `∂_x w` under `ε * ((wPlus - wMinus) / 2) ≤ 1`. -/
theorem exists_abs_deriv_smoothBurgersRarefaction_x_min_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * min (ε * ((wPlus - wMinus) / 2)) ((1 + t) ^ (-1 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le hq
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall x ↦ ?_⟩
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have h := scale_min_from_one_add_mul (a := 1) (b := 1) (γ := 1) hC hε hwH ht zero_le_one hsmall
    (by simpa only [Real.rpow_one] using hbd hε hw ht x)
  simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using h

/-- Uniform `(1 + t)` $L^\infty$ decay bound for `∂_t w` under `ε * ((wPlus - wMinus) / 2) ≤ 1`
for `t > 0`. -/
theorem exists_abs_deriv_smoothBurgersRarefaction_t_min_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 < t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ≤
        C * max |wMinus| |wPlus| *
          min (ε * ((wPlus - wMinus) / 2)) ((1 + t) ^ (-1 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_smoothBurgersRarefaction_t_le hq
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall x ↦ ?_⟩
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hMnn : 0 ≤ max |wMinus| |wPlus| := le_trans (abs_nonneg wMinus) (le_max_left _ _)
  rcases eq_or_lt_of_le hMnn with hM0 | hMpos
  · have hM0' : max |wMinus| |wPlus| = 0 := hM0.symm
    have hle := hbd hε hw ht x
    rw [hM0', mul_zero, zero_mul, zero_mul, zero_mul] at hle
    rwa [hM0', mul_zero, zero_mul]
  · have h := scale_min_from_one_add_mul (C := C * max |wMinus| |wPlus|) (a := 1) (b := 1) (γ := 1)
      (by positivity) hε hwH ht.le zero_le_one hsmall
      (by simpa only [Real.rpow_one] using hbd hε hw ht x)
    simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using h

/-- Uniform `(1 + t)` $L^\infty$ decay bound for `∂_x^2 w` under
`ε * ((wPlus - wMinus) / 2) ≤ 1`. -/
theorem exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_min_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * min (ε ^ (2 : ℝ) * ((wPlus - wMinus) / 2))
          (ε ^ (1 - 1 / (2 * q)) * ((wPlus - wMinus) / 2) ^ (-1 / (2 * q)) *
            (1 + t) ^ (-1 - 1 / (2 * q))) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_le hq
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall x ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have h := scale_min_from_one_add_mul (a := 2) (b := 1) (γ := 1 + 1 / (2 * q))
    hC hε hwH ht (by positivity) hsmall (by
      simpa only [Real.rpow_one, show ε ^ (2 : ℝ) = ε ^ (2 : ℕ) from by norm_cast] using
        hbd hε hw ht x)
  have he1 : 2 - (1 + 1 / (2 * q)) = 1 - 1 / (2 * q) := by ring
  have he2 : 1 - (1 + 1 / (2 * q)) = -1 / (2 * q) := by ring
  have he3 : -(1 + 1 / (2 * q)) = -1 - 1 / (2 * q) := by ring
  simpa only [Real.rpow_one, he1, he2, he3] using h

/-- Uniform `(1 + t)` $L^\infty$ decay bound for `∂_x^3 w` in terms of `burgersDecayAInfty` under
`ε * ((wPlus - wMinus) / 2) ≤ 1`. -/
theorem exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_min_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * min (ε ^ (3 : ℝ) * ((wPlus - wMinus) / 2))
          (burgersDecayAInfty q (1 + t) ε ((wPlus - wMinus) / 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_le hq
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall x ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have h := scale_min_from_one_add_mul (a := 3) (b := 1) (γ := 1 + 1 / q)
    hC hε hwH ht (by positivity) hsmall (by
      simpa only [Real.rpow_one, show ε ^ (3 : ℝ) = ε ^ (3 : ℕ) from by norm_cast] using
        hbd hε hw ht x)
  have he1 : 3 - (1 + 1 / q) = 2 * (1 - 1 / (2 * q)) := by field_simp [hq0.ne']; ring
  have he2 : 1 - (1 + 1 / q) = -1 / q := by ring
  have he3 : -(1 + 1 / q) = -1 - 1 / q := by ring
  rw [Real.rpow_one, he1, he2, he3] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (second_term_le_burgersDecayAInfty q (by linarith) hε hwH)) hC.le)

/-- Uniform `(1 + t)` $L^\infty$ decay bound for `∂_x^4 w` in terms of `burgersDecayBInfty` under
`ε * ((wPlus - wMinus) / 2) ≤ 1`. -/
theorem exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_min_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ε * ((wPlus - wMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * min (ε ^ (4 : ℝ) * ((wPlus - wMinus) / 2))
          (burgersDecayBInfty q (1 + t) ε ((wPlus - wMinus) / 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_le hq
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht hsmall x ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have h := scale_min_from_one_add_mul (a := 4) (b := 1) (γ := 1 + 3 / (2 * q))
    hC hε hwH ht (by positivity) hsmall (by
      simpa only [Real.rpow_one, show ε ^ (4 : ℝ) = ε ^ (4 : ℕ) from by norm_cast] using
        hbd hε hw ht x)
  have he1 : 4 - (1 + 3 / (2 * q)) = 3 * (1 - 1 / (2 * q)) := by ring
  have he2 : 1 - (1 + 3 / (2 * q)) = -3 / (2 * q) := by ring
  have he3 : -(1 + 3 / (2 * q)) = -1 - 3 / (2 * q) := by ring
  rw [Real.rpow_one, he1, he2, he3] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (second_term_le_burgersDecayBInfty q (by linarith) hε hwH)) hC.le)

/-! ### 3. Sharpness of the smallness condition `ε * w̃ ≤ 1` at `t = 0` -/

/-- No parameter-independent constant `C` satisfies
`⨆ x, |∂_x w(0, x)| ≤ C * min (ε * ((wPlus - wMinus) / 2)) ((1 + 0) ^ (-1))`
for all `wMinus < wPlus` and `ε > 0` simultaneously, showing that the smallness condition
`ε * ((wPlus - wMinus) / 2) ≤ 1` is necessary in the `(1 + t)` formulation. -/
theorem not_exists_const_iSup_deriv_smoothBurgersRarefaction_zero_unconditional {q : ℝ}
    (hq : 1 / 2 < q) :
    ¬ ∃ C : ℝ, ∀ wMinus wPlus ε : ℝ, wMinus < wPlus → 0 < ε →
      (⨆ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus 0) x|) ≤
        C * min (ε * ((wPlus - wMinus) / 2)) ((1 + (0 : ℝ)) ^ (-1 : ℝ)) := by
  rintro ⟨C, hC⟩
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  let ε : ℝ := max 1 ((max C 0 + 1) / cauchyProfileNormConst q)
  have hε1 : 1 ≤ ε := le_max_left _ _
  have hε : 0 < ε := lt_of_lt_of_le zero_lt_one hε1
  have hw : (-1 : ℝ) < 1 := by norm_num
  have hle := hC (-1) 1 ε hw hε
  have hmin : min (ε * (((1 : ℝ) - (-1)) / 2)) ((1 + (0 : ℝ)) ^ (-1 : ℝ)) = 1 := by
    rw [show ((1 : ℝ) - (-1)) / 2 = 1 by norm_num, mul_one, add_zero, Real.one_rpow,
      min_eq_right hε1]
  rw [hmin, mul_one] at hle
  obtain ⟨C0, _, h0⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le hq
  have hbdd : BddAbove (range fun x : ℝ ↦ |deriv (smoothBurgersRarefaction q ε (-1) 1 0) x|) :=
    ⟨C0 * ε * (((1 : ℝ) - (-1)) / 2) * (1 + ε * (((1 : ℝ) - (-1)) / 2) * 0) ^ (-1 : ℝ),
      forall_mem_range.mpr (h0 hε hw le_rfl)⟩
  have h0_le : |deriv (smoothBurgersRarefaction q ε (-1) 1 0) 0| ≤
      ⨆ x : ℝ, |deriv (smoothBurgersRarefaction q ε (-1) 1 0) x| := le_ciSup hbdd 0
  have h0_eq : |deriv (smoothBurgersRarefaction q ε (-1) 1 0) 0| =
      ε * cauchyProfileNormConst q := by
    rw [abs_of_pos (deriv_smoothBurgersRarefaction_x_pos hq hε hw le_rfl 0),
      deriv_smoothBurgersRarefaction_eq_weight hq hε hw le_rfl 0,
      smoothBurgersCharMap_zero hq hε hw 0]
    simp
  have hgt : max C 0 + 1 ≤ ε * cauchyProfileNormConst q :=
    (div_le_iff₀ hK).mp (le_max_right _ _)
  have hC_le : C ≤ max C 0 := le_max_left _ _
  linarith

/-! ### 4. $L^p$ and $L^2$ membership of `smoothBurgersInit` minus the Riemann step -/

/-- For `q > 1 / 2` and any exponent `r ≥ 1` satisfying `1 < (2 * q - 1) * r` (in particular
`r = 2` whenever `q > 3 / 4`, e.g. `q = 1`), the difference between `smoothBurgersInit` and the
Riemann step `fun x ↦ if x < 0 then wMinus else wPlus` belongs to `L^r(ℝ)`. -/
theorem memLp_smoothBurgersInit_sub_step {q ε wMinus wPlus r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (hr : 1 ≤ r)
    (hqr : 1 < (2 * q - 1) * r) :
    MemLp (fun x : ℝ ↦ smoothBurgersInit q ε wMinus wPlus x - if x < 0 then wMinus else wPlus)
      (ENNReal.ofReal r) volume := by
  have hrpos : 0 < r := by linarith
  have hmeas_fn : Measurable
      (fun x : ℝ ↦ smoothBurgersInit q ε wMinus wPlus x - if x < 0 then wMinus else wPlus) :=
    (contDiff_smoothBurgersInit q ε wMinus wPlus).continuous.measurable.sub
      (measurable_const.ite measurableSet_Iio measurable_const)
  rw [← integrable_norm_rpow_iff hmeas_fn.aestronglyMeasurable
      (by simp [hrpos]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hrpos.le]
  let C : ℝ := ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * (2 ^ q / (2 * q - 1))
  have hC : 0 ≤ C := by
    have := cauchyProfileNormConst_pos hq
    have : 0 < (wPlus - wMinus) / 2 := by linarith
    have : 0 < 2 * q - 1 := by linarith
    dsimp [C]; positivity
  have hq' : 1 / 2 < (q - 1 / 2) * r := by linarith
  have hint_ker : Integrable (fun x : ℝ ↦ C ^ r * (1 + (ε * x) ^ 2) ^ (-((q - 1 / 2) * r)))
      volume := by
    have hbase := (integrable_cauchyProfileWeight hq').comp_mul_left' hε.ne'
    exact (hbase.congr (Eventually.of_forall fun x ↦ by
      simp [cauchyProfileWeight_def])).const_mul (C ^ r)
  refine hint_ker.mono' (hmeas_fn.norm.pow_const r).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  have hpt : |smoothBurgersInit q ε wMinus wPlus x - if x < 0 then wMinus else wPlus| ≤
      C * (1 + (ε * x) ^ 2) ^ (1 / 2 - q) := by
    split_ifs with hx
    · exact abs_smoothBurgersInit_sub_left_le hq hε hw hx.le
    · exact abs_smoothBurgersInit_sub_right_le hq hε hw (not_lt.mp hx)
  calc |smoothBurgersInit q ε wMinus wPlus x - if x < 0 then wMinus else wPlus| ^ r
      ≤ (C * (1 + (ε * x) ^ 2) ^ (1 / 2 - q)) ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) hpt hrpos.le
    _ = C ^ r * (1 + (ε * x) ^ 2) ^ (-((q - 1 / 2) * r)) := by
        rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2; ring

/-- For `q > 3 / 4` (in particular `q = 1`), `smoothBurgersInit` minus the Riemann step belongs
to `L^2(ℝ)`. Note that for `1 / 2 < q ≤ 3 / 4`, the tail `|w₀(x) - w±| ~ |x|^(1 - 2q)` is not
square-integrable. -/
theorem memLp_two_smoothBurgersInit_sub_step {q ε wMinus wPlus : ℝ}
    (hq : 3 / 4 < q) (hε : 0 < ε) (hw : wMinus < wPlus) :
    MemLp (fun x : ℝ ↦ smoothBurgersInit q ε wMinus wPlus x - if x < 0 then wMinus else wPlus)
      2 volume := by
  have h := memLp_smoothBurgersInit_sub_step (q := q) (r := 2)
    (by linarith) hε hw one_le_two (by linarith)
  simpa using h

/-! ### 5. Uniform asymptotic convergence to the centered rarefaction wave -/

private lemma abs_smoothBurgersRarefaction_sub_centered_le {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) (x : ℝ) :
    |smoothBurgersRarefaction q ε wMinus wPlus t x - centeredBurgersRarefaction wMinus wPlus t x| ≤
      max (t ^ (-(1 / 2 : ℝ)))
        (((wPlus - wMinus) / 2) * cauchyProfileNormConst q * (2 ^ q / (2 * q - 1)) *
          (1 + (ε * t ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 - q)) := by
  let R : ℝ := t ^ (1 / 2 : ℝ)
  have hRpos : 0 < R := Real.rpow_pos_of_pos ht _
  have hRdiv : R / t = t ^ (-(1 / 2 : ℝ)) := by
    dsimp [R]; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
  have hmono := strictMono_smoothBurgersInit hq hε hw
  let x₀ := smoothBurgersCharMap q ε wMinus wPlus t x
  have hspec : x₀ + smoothBurgersInit q ε wMinus wPlus x₀ * t = x :=
    smoothBurgersCharMap_spec hq hε hw ht.le x
  have hmem := smoothBurgersInit_mem_Ioo hq hε hw x₀
  have hw_eq : smoothBurgersRarefaction q ε wMinus wPlus t x =
      smoothBurgersInit q ε wMinus wPlus x₀ := rfl
  rw [hw_eq]
  by_cases hle : x ≤ wMinus * t
  · rw [centeredBurgersRarefaction_of_le hle, abs_of_pos (by linarith [hmem.1])]
    by_cases hx₀ : x₀ ≤ -R
    · have h1 : smoothBurgersInit q ε wMinus wPlus x₀ - wMinus ≤
          smoothBurgersInit q ε wMinus wPlus (-R) - wMinus := by linarith [hmono.monotone hx₀]
      have h2 := abs_smoothBurgersInit_sub_left_le hq hε hw (x := -R) (by linarith)
      rw [abs_of_pos (by linarith [(smoothBurgersInit_mem_Ioo hq hε hw (-R)).1]), mul_neg,
        neg_sq] at h2
      exact (h1.trans h2).trans (le_max_right _ _)
    · push Not at hx₀
      have h1 : (smoothBurgersInit q ε wMinus wPlus x₀ - wMinus) * t ≤ R := by linarith
      have h2 : smoothBurgersInit q ε wMinus wPlus x₀ - wMinus ≤ R / t :=
        (le_div_iff₀ ht).mpr h1
      rw [hRdiv] at h2; exact h2.trans (le_max_left _ _)
  · push Not at hle
    by_cases hge : x ≤ wPlus * t
    · rw [centeredBurgersRarefaction_of_mem hle hge]
      have hdiff : smoothBurgersInit q ε wMinus wPlus x₀ - x / t = -(x₀ / t) := by
        field_simp [ht.ne']; linarith
      rw [hdiff, abs_neg, abs_div, abs_of_pos ht]
      by_cases hR : |x₀| ≤ R
      · exact ((div_le_div_of_nonneg_right hR ht.le).trans_eq hRdiv).trans (le_max_left _ _)
      · push Not at hR
        rcases lt_or_ge x₀ 0 with hx0 | hx0
        · have hx₀_le : x₀ ≤ -R := by rw [abs_of_neg hx0] at hR; linarith
          have h1 : -x₀ / t ≤ smoothBurgersInit q ε wMinus wPlus x₀ - wMinus := by
            rw [div_le_iff₀ ht]; linarith
          have h2 : smoothBurgersInit q ε wMinus wPlus x₀ - wMinus ≤
              smoothBurgersInit q ε wMinus wPlus (-R) - wMinus := by
            linarith [hmono.monotone hx₀_le]
          have h3 := abs_smoothBurgersInit_sub_left_le hq hε hw (x := -R) (by linarith)
          rw [abs_of_pos (by linarith [(smoothBurgersInit_mem_Ioo hq hε hw (-R)).1]), mul_neg,
            neg_sq] at h3
          rw [abs_of_neg hx0]
          exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
        · have hx₀_ge : R ≤ x₀ := by rw [abs_of_nonneg hx0] at hR; linarith
          have h1 : x₀ / t ≤ wPlus - smoothBurgersInit q ε wMinus wPlus x₀ := by
            rw [div_le_iff₀ ht]; linarith
          have h2 : wPlus - smoothBurgersInit q ε wMinus wPlus x₀ ≤
              wPlus - smoothBurgersInit q ε wMinus wPlus R := by linarith [hmono.monotone hx₀_ge]
          have h3 := abs_smoothBurgersInit_sub_right_le hq hε hw (x := R) hRpos.le
          rw [abs_of_neg (by linarith [(smoothBurgersInit_mem_Ioo hq hε hw R).2]), neg_sub] at h3
          rw [abs_of_nonneg hx0]
          exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
    · push Not at hge
      rw [centeredBurgersRarefaction_of_ge hw.le ht.le hge,
        abs_of_neg (by linarith [hmem.2]), neg_sub]
      by_cases hx₀ : R ≤ x₀
      · have h1 : wPlus - smoothBurgersInit q ε wMinus wPlus x₀ ≤
            wPlus - smoothBurgersInit q ε wMinus wPlus R := by linarith [hmono.monotone hx₀]
        have h2 := abs_smoothBurgersInit_sub_right_le hq hε hw (x := R) hRpos.le
        rw [abs_of_neg (by linarith [(smoothBurgersInit_mem_Ioo hq hε hw R).2]), neg_sub] at h2
        exact (h1.trans h2).trans (le_max_right _ _)
      · push Not at hx₀
        have h1 : (wPlus - smoothBurgersInit q ε wMinus wPlus x₀) * t ≤ R := by linarith
        have h2 : wPlus - smoothBurgersInit q ε wMinus wPlus x₀ ≤ R / t :=
          (le_div_iff₀ ht).mpr h1
        rw [hRdiv] at h2; exact h2.trans (le_max_left _ _)

/-- Uniform asymptotic convergence of `smoothBurgersRarefaction` to `centeredBurgersRarefaction`
as $t \to +\infty$. -/
theorem tendsto_iSup_abs_smoothBurgersRarefaction_sub_centered {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) :
    Tendsto (fun t : ℝ ↦
      ⨆ x : ℝ, |smoothBurgersRarefaction q ε wMinus wPlus t x -
        centeredBurgersRarefaction wMinus wPlus t x|) atTop (𝓝 0) := by
  let C₀ : ℝ := ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * (2 ^ q / (2 * q - 1))
  let U : ℝ → ℝ := fun t ↦ max (t ^ (-(1 / 2 : ℝ)))
    (C₀ * (1 + (ε * t ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 - q))
  have hU_tend : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hbase : Tendsto (fun t : ℝ ↦ 1 + (ε * t ^ (1 / 2 : ℝ)) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop (Eventually.of_forall fun t ↦ ?_)
        ((tendsto_id.const_mul_atTop (sq_pos_of_pos hε)).congr'
          (Eventually.of_forall fun _ ↦ rfl))
      by_cases ht : 0 ≤ t
      · have hsq : (ε * t ^ (1 / 2 : ℝ)) ^ 2 = ε ^ 2 * t := by
          rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht]
          norm_num
        dsimp; linarith
      · have : 0 ≤ (ε * t ^ (1 / 2 : ℝ)) ^ 2 := sq_nonneg _
        have : ε ^ 2 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (le_of_not_ge ht)
        dsimp; linarith
    have h2 : Tendsto (fun t : ℝ ↦ C₀ * (1 + (ε * t ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 - q))
        atTop (𝓝 0) := by
      have hp : Tendsto (fun t : ℝ ↦ (1 + (ε * t ^ (1 / 2 : ℝ)) ^ 2) ^ (-(q - 1 / 2)))
          atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < q - 1 / 2)).comp hbase
      simpa only [mul_zero, show -(q - 1 / 2) = 1 / 2 - q by ring] using hp.const_mul C₀
    simpa only [max_self] using h1.max h2
  refine squeeze_zero' ?_ ?_ hU_tend
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_ciSup_of_le ⟨U t, forall_mem_range.mpr
      (abs_smoothBurgersRarefaction_sub_centered_le hq hε hw ht)⟩ 0 (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ciSup_le (abs_smoothBurgersRarefaction_sub_centered_le hq hε hw ht)

/-- Uniform asymptotic convergence of `∂_x w(t, ·)` to `centeredBurgersRarefactionDerivX`
as $t \to +\infty$. -/
theorem tendsto_iSup_abs_deriv_smoothBurgersRarefaction_sub_centered {q ε wMinus wPlus : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) :
    Tendsto (fun t : ℝ ↦
      ⨆ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x -
        centeredBurgersRarefactionDerivX wMinus wPlus t x|) atTop (𝓝 0) := by
  have hbd : ∀ t > 0, ∀ x : ℝ,
      |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x -
        centeredBurgersRarefactionDerivX wMinus wPlus t x| ≤ 1 / t := fun t ht x ↦ by
    have h1 : 0 < deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x :=
      deriv_smoothBurgersRarefaction_x_pos hq hε hw ht.le x
    have h2 : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ≤ 1 / t :=
      deriv_smoothBurgersRarefaction_x_le_inv_t hq hε hw ht x
    have h3 : 0 ≤ centeredBurgersRarefactionDerivX wMinus wPlus t x := by
      rw [centeredBurgersRarefactionDerivX_def]; split_ifs <;> positivity
    have h4 : centeredBurgersRarefactionDerivX wMinus wPlus t x ≤ 1 / t := by
      rw [centeredBurgersRarefactionDerivX_def]; split_ifs
      · exact le_rfl
      · positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htend : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ htend
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_ciSup_of_le ⟨1 / t, forall_mem_range.mpr (hbd t ht)⟩ 0 (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ciSup_le (hbd t ht)

end

end PaperLib.PDE
