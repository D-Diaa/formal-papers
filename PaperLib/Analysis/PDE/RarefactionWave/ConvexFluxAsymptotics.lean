module

public import PaperLib.Analysis.PDE.RarefactionWave.ConvexFluxDecay

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decay Corollaries, Time-Integrability, and $W^{2,\infty}$ Convergence for Convex-Flux Waves

This module derives downstream asymptotic consequences from the universal scale-invariant
estimates of `ConvexFluxDecay` for `PaperLib.PDE.smoothConvexRarefaction`:

* Uniform $\varepsilon$-parameterized two-branch `min` decay bounds in $L^r(\mathbb{R})$
  ($1 \le r < \infty$) and $L^\infty(\mathbb{R})$ under the smallness condition
  $\varepsilon \tilde{\lambda} \le 1$, where $\tilde{\lambda} = (f'(u_+) - f'(u_-)) / 2 > 0$.
* Fixed-$\varepsilon$ (`0 < ε`, no upper bound on $\varepsilon$) inhomogeneous $(1 + t)$ decay
  bounds in $L^r(\mathbb{R})$ and $L^\infty(\mathbb{R})$ for all spatial derivatives up to order
  four ($t \ge 0$) and time / mixed space-time derivatives up to third spatial order ($t > 0$).
* Global time-integrability on $[0, \infty)$ of $L^1$-powers, $L^2$-powers, and $L^2$-squares
  of spatial and mixed derivatives, together with uniform-in-time bounds on $U^r$, $\partial_x U^r$,
  $\partial_x^2 U^r$, $\|\partial_x U^r\|_{L^2}^2$, and $\|\partial_x U^r\|_{L^4}^4$.
* Uniform $W^{2,\infty}(\mathbb{R})$ asymptotic convergence as $t \to +\infty$ of $U^r(t, \cdot)$,
  $\partial_x U^r(t, \cdot)$, and $\partial_x^2 U^r(t, \cdot)$ to the centered convex-flux
  rarefaction wave and its piecewise spatial derivatives, with explicit `BddAbove` witnesses.

## Main declarations

All declarations below live in namespace `PaperLib.PDE`:

* `exists_integral_rpow_deriv_smoothConvexRarefaction_x_min_le`,
  `exists_integral_rpow_deriv_smoothConvexRarefaction_t_min_le`,
  `exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_min_le`,
  `exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_min_sharp_le`,
  `exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_min_le`,
  `exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_min_sharp_le`,
  `exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_min_le`:
  uniform two-branch `min` $L^r$ decay corollaries (together with their $L^\infty$ counterparts).
* `exists_integral_rpow_deriv_smoothConvexRarefaction_x_one_add_le`,
  `exists_integral_rpow_deriv_smoothConvexRarefaction_t_one_add_le`,
  `exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_one_add_le`,
  `exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_one_add_le`,
  `exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_one_add_le`,
  `exists_integral_rpow_deriv_timeDeriv_smoothConvexRarefaction_one_add_le`,
  `exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_one_add_le`,
  `exists_integral_rpow_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_one_add_le`:
  fixed-$\varepsilon$ $(1 + t)$ $L^r$ decay corollaries (and their $L^\infty$ counterparts).
* `integrableOn_Ici_rpow_integral_sq_deriv_smoothConvexRarefaction_x`,
  `integrableOn_Ici_rpow_integral_abs_iteratedDeriv_two_smoothConvexRarefaction`,
  `integrableOn_Ici_rpow_integral_abs_iteratedDeriv_three_smoothConvexRarefaction`,
  `integrableOn_Ici_rpow_integral_abs_iteratedDeriv_four_smoothConvexRarefaction`,
  `integrableOn_Ici_rpow_integral_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction`,
  `integrableOn_Ici_integral_sq_iteratedDeriv_two_smoothConvexRarefaction`,
  `integrableOn_Ici_integral_sq_iteratedDeriv_three_smoothConvexRarefaction`,
  `integrableOn_Ici_integral_sq_iteratedDeriv_four_smoothConvexRarefaction`,
  `integrableOn_Ici_integral_sq_deriv_timeDeriv_smoothConvexRarefaction`,
  `integrableOn_Ici_integral_sq_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction`,
  `integrableOn_Ici_integral_sq_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction`:
  global time-integrability on `Set.Ici 0`.
* `tendsto_iSup_abs_smoothConvexRarefaction_sub_centered`,
  `tendsto_iSup_abs_deriv_smoothConvexRarefaction_sub_centered`,
  `tendsto_iSup_abs_iteratedDeriv_two_smoothConvexRarefaction_sub_centered`:
  uniform $W^{2,\infty}(\mathbb{R})$ convergence to the centered convex-flux rarefaction wave.
-/

open Filter Set Topology MeasureTheory

namespace PaperLib.PDE

public section

/-! ### 1. Algebraic scaling helpers -/

private lemma rpow_one_add_mul_le_min_fixed {K t γ : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (hγ : 0 ≤ γ) :
    (1 + K * t) ^ (-γ) ≤ (min 1 K) ^ (-γ) * (1 + t) ^ (-γ) := by
  have hm : 0 < min 1 K := lt_min zero_lt_one hK
  have hle : min 1 K * (1 + t) ≤ 1 + K * t := by
    have := min_le_left 1 K; have := min_le_right 1 K; nlinarith
  rw [← Real.mul_rpow hm.le (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

private lemma scale_fixed_one_add {Q C ε lam t a γ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hlam : 0 < lam)
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hQ : Q ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ)) :
    Q ≤ (C * ε ^ a * (min 1 (ε * lam)) ^ (-γ)) * (1 + t) ^ (-γ) := by
  have hs := rpow_one_add_mul_le_min_fixed (K := ε * lam) (t := t) (γ := γ) (by positivity) ht hγ
  calc Q ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ) := hQ
    _ ≤ C * ε ^ a * ((min 1 (ε * lam)) ^ (-γ) * (1 + t) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

private lemma exists_one_add_of_scale {P : ℝ → Prop} {F : ℝ → ℝ → ℝ} {lam ε a γ : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 ≤ γ) (hP : ∀ t, P t → 0 ≤ t)
    (h : ∃ C > 0, ∀ {ε' t : ℝ}, 0 < ε' → P t → F ε' t ≤ C * ε' ^ a * (1 + ε' * lam * t) ^ (-γ)) :
    ∃ C > 0, ∀ t, P t → F ε t ≤ C * (1 + t) ^ (-γ) := by
  obtain ⟨C₀, hC₀, hbd⟩ := h
  have hm : 0 < min 1 (ε * lam) := lt_min zero_lt_one (by positivity)
  exact ⟨C₀ * ε ^ a * (min 1 (ε * lam)) ^ (-γ), by positivity, fun t ht ↦
    scale_fixed_one_add hC₀ hε hlam (hP t ht) hγ (hbd hε ht)⟩

private lemma exists_one_add_pt_of_scale {P : ℝ → Prop} {F : ℝ → ℝ → ℝ → ℝ} {lam ε a γ : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 ≤ γ) (hP : ∀ t, P t → 0 ≤ t)
    (h : ∃ C > 0, ∀ {ε' t : ℝ}, 0 < ε' → P t → ∀ x : ℝ,
      F ε' t x ≤ C * ε' ^ a * (1 + ε' * lam * t) ^ (-γ)) :
    ∃ C > 0, ∀ t, P t → ∀ x : ℝ, F ε t x ≤ C * (1 + t) ^ (-γ) := by
  obtain ⟨C₀, hC₀, hbd⟩ := h
  have hm : 0 < min 1 (ε * lam) := lt_min zero_lt_one (by positivity)
  exact ⟨C₀ * ε ^ a * (min 1 (ε * lam)) ^ (-γ), by positivity, fun t ht x ↦
    scale_fixed_one_add hC₀ hε hlam (hP t ht) hγ (hbd hε ht x)⟩

private lemma scale_min_convex {Q C ε lam t a γ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hlam : 0 < lam)
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hsmall : ε * lam ≤ 1)
    (hQ : Q ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ)) :
    Q ≤ (C * max 1 (lam ^ (-γ))) * min (ε ^ a) (ε ^ (a - γ) * (1 + t) ^ (-γ)) := by
  have hM : 0 < C * max 1 (lam ^ (-γ)) :=
    mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have h1 : (1 + ε * lam * t) ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_pos hε hlam]) (by linarith)
  have h2 : (1 + ε * lam * t) ^ (-γ) ≤ (ε * lam) ^ (-γ) * (1 + t) ^ (-γ) := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  rw [mul_min_of_nonneg _ _ hM.le]
  refine le_min ?_ ?_
  · calc Q ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ) := hQ
      _ ≤ C * ε ^ a * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * 1 * ε ^ a := by ring
      _ ≤ C * max 1 (lam ^ (-γ)) * ε ^ a := by gcongr; exact le_max_left _ _
  · have hcancel : ε ^ a * (ε * lam) ^ (-γ) = lam ^ (-γ) * ε ^ (a - γ) := by
      rw [Real.mul_rpow hε.le hlam.le]
      calc ε ^ a * (ε ^ (-γ) * lam ^ (-γ)) = lam ^ (-γ) * (ε ^ a * ε ^ (-γ)) := by ring
        _ = lam ^ (-γ) * ε ^ (a + -γ) := by rw [← Real.rpow_add hε]
        _ = lam ^ (-γ) * ε ^ (a - γ) := by simp only [sub_eq_add_neg]
    calc Q ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ) := hQ
      _ ≤ C * ε ^ a * ((ε * lam) ^ (-γ) * (1 + t) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * (ε ^ a * (ε * lam) ^ (-γ)) * (1 + t) ^ (-γ) := by ring
      _ = C * lam ^ (-γ) * (ε ^ (a - γ) * (1 + t) ^ (-γ)) := by rw [hcancel]; ring
      _ ≤ C * max 1 (lam ^ (-γ)) * (ε ^ (a - γ) * (1 + t) ^ (-γ)) := by
          gcongr; exact le_max_right _ _

private lemma min_branch_weaken_of_small {C ε lam t a b₁ b₂ γ₁ γ₂ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hlam : 0 < lam) (ht : 0 ≤ t) (hsm : ε * lam ≤ 1) (hb : b₂ ≤ b₁) (hγ : γ₂ ≤ γ₁) :
    C * min (ε ^ a) (ε ^ b₁ * (1 + t) ^ (-γ₁)) ≤
      (C * max 1 (lam ^ (-(b₁ - b₂)))) * min (ε ^ a) (ε ^ b₂ * (1 + t) ^ (-γ₂)) := by
  have hK : 1 ≤ max 1 (lam ^ (-(b₁ - b₂))) := le_max_left _ _
  have hKpos : 0 < C * max 1 (lam ^ (-(b₁ - b₂))) := mul_pos hC (lt_of_lt_of_le zero_lt_one hK)
  have hεle : ε ≤ lam⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hlam]; exact hsm
  have hpow : ε ^ (b₁ - b₂) ≤ lam ^ (-(b₁ - b₂)) := by
    calc ε ^ (b₁ - b₂) ≤ (lam⁻¹) ^ (b₁ - b₂) :=
          Real.rpow_le_rpow hε.le hεle (by linarith)
      _ = lam ^ (-(b₁ - b₂)) := by rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  rw [mul_min_of_nonneg _ _ hC.le, mul_min_of_nonneg _ _ hKpos.le]
  refine min_le_min ?_ ?_
  · calc C * ε ^ a = C * 1 * ε ^ a := by ring
      _ ≤ C * max 1 (lam ^ (-(b₁ - b₂))) * ε ^ a := by gcongr
  · have hεeq : ε ^ b₁ = ε ^ (b₁ - b₂) * ε ^ b₂ := by
      rw [← Real.rpow_add hε, sub_add_cancel]
    have htpow : (1 + t) ^ (-γ₁) ≤ (1 + t) ^ (-γ₂) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc C * (ε ^ b₁ * (1 + t) ^ (-γ₁))
        = C * ε ^ (b₁ - b₂) * (ε ^ b₂ * (1 + t) ^ (-γ₁)) := by rw [hεeq]; ring
      _ ≤ C * lam ^ (-(b₁ - b₂)) * (ε ^ b₂ * (1 + t) ^ (-γ₂)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le)
            (mul_le_mul_of_nonneg_left htpow (by positivity)) (by positivity) (by positivity)
      _ ≤ C * max 1 (lam ^ (-(b₁ - b₂))) * (ε ^ b₂ * (1 + t) ^ (-γ₂)) := by
          gcongr; exact le_max_right _ _

private lemma exists_min_of_scale {P : ℝ → Prop} {F : ℝ → ℝ → ℝ} {lam a γ : ℝ} (hlam : 0 < lam)
    (hγ : 0 ≤ γ) (hP : ∀ t, P t → 0 ≤ t)
    (h : ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → P t → F ε t ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ)) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → P t → ε * lam ≤ 1 →
      F ε t ≤ C * min (ε ^ a) (ε ^ (a - γ) * (1 + t) ^ (-γ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := h
  exact ⟨C₀ * max 1 (lam ^ (-γ)), mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    fun hε ht hsm ↦ scale_min_convex hC₀ hε hlam (hP _ ht) hγ hsm (hbd hε ht)⟩

private lemma exists_min_pt_of_scale {P : ℝ → Prop} {F : ℝ → ℝ → ℝ → ℝ} {lam a γ : ℝ}
    (hlam : 0 < lam) (hγ : 0 ≤ γ) (hP : ∀ t, P t → 0 ≤ t)
    (h : ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → P t → ∀ x : ℝ,
      F ε t x ≤ C * ε ^ a * (1 + ε * lam * t) ^ (-γ)) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → P t → ε * lam ≤ 1 → ∀ x : ℝ,
      F ε t x ≤ C * min (ε ^ a) (ε ^ (a - γ) * (1 + t) ^ (-γ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := h
  exact ⟨C₀ * max 1 (lam ^ (-γ)), mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    fun hε ht hsm x ↦ scale_min_convex hC₀ hε hlam (hP _ ht) hγ hsm (hbd hε ht x)⟩

/-! ### 2. Uniform two-branch `min` $L^r$ and $L^\infty$ decay corollaries -/

/-- Uniform two-branch `min` $L^r$ decay bound for `∂_x U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_integral_rpow_deriv_smoothConvexRarefaction_x_min_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * min (ε ^ (r - 1)) ((1 + t) ^ (-r + 1)) := by
  simpa [sub_self, Real.rpow_zero, one_mul, show -(r - 1) = -r + 1 by ring] using
    exists_min_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) (by linarith)
      (fun _ ↦ id) (exists_integral_rpow_deriv_smoothConvexRarefaction_x_le hf hu hr)

/-- Uniform two-branch `min` $L^r$ decay bound for `∂_t U^r(t, ·)` (`t > 0`) under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_integral_rpow_deriv_smoothConvexRarefaction_t_min_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ^ r ≤
        C * min (ε ^ (r - 1)) ((1 + t) ^ (-r + 1)) := by
  simpa [sub_self, Real.rpow_zero, one_mul, show -(r - 1) = -r + 1 by ring] using
    exists_min_of_scale (P := (0 < ·)) (by linarith [hf.deriv_lt_deriv hu]) (by linarith)
      (fun _ ↦ le_of_lt) (exists_integral_rpow_deriv_smoothConvexRarefaction_t_le hf hu hr)

/-- Uniform two-branch `min` $L^r$ decay bound for `∂_x^2 U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_min_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * min (ε ^ (2 * r - 1)) (ε ^ ((r - 1) / 2) * (1 + t) ^ (-((3 * r - 1) / 2))) := by
  simpa only [show 2 * r - 1 - (3 * r - 1) / 2 = (r - 1) / 2 by ring] using
    exists_min_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) (by linarith)
      (fun _ ↦ id) (exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_le hf hu hr)

/-- Sharp uniform two-branch `min` $L^r$ decay bound for `∂_x^3 U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_min_sharp_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * min (ε ^ (3 * r - 1)) (ε ^ ((2 * r - 1) / 2) * (1 + t) ^ (-((4 * r - 1) / 2))) := by
  simpa only [show 3 * r - 1 - (4 * r - 1) / 2 = (2 * r - 1) / 2 by ring] using
    exists_min_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) (by linarith)
      (fun _ ↦ id) (exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_le hf hu hr)

/-- Weakened uniform two-branch `min` $L^r$ decay bound for `∂_x^3 U^r(t, ·)` under
`0 < ε` and `ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`, obtained from
`exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_min_sharp_le`. -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_min_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * min (ε ^ (3 * r - 1)) (ε ^ (r - 1) * (1 + t) ^ (-2 * r + 1)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨C, hC, hbd⟩ :=
    exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_min_sharp_le hf hu hr
  refine ⟨C * max 1 (((deriv f uPlus - deriv f uMinus) / 2) ^ (-(((2 * r - 1) / 2) - (r - 1)))),
    mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun hε ht hsm ↦ ?_⟩
  have h := (hbd hε ht hsm).trans (min_branch_weaken_of_small hC hε hlam ht hsm
    (b₁ := (2 * r - 1) / 2) (b₂ := r - 1) (γ₁ := (4 * r - 1) / 2) (γ₂ := 2 * r - 1)
    (by linarith) (by linarith))
  rwa [show -(2 * r - 1) = -2 * r + 1 by ring] at h

/-- Sharp uniform two-branch `min` $L^r$ decay bound for `∂_x^4 U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_min_sharp_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * min (ε ^ (4 * r - 1)) (ε ^ ((3 * r - 1) / 2) * (1 + t) ^ (-((5 * r - 1) / 2))) := by
  simpa only [show 4 * r - 1 - (5 * r - 1) / 2 = (3 * r - 1) / 2 by ring] using
    exists_min_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) (by linarith)
      (fun _ ↦ id) (exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_le hf hu hr)

/-- Weakened uniform two-branch `min` $L^r$ decay bound for `∂_x^4 U^r(t, ·)` under
`0 < ε` and `ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`, obtained from
`exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_min_sharp_le`. -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_min_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 →
      ∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * min (ε ^ (4 * r - 1))
          (ε ^ ((3 * r - 2) / 2) * (1 + t) ^ (-min (3 / 2 * r + 1) (5 / 2 * r - 1))) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨C, hC, hbd⟩ :=
    exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_min_sharp_le hf hu hr
  refine ⟨C * max 1 (((deriv f uPlus - deriv f uMinus) / 2) ^
      (-(((3 * r - 1) / 2) - (3 * r - 2) / 2))),
    mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun hε ht hsm ↦ ?_⟩
  exact (hbd hε ht hsm).trans (min_branch_weaken_of_small hC hε hlam ht hsm
    (b₁ := (3 * r - 1) / 2) (b₂ := (3 * r - 2) / 2)
    (γ₁ := (5 * r - 1) / 2) (γ₂ := min (3 / 2 * r + 1) (5 / 2 * r - 1))
    (by linarith) ((min_le_right _ _).trans (by linarith)))

/-- Uniform two-branch `min` $L^\infty$ decay bound for `∂_x U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_abs_deriv_smoothConvexRarefaction_x_min_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * min ε ((1 + t) ^ (-1 : ℝ)) := by
  simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using
    exists_min_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2) (a := 1)
      (γ := 1) (by linarith [hf.deriv_lt_deriv hu]) zero_le_one (fun _ ↦ id) (by
        simpa only [Real.rpow_one] using exists_abs_deriv_smoothConvexRarefaction_x_le hf hu)

/-- Uniform two-branch `min` $L^\infty$ decay bound for `∂_t U^r(t, ·)` (`t > 0`) under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_abs_deriv_smoothConvexRarefaction_t_min_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ≤
        C * min ε ((1 + t) ^ (-1 : ℝ)) := by
  simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using
    exists_min_pt_of_scale (P := (0 < ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2) (a := 1)
      (γ := 1) (by linarith [hf.deriv_lt_deriv hu]) zero_le_one (fun _ ↦ le_of_lt) (by
        simpa only [Real.rpow_one] using exists_abs_deriv_smoothConvexRarefaction_t_le hf hu)

/-- Uniform two-branch `min` $L^\infty$ decay bound for `∂_x^2 U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_abs_iteratedDeriv_two_smoothConvexRarefaction_min_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * min (ε ^ (2 : ℝ)) (ε ^ (1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ))) := by
  simpa only [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num] using
    exists_min_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2) (a := 2)
      (γ := 3 / 2) (by linarith [hf.deriv_lt_deriv hu]) (by norm_num) (fun _ ↦ id) (by
        simpa only [Real.rpow_two] using
          exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le hf hu)

/-- Uniform two-branch `min` $L^\infty$ decay bound for `∂_x^3 U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_abs_iteratedDeriv_three_smoothConvexRarefaction_min_le {f : ℝ → ℝ}
    {uMinus uPlus : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * min (ε ^ (3 : ℝ)) (ε * (1 + t) ^ (-2 : ℝ)) := by
  simpa only [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] using
    exists_min_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2) (a := 3)
      (γ := 2) (by linarith [hf.deriv_lt_deriv hu]) (by norm_num) (fun _ ↦ id) (by
        simpa only [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) from fun _ ↦ by norm_cast] using
          exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le hf hu)

/-- Uniform two-branch `min` $L^\infty$ decay bound for `∂_x^4 U^r(t, ·)` under
`ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1`. -/
theorem exists_abs_iteratedDeriv_four_smoothConvexRarefaction_min_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ε * ((deriv f uPlus - deriv f uMinus) / 2) ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * min (ε ^ (4 : ℝ)) (ε ^ (3 / 2 : ℝ) * (1 + t) ^ (-(5 / 2 : ℝ))) := by
  simpa only [show (4 : ℝ) - 5 / 2 = 3 / 2 by norm_num] using
    exists_min_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2) (a := 4)
      (γ := 5 / 2) (by linarith [hf.deriv_lt_deriv hu]) (by norm_num) (fun _ ↦ id) (by
        simpa only [show ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) from fun _ ↦ by norm_cast] using
          exists_abs_iteratedDeriv_four_smoothConvexRarefaction_le hf hu)

/-! ### 3. Fixed-`ε` inhomogeneous `(1 + t)` decay corollaries ($L^r$ and $L^\infty$) -/

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x U^r(t, ·)`. -/
theorem exists_integral_rpow_deriv_smoothConvexRarefaction_x_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * (1 + t) ^ (-(r - 1)) :=
  exists_one_add_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ id) (exists_integral_rpow_deriv_smoothConvexRarefaction_x_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_t U^r(t, ·)` (`t > 0`). -/
theorem exists_integral_rpow_deriv_smoothConvexRarefaction_t_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t > 0,
      ∫ x : ℝ, |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ^ r ≤
        C * (1 + t) ^ (-(r - 1)) :=
  exists_one_add_of_scale (P := (0 < ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ le_of_lt) (exists_integral_rpow_deriv_smoothConvexRarefaction_t_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x^2 U^r(t, ·)`. -/
theorem exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * (1 + t) ^ (-((3 * r - 1) / 2)) :=
  exists_one_add_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ id) (exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x^3 U^r(t, ·)`. -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * (1 + t) ^ (-((4 * r - 1) / 2)) :=
  exists_one_add_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ id) (exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x^4 U^r(t, ·)`. -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t ≥ 0,
      ∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * (1 + t) ^ (-((5 * r - 1) / 2)) :=
  exists_one_add_of_scale (P := (0 ≤ ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ id) (exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_integral_rpow_deriv_timeDeriv_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t > 0,
      ∫ x : ℝ,
        |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * (1 + t) ^ (-((3 * r - 1) / 2)) :=
  exists_one_add_of_scale (P := (0 < ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ le_of_lt) (exists_integral_rpow_deriv_timeDeriv_smoothConvexRarefaction_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x^2 (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_one_add_le
    {f : ℝ → ℝ} {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus)
    (hu : uMinus < uPlus) (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t > 0,
      ∫ x : ℝ,
        |iteratedDeriv 2
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * (1 + t) ^ (-((4 * r - 1) / 2)) :=
  exists_one_add_of_scale (P := (0 < ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ le_of_lt)
    (exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^r$ decay bound for `∂_x^3 (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_integral_rpow_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_one_add_le
    {f : ℝ → ℝ} {uMinus uPlus ε r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus)
    (hu : uMinus < uPlus) (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ t > 0,
      ∫ x : ℝ,
        |iteratedDeriv 3
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * (1 + t) ^ (-((5 * r - 1) / 2)) :=
  exists_one_add_of_scale (P := (0 < ·)) (by linarith [hf.deriv_lt_deriv hu]) hε (by linarith)
    (fun _ ↦ le_of_lt)
    (exists_integral_rpow_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le hf hu hr)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x U^r(t, ·)`. -/
theorem exists_abs_deriv_smoothConvexRarefaction_x_one_add_le {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ,
      |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤ C * (1 + t) ^ (-1 : ℝ) :=
  exists_one_add_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 1) (γ := 1) (by linarith [hf.deriv_lt_deriv hu]) hε zero_le_one (fun _ ↦ id) (by
      simpa only [Real.rpow_one] using exists_abs_deriv_smoothConvexRarefaction_x_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_t U^r(t, ·)` (`t > 0`). -/
theorem exists_abs_deriv_smoothConvexRarefaction_t_one_add_le {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ∃ C > 0, ∀ t > 0, ∀ x : ℝ,
      |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ≤
        C * (1 + t) ^ (-1 : ℝ) :=
  exists_one_add_pt_of_scale (P := (0 < ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 1) (γ := 1) (by linarith [hf.deriv_lt_deriv hu]) hε zero_le_one (fun _ ↦ le_of_lt) (by
      simpa only [Real.rpow_one] using exists_abs_deriv_smoothConvexRarefaction_t_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x^2 U^r(t, ·)`. -/
theorem exists_abs_iteratedDeriv_two_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ,
      |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * (1 + t) ^ (-(3 / 2 : ℝ)) :=
  exists_one_add_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 2) (γ := 3 / 2) (by linarith [hf.deriv_lt_deriv hu]) hε (by norm_num) (fun _ ↦ id) (by
      simpa only [Real.rpow_two] using
        exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x^3 U^r(t, ·)`. -/
theorem exists_abs_iteratedDeriv_three_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ,
      |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * (1 + t) ^ (-2 : ℝ) :=
  exists_one_add_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 3) (γ := 2) (by linarith [hf.deriv_lt_deriv hu]) hε (by norm_num) (fun _ ↦ id) (by
      simpa only [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) from fun _ ↦ by norm_cast] using
        exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x^4 U^r(t, ·)`. -/
theorem exists_abs_iteratedDeriv_four_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ,
      |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * (1 + t) ^ (-(5 / 2 : ℝ)) :=
  exists_one_add_pt_of_scale (P := (0 ≤ ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 4) (γ := 5 / 2) (by linarith [hf.deriv_lt_deriv hu]) hε (by norm_num) (fun _ ↦ id) (by
      simpa only [show ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) from fun _ ↦ by norm_cast] using
        exists_abs_iteratedDeriv_four_smoothConvexRarefaction_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_abs_deriv_timeDeriv_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t > 0, ∀ x : ℝ,
      |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ≤
        C * (1 + t) ^ (-(3 / 2 : ℝ)) :=
  exists_one_add_pt_of_scale (P := (0 < ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 2) (γ := 3 / 2) (by linarith [hf.deriv_lt_deriv hu]) hε (by norm_num) (fun _ ↦ le_of_lt)
    (by simpa only [Real.rpow_two] using
      exists_abs_deriv_timeDeriv_smoothConvexRarefaction_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x^2 (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t > 0, ∀ x : ℝ,
      |iteratedDeriv 2
        (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ≤
        C * (1 + t) ^ (-2 : ℝ) :=
  exists_one_add_pt_of_scale (P := (0 < ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 3) (γ := 2) (by linarith [hf.deriv_lt_deriv hu]) hε (by norm_num) (fun _ ↦ le_of_lt) (by
      simpa only [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) from fun _ ↦ by norm_cast] using
        exists_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le hf hu)

/-- Fixed-`ε` `(1 + t)` $L^\infty$ decay bound for `∂_x^3 (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_abs_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_one_add_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t > 0, ∀ x : ℝ,
      |iteratedDeriv 3
        (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ≤
        C * (1 + t) ^ (-(5 / 2 : ℝ)) :=
  exists_one_add_pt_of_scale (P := (0 < ·)) (lam := (deriv f uPlus - deriv f uMinus) / 2)
    (a := 4) (γ := 5 / 2) (by linarith [hf.deriv_lt_deriv hu]) hε (by norm_num) (fun _ ↦ le_of_lt)
    (by simpa only [show ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) from fun _ ↦ by norm_cast] using
      exists_abs_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le hf hu)

/-! ### 4. Uniform-in-time bounds on $[0, \infty)$ -/

private lemma exists_uniform_of_one_add {F : ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∃ C > 0, ∀ t ≥ 0, F t ≤ C * (1 + t) ^ (-γ)) :
    ∃ C > 0, ∀ t ≥ 0, F t ≤ C := by
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨C, hC, fun t ht ↦ (hbd t ht).trans ?_⟩
  have h1 : (1 + t) ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  nlinarith

private lemma exists_uniform_pt_of_one_add {F : ℝ → ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ, F t x ≤ C * (1 + t) ^ (-γ)) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ, F t x ≤ C := by
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨C, hC, fun t ht x ↦ (hbd t ht x).trans ?_⟩
  have h1 : (1 + t) ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  nlinarith

/-- Uniform pointwise bound on `|U^r(t, x)|` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem exists_abs_smoothConvexRarefaction_le_uniform {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ, |smoothConvexRarefaction f uMinus uPlus ε t x| ≤ C := by
  refine ⟨max |uMinus| |uPlus| + 1,
    add_pos_of_nonneg_of_pos ((abs_nonneg uMinus).trans (le_max_left _ _)) zero_lt_one,
    fun t _ x ↦ ?_⟩
  have hmem := smoothConvexRarefaction_mem_Ioo hf hu hε (t := t) x
  have hle : |smoothConvexRarefaction f uMinus uPlus ε t x| ≤ max |uMinus| |uPlus| :=
    abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le uMinus, le_max_left |uMinus| |uPlus|],
      by linarith [hmem.2, le_abs_self uPlus, le_max_right |uMinus| |uPlus|]⟩
  linarith

/-- Uniform pointwise bound on `|∂_x U^r(t, x)|` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem exists_abs_deriv_smoothConvexRarefaction_x_le_uniform {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤ C :=
  exists_uniform_pt_of_one_add zero_le_one
    (exists_abs_deriv_smoothConvexRarefaction_x_one_add_le hf hu hε)

/-- Uniform pointwise bound on `|∂_x^2 U^r(t, x)|` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le_uniform {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ,
      |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤ C :=
  exists_uniform_pt_of_one_add (by norm_num)
    (exists_abs_iteratedDeriv_two_smoothConvexRarefaction_one_add_le hf hu hε)

/-- Uniform-in-time bound on `∫ x, |∂_x U^r(t, x)| ^ (2 : ℝ)` for `t ≥ 0`. -/
theorem exists_integral_sq_deriv_smoothConvexRarefaction_x_le_uniform {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (2 : ℝ) ≤
      C :=
  exists_uniform_of_one_add (by norm_num)
    (exists_integral_rpow_deriv_smoothConvexRarefaction_x_one_add_le hf hu hε (r := 2)
      (by norm_num))

/-- Uniform-in-time bound on `∫ x, |∂_x U^r(t, x)| ^ (4 : ℝ)` for `t ≥ 0`. -/
theorem exists_integral_four_deriv_smoothConvexRarefaction_x_le_uniform {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ≥ 0, ∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (4 : ℝ) ≤
      C :=
  exists_uniform_of_one_add (by norm_num)
    (exists_integral_rpow_deriv_smoothConvexRarefaction_x_one_add_le hf hu hε (r := 4)
      (by norm_num))

/-! ### 5. Global time-integrability on `Set.Ici 0` -/

private lemma integrableOn_Ici_one_add_rpow {γ : ℝ} (hγ : 1 < γ) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-γ)) (Ici (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-γ)) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h1i : Integrable ((Ioi (1 : ℝ)).indicator (fun u : ℝ ↦ u ^ (-γ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have h2i : Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ (1 + s) ^ (-γ)) t)
      volume := by
    refine (h1i.comp_add_right 1).congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht1 : t + 1 ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi] at ht ⊢; linarith
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht1, add_comm]
    · have ht1 : t + 1 ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi] at ht ⊢; linarith
      simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht1]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    ((integrable_indicator_iff measurableSet_Ioi).mp h2i)

private lemma integrableOn_Ici_of_nonneg_le_one_add {g : ℝ → ℝ} {C γ : ℝ} (hγ : 1 < γ)
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hnn : ∀ t > 0, 0 ≤ g t) (hle : ∀ t > 0, g t ≤ C * (1 + t) ^ (-γ)) :
    IntegrableOn g (Ici (0 : ℝ)) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (1 + t) ^ (-γ)) (Ioi (0 : ℝ)) volume :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp (integrableOn_Ici_one_add_rpow hγ)).const_mul C
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ht)]
  exact hle t ht

private lemma continuousOn_burgers_derivs_joint {wMinus wPlus ε : ℝ} (hε : 0 < ε)
    (hw : wMinus < wPlus) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      smoothBurgersRarefaction 1 ε wMinus wPlus p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (smoothBurgersRarefaction 1 ε wMinus wPlus p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 2 (smoothBurgersRarefaction 1 ε wMinus wPlus p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 3 (smoothBurgersRarefaction 1 ε wMinus wPlus p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 4 (smoothBurgersRarefaction 1 ε wMinus wPlus p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    Set.prod_mono Ioi_subset_Ici_self Subset.rfl
  have hchar : ContinuousOn (fun p : ℝ × ℝ ↦
      smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
    (contDiffOn_smoothBurgersCharMap_joint (q := 1) (by norm_num) hε hw).continuousOn.mono hsub
  have hw0 : ContinuousOn (fun p : ℝ × ℝ ↦
      smoothBurgersRarefaction 1 ε wMinus wPlus p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
    (contDiffOn_smoothBurgersRarefaction_joint (q := 1) (by norm_num) hε hw).continuousOn.mono hsub
  have hg_cont : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv k (cauchyProfileWeight 1)
        (ε * smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2)) (Ioi (0 : ℝ) ×ˢ univ) := fun k ↦
    ((contDiff_cauchyProfileWeight 1).continuous_iteratedDeriv k (by simp)).comp_continuousOn
      (continuousOn_const.mul hchar)
  let g0 : ℝ × ℝ → ℝ :=
    fun p ↦ cauchyProfileWeight 1 (ε * smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2)
  let g1 : ℝ × ℝ → ℝ :=
    fun p ↦ deriv (cauchyProfileWeight 1) (ε * smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2)
  let g2 : ℝ × ℝ → ℝ := fun p ↦
    iteratedDeriv 2 (cauchyProfileWeight 1) (ε * smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2)
  let g3 : ℝ × ℝ → ℝ := fun p ↦
    iteratedDeriv 3 (cauchyProfileWeight 1) (ε * smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2)
  have hg0 : ContinuousOn g0 (Ioi (0 : ℝ) ×ˢ univ) := by
    simpa only [g0, iteratedDeriv_zero] using hg_cont 0
  have hg1 : ContinuousOn g1 (Ioi (0 : ℝ) ×ˢ univ) := by
    simpa only [g1, iteratedDeriv_one] using hg_cont 1
  have hg2 : ContinuousOn g2 (Ioi (0 : ℝ) ×ˢ univ) := hg_cont 2
  have hg3 : ContinuousOn g3 (Ioi (0 : ℝ) ×ˢ univ) := hg_cont 3
  let C : ℝ := ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst 1
  let D : ℝ × ℝ → ℝ := fun p ↦ 1 + C * p.1 * g0 p
  have hD : ContinuousOn D (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_fst).mul hg0)
  have hDne : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), D p ≠ 0 := fun p hp ↦ by
    have hK := cauchyProfileNormConst_pos (q := 1) (by norm_num)
    have hgw := cauchyProfileWeight_pos (1 : ℝ) (ε * smoothBurgersCharMap 1 ε wMinus wPlus p.1 p.2)
    have ht : 0 < p.1 := hp.1
    have hw2 : 0 < (wPlus - wMinus) / 2 := by linarith
    have hCpos : 0 < C := by dsimp [C]; positivity
    exact (by dsimp [D, g0]; positivity : 0 < D p).ne'
  have hDpow : ∀ n : ℕ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), D p ^ n ≠ 0 :=
    fun n p hp ↦ pow_ne_zero n (hDne p hp)
  have hCt : ContinuousOn (fun p : ℝ × ℝ ↦ C * p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.mul continuousOn_fst
  refine ⟨hw0, ?_, ?_, ?_, ?_⟩
  · refine ((continuousOn_const.mul hg0).div hD hDne :
        ContinuousOn (fun p ↦ C * g0 p / D p) _).congr fun p hp ↦ by
      simpa [C, D, g0] using deriv_smoothBurgersRarefaction_eq_weight (q := 1) (by norm_num) hε hw
        hp.1.le p.2
  · refine ((continuousOn_const.mul hg1).div (hD.pow 3) (hDpow 3) :
        ContinuousOn (fun p ↦ C * ε * g1 p / D p ^ 3) _).congr fun p hp ↦ by
      rw [iteratedDeriv_two_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw hp.1.le p.2]
      dsimp [C, D, g0, g1]; ring
  · refine (continuousOn_const.mul ((hg2.div (hD.pow 4) (hDpow 4)).sub
        (((continuousOn_const.mul hCt).mul (hg1.pow 2)).div (hD.pow 5) (hDpow 5))) :
        ContinuousOn (fun p ↦ C * ε ^ 2 * (g2 p / D p ^ 4 - 3 * (C * p.1) * g1 p ^ 2 / D p ^ 5))
          _).congr fun p hp ↦ by
      rw [iteratedDeriv_three_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw hp.1.le p.2]
      dsimp [C, D, g0, g1, g2]; ring
  · refine (continuousOn_const.mul (((hg3.div (hD.pow 5) (hDpow 5)).sub
        ((((continuousOn_const.mul hCt).mul hg1).mul hg2).div (hD.pow 6) (hDpow 6))).add
        (((continuousOn_const.mul (hCt.pow 2)).mul (hg1.pow 3)).div (hD.pow 7) (hDpow 7))) :
        ContinuousOn (fun p ↦ C * ε ^ 3 * (g3 p / D p ^ 5 -
          10 * (C * p.1) * g1 p * g2 p / D p ^ 6 +
          15 * (C * p.1) ^ 2 * g1 p ^ 3 / D p ^ 7)) _).congr fun p hp ↦ by
      rw [iteratedDeriv_four_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw hp.1.le p.2]
      dsimp [C, D, g0, g1, g2, g3]; ring

private lemma continuousOn_convex_derivs_joint {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (smoothConvexRarefaction f uMinus uPlus ε p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hw := hf.deriv_lt_deriv hu
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := continuousOn_burgers_derivs_joint hε hw
  have hΨ1 := (continuous_convexFluxSpeedInvDeriv1 hf hu.le).comp_continuousOn hc0
  have hΨ2 := (continuous_convexFluxSpeedInvDeriv2 hf hu.le).comp_continuousOn hc0
  have hΨ3 := (continuous_convexFluxSpeedInvDeriv3 hf hu.le).comp_continuousOn hc0
  have hΨ4 := (continuous_convexFluxSpeedInvDeriv4 hf hu.le).comp_continuousOn hc0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hΨ1.mul hc1).congr fun p hp ↦ deriv_smoothConvexRarefaction_x hf hu hε hp.1.le p.2
  · exact ((hΨ2.mul (hc1.pow 2)).add (hΨ1.mul hc2)).congr fun p hp ↦
      iteratedDeriv_two_smoothConvexRarefaction hf hu hε hp.1.le p.2
  · exact (((hΨ3.mul (hc1.pow 3)).add (((continuousOn_const.mul hΨ2).mul hc1).mul hc2)).add
      (hΨ1.mul hc3)).congr fun p hp ↦
        iteratedDeriv_three_smoothConvexRarefaction hf hu hε hp.1.le p.2
  · exact (((((hΨ4.mul (hc1.pow 4)).add
        (((continuousOn_const.mul hΨ3).mul (hc1.pow 2)).mul hc2)).add
      ((continuousOn_const.mul hΨ2).mul (hc2.pow 2))).add
      (((continuousOn_const.mul hΨ2).mul hc1).mul hc3)).add
      (hΨ1.mul hc4)).congr fun p hp ↦
        iteratedDeriv_four_smoothConvexRarefaction hf hu hε hp.1.le p.2

private lemma continuousOn_convex_timeDerivs_joint {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 2
        (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 3
        (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    Set.prod_mono Ioi_subset_Ici_self Subset.rfl
  have hU0 : ContinuousOn (fun p : ℝ × ℝ ↦ smoothConvexRarefaction f uMinus uPlus ε p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (contDiffOn_smoothConvexRarefaction_joint hf hu hε).continuousOn.mono hsub
  obtain ⟨hu1, hu2, hu3, hu4⟩ := continuousOn_convex_derivs_joint hf hu hε
  have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦
      deriv f (smoothConvexRarefaction f uMinus uPlus ε p.1 p.2)) (Ioi (0 : ℝ) ×ˢ univ) :=
    ((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv (by norm_num)).comp_continuousOn hU0
  have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (hf.contDiff.continuous_iteratedDeriv 2 (by norm_num)).comp_continuousOn hU0
  have hf3 : ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (hf.contDiff.continuous_iteratedDeriv 3 (by norm_num)).comp_continuousOn hU0
  have hf4 : ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv 4 f (smoothConvexRarefaction f uMinus uPlus ε p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (hf.contDiff.continuous_iteratedDeriv 4 (by norm_num)).comp_continuousOn hU0
  refine ⟨?_, ?_, ?_⟩
  · exact ((hf2.neg.mul (hu1.pow 2)).sub (hf1.mul hu2)).congr fun p hp ↦
      deriv_timeDeriv_smoothConvexRarefaction hf hu hε hp.1 p.2
  · exact (((hf3.neg.mul (hu1.pow 3)).sub
      (((continuousOn_const.mul hf2).mul hu1).mul hu2)).sub (hf1.mul hu3)).congr fun p hp ↦
        iteratedDeriv_two_timeDeriv_smoothConvexRarefaction hf hu hε hp.1 p.2
  · exact (((((hf4.neg.mul (hu1.pow 4)).sub
        (((continuousOn_const.mul hf3).mul (hu1.pow 2)).mul hu2)).sub
      ((continuousOn_const.mul hf2).mul (hu2.pow 2))).sub
      (((continuousOn_const.mul hf2).mul hu1).mul hu3)).sub (hf1.mul hu4)).congr fun p hp ↦
        iteratedDeriv_three_timeDeriv_smoothConvexRarefaction hf hu hε hp.1 p.2

private lemma aestronglyMeasurable_integral_rpow_of_continuousOn {G : ℝ → ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r)
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ)) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, |G t x| ^ r) (volume.restrict (Ioi (0 : ℝ))) := by
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hHcont : ContinuousOn (fun p : ℝ × ℝ ↦ |G p.1 p.2| ^ r) (Ioi (0 : ℝ) ×ˢ univ) :=
    hG.abs.rpow_const fun _ _ ↦ Or.inr hr
  have hHae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |G p.1 p.2| ^ r)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    exact hHcont.aestronglyMeasurable hs
  exact hHae.integral_prod_right'

private lemma integrableOn_Ici_rpow_integral_rpow_of_bound {G : ℝ → ℝ → ℝ} {r s γ : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hγ : 1 < γ * s)
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hex : ∃ C > 0, ∀ t > 0, ∫ x : ℝ, |G t x| ^ r ≤ C * (1 + t) ^ (-γ)) :
    IntegrableOn (fun t : ℝ ↦ (∫ x : ℝ, |G t x| ^ r) ^ s) (Ici (0 : ℝ)) volume := by
  obtain ⟨C, hC, hbd⟩ := hex
  have hm := (aestronglyMeasurable_integral_rpow_of_continuousOn hr hG).aemeasurable.pow_const s
  refine integrableOn_Ici_of_nonneg_le_one_add (C := C ^ s) (γ := γ * s) hγ
    hm.aestronglyMeasurable (fun t _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) s)
    fun t ht ↦ ?_
  calc (∫ x : ℝ, |G t x| ^ r) ^ s ≤ (C * (1 + t) ^ (-γ)) ^ s :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hbd t ht) hs
    _ = C ^ s * (1 + t) ^ (-(γ * s)) := by
        rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2; ring

private lemma integrableOn_Ici_rpow_integral_abs_of_bound {G : ℝ → ℝ → ℝ} {s γ : ℝ}
    (hs : 0 ≤ s) (hγ : 1 < γ * s)
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hex : ∃ C > 0, ∀ t > 0, ∫ x : ℝ, |G t x| ^ (1 : ℝ) ≤ C * (1 + t) ^ (-γ)) :
    IntegrableOn (fun t : ℝ ↦ (∫ x : ℝ, |G t x|) ^ s) (Ici (0 : ℝ)) volume := by
  simpa only [Real.rpow_one] using
    integrableOn_Ici_rpow_integral_rpow_of_bound zero_le_one hs hγ hG hex

private lemma integrableOn_Ici_integral_sq_of_bound {G : ℝ → ℝ → ℝ} {γ : ℝ} (hγ : 1 < γ)
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hex : ∃ C > 0, ∀ t > 0, ∫ x : ℝ, |G t x| ^ (2 : ℝ) ≤ C * (1 + t) ^ (-γ)) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, |G t x| ^ (2 : ℝ)) (Ici (0 : ℝ)) volume := by
  simpa only [Real.rpow_one] using
    integrableOn_Ici_rpow_integral_rpow_of_bound (s := 1) (by norm_num) zero_le_one
      (by linarith) hG hex

private lemma exists_gt_of_ge {F : ℝ → ℝ} {γ γ' : ℝ} (hγ : γ = γ')
    (h : ∃ C > 0, ∀ t ≥ 0, F t ≤ C * (1 + t) ^ (-γ)) :
    ∃ C > 0, ∀ t > 0, F t ≤ C * (1 + t) ^ (-γ') :=
  let ⟨C, hC, hbd⟩ := h; ⟨C, hC, fun t ht ↦ hγ ▸ hbd t ht.le⟩

private lemma exists_gt_eq {F : ℝ → ℝ} {γ γ' : ℝ} (hγ : γ = γ')
    (h : ∃ C > 0, ∀ t > 0, F t ≤ C * (1 + t) ^ (-γ)) :
    ∃ C > 0, ∀ t > 0, F t ≤ C * (1 + t) ^ (-γ') :=
  hγ ▸ h

/-- Global time-integrability of `(∫ x, |∂_x U^r(t, x)| ^ (2 : ℝ)) ^ s` on `[0, ∞)` for any
`s > 1` (in particular `s = 4 / 3`, i.e. `‖∂_x U^r(t)‖_{L^2}^{8/3}`). -/
theorem integrableOn_Ici_rpow_integral_sq_deriv_smoothConvexRarefaction_x {f : ℝ → ℝ}
    {uMinus uPlus ε s : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hs : 1 < s) :
    IntegrableOn
      (fun t : ℝ ↦ (∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (2 : ℝ)) ^ s)
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_rpow_integral_rpow_of_bound (r := 2) (s := s) (γ := 1) (by norm_num)
    (by linarith) (by linarith) (continuousOn_convex_derivs_joint hf hu hε).1
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_deriv_smoothConvexRarefaction_x_one_add_le hf hu hε (r := 2)
        (by norm_num)))

/-- Global time-integrability of `‖∂_x U^r(t)‖_{L^2}^{8/3}` on `[0, ∞)`. -/
theorem integrableOn_Ici_four_thirds_integral_sq_deriv_smoothConvexRarefaction_x {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (2 : ℝ)) ^ (4 / 3 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_rpow_integral_sq_deriv_smoothConvexRarefaction_x hf hu hε (by norm_num)

/-- Global time-integrability of `(∫ x, |∂_x^2 U^r(t, x)|) ^ s` on `[0, ∞)` for any `s > 1`
(in particular `s = 4 / 3`). -/
theorem integrableOn_Ici_rpow_integral_abs_iteratedDeriv_two_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε s : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hs : 1 < s) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x|) ^ s)
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_rpow_integral_abs_of_bound (γ := 1) (by linarith) (by linarith)
    (continuousOn_convex_derivs_joint hf hu hε).2.1
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 1) le_rfl))

/-- Global time-integrability of `(∫ x, |∂_x^3 U^r(t, x)|) ^ s` on `[0, ∞)` for any `s > 2 / 3`
(in particular `s = 1` and `s = 4 / 3`). -/
theorem integrableOn_Ici_rpow_integral_abs_iteratedDeriv_three_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε s : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hs : 2 / 3 < s) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x|) ^ s)
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_rpow_integral_abs_of_bound (γ := 3 / 2) (by linarith) (by linarith)
    (continuousOn_convex_derivs_joint hf hu hε).2.2.1
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 1) le_rfl))

/-- Global time-integrability of `(∫ x, |∂_x^4 U^r(t, x)|) ^ s` on `[0, ∞)` for any `s > 1 / 2`
(in particular `s = 1` and `s = 4 / 3`). -/
theorem integrableOn_Ici_rpow_integral_abs_iteratedDeriv_four_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε s : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (hs : 1 / 2 < s) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x|) ^ s)
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_rpow_integral_abs_of_bound (γ := 2) (by linarith) (by linarith)
    (continuousOn_convex_derivs_joint hf hu hε).2.2.2
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 1) le_rfl))

/-- Global time-integrability of `(∫ x, |∂_x^2 (∂_t U^r)(t, x)|) ^ s` on `[0, ∞)` for any
`s > 2 / 3` (in particular `s = 1` and `s = 4 / 3`). -/
theorem integrableOn_Ici_rpow_integral_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction
    {f : ℝ → ℝ} {uMinus uPlus ε s : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus)
    (hu : uMinus < uPlus) (hε : 0 < ε) (hs : 2 / 3 < s) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ x : ℝ, |iteratedDeriv 2
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x|) ^ s)
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_rpow_integral_abs_of_bound (γ := 3 / 2) (by linarith) (by linarith)
    (continuousOn_convex_timeDerivs_joint hf hu hε).2.1
    (exists_gt_eq (by norm_num)
      (exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 1) le_rfl))

/-- Global time-integrability of `∫ x, |∂_x^2 U^r(t, x)| ^ (2 : ℝ)` on `[0, ∞)`. -/
theorem integrableOn_Ici_integral_sq_iteratedDeriv_two_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦
      ∫ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (2 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_integral_sq_of_bound (γ := 5 / 2) (by norm_num)
    (continuousOn_convex_derivs_joint hf hu hε).2.1
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 2) (by norm_num)))

/-- Global time-integrability of `∫ x, |∂_x^3 U^r(t, x)| ^ (2 : ℝ)` on `[0, ∞)`. -/
theorem integrableOn_Ici_integral_sq_iteratedDeriv_three_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦
      ∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (2 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_integral_sq_of_bound (γ := 7 / 2) (by norm_num)
    (continuousOn_convex_derivs_joint hf hu hε).2.2.1
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 2) (by norm_num)))

/-- Global time-integrability of `∫ x, |∂_x^4 U^r(t, x)| ^ (2 : ℝ)` on `[0, ∞)`. -/
theorem integrableOn_Ici_integral_sq_iteratedDeriv_four_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦
      ∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ (2 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_integral_sq_of_bound (γ := 9 / 2) (by norm_num)
    (continuousOn_convex_derivs_joint hf hu hε).2.2.2
    (exists_gt_of_ge (by norm_num)
      (exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 2) (by norm_num)))

/-- Global time-integrability of `∫ x, |∂_x (∂_t U^r)(t, x)| ^ (2 : ℝ)` on `[0, ∞)`. -/
theorem integrableOn_Ici_integral_sq_deriv_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ,
      |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ (2 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_integral_sq_of_bound (γ := 5 / 2) (by norm_num)
    (continuousOn_convex_timeDerivs_joint hf hu hε).1
    (exists_gt_eq (by norm_num)
      (exists_integral_rpow_deriv_timeDeriv_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 2) (by norm_num)))

/-- Global time-integrability of `∫ x, |∂_x^2 (∂_t U^r)(t, x)| ^ (2 : ℝ)` on `[0, ∞)`. -/
theorem integrableOn_Ici_integral_sq_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction
    {f : ℝ → ℝ} {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus)
    (hu : uMinus < uPlus) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, |iteratedDeriv 2
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ (2 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_integral_sq_of_bound (γ := 7 / 2) (by norm_num)
    (continuousOn_convex_timeDerivs_joint hf hu hε).2.1
    (exists_gt_eq (by norm_num)
      (exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_one_add_le hf hu hε
        (r := 2) (by norm_num)))

/-- Global time-integrability of `∫ x, |∂_x^3 (∂_t U^r)(t, x)| ^ (2 : ℝ)` on `[0, ∞)`. -/
theorem integrableOn_Ici_integral_sq_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction
    {f : ℝ → ℝ} {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus)
    (hu : uMinus < uPlus) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, |iteratedDeriv 3
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ (2 : ℝ))
      (Ici (0 : ℝ)) volume :=
  integrableOn_Ici_integral_sq_of_bound (γ := 9 / 2) (by norm_num)
    (continuousOn_convex_timeDerivs_joint hf hu hε).2.2
    (exists_gt_eq (by norm_num)
      (exists_integral_rpow_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_one_add_le
        hf hu hε (r := 2) (by norm_num)))

/-! ### 6. Uniform $W^{2,\infty}(\mathbb{R})$ convergence to the centered rarefaction wave -/

private lemma abs_sub_le_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  have h := abs_sub_le a 0 b
  rw [sub_zero, zero_sub, abs_neg] at h; linarith

/-- `BddAbove` witness for `x ↦ |U^r(t, x) - u^r(x/t)|` at every `t > 0`. -/
theorem bddAbove_range_abs_smoothConvexRarefaction_sub_centered {f : ℝ → ℝ}
    {uMinus uPlus ε t : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    BddAbove (range fun x : ℝ ↦
      |smoothConvexRarefaction f uMinus uPlus ε t x -
        centeredConvexRarefaction f uMinus uPlus t x|) := by
  refine ⟨uPlus - uMinus, forall_mem_range.mpr fun x ↦ ?_⟩
  have h1 := smoothConvexRarefaction_mem_Ioo hf hu hε (t := t) x
  have h2 : centeredConvexRarefaction f uMinus uPlus t x ∈ Icc uMinus uPlus := by
    rw [centeredConvexRarefaction_def]; exact convexFluxSpeedInv_mem_Icc f hu.le _
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Uniform $L^\infty(\mathbb{R})$ convergence `sup_x |U^r(t, x) - u^r(x/t)| → 0` as
`t → +∞`. -/
theorem tendsto_iSup_abs_smoothConvexRarefaction_sub_centered {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦
      ⨆ x : ℝ, |smoothConvexRarefaction f uMinus uPlus ε t x -
        centeredConvexRarefaction f uMinus uPlus t x|) atTop (𝓝 0) := by
  have hw := hf.deriv_lt_deriv hu
  obtain ⟨c₀, hc₀, hlow⟩ := hf.exists_pos_le_iteratedDeriv_two hu.le
  have hbw := tendsto_iSup_abs_smoothBurgersRarefaction_sub_centered (q := 1) (by norm_num) hε hw
  have hbdd_w : ∀ t > 0, BddAbove (range fun x : ℝ ↦
      |smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x -
        centeredBurgersRarefaction (deriv f uMinus) (deriv f uPlus) t x|) := fun t ht ↦ by
    refine ⟨deriv f uPlus - deriv f uMinus, forall_mem_range.mpr fun x ↦ ?_⟩
    have h1 := smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw x
    have h2 : centeredBurgersRarefaction (deriv f uMinus) (deriv f uPlus) t x ∈
        Icc (deriv f uMinus) (deriv f uPlus) := by
      rw [centeredBurgersRarefaction_def]
      split_ifs with hx1 hx2
      · exact ⟨le_rfl, hw.le⟩
      · exact ⟨(le_div_iff₀ ht).mpr (by linarith), (div_le_iff₀ ht).mpr hx2⟩
      · exact ⟨hw.le, le_rfl⟩
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hbw.const_mul c₀⁻¹)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    exact le_ciSup_of_le (bddAbove_range_abs_smoothConvexRarefaction_sub_centered hf hu hε) 0
      (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine ciSup_le fun x ↦ ?_
    rw [smoothConvexRarefaction_def, centeredConvexRarefaction_def]
    exact (abs_convexFluxSpeedInv_sub_le hf hu.le hc₀ hlow _ _).trans
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd_w t ht) x) (inv_nonneg.mpr hc₀.le))

private lemma abs_centeredBurgersRarefactionDerivX_le {wMinus wPlus t : ℝ} (ht : 0 < t) (x : ℝ) :
    |centeredBurgersRarefactionDerivX wMinus wPlus t x| ≤ 1 / t := by
  rw [centeredBurgersRarefactionDerivX_def]
  split_ifs <;> [rw [abs_of_pos (by positivity)]; simp [ht.le]]

private lemma exists_abs_deriv_smoothConvexRarefaction_sub_centered_le {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    ∃ M > 0, ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x -
        centeredConvexRarefactionDerivX f uMinus uPlus t x| ≤ 2 * M / t := by
  have hw := hf.deriv_lt_deriv hu
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  refine ⟨M, hM, fun {t} ht x ↦ ?_⟩
  rw [deriv_smoothConvexRarefaction_x hf hu hε ht.le x, centeredConvexRarefactionDerivX_eq_mul]
  have h1 : |deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x| ≤
      1 / t := by
    rw [abs_of_pos (deriv_smoothBurgersRarefaction_x_pos (q := 1) (by norm_num) hε hw ht.le x)]
    exact deriv_smoothBurgersRarefaction_x_le_inv_t (q := 1) (by norm_num) hε hw ht x
  have h2 := abs_centeredBurgersRarefactionDerivX_le (wMinus := deriv f uMinus)
    (wPlus := deriv f uPlus) ht x
  refine (abs_sub_le_of_le (A := M * (1 / t)) (B := M * (1 / t)) ?_ ?_).trans_eq (by ring)
  · rw [abs_mul]; exact mul_le_mul (hΨ _).1 h1 (abs_nonneg _) hM.le
  · rw [abs_mul]; exact mul_le_mul (hΨ _).1 h2 (abs_nonneg _) hM.le

/-- `BddAbove` witness for `x ↦ |∂_x U^r(t, x) - ∂_x u^r(t, x)|` at every `t > 0`. -/
theorem bddAbove_range_abs_deriv_smoothConvexRarefaction_sub_centered {f : ℝ → ℝ}
    {uMinus uPlus ε t : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) :
    BddAbove (range fun x : ℝ ↦
      |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x -
        centeredConvexRarefactionDerivX f uMinus uPlus t x|) :=
  let ⟨M, _, hpt⟩ := exists_abs_deriv_smoothConvexRarefaction_sub_centered_le hf hu hε
  ⟨2 * M / t, forall_mem_range.mpr (hpt ht)⟩

/-- Uniform $L^\infty(\mathbb{R})$ convergence `sup_x |∂_x U^r(t, x) - ∂_x u^r(t, x)| → 0` as
`t → +∞`. -/
theorem tendsto_iSup_abs_deriv_smoothConvexRarefaction_sub_centered {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦
      ⨆ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x -
        centeredConvexRarefactionDerivX f uMinus uPlus t x|) atTop (𝓝 0) := by
  obtain ⟨M, _, hpt⟩ := exists_abs_deriv_smoothConvexRarefaction_sub_centered_le hf hu hε
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ ↦ 2 * M / t) atTop (𝓝 0))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_ciSup_of_le
      (bddAbove_range_abs_deriv_smoothConvexRarefaction_sub_centered hf hu hε ht) 0 (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ciSup_le (hpt ht)

/-- Pointwise bound on `|∂_x^2 u^r(t, x)| ≤ M / t ^ 2` for `t > 0`. -/
theorem exists_abs_centeredConvexRarefactionDerivX2_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ M > 0, ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      |centeredConvexRarefactionDerivX2 f uMinus uPlus t x| ≤ M / t ^ 2 := by
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  refine ⟨M, hM, fun {t} ht x ↦ ?_⟩
  rw [centeredConvexRarefactionDerivX2_eq_mul, abs_mul, abs_pow]
  have hsq : |centeredBurgersRarefactionDerivX (deriv f uMinus) (deriv f uPlus) t x| ^ 2 ≤
      1 / t ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_centeredBurgersRarefactionDerivX_le ht x) 2).trans_eq
      (by ring)
  exact (mul_le_mul (hΨ _).2.1 hsq (sq_nonneg _) hM.le).trans_eq (by ring)

/-- `BddAbove` witness for `x ↦ |∂_x^2 U^r(t, x) - ∂_x^2 u^r(t, x)|` at every `t > 0`. -/
theorem bddAbove_range_abs_iteratedDeriv_two_smoothConvexRarefaction_sub_centered {f : ℝ → ℝ}
    {uMinus uPlus ε t : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) :
    BddAbove (range fun x : ℝ ↦
      |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x -
        centeredConvexRarefactionDerivX2 f uMinus uPlus t x|) := by
  obtain ⟨C, _, hU⟩ := exists_abs_iteratedDeriv_two_smoothConvexRarefaction_one_add_le hf hu hε
  obtain ⟨M, _, hu2⟩ := exists_abs_centeredConvexRarefactionDerivX2_le hf hu
  exact ⟨C * (1 + t) ^ (-(3 / 2 : ℝ)) + M / t ^ 2,
    forall_mem_range.mpr fun x ↦ abs_sub_le_of_le (hU t ht.le x) (hu2 ht x)⟩

/-- Uniform $L^\infty(\mathbb{R})$ convergence `sup_x |∂_x^2 U^r(t, x) - ∂_x^2 u^r(t, x)| → 0` as
`t → +∞`. -/
theorem tendsto_iSup_abs_iteratedDeriv_two_smoothConvexRarefaction_sub_centered {f : ℝ → ℝ}
    {uMinus uPlus ε : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦
      ⨆ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x -
        centeredConvexRarefactionDerivX2 f uMinus uPlus t x|) atTop (𝓝 0) := by
  obtain ⟨C, _, hU⟩ := exists_abs_iteratedDeriv_two_smoothConvexRarefaction_one_add_le hf hu hε
  obtain ⟨M, _, hu2⟩ := exists_abs_centeredConvexRarefactionDerivX2_le hf hu
  have h1 : Tendsto (fun t : ℝ ↦ C * (1 + t) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul C
  have h2 : Tendsto (fun t : ℝ ↦ M / t ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using h1.add h2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_ciSup_of_le
      (bddAbove_range_abs_iteratedDeriv_two_smoothConvexRarefaction_sub_centered hf hu hε ht) 0
      (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ciSup_le fun x ↦ abs_sub_le_of_le (hU t ht.le x) (hu2 ht x)

end
end PaperLib.PDE
