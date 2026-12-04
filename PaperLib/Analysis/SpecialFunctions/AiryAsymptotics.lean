module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection

/-!
# Airy Function Macdonald Connection, Exponential Decay, and Negative Zeros

Asymptotic, monotonicity, oscillation, and spectral zero theory for `Real.airyAi` from
`PaperLib.Analysis.SpecialFunctions.Airy`, building on `Real.besselK` from
`PaperLib.Analysis.SpecialFunctions.ModifiedBessel`.

## Main declarations

- `Real.airyAi_eq_besselK`, `Real.airyAi_pos_of_nonneg`, `Real.deriv_airyAi_eq_besselK`,
  `Real.deriv_airyAi_neg_of_nonneg`, `Real.strictAntiOn_airyAi_Ici`, `Real.convexOn_airyAi_Ici`:
  Macdonald `K_{1/3}`/`K_{2/3}` formulas on `(0, ∞)` and positivity/antitonicity/convexity on
  `[0, ∞)`.
- `Real.exists_abs_airyAi_le_exp_stretched`, `Real.exists_abs_airyAi_le_exp_neg`,
  `Real.exists_abs_deriv_airyAi_le_exp_neg`, `Real.tendsto_airyAi_atTop`,
  `Real.tendsto_deriv_airyAi_atTop`: stretched and arbitrary-rate exponential decay on `[0, ∞)`.
- `Real.airyAi_ne_zero_or_deriv_ne_zero`, `Real.exists_airyAi_eq_zero_Icc`,
  `Real.airyAiNegZero`, `Real.derivAiryAiNegZero`, `Real.derivAiryAiNegZero_lt_airyAiNegZero`,
  `Real.airyAiNegZero_lt_derivAiryAiNegZero_succ`, `Real.finite_airyAi_neg_zeros_inter_Icc`,
  `Real.finite_deriv_airyAi_neg_zeros_inter_Icc`: Sturm oscillation, negated zero enumerations,
  strict interlacing, and local finiteness.
- `Real.airySpectralZero`, `Real.strictMono_airySpectralZero`,
  `Real.tendsto_airySpectralZero_atTop`, `Real.deriv_airyAi_neg_airySpectralZero_of_odd`,
  `Real.airyAi_neg_airySpectralZero_of_even`, `Real.airySpectralZero_dichotomy`,
  `Real.airyAi_or_deriv_eq_zero_iff`: combined spectral zero sequence and sign-change witnesses.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real ContDiff

namespace Real

/-! ### Macdonald `K_{1/3}` and `K_{2/3}` connection on `(0, ∞)` -/

private lemma differentiable_deriv_airyAi : Differentiable ℝ (deriv airyAi) := by
  simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private lemma continuous_deriv_airyAi : Continuous (deriv airyAi) :=
  differentiable_deriv_airyAi.continuous

/-- **Macdonald `K_{1/3}` representation of `Real.airyAi` on `(0, ∞)`** (DLMF 9.6.1):
`Ai(x) = (1 / π) * √(x / 3) * K_{1/3}(2/3 x^(3/2))` for `0 < x`. -/
theorem airyAi_eq_besselK {x : ℝ} (hx : 0 < x) :
    airyAi x = (1 / Real.pi) * Real.sqrt (x / 3) * besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
  set z : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hK := two_mul_sin_pi_mul_besselK (1 / 3) (by positivity : 0 < z)
  rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, sin_pi_div_three,
    show -(1 / 3 : ℝ) = -1 / 3 by ring] at hK
  have hsub : besselI (-1 / 3) z - besselI (1 / 3) z =
      Real.sqrt 3 / Real.pi * besselK (1 / 3) z := by
    field_simp [Real.pi_ne_zero]; linarith
  rw [airyAi_eq_besselI hx, hsub, Real.sqrt_div hx.le]
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hmul : Real.sqrt x / 3 * (Real.sqrt 3 / Real.pi) =
      1 / Real.pi * (Real.sqrt x / Real.sqrt 3) := by
    field_simp [hsq3, Real.pi_ne_zero]; rw [Real.sq_sqrt (by norm_num)]
  linear_combination besselK (1 / 3) z * hmul

/-- Strict positivity of `Real.airyAi` on `[0, ∞)`: `0 < Ai(x)` for every `0 ≤ x`. -/
theorem airyAi_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < airyAi x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [airyAi_zero]; exact div_pos (by positivity) (Gamma_pos_of_pos (by norm_num))
  · rw [airyAi_eq_besselK hx]
    have hK := besselK_pos (1 / 3) (by positivity : 0 < 2 / 3 * x ^ (3 / 2 : ℝ))
    positivity

/-- **Macdonald `K_{2/3}` representation of `deriv Real.airyAi` on `(0, ∞)`** (DLMF 9.6.1):
`Ai'(x) = -(x / (π * √3)) * K_{2/3}(2/3 x^(3/2))` for `0 < x`. -/
theorem deriv_airyAi_eq_besselK {x : ℝ} (hx : 0 < x) :
    deriv airyAi x =
      -(x / (Real.pi * Real.sqrt 3)) * besselK (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
  set z : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hz : 0 < z := by positivity
  have hxsq : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one]
  have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    refine ((hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.sqrt_eq_rpow t)).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hx.le, ← Real.sqrt_eq_rpow]; ring
  have hz_deriv : HasDerivAt (fun t : ℝ ↦ 2 / 3 * t ^ (3 / 2 : ℝ)) (Real.sqrt x) x := by
    refine ((hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
      (Or.inl hx.ne')).const_mul (2 / 3)).congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; ring
  have hK_deriv : HasDerivAt (besselK (1 / 3))
      (-((1 / 3 : ℝ) / z * besselK (1 / 3) z) - besselK (2 / 3) z) z := by
    refine (hasDerivAt_besselK (1 / 3) hz).congr_deriv ?_
    have hrec := besselK_add_one_sub_besselK_sub_one (1 / 3) hz
    rw [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num, besselK_neg_left] at hrec ⊢
    linear_combination -hrec / 2
  have hprod := (hsqrt_deriv.mul (hK_deriv.comp x hz_deriv)).const_mul (1 / (Real.pi * Real.sqrt 3))
  have hev : airyAi =ᶠ[𝓝 x]
      fun t : ℝ ↦ 1 / (Real.pi * Real.sqrt 3) * (Real.sqrt t *
        besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ))) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [airyAi_eq_besselK ht, Real.sqrt_div ht.le]; ring
  rw [(hprod.congr_of_eventuallyEq hev).deriv]; dsimp only [Function.comp_apply]
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hcancel : 1 / (2 * Real.sqrt x) * besselK (1 / 3) z +
      Real.sqrt x * ((-((1 / 3 : ℝ) / z * besselK (1 / 3) z) - besselK (2 / 3) z) *
        Real.sqrt x) = -x * besselK (2 / 3) z := by
    have hz_eq : z = 2 / 3 * (x * Real.sqrt x) := by dsimp only [z]; rw [hxsq]
    rw [hz_eq]; field_simp [hx.ne', hsqrt_ne]; rw [Real.sq_sqrt hx.le]; ring
  rw [hcancel]; field_simp [Real.pi_ne_zero, hsq3_ne]

/-- Strict negativity of `deriv Real.airyAi` on `[0, ∞)`: `Ai'(x) < 0` for every `0 ≤ x`. -/
theorem deriv_airyAi_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : deriv airyAi x < 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [deriv_airyAi_zero]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Gamma_pos_of_pos (by norm_num))
  · rw [deriv_airyAi_eq_besselK hx]
    have hK := besselK_pos (2 / 3) (by positivity : 0 < 2 / 3 * x ^ (3 / 2 : ℝ))
    have hpos : 0 < x / (Real.pi * Real.sqrt 3) * besselK (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
      positivity
    linarith

/-- `Real.airyAi` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_airyAi_Ici : StrictAntiOn airyAi (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_airyAi.continuousOn fun _ hx ↦ by
    rw [interior_Ici] at hx; exact deriv_airyAi_neg_of_nonneg hx.le

/-- `Real.airyAi` is convex on `[0, ∞)`. -/
theorem convexOn_airyAi_Ici : ConvexOn ℝ (Set.Ici 0) airyAi := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuous_airyAi.continuousOn
    differentiable_airyAi.differentiableOn differentiable_deriv_airyAi.differentiableOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; change 0 ≤ deriv (deriv airyAi) x; rw [deriv_deriv_airyAi]
  exact mul_nonneg hx.le (airyAi_pos_of_nonneg hx.le).le

/-! ### Quantitative exponential decay on `[0, ∞)` -/

private lemma besselK_airy_arg_div_le (ν : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    besselK ν (2 / 3 * t ^ (3 / 2 : ℝ)) / (Real.pi * Real.sqrt 3) ≤
      Real.exp (3 / 4 * ν ^ 2) / Real.sqrt Real.pi *
        t ^ (-3 / 4 : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set z : ℝ := 2 / 3 * t ^ (3 / 2 : ℝ)
  have ht32 : 1 ≤ t ^ (3 / 2 : ℝ) := one_le_rpow ht (by norm_num)
  have hz : 0 < z := by positivity
  have hz_ge : 2 / 3 ≤ z := by dsimp only [z]; linarith
  have hsq : Real.sqrt (2 * Real.pi / z) = Real.sqrt 3 * Real.sqrt Real.pi * t ^ (-3 / 4 : ℝ) := by
    have harg : 2 * Real.pi / z = 3 * Real.pi * t ^ (-3 / 2 : ℝ) := by
      dsimp only [z]; rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, rpow_neg ht0.le]
      field_simp [(rpow_pos_of_pos ht0 _).ne']
    rw [harg, Real.sqrt_mul (by positivity : 0 ≤ 3 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow (t ^ (-3 / 2 : ℝ)),
      ← rpow_mul ht0.le, show (-3 / 2 : ℝ) * (1 / 2) = -3 / 4 by norm_num]
  have hexp : Real.exp (-z + ν ^ 2 / (2 * z)) ≤ Real.exp (3 / 4 * ν ^ 2) * Real.exp (-z) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : ν ^ 2 / (2 * z) ≤ 3 / 4 * ν ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * z)]; nlinarith [sq_nonneg ν]
    linarith
  have hK : besselK ν z ≤ Real.sqrt 3 * Real.sqrt Real.pi * Real.exp (3 / 4 * ν ^ 2) *
      t ^ (-3 / 4 : ℝ) * Real.exp (-z) :=
    (besselK_le_sqrt_two_mul_pi_div_mul_exp ν hz).trans <| by
      rw [hsq]; exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
  refine (div_le_div_of_nonneg_right hK (by positivity)).trans_eq ?_
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  dsimp only [z]; field_simp [hsq3, hspi, Real.pi_ne_zero]; rw [Real.sq_sqrt Real.pi_pos.le]

private lemma exp_stretched_dominates_exp_neg (α : ℝ) (hα : 0 < α) :
    ∃ M > 0, ∀ t ≥ 0, Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) ≤ M * Real.exp (-α * t) := by
  set A : ℝ := 3 / 2 * α
  refine ⟨Real.exp (α * A ^ 2), Real.exp_pos _, fun t ht ↦ ?_⟩
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  set u : ℝ := Real.sqrt t
  have hu : 0 ≤ u := Real.sqrt_nonneg t
  have ht32 : t ^ (3 / 2 : ℝ) = u ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' ht (by norm_num), rpow_one,
      ← Real.sqrt_eq_rpow]
    dsimp only [u]; rw [pow_succ', Real.sq_sqrt ht]; ring
  rw [ht32, (Real.sq_sqrt ht).symm]
  rcases le_or_gt u A with huA | hAu
  · have hsq : u ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith) huA
    have hu3 : 0 ≤ 2 / 3 * u ^ 3 := by positivity
    nlinarith
  · have h1 : α ≤ 2 / 3 * u := by dsimp only [A] at hAu; linarith
    nlinarith [sq_nonneg u, show 0 ≤ α * A ^ 2 by positivity]

private lemma exists_bound_exp_neg_of_split {f : ℝ → ℝ} {γ C₀ C₁ : ℝ}
    (hγ : 0 < γ) (hC₀ : 0 < C₀)
    (hsmall : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C₀)
    (hlarge : ∀ t ≥ 1, |f t| ≤ C₁ * Real.exp (-γ * t)) :
    ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (-γ * t) := by
  refine ⟨max (C₀ * Real.exp γ) C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have hexp : 1 ≤ Real.exp γ * Real.exp (-γ * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc |f t| ≤ C₀ * (Real.exp γ * Real.exp (-γ * t)) :=
          (hsmall t ⟨ht, ht1⟩).trans (by nlinarith)
      _ ≤ max (C₀ * Real.exp γ) C₁ * Real.exp (-γ * t) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · exact (hlarge t ht1.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Stretched exponential upper bound for `Real.airyAi`** on `[1, ∞)`:
there exists `C > 0` such that `|Ai(t)| ≤ C * t^(-1/4) * exp(-(2/3) * t^(3/2))` for all `t ≥ 1`. -/
theorem exists_abs_airyAi_le_exp_stretched :
    ∃ C > 0, ∀ t ≥ 1,
      |airyAi t| ≤ C * t ^ (-1 / 4 : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) := by
  refine ⟨Real.exp (1 / 12) / Real.sqrt Real.pi, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hK := besselK_airy_arg_div_le (1 / 3) ht
  rw [show 3 / 4 * (1 / 3 : ℝ) ^ 2 = 1 / 12 by norm_num] at hK
  have hpow : Real.sqrt t * t ^ (-3 / 4 : ℝ) = t ^ (-1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add ht0]; norm_num
  rw [abs_of_pos (airyAi_pos_of_nonneg ht0.le), airyAi_eq_besselK ht0, Real.sqrt_div ht0.le,
    show 1 / Real.pi * (Real.sqrt t / Real.sqrt 3) * besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) =
      Real.sqrt t * (besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) / (Real.pi * Real.sqrt 3)) by ring]
  exact (mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg t)).trans_eq
    (by linear_combination Real.exp (1 / 12) / Real.sqrt Real.pi *
      Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * hpow)

/-- **Arbitrary-rate exponential decay of `Real.airyAi`** on `[0, ∞)`:
for every `γ > 0`, there exists `C > 0` such that `|Ai(t)| ≤ C * exp (-γ * t)` for all `t ≥ 0`. -/
theorem exists_abs_airyAi_le_exp_neg (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ t ≥ 0, |airyAi t| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨C₁, hC₁, hstr⟩ := exists_abs_airyAi_le_exp_stretched
  obtain ⟨M, _, hdom⟩ := exp_stretched_dominates_exp_neg γ hγ
  refine exists_bound_exp_neg_of_split (C₁ := C₁ * M) hγ (airyAi_pos_of_nonneg le_rfl)
    (fun t ht ↦ by
      rw [abs_of_pos (airyAi_pos_of_nonneg ht.1)]
      exact strictAntiOn_airyAi_Ici.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.1) ht.1)
    (fun t ht ↦ ?_)
  have htrpow : t ^ (-1 / 4 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  calc |airyAi t| ≤ C₁ * t ^ (-1 / 4 : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) := hstr t ht
    _ ≤ C₁ * 1 * (M * Real.exp (-γ * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htrpow hC₁.le) (hdom t (by linarith))
          (Real.exp_pos _).le (by positivity)
    _ = C₁ * M * Real.exp (-γ * t) := by ring

/-- **Arbitrary-rate exponential decay of `deriv Real.airyAi`** on `[0, ∞)`:
for every `γ > 0`, there exists `C > 0` such that `|Ai'(t)| ≤ C * exp (-γ * t)` for all `t ≥ 0`. -/
theorem exists_abs_deriv_airyAi_le_exp_neg (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ t ≥ 0, |deriv airyAi t| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨M, _, hdom⟩ := exp_stretched_dominates_exp_neg (γ + 1) (by linarith)
  set C₁ : ℝ := Real.exp (1 / 3) / Real.sqrt Real.pi
  have hmono : MonotoneOn (deriv airyAi) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_deriv_airyAi.continuousOn
      differentiable_deriv_airyAi.differentiableOn fun x hx ↦ by
        rw [interior_Ici] at hx; rw [deriv_deriv_airyAi]
        exact mul_nonneg hx.le (airyAi_pos_of_nonneg hx.le).le
  refine exists_bound_exp_neg_of_split (C₁ := C₁ * M) hγ
    (neg_pos.mpr (deriv_airyAi_neg_of_nonneg le_rfl))
    (fun t ht ↦ by
      rw [abs_of_neg (deriv_airyAi_neg_of_nonneg ht.1)]
      linarith [hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.1) ht.1])
    (fun t ht ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hK := besselK_airy_arg_div_le (2 / 3) ht
  rw [show 3 / 4 * (2 / 3 : ℝ) ^ 2 = 1 / 3 by norm_num] at hK
  have hpow : t * t ^ (-3 / 4 : ℝ) = t ^ (1 / 4 : ℝ) := by
    rw [← rpow_one_add' ht0.le (by norm_num)]; norm_num
  have htrpow : t ^ (1 / 4 : ℝ) ≤ Real.exp t := by
    have h1 : t ^ (1 / 4 : ℝ) ≤ t := by
      simpa [rpow_one] using rpow_le_rpow_of_exponent_le ht (by norm_num : (1 / 4 : ℝ) ≤ 1)
    linarith [add_one_le_exp t]
  have hcomb : t ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) ≤
      M * Real.exp (-γ * t) :=
    (mul_le_mul htrpow (hdom t ht0.le) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq <| by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [abs_of_neg (deriv_airyAi_neg_of_nonneg ht0.le), deriv_airyAi_eq_besselK ht0, neg_mul, neg_neg,
    show t / (Real.pi * Real.sqrt 3) * besselK (2 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) =
      t * (besselK (2 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) / (Real.pi * Real.sqrt 3)) by ring]
  calc t * (besselK (2 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) / (Real.pi * Real.sqrt 3))
      ≤ C₁ * (t ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ))) :=
        (mul_le_mul_of_nonneg_left hK ht0.le).trans_eq
          (by dsimp only [C₁]; linear_combination C₁ * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * hpow)
    _ ≤ C₁ * M * Real.exp (-γ * t) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- `Real.airyAi t → 0` as `t → +∞`. -/
theorem tendsto_airyAi_atTop : Filter.Tendsto airyAi Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using hC t ht

/-- `deriv Real.airyAi t → 0` as `t → +∞`. -/
theorem tendsto_deriv_airyAi_atTop : Filter.Tendsto (deriv airyAi) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_deriv_airyAi_le_exp_neg 1 zero_lt_one
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using hC t ht

/-! ### Negative zeros of `Ai` and `Ai'`, Sturm oscillation, and interlacing -/

/-- `Real.airyAi` and `deriv Real.airyAi` never vanish simultaneously on `ℝ`. -/
theorem airyAi_ne_zero_or_deriv_ne_zero (x : ℝ) : airyAi x ≠ 0 ∨ deriv airyAi x ≠ 0 := by
  by_contra! h
  have hW := wronskian_airyAi_airyBi x
  rw [h.1, h.2, zero_mul, zero_mul, sub_self] at hW
  exact (inv_ne_zero Real.pi_ne_zero) hW.symm

/-- **Sturm comparison oscillation for `Real.airyAi`**: every interval `[a, a + π]` contained in
`(-∞, -1]` contains a zero of `Real.airyAi`. -/
theorem exists_airyAi_eq_zero_Icc {a : ℝ} (ha : a + Real.pi ≤ -1) :
    ∃ x ∈ Set.Icc a (a + Real.pi), airyAi x = 0 := by
  by_contra! hne
  let σ : ℝ := if 0 < airyAi a then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have ha_pos : 0 < σ * airyAi a := by
    have ha_ne : airyAi a ≠ 0 := hne a ⟨le_rfl, by linarith [Real.pi_pos]⟩
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) ha_ne]
  have hpos : ∀ x ∈ Set.Icc a (a + Real.pi), 0 ≤ σ * airyAi x := fun x hx ↦ by
    by_contra! hx_neg
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1
      (continuous_const.mul continuous_airyAi).continuousOn ⟨hx_neg.le, ha_pos.le⟩
    exact hne c ⟨hc.1, hc.2.trans hx.2⟩ ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
  let W : ℝ → ℝ := fun x ↦ σ * (deriv airyAi x * Real.sin (x - a) - airyAi x * Real.cos (x - a))
  have hW_deriv (x : ℝ) : HasDerivAt W ((x + 1) * (σ * airyAi x) * Real.sin (x - a)) x := by
    have hsin : HasDerivAt (fun y ↦ Real.sin (y - a)) (Real.cos (x - a)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).sin
    have hcos : HasDerivAt (fun y ↦ Real.cos (y - a)) (-Real.sin (x - a)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).cos
    refine ((((differentiable_deriv_airyAi x).hasDerivAt.mul hsin).sub
      ((differentiable_airyAi x).hasDerivAt.mul hcos)).const_mul σ).congr_deriv ?_
    rw [deriv_deriv_airyAi]; ring
  have hanti : AntitoneOn W (Set.Icc a (a + Real.pi)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a (a + Real.pi))
      (fun x _ ↦ (hW_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hW_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hW_deriv x).deriv]
        have hsin : 0 ≤ Real.sin (x - a) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
        nlinarith [mul_nonneg (hpos x ⟨hx.1.le, hx.2.le⟩) hsin, show x + 1 ≤ 0 by linarith [hx.2]]
  have hle : W (a + Real.pi) ≤ W a :=
    hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by linarith [Real.pi_pos])
  dsimp only [W] at hle
  rw [add_sub_cancel_left, Real.sin_pi, Real.cos_pi, sub_self, Real.sin_zero, Real.cos_zero] at hle
  linarith [hpos (a + Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩]

private lemma eventually_ne_zero_of_simple_zeros {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hsimple : ∀ x, f x = 0 → deriv f x ≠ 0) (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, f x ≠ 0 := by
  by_cases hfa : f a = 0
  · filter_upwards [(hasDerivAt_iff_tendsto_slope.mp (hf a).hasDerivAt).eventually_ne
      (hsimple a hfa)] with x hx hfx
    exact hx (by rw [slope_def_field, hfa, hfx, sub_self, zero_div])
  · exact nhdsWithin_le_nhds (hf.continuous.continuousAt.eventually_ne hfa)

private lemma eventually_airyAi_neg_ne_zero (a : ℝ) : ∀ᶠ s in 𝓝[≠] a, airyAi (-s) ≠ 0 :=
  eventually_ne_zero_of_simple_zeros (differentiable_airyAi.comp differentiable_neg)
    (fun s hs ↦ by
      have hd : deriv (airyAi ∘ Neg.neg) s = -deriv airyAi (-s) := by
        simpa using ((differentiable_airyAi (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).deriv
      rw [hd, neg_ne_zero]
      exact (airyAi_ne_zero_or_deriv_ne_zero (-s)).resolve_left (not_not.mpr hs)) a

private lemma eventually_deriv_airyAi_neg_ne_zero (a : ℝ) :
    ∀ᶠ s in 𝓝[≠] a, deriv airyAi (-s) ≠ 0 :=
  eventually_ne_zero_of_simple_zeros (differentiable_deriv_airyAi.comp differentiable_neg)
    (fun s hs ↦ by
      have hd : deriv (deriv airyAi ∘ Neg.neg) s = s * airyAi (-s) := by
        have h := ((differentiable_deriv_airyAi (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).deriv
        rw [h, deriv_deriv_airyAi]; ring
      rw [hd]
      have hs_pos : 0 < s := by
        by_contra! hle; exact (deriv_airyAi_neg_of_nonneg (by linarith)).ne hs
      exact mul_ne_zero hs_pos.ne'
        ((airyAi_ne_zero_or_deriv_ne_zero (-s)).resolve_right (not_not.mpr hs))) a

private lemma sInf_gt_spec {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_iso : ∀ a, ∀ᶠ s in 𝓝[≠] a, f s ≠ 0) (hf_unbdd : ∀ a, ∃ s > a, f s = 0) (a : ℝ) :
    a < sInf {s : ℝ | a < s ∧ f s = 0} ∧ f (sInf {s : ℝ | a < s ∧ f s = 0}) = 0 := by
  let S : Set ℝ := {s : ℝ | a < s ∧ f s = 0}
  obtain ⟨s₀, hs₀, hfs₀⟩ := hf_unbdd a
  have hne : S.Nonempty := ⟨s₀, hs₀, hfs₀⟩
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  refine ⟨lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ ?_,
    ((isClosed_eq hf_cont continuous_const).closure_subset_iff.mpr
      fun _ (hs : _ ∈ S) ↦ hs.2) hclos⟩
  rw [← heq, Metric.mem_closure_iff] at hclos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hf_iso a))
  obtain ⟨y, hyS, hydist⟩ := hclos ε hε
  rw [dist_comm] at hydist; exact hball hydist hyS.1.ne' hyS.2

private lemma tendsto_enum_atTop {f : ℝ → ℝ} {seq : ℕ → ℝ} (hmono : StrictMono seq)
    (hf_iso : ∀ a, ∀ᶠ s in 𝓝[≠] a, f s ≠ 0) (hroot : ∀ m ≥ 1, f (seq m) = 0) :
    Tendsto seq atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ m : ℕ, B ≤ seq m from
    let ⟨m, hm⟩ := this; ⟨m, fun k hk ↦ hm.trans (hmono.monotone hk)⟩
  by_contra! hlt
  have hbdd : BddAbove (range seq) := ⟨B, forall_mem_range.mpr fun m ↦ (hlt m).le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hf_iso (⨆ m : ℕ, seq m)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_atTop_ciSup hmono.monotone hbdd)) ε hε
  exact hball (hN (N + 1) (by omega))
    (lt_of_lt_of_le (hmono (Nat.lt_succ_self (N + 1))) (le_ciSup hbdd (N + 2))).ne
    (hroot (N + 1) (by omega))

private lemma enum_eq_zero_iff {f : ℝ → ℝ} {seq : ℕ → ℝ} (hzero : seq 0 = 0)
    (hsucc : ∀ m, seq (m + 1) = sInf {s : ℝ | seq m < s ∧ f s = 0})
    (hroot : ∀ m ≥ 1, f (seq m) = 0) (hpos_of_zero : ∀ s, f s = 0 → 0 < s)
    (htend : Tendsto seq atTop atTop) (s : ℝ) :
    f s = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ s = seq m := by
  refine ⟨fun hs ↦ ?_, fun ⟨m, hm, hsm⟩ ↦ hsm ▸ hroot m hm⟩
  by_contra! hnot
  have hlt_all : ∀ m : ℕ, seq m < s := fun m ↦ by
    induction m with
    | zero => simpa [hzero] using hpos_of_zero s hs
    | succ m ih =>
      exact lt_of_le_of_ne
        (by rw [hsucc m]; exact csInf_le ⟨seq m, fun _ hy ↦ hy.1.le⟩ ⟨ih, hs⟩)
        (hnot (m + 1) (by omega)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp htend) s
  exact (hlt_all N).not_ge (hN N le_rfl)

private lemma finite_zeros_inter_Icc_of_enum {f : ℝ → ℝ} {seq : ℕ → ℝ}
    (hiff : ∀ s, f s = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ s = seq m)
    (htend : Tendsto seq atTop atTop) (R : ℝ) :
    ({s : ℝ | 0 < s ∧ f s = 0} ∩ Set.Icc 0 R).Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp htend) (R + 1)
  refine ((finite_lt_nat N).image seq).subset fun s ⟨hs, _, hsR⟩ ↦ ?_
  obtain ⟨m, _, rfl⟩ := (hiff s).mp hs.2
  exact ⟨m, lt_of_not_ge fun hm ↦ by linarith [hN m hm], rfl⟩

private lemma exists_airyAi_neg_zero_gt (a : ℝ) : ∃ s > a, airyAi (-s) = 0 := by
  set b : ℝ := max a 0 + 1
  obtain ⟨x, hx, hx0⟩ := exists_airyAi_eq_zero_Icc (a := -(b + Real.pi))
    (by dsimp only [b]; linarith [le_max_right a 0])
  exact ⟨-x, by dsimp only [b] at hx; linarith [hx.2, le_max_left a 0], by simpa using hx0⟩

/-- Strictly increasing enumeration `a_m` (`m ≥ 1`) of the positive negated zeros of `Real.airyAi`
(so `Ai(-a_m) = 0`), anchored at `airyAiNegZero 0 = 0`. -/
def airyAiNegZero : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {s : ℝ | airyAiNegZero m < s ∧ airyAi (-s) = 0}

/-- Definitional unfolding of `Real.airyAiNegZero`. -/
theorem airyAiNegZero_def (m : ℕ) :
    airyAiNegZero m = match m with
      | 0 => 0
      | k + 1 => sInf {s : ℝ | airyAiNegZero k < s ∧ airyAi (-s) = 0} := by
  cases m <;> rfl

/-- Anchor value `airyAiNegZero 0 = 0`. -/
@[simp, grind =]
theorem airyAiNegZero_zero : airyAiNegZero 0 = 0 := by rfl

/-- Inductive step `airyAiNegZero (m + 1) = sInf {s | airyAiNegZero m < s ∧ Ai(-s) = 0}`. -/
theorem airyAiNegZero_succ (m : ℕ) :
    airyAiNegZero (m + 1) = sInf {s : ℝ | airyAiNegZero m < s ∧ airyAi (-s) = 0} := by rfl

/-- `Real.airyAiNegZero` is strictly increasing on `ℕ`. -/
theorem strictMono_airyAiNegZero : StrictMono airyAiNegZero :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [airyAiNegZero_succ]
    exact (sInf_gt_spec (continuous_airyAi.comp continuous_neg) eventually_airyAi_neg_ne_zero
      exists_airyAi_neg_zero_gt (airyAiNegZero m)).1

/-- Strict positivity `0 < Real.airyAiNegZero m` for every `m ≥ 1`. -/
theorem airyAiNegZero_pos {m : ℕ} (hm : 1 ≤ m) : 0 < airyAiNegZero m := by
  simpa [airyAiNegZero_zero] using strictMono_airyAiNegZero (Nat.pos_of_ne_zero (by omega))

/-- Every `Real.airyAiNegZero m` (`m ≥ 1`) satisfies `Ai(-a_m) = 0`. -/
@[simp, grind =]
theorem airyAi_neg_airyAiNegZero {m : ℕ} (hm : 1 ≤ m) : airyAi (-airyAiNegZero m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [airyAiNegZero_succ]
  exact (sInf_gt_spec (continuous_airyAi.comp continuous_neg) eventually_airyAi_neg_ne_zero
    exists_airyAi_neg_zero_gt (airyAiNegZero k)).2

/-- Every root `-Real.airyAiNegZero m` (`m ≥ 1`) is simple: `Ai'(-a_m) ≠ 0`. -/
theorem deriv_airyAi_neg_airyAiNegZero_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    deriv airyAi (-airyAiNegZero m) ≠ 0 :=
  (airyAi_ne_zero_or_deriv_ne_zero _).resolve_left (not_not.mpr (airyAi_neg_airyAiNegZero hm))

/-- `Real.airyAiNegZero m → +∞` as `m → ∞`. -/
theorem tendsto_airyAiNegZero_atTop : Filter.Tendsto airyAiNegZero Filter.atTop Filter.atTop :=
  tendsto_enum_atTop strictMono_airyAiNegZero eventually_airyAi_neg_ne_zero
    fun _ hm ↦ airyAi_neg_airyAiNegZero hm

/-- Exhaustive characterization of zeros of `s ↦ Real.airyAi (-s)` on `ℝ`:
`Ai(-s) = 0 ↔ ∃ m ≥ 1, s = airyAiNegZero m`. -/
theorem airyAi_neg_eq_zero_iff (s : ℝ) :
    airyAi (-s) = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ s = airyAiNegZero m :=
  enum_eq_zero_iff airyAiNegZero_zero airyAiNegZero_succ (fun _ hm ↦ airyAi_neg_airyAiNegZero hm)
    (fun t ht ↦ by by_contra! hle; exact (airyAi_pos_of_nonneg (by linarith)).ne' ht)
    tendsto_airyAiNegZero_atTop s

/-- For every `R : ℝ`, `s ↦ Real.airyAi (-s)` has only finitely many positive zeros in `[0, R]`. -/
theorem finite_airyAi_neg_zeros_inter_Icc (R : ℝ) :
    ({s : ℝ | 0 < s ∧ airyAi (-s) = 0} ∩ Set.Icc 0 R).Finite :=
  finite_zeros_inter_Icc_of_enum airyAi_neg_eq_zero_iff tendsto_airyAiNegZero_atTop R

/-! ### Zeros of `deriv Real.airyAi` and strict interlacing -/

private lemma continuous_sign_const_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, f x < 0) ∨ (∀ x ∈ Set.Ioo a b, 0 < f x) := by
  set mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  have hsame : ∀ x ∈ Set.Ioo a b, (f x < 0 ↔ f mid < 0) := fun x hx ↦ by
    have hsub : Set.uIcc x mid ⊆ Set.Ioo a b := fun u hu ↦
      ⟨lt_of_lt_of_le (lt_min hx.1 hmid.1) hu.1, lt_of_le_of_lt hu.2 (max_lt hx.2 hmid.2)⟩
    have h0 : (0 : ℝ) ∉ Set.uIcc (f x) (f mid) := fun hmem ↦ by
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hf.continuousOn hmem
      exact hne u (hsub hu) hu0
    rcases (hne x hx).lt_or_gt with hx' | hx' <;> rcases (hne mid hmid).lt_or_gt with hm' | hm'
    · exact ⟨fun _ ↦ hm', fun _ ↦ hx'⟩
    · exact (h0 (by rw [Set.uIcc_of_le (hx'.le.trans hm'.le)]; exact ⟨hx'.le, hm'.le⟩)).elim
    · exact (h0 (by rw [Set.uIcc_of_ge (hm'.le.trans hx'.le)]; exact ⟨hm'.le, hx'.le⟩)).elim
    · exact ⟨fun h ↦ (hx'.not_gt h).elim, fun h ↦ (hm'.not_gt h).elim⟩
  rcases (hne mid hmid).lt_or_gt with hm' | hm'
  · exact Or.inl fun x hx ↦ (hsame x hx).mpr hm'
  · exact Or.inr fun x hx ↦ lt_of_le_of_ne (not_lt.mp fun h ↦ hm'.not_gt ((hsame x hx).mp h))
      (hne x hx).symm

private lemma existsUnique_deriv_airyAi_neg_zero_Ioo (m : ℕ) :
    ∃! b ∈ Set.Ioo (airyAiNegZero m) (airyAiNegZero (m + 1)), deriv airyAi (-b) = 0 := by
  set a := airyAiNegZero m
  set c := airyAiNegZero (m + 1)
  have hac : a < c := strictMono_airyAiNegZero (Nat.lt_succ_self m)
  have ha0 : 0 ≤ a := by
    cases m with
    | zero => simp [a]
    | succ k => exact (airyAiNegZero_pos (by omega : 1 ≤ k + 1)).le
  have hne : ∀ x ∈ Set.Ioo (-c) (-a), airyAi x ≠ 0 := fun x hx h0 ↦ by
    have hle : c ≤ -x := by
      dsimp only [c]; rw [airyAiNegZero_succ]
      exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨by linarith [hx.2], by simpa using h0⟩
    linarith [hx.1]
  have hmono_or_anti : StrictMonoOn (deriv airyAi) (Set.Icc (-c) (-a)) ∨
      StrictAntiOn (deriv airyAi) (Set.Icc (-c) (-a)) := by
    rcases continuous_sign_const_Ioo continuous_airyAi (by linarith : -c < -a) hne with hneg | hpos
    · exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc (-c) (-a))
        continuous_deriv_airyAi.continuousOn fun x hx ↦ by
          rw [interior_Icc] at hx; rw [deriv_deriv_airyAi]
          exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (hneg x hx))
    · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Icc (-c) (-a))
        continuous_deriv_airyAi.continuousOn fun x hx ↦ by
          rw [interior_Icc] at hx; rw [deriv_deriv_airyAi]
          exact mul_neg_of_neg_of_pos (by linarith [hx.2]) (hpos x hx))
  have hex : ∃ x ∈ Set.Ioo (-c) (-a), deriv airyAi x = 0 := by
    cases m with
    | zero =>
      have ha_eq : a = 0 := airyAiNegZero_zero
      have hAc0 : airyAi (-c) = 0 := airyAi_neg_airyAiNegZero (m := 1) le_rfl
      have hA_pos : ∀ x ∈ Set.Ioo (-c) 0, 0 < airyAi x := fun x hx ↦ by
        by_contra! hle
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hx.2.le continuous_airyAi.continuousOn
          ⟨hle, (airyAi_pos_of_nonneg le_rfl).le⟩
        have hu_lt : u < 0 := lt_of_le_of_ne hu.2 fun heq ↦
          (airyAi_pos_of_nonneg le_rfl).ne' (heq ▸ hu0)
        exact hne u ⟨hx.1.trans_le hu.1, by linarith [ha_eq]⟩ hu0
      have hd_c_pos : 0 < deriv airyAi (-c) := by
        have hslope : Tendsto (slope airyAi (-c)) (𝓝[>] (-c)) (𝓝 (deriv airyAi (-c))) :=
          (hasDerivAt_iff_tendsto_slope.mp (differentiable_airyAi (-c)).hasDerivAt).mono_left
            (nhdsWithin_mono _ fun _ hy ↦ hy.ne')
        have hd_ge : 0 ≤ deriv airyAi (-c) := ge_of_tendsto hslope <| by
          filter_upwards [Ioo_mem_nhdsGT (by linarith : -c < 0)] with y hy
          rw [slope_def_field, hAc0, sub_zero]
          exact div_nonneg (hA_pos y hy).le (by linarith [hy.1])
        exact lt_of_le_of_ne hd_ge (deriv_airyAi_neg_airyAiNegZero_ne_zero (m := 1) le_rfl).symm
      have hd0_neg : deriv airyAi 0 < 0 := deriv_airyAi_neg_of_nonneg le_rfl
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by linarith : -c ≤ 0)
        continuous_deriv_airyAi.continuousOn ⟨hd0_neg.le, hd_c_pos.le⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun heq ↦ hd_c_pos.ne' (heq ▸ hx0),
        by linarith [ha_eq, lt_of_le_of_ne hx.2 fun heq ↦ hd0_neg.ne (heq ▸ hx0)]⟩, hx0⟩
    | succ k =>
      exact exists_deriv_eq_zero (by linarith : -c < -a) continuous_airyAi.continuousOn
        ((airyAi_neg_airyAiNegZero (by omega)).trans (airyAi_neg_airyAiNegZero (by omega)).symm)
  obtain ⟨x, hx, hx0⟩ := hex
  refine ⟨-x, ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by simpa using hx0⟩, fun b ⟨hb, hb0⟩ ↦ ?_⟩
  have hmb : -b ∈ Set.Icc (-c) (-a) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hmx : x ∈ Set.Icc (-c) (-a) := ⟨hx.1.le, hx.2.le⟩
  have hbx : -b = x := hmono_or_anti.elim (fun hm ↦ hm.injOn hmb hmx (hb0.trans hx0.symm))
    (fun ha' ↦ ha'.injOn hmb hmx (hb0.trans hx0.symm))
  linarith

private lemma exists_deriv_airyAi_neg_zero_gt (a : ℝ) : ∃ s > a, deriv airyAi (-s) = 0 := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp tendsto_airyAiNegZero_atTop) (a + 1)
  obtain ⟨b, ⟨hb, hb0⟩, _⟩ := existsUnique_deriv_airyAi_neg_zero_Ioo N
  exact ⟨b, by linarith [hN N le_rfl, hb.1], hb0⟩

/-- Strictly increasing enumeration `a'_m` (`m ≥ 1`) of the positive negated zeros of
`deriv Real.airyAi` (so `Ai'(-a'_m) = 0`), anchored at `derivAiryAiNegZero 0 = 0`. -/
def derivAiryAiNegZero : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {s : ℝ | derivAiryAiNegZero m < s ∧ deriv airyAi (-s) = 0}

/-- Definitional unfolding of `Real.derivAiryAiNegZero`. -/
theorem derivAiryAiNegZero_def (m : ℕ) :
    derivAiryAiNegZero m = match m with
      | 0 => 0
      | k + 1 => sInf {s : ℝ | derivAiryAiNegZero k < s ∧ deriv airyAi (-s) = 0} := by
  cases m <;> rfl

/-- Anchor value `derivAiryAiNegZero 0 = 0`. -/
@[simp, grind =]
theorem derivAiryAiNegZero_zero : derivAiryAiNegZero 0 = 0 := by rfl

/-- Inductive step
`derivAiryAiNegZero (m + 1) = sInf {s | derivAiryAiNegZero m < s ∧ Ai'(-s) = 0}`. -/
theorem derivAiryAiNegZero_succ (m : ℕ) :
    derivAiryAiNegZero (m + 1) =
      sInf {s : ℝ | derivAiryAiNegZero m < s ∧ deriv airyAi (-s) = 0} := by rfl

/-- `Real.derivAiryAiNegZero` is strictly increasing on `ℕ`. -/
theorem strictMono_derivAiryAiNegZero : StrictMono derivAiryAiNegZero :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [derivAiryAiNegZero_succ]
    exact (sInf_gt_spec (continuous_deriv_airyAi.comp continuous_neg)
      eventually_deriv_airyAi_neg_ne_zero exists_deriv_airyAi_neg_zero_gt
      (derivAiryAiNegZero m)).1

/-- Strict positivity `0 < Real.derivAiryAiNegZero m` for every `m ≥ 1`. -/
theorem derivAiryAiNegZero_pos {m : ℕ} (hm : 1 ≤ m) : 0 < derivAiryAiNegZero m := by
  simpa [derivAiryAiNegZero_zero] using
    strictMono_derivAiryAiNegZero (Nat.pos_of_ne_zero (by omega))

/-- Every `Real.derivAiryAiNegZero m` (`m ≥ 1`) satisfies `Ai'(-a'_m) = 0`. -/
@[simp, grind =]
theorem deriv_airyAi_neg_derivAiryAiNegZero {m : ℕ} (hm : 1 ≤ m) :
    deriv airyAi (-derivAiryAiNegZero m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [derivAiryAiNegZero_succ]
  exact (sInf_gt_spec (continuous_deriv_airyAi.comp continuous_neg)
    eventually_deriv_airyAi_neg_ne_zero exists_deriv_airyAi_neg_zero_gt
    (derivAiryAiNegZero k)).2

/-- At every root `-Real.derivAiryAiNegZero m` (`m ≥ 1`) of `Ai'`, `Ai(-a'_m) ≠ 0`. -/
theorem airyAi_neg_derivAiryAiNegZero_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    airyAi (-derivAiryAiNegZero m) ≠ 0 :=
  (airyAi_ne_zero_or_deriv_ne_zero _).resolve_right
    (not_not.mpr (deriv_airyAi_neg_derivAiryAiNegZero hm))

/-- `Real.derivAiryAiNegZero m → +∞` as `m → ∞`. -/
theorem tendsto_derivAiryAiNegZero_atTop :
    Filter.Tendsto derivAiryAiNegZero Filter.atTop Filter.atTop :=
  tendsto_enum_atTop strictMono_derivAiryAiNegZero eventually_deriv_airyAi_neg_ne_zero
    fun _ hm ↦ deriv_airyAi_neg_derivAiryAiNegZero hm

/-- Exhaustive characterization of zeros of `s ↦ deriv Real.airyAi (-s)` on `ℝ`:
`Ai'(-s) = 0 ↔ ∃ m ≥ 1, s = derivAiryAiNegZero m`. -/
theorem deriv_airyAi_neg_eq_zero_iff (s : ℝ) :
    deriv airyAi (-s) = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ s = derivAiryAiNegZero m :=
  enum_eq_zero_iff derivAiryAiNegZero_zero derivAiryAiNegZero_succ
    (fun _ hm ↦ deriv_airyAi_neg_derivAiryAiNegZero hm)
    (fun t ht ↦ by by_contra! hle; exact (deriv_airyAi_neg_of_nonneg (by linarith)).ne ht)
    tendsto_derivAiryAiNegZero_atTop s

/-- For every `R : ℝ`, `s ↦ deriv Real.airyAi (-s)` has only finitely many positive zeros in
`[0, R]`. -/
theorem finite_deriv_airyAi_neg_zeros_inter_Icc (R : ℝ) :
    ({s : ℝ | 0 < s ∧ deriv airyAi (-s) = 0} ∩ Set.Icc 0 R).Finite :=
  finite_zeros_inter_Icc_of_enum deriv_airyAi_neg_eq_zero_iff tendsto_derivAiryAiNegZero_atTop R

private lemma airyAiNegZero_interlace_aux (m : ℕ) :
    airyAiNegZero m < derivAiryAiNegZero (m + 1) ∧
      derivAiryAiNegZero (m + 1) < airyAiNegZero (m + 1) := by
  induction m with
  | zero =>
    obtain ⟨b, ⟨hb, hb0⟩, _⟩ := existsUnique_deriv_airyAi_neg_zero_Ioo 0
    have hle : derivAiryAiNegZero 1 ≤ b := by
      rw [derivAiryAiNegZero_succ, derivAiryAiNegZero_zero]
      exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hb.1, hb0⟩
    exact ⟨derivAiryAiNegZero_pos le_rfl, hle.trans_lt hb.2⟩
  | succ m ih =>
    obtain ⟨b, ⟨hb, hb0⟩, _⟩ := existsUnique_deriv_airyAi_neg_zero_Ioo (m + 1)
    obtain ⟨_, _, huniq_prev⟩ := existsUnique_deriv_airyAi_neg_zero_Ioo m
    have hstep : derivAiryAiNegZero (m + 1) < derivAiryAiNegZero (m + 2) :=
      strictMono_derivAiryAiNegZero (Nat.lt_succ_self (m + 1))
    have hle_b : derivAiryAiNegZero (m + 2) ≤ b := by
      rw [derivAiryAiNegZero_succ]
      exact csInf_le ⟨derivAiryAiNegZero (m + 1), fun _ hy ↦ hy.1.le⟩ ⟨ih.2.trans hb.1, hb0⟩
    have hgt : airyAiNegZero (m + 1) < derivAiryAiNegZero (m + 2) := by
      by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · exact deriv_airyAi_neg_airyAiNegZero_ne_zero (by omega : 1 ≤ m + 1)
          (heq ▸ deriv_airyAi_neg_derivAiryAiNegZero (by omega : 1 ≤ m + 2))
      · have h1 := huniq_prev (derivAiryAiNegZero (m + 1))
          ⟨⟨ih.1, ih.2⟩, deriv_airyAi_neg_derivAiryAiNegZero (by omega)⟩
        have h2 := huniq_prev (derivAiryAiNegZero (m + 2))
          ⟨⟨ih.1.trans hstep, hlt⟩, deriv_airyAi_neg_derivAiryAiNegZero (by omega)⟩
        linarith
    exact ⟨hgt, hle_b.trans_lt hb.2⟩

/-- **Strict interlacing (first half)**: for every `m ≥ 1`, `a'_m < a_m`, i.e., the `m`-th
positive negated zero of `Ai'` strictly precedes the `m`-th positive negated zero of `Ai`. -/
theorem derivAiryAiNegZero_lt_airyAiNegZero {m : ℕ} (hm : 1 ≤ m) :
    derivAiryAiNegZero m < airyAiNegZero m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (airyAiNegZero_interlace_aux k).2

/-- **Strict interlacing (second half)**: for every `m : ℕ`, `a_m < a'_{m + 1}`, i.e., the `m`-th
negated zero of `Ai` (or anchor `0` at `m = 0`) strictly precedes the `(m + 1)`-st positive negated
zero of `Ai'`. -/
theorem airyAiNegZero_lt_derivAiryAiNegZero_succ (m : ℕ) :
    airyAiNegZero m < derivAiryAiNegZero (m + 1) :=
  (airyAiNegZero_interlace_aux m).1

/-! ### Combined Airy spectral zero sequence -/

/-- Combined strictly increasing sequence `ζ_n` of positive negated zeros of `deriv Real.airyAi`
(at odd indices `n = 2k + 1`) and `Real.airyAi` (at even indices `n = 2k + 2`), anchored at
`airySpectralZero 0 = 0`. -/
def airySpectralZero : ℕ → ℝ
  | 0 => 0
  | n + 1 => if Even n then derivAiryAiNegZero (n / 2 + 1) else airyAiNegZero (n / 2 + 1)

/-- Definitional unfolding of `Real.airySpectralZero`. -/
theorem airySpectralZero_def (n : ℕ) :
    airySpectralZero n = match n with
      | 0 => 0
      | m + 1 => if Even m then derivAiryAiNegZero (m / 2 + 1) else airyAiNegZero (m / 2 + 1) := by
  cases n <;> rfl

/-- Anchor value `airySpectralZero 0 = 0`. -/
@[simp, grind =]
theorem airySpectralZero_zero : airySpectralZero 0 = 0 := by rfl

/-- At odd index `2 * k + 1`, `airySpectralZero (2 * k + 1) = derivAiryAiNegZero (k + 1)`. -/
@[simp, grind =]
theorem airySpectralZero_two_mul_add_one (k : ℕ) :
    airySpectralZero (2 * k + 1) = derivAiryAiNegZero (k + 1) := by
  rw [airySpectralZero_def]; simp

/-- At even index `2 * k + 2`, `airySpectralZero (2 * k + 2) = airyAiNegZero (k + 1)`. -/
@[simp, grind =]
theorem airySpectralZero_two_mul_add_two (k : ℕ) :
    airySpectralZero (2 * k + 2) = airyAiNegZero (k + 1) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, airySpectralZero_def]
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hodd, hdiv]

/-- `Real.airySpectralZero` is strictly increasing on `ℕ`. -/
theorem strictMono_airySpectralZero : StrictMono airySpectralZero := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases n with _ | m
  · rw [airySpectralZero_zero, zero_add, show (1 : ℕ) = 2 * 0 + 1 by rfl,
      airySpectralZero_two_mul_add_one]
    exact derivAiryAiNegZero_pos le_rfl
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        airySpectralZero_two_mul_add_one, airySpectralZero_two_mul_add_two]
      exact derivAiryAiNegZero_lt_airyAiNegZero (by omega)
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega,
        airySpectralZero_two_mul_add_two, airySpectralZero_two_mul_add_one]
      exact airyAiNegZero_lt_derivAiryAiNegZero_succ (k + 1)

/-- Strict positivity `0 < Real.airySpectralZero n` for every `n ≥ 1`. -/
theorem airySpectralZero_pos {n : ℕ} (hn : 1 ≤ n) : 0 < airySpectralZero n := by
  simpa [airySpectralZero_zero] using strictMono_airySpectralZero (Nat.pos_of_ne_zero (by omega))

/-- `Real.airySpectralZero n → +∞` as `n → ∞`. -/
theorem tendsto_airySpectralZero_atTop :
    Filter.Tendsto airySpectralZero Filter.atTop Filter.atTop := by
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_airyAiNegZero_atTop.comp hhalf)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp
    | succ k =>
      have hdiv : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
      rw [Function.comp_apply, hdiv, show k + 1 + (k + 1) = 2 * k + 2 by omega,
        airySpectralZero_two_mul_add_two]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [Function.comp_apply, hdiv, airySpectralZero_two_mul_add_one]
    exact (airyAiNegZero_lt_derivAiryAiNegZero_succ k).le

/-- At every odd index `n`, `deriv Real.airyAi (-airySpectralZero n) = 0`. -/
theorem deriv_airyAi_neg_airySpectralZero_of_odd {n : ℕ} (hn : Odd n) :
    deriv airyAi (-airySpectralZero n) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [airySpectralZero_two_mul_add_one]
  exact deriv_airyAi_neg_derivAiryAiNegZero (by omega)

/-- At every positive even index `n ≥ 1`, `Real.airyAi (-airySpectralZero n) = 0`. -/
theorem airyAi_neg_airySpectralZero_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    airyAi (-airySpectralZero n) = 0 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, airySpectralZero_two_mul_add_two]
  exact airyAi_neg_airyAiNegZero (by omega)

/-- **Parity dichotomy for `Real.airySpectralZero`**: for every `n ≥ 1`, either `n` is odd with
`Ai'(-ζ_n) = 0` and `Ai(-ζ_n) ≠ 0`, or `n` is even with `Ai(-ζ_n) = 0` and `Ai'(-ζ_n) ≠ 0`. -/
theorem airySpectralZero_dichotomy {n : ℕ} (hn : 1 ≤ n) :
    (Odd n ∧ deriv airyAi (-airySpectralZero n) = 0 ∧ airyAi (-airySpectralZero n) ≠ 0) ∨
      (Even n ∧ airyAi (-airySpectralZero n) = 0 ∧ deriv airyAi (-airySpectralZero n) ≠ 0) := by
  rcases Nat.even_or_odd n with he | ho
  · have h0 := airyAi_neg_airySpectralZero_of_even hn he
    exact Or.inr ⟨he, h0, (airyAi_ne_zero_or_deriv_ne_zero _).resolve_left (not_not.mpr h0)⟩
  · have h0 := deriv_airyAi_neg_airySpectralZero_of_odd ho
    exact Or.inl ⟨ho, h0, (airyAi_ne_zero_or_deriv_ne_zero _).resolve_right (not_not.mpr h0)⟩

/-- Exhaustive characterization of the combined zero set of `s ↦ Ai(-s)` and `s ↦ Ai'(-s)` on `ℝ`:
`(Ai(-s) = 0 ∨ Ai'(-s) = 0) ↔ ∃ n ≥ 1, s = airySpectralZero n`. -/
theorem airyAi_or_deriv_eq_zero_iff (s : ℝ) :
    (airyAi (-s) = 0 ∨ deriv airyAi (-s) = 0) ↔ ∃ n : ℕ, 1 ≤ n ∧ s = airySpectralZero n := by
  constructor
  · rintro (hA | hd)
    · obtain ⟨m, hm, rfl⟩ := (airyAi_neg_eq_zero_iff s).mp hA
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact ⟨2 * k + 2, by omega, (airySpectralZero_two_mul_add_two k).symm⟩
    · obtain ⟨m, hm, rfl⟩ := (deriv_airyAi_neg_eq_zero_iff s).mp hd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact ⟨2 * k + 1, by omega, (airySpectralZero_two_mul_add_one k).symm⟩
  · rintro ⟨n, hn, rfl⟩
    rcases airySpectralZero_dichotomy hn with ⟨_, hd, _⟩ | ⟨_, hA, _⟩
    · exact Or.inr hd
    · exact Or.inl hA

/-! ### Non-vacuity and sharpness witnesses -/

/-- Witness that `Real.airyAi` vanishes on `(-∞, 0)` while remaining strictly positive at `0`. -/
theorem exists_airyAi_neg_zero_and_pos_zero : (∃ x < 0, airyAi x = 0) ∧ 0 < airyAi 0 :=
  ⟨⟨-airyAiNegZero 1, neg_lt_zero.mpr (airyAiNegZero_pos le_rfl),
    airyAi_neg_airyAiNegZero le_rfl⟩, airyAi_pos_of_nonneg le_rfl⟩

/-- Witness that `deriv Real.airyAi` vanishes on `(-∞, 0)` while remaining strictly negative at `0`.
-/
theorem exists_deriv_airyAi_neg_zero_and_neg_zero :
    (∃ x < 0, deriv airyAi x = 0) ∧ deriv airyAi 0 < 0 :=
  ⟨⟨-derivAiryAiNegZero 1, neg_lt_zero.mpr (derivAiryAiNegZero_pos le_rfl),
    deriv_airyAi_neg_derivAiryAiNegZero le_rfl⟩, deriv_airyAi_neg_of_nonneg le_rfl⟩

end Real

end
