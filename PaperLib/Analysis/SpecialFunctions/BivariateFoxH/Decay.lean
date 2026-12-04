module

public import PaperLib.Analysis.SpecialFunctions.BivariateFoxH.Kernel

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Vertical Strip Stirling Decay for Bivariate Fox's $H$-Function

Establishes uniform vertical-strip Stirling upper bounds and homogeneous ray lower bounds for
`SpecialFunctions.bivariateFoxHKernel`:

1. **Uniform strip upper bounds**:
   `norm_bivariateFoxHKernel_compact_box_le` bounds `‖bivariateFoxHKernel P (c₀ + i τ₀)
   (c₁ + i τ₁)‖` uniformly over any compact rectangle inside `{σ | IsSeparatingAbscissa P σ}` in
   terms of polynomial growth in `1 + |τ_j|` and `Real.exp (-bivKernelHomRate P τ)`.
2. **Sharp homogeneous ray lower bounds**:
   `bivKernelHomRate_ge_of_decay` proves that any separating decay contour
   `IsSeparatingDecayContour P σ θ` forces `θ 0 * |τ 0| + θ 1 * |τ 1| ≤ bivKernelHomRate P τ`
   everywhere on `ℝ²` whenever no constant zero denominator factor kills the kernel identically.
3. **Transfer of exponential decay across separating abscissae**:
   `exists_strip_exp_decay_of_compact_box` and `exists_vertical_exp_decay_of_isSeparatingAbscissa`
   propagate exponential decay at every sub-rate `0 < η i < θ i` to any compact rectangle or
   point in the open convex set `{σ | IsSeparatingAbscissa P σ}`.

## Main declarations

- `SpecialFunctions.bivKernelHomRate`, `SpecialFunctions.bivKernelHomRate_def`,
  `SpecialFunctions.bivKernelHomRate_apply`
- `SpecialFunctions.norm_bivariateFoxHKernel_compact_box_le`
- `SpecialFunctions.bivKernelHomRate_ge_of_decay`
- `SpecialFunctions.exists_strip_exp_decay_of_compact_box`
- `SpecialFunctions.exists_vertical_exp_decay_of_isSeparatingAbscissa`
- `SpecialFunctions.isSeparatingDecayContour_of_homRate_le`
-/

public section

namespace SpecialFunctions

open Filter Set Real Complex Metric MeasureTheory
open scoped Topology BigOperators

/-! ### 1. Strip Upper Bounds and Homogeneous Decay Rate -/

section StripBounds

private lemma norm_Gamma_strip_upper {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u₁) :
    ∃ C > 0, ∃ N : ℕ, ∀ u ∈ Set.Icc u₀ u₁, ∀ v : ℝ,
      ‖Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        C * (1 + |v|) ^ N * Real.exp (-Real.pi * |v| / 2) := by
  obtain ⟨_, c₂, _, hc₂, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds u₀ u₁
  let N : ℕ := Nat.ceil (max (u₁ - 1 / 2) 0)
  let K : Set (ℝ × ℝ) := Set.Icc u₀ u₁ ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_ne : K.Nonempty := ⟨(u₀, 0), left_mem_Icc.mpr hu, by norm_num⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) K := by
    refine ContinuousOn.norm fun p hp ↦ ?_
    have hre : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact lt_of_lt_of_le hu₀ hp.1.1
    have hd := Complex.differentiableAt_Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have harg : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by fun_prop
    exact (hd.continuousAt.comp (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
      harg.continuousAt).continuousWithinAt
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  let M₂ : ℝ := max ‖Complex.Gamma ((p_max.1 : ℂ) + (p_max.2 : ℂ) * Complex.I)‖ 0
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  refine ⟨max c₂ (M₂ * Real.exp (Real.pi / 2)) + 1, by positivity, N, fun u hu_mem v ↦ ?_⟩
  have hC1 : c₂ ≤ max c₂ (M₂ * Real.exp (Real.pi / 2)) + 1 := by
    linarith [le_max_left c₂ (M₂ * Real.exp (Real.pi / 2))]
  have hC2 : M₂ * Real.exp (Real.pi / 2) ≤ max c₂ (M₂ * Real.exp (Real.pi / 2)) + 1 := by
    linarith [le_max_right c₂ (M₂ * Real.exp (Real.pi / 2))]
  have h1v : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  rcases le_or_gt 1 |v| with hv | hv
  · have hst := (hstrip u hu_mem v hv).2
    have huN : u - 1 / 2 ≤ (N : ℝ) :=
      (le_max_of_le_left (by linarith [hu_mem.2])).trans (Nat.le_ceil _)
    have hrpow : |v| ^ (u - 1 / 2) ≤ (1 + |v|) ^ N := by
      calc |v| ^ (u - 1 / 2)
          ≤ |v| ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hv huN
        _ = |v| ^ N := Real.rpow_natCast _ N
        _ ≤ (1 + |v|) ^ N := pow_le_pow_left₀ (abs_nonneg v) (by linarith) N
    calc ‖Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ c₂ * |v| ^ (u - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := hst
      _ ≤ (max c₂ (M₂ * Real.exp (Real.pi / 2)) + 1) * (1 + |v|) ^ N *
            Real.exp (-Real.pi * |v| / 2) := by
          gcongr
  · have hv_mem : (u, v) ∈ K := ⟨hu_mem, abs_le.mp hv.le⟩
    have hleM₂ : ‖Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤ M₂ :=
      (hp_max hv_mem).trans (le_max_left _ _)
    have hexp : Real.exp (-Real.pi / 2) ≤ Real.exp (-Real.pi * |v| / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hv])
    have hpow : (1 : ℝ) ≤ (1 + |v|) ^ N := one_le_pow₀ h1v
    calc ‖Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ M₂ := hleM₂
      _ = M₂ * Real.exp (Real.pi / 2) * 1 * Real.exp (-Real.pi / 2) := by
          rw [mul_one, mul_assoc, ← Real.exp_add,
            show Real.pi / 2 + -Real.pi / 2 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (max c₂ (M₂ * Real.exp (Real.pi / 2)) + 1) * (1 + |v|) ^ N *
            Real.exp (-Real.pi * |v| / 2) := by
          gcongr

private lemma norm_Gamma_inv_strip_upper {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    ∃ C > 0, ∃ N : ℕ, ∀ u ∈ Set.Icc u₀ u₁, ∀ v : ℝ,
      ‖(Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I))⁻¹‖ ≤
        C * (1 + |v|) ^ N * Real.exp (Real.pi * |v| / 2) := by
  obtain ⟨c₁, _, hc₁, _, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds u₀ u₁
  let N : ℕ := Nat.ceil (max (1 / 2 - u₀) 0)
  let K : Set (ℝ × ℝ) := Set.Icc u₀ u₁ ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_ne : K.Nonempty := ⟨(u₀, 0), left_mem_Icc.mpr hu, by norm_num⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ ‖(Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖) :=
    (Complex.differentiable_one_div_Gamma.continuous.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)).norm
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  let M₂ : ℝ := max ‖(Complex.Gamma ((p_max.1 : ℂ) + (p_max.2 : ℂ) * Complex.I))⁻¹‖ 0
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  refine ⟨max c₁⁻¹ M₂ + 1, by positivity, N, fun u hu_mem v ↦ ?_⟩
  have hC1 : c₁⁻¹ ≤ max c₁⁻¹ M₂ + 1 := by linarith [le_max_left c₁⁻¹ M₂]
  have hC2 : M₂ ≤ max c₁⁻¹ M₂ + 1 := by linarith [le_max_right c₁⁻¹ M₂]
  have h1v : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  rcases le_or_gt 1 |v| with hv | hv
  · have hst := (hstrip u hu_mem v hv).1
    have hpos_lo : 0 < c₁ * |v| ^ (u - 1 / 2) * Real.exp (-Real.pi * |v| / 2) :=
      mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
    have hinv_le : ‖(Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I))⁻¹‖ ≤
        c₁⁻¹ * |v| ^ (1 / 2 - u) * Real.exp (Real.pi * |v| / 2) := by
      rw [norm_inv]
      refine (inv_anti₀ hpos_lo hst).trans_eq ?_
      rw [mul_inv, mul_inv, ← Real.rpow_neg (by linarith), ← Real.exp_neg,
        show (1 : ℝ) / 2 - u = -(u - 1 / 2) by ring,
        show Real.pi * |v| / 2 = -(-Real.pi * |v| / 2) by ring]
    have huN : 1 / 2 - u ≤ (N : ℝ) :=
      (le_max_of_le_left (by linarith [hu_mem.1])).trans (Nat.le_ceil _)
    have hrpow : |v| ^ (1 / 2 - u) ≤ (1 + |v|) ^ N := by
      calc |v| ^ (1 / 2 - u)
          ≤ |v| ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hv huN
        _ = |v| ^ N := Real.rpow_natCast _ N
        _ ≤ (1 + |v|) ^ N := pow_le_pow_left₀ (abs_nonneg v) (by linarith) N
    calc ‖(Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I))⁻¹‖
        ≤ c₁⁻¹ * |v| ^ (1 / 2 - u) * Real.exp (Real.pi * |v| / 2) := hinv_le
      _ ≤ (max c₁⁻¹ M₂ + 1) * (1 + |v|) ^ N * Real.exp (Real.pi * |v| / 2) := by gcongr
  · have hv_mem : (u, v) ∈ K := ⟨hu_mem, abs_le.mp hv.le⟩
    have hleM₂ : ‖(Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I))⁻¹‖ ≤ M₂ :=
      (hp_max hv_mem).trans (le_max_left _ _)
    have hexp : (1 : ℝ) ≤ Real.exp (Real.pi * |v| / 2) :=
      Real.one_le_exp (by positivity)
    have hpow : (1 : ℝ) ≤ (1 + |v|) ^ N := one_le_pow₀ h1v
    calc ‖(Complex.Gamma ((u : ℂ) + (v : ℂ) * Complex.I))⁻¹‖
        ≤ M₂ := hleM₂
      _ = M₂ * 1 * 1 := by ring
      _ ≤ (max c₁⁻¹ M₂ + 1) * (1 + |v|) ^ N * Real.exp (Real.pi * |v| / 2) := by gcongr

private lemma one_add_abs_bivFormEvalIm_le (L : BivariateFoxHParam) (τ : Fin 2 → ℝ) :
    1 + |bivFormEvalIm L τ| ≤
      (1 + |L.val.im| + |L.coeff₁| + |L.coeff₂|) * (1 + |τ 0|) * (1 + |τ 1|) := by
  have h0 : 0 ≤ |τ 0| := abs_nonneg _
  have h1 : 0 ≤ |τ 1| := abs_nonneg _
  have him : |bivFormEvalIm L τ| ≤ |L.val.im| + |L.coeff₁| * |τ 0| + |L.coeff₂| * |τ 1| := by
    rw [bivFormEvalIm_apply]
    calc |L.val.im + L.coeff₁ * τ 0 + L.coeff₂ * τ 1|
        ≤ |L.val.im + L.coeff₁ * τ 0| + |L.coeff₂ * τ 1| := abs_add_le _ _
      _ ≤ |L.val.im| + |L.coeff₁ * τ 0| + |L.coeff₂ * τ 1| := by
          linarith [abs_add_le L.val.im (L.coeff₁ * τ 0)]
      _ = |L.val.im| + |L.coeff₁| * |τ 0| + |L.coeff₂| * |τ 1| := by rw [abs_mul, abs_mul]
  let M : ℝ := 1 + |L.val.im| + |L.coeff₁| + |L.coeff₂|
  have hM0 : 1 + |L.val.im| ≤ M := by
    simp only [M]; linarith [abs_nonneg L.coeff₁, abs_nonneg L.coeff₂]
  have hc1 : |L.coeff₁| * |τ 0| ≤ M * |τ 0| :=
    mul_le_mul_of_nonneg_right
      (by simp only [M]; linarith [abs_nonneg L.val.im, abs_nonneg L.coeff₂]) h0
  have hc2 : |L.coeff₂| * |τ 1| ≤ M * |τ 1| :=
    mul_le_mul_of_nonneg_right
      (by simp only [M]; linarith [abs_nonneg L.val.im, abs_nonneg L.coeff₁]) h1
  have hprod : M * (1 + |τ 0|) * (1 + |τ 1|) =
      M + M * |τ 0| + M * |τ 1| + M * |τ 0| * |τ 1| := by ring
  rw [hprod]
  have hM_nn : 0 ≤ M := by linarith [abs_nonneg L.val.im]
  linarith [mul_nonneg (mul_nonneg hM_nn h0) h1]

private lemma norm_list_prod_Gamma_strip_upper (l : List BivariateFoxHParam)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hpos : ∀ L ∈ l, ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      0 < bivFormEvalRe L c) :
    ∃ C > 0, ∃ N : ℕ, ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      ∀ τ : Fin 2 → ℝ,
        ‖(l.map fun L ↦ Complex.Gamma (bivFormEval L ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
          ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ)))).prod‖ ≤
          C * (1 + |τ 0|) ^ N * (1 + |τ 1|) ^ N *
            Real.exp (-(Real.pi / 2) * (l.map fun L ↦ |bivFormEvalIm L τ|).sum) := by
  induction l with
  | nil =>
    refine ⟨1, one_pos, 0, fun _ _ _ _ ↦ by simp⟩
  | cons L xs ih =>
    obtain ⟨C_xs, hC_xs, N_xs, hxs⟩ :=
      ih fun L' hL' c hc0 hc1 ↦ hpos L' (by simp [hL']) c hc0 hc1
    let K : Set (ℝ × ℝ) := Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁
    have hK_ne : K.Nonempty := ⟨(a₀, b₀), left_mem_Icc.mpr ha, left_mem_Icc.mpr hb⟩
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    let g : ℝ × ℝ → ℝ := fun q ↦ bivFormEvalRe L ![q.1, q.2]
    have hg_cont : Continuous g := by
      simp only [g, bivFormEvalRe_def]
      fun_prop
    obtain ⟨q_min, hq_minK, hq_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
    obtain ⟨q_max, hq_maxK, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont.continuousOn
    have hu₀ : 0 < g q_min := hpos L (by simp) ![q_min.1, q_min.2] hq_minK.1 hq_minK.2
    have hu : g q_min ≤ g q_max := hq_min hq_maxK
    obtain ⟨C_L, hC_L, N_L, hL_bd⟩ := norm_Gamma_strip_upper hu₀ hu
    let M_L : ℝ := 1 + |L.val.im| + |L.coeff₁| + |L.coeff₂|
    have hM_L : 0 ≤ M_L := by positivity
    refine ⟨C_L * M_L ^ N_L * C_xs, by positivity, N_L + N_xs, fun c hc0 hc1 τ ↦ ?_⟩
    have hc_eq : c = ![c 0, c 1] := by ext i; fin_cases i <;> rfl
    have hc_mem : g (c 0, c 1) ∈ Set.Icc (g q_min) (g q_max) :=
      ⟨hq_min ⟨hc0, hc1⟩, hq_max ⟨hc0, hc1⟩⟩
    have hg_eq : bivFormEvalRe L c = g (c 0, c 1) := by nth_rw 1 [hc_eq]
    have h1 := hL_bd (bivFormEvalRe L c) (hg_eq ▸ hc_mem) (bivFormEvalIm L τ)
    have h2 := hxs c hc0 hc1 τ
    have him_pow : (1 + |bivFormEvalIm L τ|) ^ N_L ≤
        M_L ^ N_L * (1 + |τ 0|) ^ N_L * (1 + |τ 1|) ^ N_L := by
      calc (1 + |bivFormEvalIm L τ|) ^ N_L
          ≤ (M_L * (1 + |τ 0|) * (1 + |τ 1|)) ^ N_L :=
              pow_le_pow_left₀ (by positivity) (one_add_abs_bivFormEvalIm_le L τ) N_L
        _ = M_L ^ N_L * (1 + |τ 0|) ^ N_L * (1 + |τ 1|) ^ N_L := by
            rw [mul_pow, mul_pow]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
    rw [bivFormEval_add_mul_I]
    have h1' : ‖Complex.Gamma ((bivFormEvalRe L c : ℂ) +
        Complex.I * (bivFormEvalIm L τ : ℂ))‖ ≤
        C_L * (1 + |bivFormEvalIm L τ|) ^ N_L * Real.exp (-Real.pi * |bivFormEvalIm L τ| / 2) := by
      simpa only [mul_comm Complex.I] using h1
    calc ‖Complex.Gamma ((bivFormEvalRe L c : ℂ) + Complex.I * (bivFormEvalIm L τ : ℂ))‖ *
          ‖(xs.map fun L' ↦ Complex.Gamma (bivFormEval L' ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
            ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ)))).prod‖
        ≤ (C_L * (1 + |bivFormEvalIm L τ|) ^ N_L * Real.exp (-Real.pi * |bivFormEvalIm L τ| / 2)) *
            (C_xs * (1 + |τ 0|) ^ N_xs * (1 + |τ 1|) ^ N_xs *
              Real.exp (-(Real.pi / 2) * (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) :=
          mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
      _ ≤ (C_L * (M_L ^ N_L * (1 + |τ 0|) ^ N_L * (1 + |τ 1|) ^ N_L) *
            Real.exp (-Real.pi * |bivFormEvalIm L τ| / 2)) *
            (C_xs * (1 + |τ 0|) ^ N_xs * (1 + |τ 1|) ^ N_xs *
              Real.exp (-(Real.pi / 2) * (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) := by
          gcongr
      _ = (C_L * M_L ^ N_L * C_xs) * ((1 + |τ 0|) ^ N_L * (1 + |τ 0|) ^ N_xs) *
            ((1 + |τ 1|) ^ N_L * (1 + |τ 1|) ^ N_xs) *
            (Real.exp (-(Real.pi / 2) * |bivFormEvalIm L τ|) *
              Real.exp (-(Real.pi / 2) * (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) := by
          ring_nf
      _ = (C_L * M_L ^ N_L * C_xs) * (1 + |τ 0|) ^ (N_L + N_xs) * (1 + |τ 1|) ^ (N_L + N_xs) *
            Real.exp (-(Real.pi / 2) *
              (|bivFormEvalIm L τ| + (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) := by
          rw [← pow_add, ← pow_add, ← Real.exp_add, ← mul_add]

private lemma norm_list_prod_Gamma_inv_strip_upper (l : List BivariateFoxHParam)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    ∃ C > 0, ∃ N : ℕ, ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      ∀ τ : Fin 2 → ℝ,
        ‖(l.map fun L ↦ (Complex.Gamma (bivFormEval L ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
          ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))))⁻¹).prod‖ ≤
          C * (1 + |τ 0|) ^ N * (1 + |τ 1|) ^ N *
            Real.exp ((Real.pi / 2) * (l.map fun L ↦ |bivFormEvalIm L τ|).sum) := by
  induction l with
  | nil =>
    refine ⟨1, one_pos, 0, fun _ _ _ _ ↦ by simp⟩
  | cons L xs ih =>
    obtain ⟨C_xs, hC_xs, N_xs, hxs⟩ := ih
    let K : Set (ℝ × ℝ) := Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁
    have hK_ne : K.Nonempty := ⟨(a₀, b₀), left_mem_Icc.mpr ha, left_mem_Icc.mpr hb⟩
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    let g : ℝ × ℝ → ℝ := fun q ↦ bivFormEvalRe L ![q.1, q.2]
    have hg_cont : Continuous g := by
      simp only [g, bivFormEvalRe_def]
      fun_prop
    obtain ⟨q_min, _, hq_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
    obtain ⟨q_max, hq_maxK, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont.continuousOn
    obtain ⟨C_L, hC_L, N_L, hL_bd⟩ := norm_Gamma_inv_strip_upper (hq_min hq_maxK)
    let M_L : ℝ := 1 + |L.val.im| + |L.coeff₁| + |L.coeff₂|
    have hM_L : 0 ≤ M_L := by positivity
    refine ⟨C_L * M_L ^ N_L * C_xs, by positivity, N_L + N_xs, fun c hc0 hc1 τ ↦ ?_⟩
    have hc_eq : c = ![c 0, c 1] := by ext i; fin_cases i <;> rfl
    have hc_mem : g (c 0, c 1) ∈ Set.Icc (g q_min) (g q_max) :=
      ⟨hq_min ⟨hc0, hc1⟩, hq_max ⟨hc0, hc1⟩⟩
    have hg_eq : bivFormEvalRe L c = g (c 0, c 1) := by nth_rw 1 [hc_eq]
    have h1 := hL_bd (bivFormEvalRe L c) (hg_eq ▸ hc_mem) (bivFormEvalIm L τ)
    have h2 := hxs c hc0 hc1 τ
    have him_pow : (1 + |bivFormEvalIm L τ|) ^ N_L ≤
        M_L ^ N_L * (1 + |τ 0|) ^ N_L * (1 + |τ 1|) ^ N_L := by
      calc (1 + |bivFormEvalIm L τ|) ^ N_L
          ≤ (M_L * (1 + |τ 0|) * (1 + |τ 1|)) ^ N_L :=
              pow_le_pow_left₀ (by positivity) (one_add_abs_bivFormEvalIm_le L τ) N_L
        _ = M_L ^ N_L * (1 + |τ 0|) ^ N_L * (1 + |τ 1|) ^ N_L := by
            rw [mul_pow, mul_pow]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
    rw [bivFormEval_add_mul_I]
    have h1' : ‖(Complex.Gamma ((bivFormEvalRe L c : ℂ) +
        Complex.I * (bivFormEvalIm L τ : ℂ)))⁻¹‖ ≤
        C_L * (1 + |bivFormEvalIm L τ|) ^ N_L * Real.exp (Real.pi * |bivFormEvalIm L τ| / 2) := by
      simpa only [mul_comm Complex.I] using h1
    calc ‖(Complex.Gamma ((bivFormEvalRe L c : ℂ) + Complex.I * (bivFormEvalIm L τ : ℂ)))⁻¹‖ *
          ‖(xs.map fun L' ↦ (Complex.Gamma (bivFormEval L' ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
            ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))))⁻¹).prod‖
        ≤ (C_L * (1 + |bivFormEvalIm L τ|) ^ N_L * Real.exp (Real.pi * |bivFormEvalIm L τ| / 2)) *
            (C_xs * (1 + |τ 0|) ^ N_xs * (1 + |τ 1|) ^ N_xs *
              Real.exp ((Real.pi / 2) * (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) :=
          mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
      _ ≤ (C_L * (M_L ^ N_L * (1 + |τ 0|) ^ N_L * (1 + |τ 1|) ^ N_L) *
            Real.exp (Real.pi * |bivFormEvalIm L τ| / 2)) *
            (C_xs * (1 + |τ 0|) ^ N_xs * (1 + |τ 1|) ^ N_xs *
              Real.exp ((Real.pi / 2) * (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) := by
          gcongr
      _ = (C_L * M_L ^ N_L * C_xs) * ((1 + |τ 0|) ^ N_L * (1 + |τ 0|) ^ N_xs) *
            ((1 + |τ 1|) ^ N_L * (1 + |τ 1|) ^ N_xs) *
            (Real.exp ((Real.pi / 2) * |bivFormEvalIm L τ|) *
              Real.exp ((Real.pi / 2) * (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) := by
          ring_nf
      _ = (C_L * M_L ^ N_L * C_xs) * (1 + |τ 0|) ^ (N_L + N_xs) * (1 + |τ 1|) ^ (N_L + N_xs) *
            Real.exp ((Real.pi / 2) *
              (|bivFormEvalIm L τ| + (xs.map fun L' ↦ |bivFormEvalIm L' τ|).sum)) := by
          rw [← pow_add, ← pow_add, ← Real.exp_add, ← mul_add]

/-- Homogeneous exponential decay rate `(π/2) * (∑_{num} |α₁ τ₀ + α₂ τ₁| - ∑_{den} |β₁ τ₀ + β₂ τ₁|)`
governing the vertical asymptotics of `bivariateFoxHKernel P`. -/
noncomputable def bivKernelHomRate (P : BivariateFoxHParams) (τ : Fin 2 → ℝ) : ℝ :=
  (Real.pi / 2) * (((foxHNumForms P).map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum -
    ((foxHDenForms P).map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum)

/-- Definitional unfolding of `bivKernelHomRate`. -/
theorem bivKernelHomRate_def (P : BivariateFoxHParams) :
    bivKernelHomRate P = fun τ ↦
      (Real.pi / 2) * (((foxHNumForms P).map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum -
        ((foxHDenForms P).map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum) := by
  rfl

/-- Pointwise evaluation of `bivKernelHomRate`. -/
@[simp, grind =]
theorem bivKernelHomRate_apply (P : BivariateFoxHParams) (τ : Fin 2 → ℝ) :
    bivKernelHomRate P τ =
      (Real.pi / 2) * (((foxHNumForms P).map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum -
        ((foxHDenForms P).map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum) := by
  rfl

private lemma abs_sum_bivFormEvalIm_sub_hom_le (l : List BivariateFoxHParam) (τ : Fin 2 → ℝ) :
    abs ((l.map fun L ↦ |bivFormEvalIm L τ|).sum -
      (l.map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum) ≤
      (l.map fun L ↦ |L.val.im|).sum := by
  induction l with
  | nil => simp
  | cons L xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : abs (|bivFormEvalIm L τ| - |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|) ≤ |L.val.im| := by
      have hsub : bivFormEvalIm L τ - (L.coeff₁ * τ 0 + L.coeff₂ * τ 1) = L.val.im := by
        rw [bivFormEvalIm_apply]; ring
      simpa only [hsub] using abs_abs_sub_abs_le_abs_sub (bivFormEvalIm L τ)
        (L.coeff₁ * τ 0 + L.coeff₂ * τ 1)
    rw [show (|bivFormEvalIm L τ| + (xs.map fun L ↦ |bivFormEvalIm L τ|).sum) -
        (|L.coeff₁ * τ 0 + L.coeff₂ * τ 1| +
          (xs.map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum) =
        (|bivFormEvalIm L τ| - |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|) +
        ((xs.map fun L ↦ |bivFormEvalIm L τ|).sum -
          (xs.map fun L ↦ |L.coeff₁ * τ 0 + L.coeff₂ * τ 1|).sum) by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 ih)

/-- Uniform vertical-strip Stirling upper bound for `bivariateFoxHKernel P` over any compact
rectangle `Icc a₀ a₁ ×ˢ Icc b₀ b₁` inside `{σ | IsSeparatingAbscissa P σ}`. -/
theorem norm_bivariateFoxHKernel_compact_box_le (P : BivariateFoxHParams)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hsep : ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      IsSeparatingAbscissa P c) :
    ∃ C > 0, ∃ N : ℕ, ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      ∀ τ : Fin 2 → ℝ,
        ‖bivariateFoxHKernel P ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
          ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))‖ ≤
          C * (1 + |τ 0|) ^ N * (1 + |τ 1|) ^ N * Real.exp (-bivKernelHomRate P τ) := by
  have hpos : ∀ L ∈ foxHNumForms P, ∀ c : Fin 2 → ℝ,
      c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ → 0 < bivFormEvalRe L c :=
    fun L hL c hc0 hc1 ↦ (isSeparatingAbscissa_iff_numForms P c).mp (hsep c hc0 hc1) L hL
  obtain ⟨C₁, hC₁, N₁, hnum⟩ := norm_list_prod_Gamma_strip_upper (foxHNumForms P) ha hb hpos
  obtain ⟨C₂, hC₂, N₂, hden⟩ := norm_list_prod_Gamma_inv_strip_upper (foxHDenForms P) ha hb
  let I_im : ℝ := ((foxHNumForms P).map fun L ↦ |L.val.im|).sum +
    ((foxHDenForms P).map fun L ↦ |L.val.im|).sum
  refine ⟨C₁ * C₂ * Real.exp ((Real.pi / 2) * I_im), by positivity, N₁ + N₂,
    fun c hc0 hc1 τ ↦ ?_⟩
  have h1 := hnum c hc0 hc1 τ
  have h2 := hden c hc0 hc1 τ
  have h_im_num := (abs_le.mp (abs_sum_bivFormEvalIm_sub_hom_le (foxHNumForms P) τ)).1
  have h_im_den := (abs_le.mp (abs_sum_bivFormEvalIm_sub_hom_le (foxHDenForms P) τ)).2
  have hexp_le :
      Real.exp (-(Real.pi / 2) * (foxHNumForms P |>.map fun L ↦ |bivFormEvalIm L τ|).sum) *
      Real.exp ((Real.pi / 2) * (foxHDenForms P |>.map fun L ↦ |bivFormEvalIm L τ|).sum) ≤
      Real.exp ((Real.pi / 2) * I_im) * Real.exp (-bivKernelHomRate P τ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [bivKernelHomRate_apply]
    nlinarith [Real.pi_pos]
  rw [bivariateFoxHKernel_eq_list_prod, norm_mul]
  calc ‖((foxHNumForms P).map fun L ↦
          Complex.Gamma (bivFormEval L ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
            ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ)))).prod‖ *
        ‖((foxHDenForms P).map fun L ↦ (Complex.Gamma (bivFormEval L
          ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ)) ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))))⁻¹).prod‖
      ≤ (C₁ * (1 + |τ 0|) ^ N₁ * (1 + |τ 1|) ^ N₁ *
          Real.exp (-(Real.pi / 2) * ((foxHNumForms P).map fun L ↦ |bivFormEvalIm L τ|).sum)) *
          (C₂ * (1 + |τ 0|) ^ N₂ * (1 + |τ 1|) ^ N₂ *
          Real.exp ((Real.pi / 2) * ((foxHDenForms P).map fun L ↦ |bivFormEvalIm L τ|).sum)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂) * ((1 + |τ 0|) ^ N₁ * (1 + |τ 0|) ^ N₂) *
          ((1 + |τ 1|) ^ N₁ * (1 + |τ 1|) ^ N₂) *
          (Real.exp (-(Real.pi / 2) * ((foxHNumForms P).map fun L ↦ |bivFormEvalIm L τ|).sum) *
          Real.exp ((Real.pi / 2) * ((foxHDenForms P).map fun L ↦ |bivFormEvalIm L τ|).sum)) := by
        ring
    _ ≤ (C₁ * C₂) * (1 + |τ 0|) ^ (N₁ + N₂) * (1 + |τ 1|) ^ (N₁ + N₂) *
          (Real.exp ((Real.pi / 2) * I_im) * Real.exp (-bivKernelHomRate P τ)) := by
        rw [← pow_add, ← pow_add]
        gcongr
    _ = (C₁ * C₂ * Real.exp ((Real.pi / 2) * I_im)) * (1 + |τ 0|) ^ (N₁ + N₂) *
          (1 + |τ 1|) ^ (N₁ + N₂) * Real.exp (-bivKernelHomRate P τ) := by ring

end StripBounds

/-! ### 2. Homogeneous Ray Lower Bounds and Exponential Decay Transfer -/

section HomRayLowerAndTransfer

private lemma list_prod_Gamma_ray_lower (l : List BivariateFoxHParam) (σ v : Fin 2 → ℝ)
    (hpos : ∀ L ∈ l, 0 < bivFormEvalRe L σ)
    (hv : ∀ L ∈ l, L.coeff₁ * v 0 + L.coeff₂ * v 1 ≠ 0 ∨ (L.coeff₁ = 0 ∧ L.coeff₂ = 0)) :
    ∃ R₀ ≥ (1 : ℝ), ∃ c > 0, ∃ M : ℝ, ∀ R ≥ R₀,
      c * R ^ (-M) * Real.exp (-(Real.pi / 2) * R *
          (l.map fun L ↦ |L.coeff₁ * v 0 + L.coeff₂ * v 1|).sum) ≤
        ‖(l.map fun L ↦ Complex.Gamma (bivFormEval L ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)))).prod‖ := by
  induction l with
  | nil =>
    refine ⟨1, le_rfl, 1, one_pos, 0, fun R _ ↦ by simp⟩
  | cons L xs ih =>
    obtain ⟨R₁, hR₁, c₁, hc₁, M₁, hxs⟩ :=
      ih (fun L' hL' ↦ hpos L' (by simp [hL'])) (fun L' hL' ↦ hv L' (by simp [hL']))
    rcases hv L (by simp) with hd | ⟨hc0, hc1⟩
    · set d : ℝ := L.coeff₁ * v 0 + L.coeff₂ * v 1
      set u : ℝ := bivFormEvalRe L σ
      obtain ⟨g₁, _, hg₁, _, hline⟩ := Complex.exists_vertical_Gamma_bounds u
      set R_L : ℝ := max 1 ((1 + |L.val.im|) / |d|)
      set K_L : ℝ := min 1 ((|L.val.im| + |d|) ^ (u - 1 / 2))
      have hK_L : 0 < K_L :=
        lt_min one_pos (Real.rpow_pos_of_pos (by positivity [abs_pos.mpr hd]) _)
      set c_L : ℝ := g₁ * K_L * Real.exp (-Real.pi * |L.val.im| / 2)
      set M_L : ℝ := |u - 1 / 2|
      refine ⟨max R_L R₁, le_max_of_le_right hR₁, c_L * c₁, mul_pos (by positivity) hc₁,
        M_L + M₁, fun R hR ↦ ?_⟩
      have hRR_L : R_L ≤ R := (le_max_left _ _).trans hR
      have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hRR_L
      have hRd : 1 ≤ R * |d| - |L.val.im| := by
        have h1 : (1 + |L.val.im|) / |d| ≤ R := (le_max_right _ _).trans hRR_L
        linarith [(div_le_iff₀ (abs_pos.mpr hd)).mp h1]
      let Rv : Fin 2 → ℝ := fun i ↦ R * v i
      have him_eq : bivFormEvalIm L Rv = L.val.im + R * d := by
        simp only [bivFormEvalIm_apply, Rv, d]; ring
      have him_ge : 1 ≤ |bivFormEvalIm L Rv| := by
        rw [him_eq]
        have htri : |R * d| - |L.val.im| ≤ |L.val.im + R * d| := by
          simpa [add_comm] using abs_sub_abs_le_abs_sub (R * d) (-L.val.im)
        rw [abs_mul, abs_of_pos (by linarith : 0 < R)] at htri
        linarith
      have him_le : |bivFormEvalIm L Rv| ≤ (|L.val.im| + |d|) * R := by
        rw [him_eq]
        calc |L.val.im + R * d|
            ≤ |L.val.im| + |R * d| := abs_add_le _ _
          _ = |L.val.im| + R * |d| := by rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
          _ ≤ |L.val.im| * R + R * |d| := by nlinarith [abs_nonneg L.val.im]
          _ = (|L.val.im| + |d|) * R := by ring
      have hrpow_ge : K_L * R ^ (-M_L) ≤ |bivFormEvalIm L Rv| ^ (u - 1 / 2) := by
        rcases le_total 0 (u - 1 / 2) with hu | hu
        · have h1 : 1 ≤ |bivFormEvalIm L Rv| ^ (u - 1 / 2) := Real.one_le_rpow him_ge hu
          have h2 : R ^ (-M_L) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hR1 (neg_nonpos.mpr (abs_nonneg _))
          calc K_L * R ^ (-M_L) ≤ 1 * 1 :=
                mul_le_mul (min_le_left _ _) h2 (Real.rpow_nonneg (by linarith) _) zero_le_one
            _ ≤ |bivFormEvalIm L Rv| ^ (u - 1 / 2) := by linarith
        · have hM_eq : u - 1 / 2 = -M_L := by
            simp only [M_L, abs_of_nonpos hu, neg_neg]
          have h1 : ((|L.val.im| + |d|) * R) ^ (u - 1 / 2) ≤
              |bivFormEvalIm L Rv| ^ (u - 1 / 2) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) him_le hu
          rw [Real.mul_rpow (by positivity) (by linarith)] at h1
          have h1' : (|L.val.im| + |d|) ^ (u - 1 / 2) * R ^ (-M_L) ≤
              |bivFormEvalIm L Rv| ^ (u - 1 / 2) := by
            simpa only [← hM_eq] using h1
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (by linarith) _)).trans h1'
      have hexp_ge : Real.exp (-Real.pi * |L.val.im| / 2) * Real.exp (-(Real.pi / 2) * R * |d|) ≤
          Real.exp (-Real.pi * |bivFormEvalIm L Rv| / 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : |bivFormEvalIm L Rv| ≤ |L.val.im| + R * |d| := by
          rw [him_eq]
          calc |L.val.im + R * d|
              ≤ |L.val.im| + |R * d| := abs_add_le _ _
            _ = |L.val.im| + R * |d| := by rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
        nlinarith [Real.pi_pos]
      have hst := (hline (bivFormEvalIm L Rv) him_ge).1
      have hL_ge : c_L * R ^ (-M_L) * Real.exp (-(Real.pi / 2) * R * |d|) ≤
          ‖Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I)‖ := by
        calc c_L * R ^ (-M_L) * Real.exp (-(Real.pi / 2) * R * |d|)
            = g₁ * (K_L * R ^ (-M_L)) *
                (Real.exp (-Real.pi * |L.val.im| / 2) *
                  Real.exp (-(Real.pi / 2) * R * |d|)) := by simp only [c_L]; ring
          _ ≤ g₁ * |bivFormEvalIm L Rv| ^ (u - 1 / 2) *
                Real.exp (-Real.pi * |bivFormEvalIm L Rv| / 2) := by
              gcongr
          _ ≤ ‖Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I)‖ := hst
      simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
      have hev : bivFormEval L ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)) =
          (u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I := by
        simpa only [u, Rv, mul_comm Complex.I] using bivFormEval_add_mul_I L σ Rv
      rw [hev]
      have hxsR := hxs R hRR₁
      calc (c_L * c₁) * R ^ (-(M_L + M₁)) *
            Real.exp (-(Real.pi / 2) * R *
              (|d| + (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum))
          = (c_L * R ^ (-M_L) * Real.exp (-(Real.pi / 2) * R * |d|)) *
              (c₁ * R ^ (-M₁) * Real.exp (-(Real.pi / 2) * R *
                (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum)) := by
            rw [neg_add, Real.rpow_add (by linarith), mul_add, Real.exp_add]
            ring
        _ ≤ ‖Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I)‖ *
              ‖(xs.map fun L' ↦ Complex.Gamma (bivFormEval L'
                ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
                ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)))).prod‖ :=
            mul_le_mul hL_ge hxsR (by positivity) (norm_nonneg _)
    · have hre : 0 < L.val.re := by
        have hp := hpos L (by simp)
        simpa only [bivFormEvalRe_apply, hc0, hc1, zero_mul, add_zero] using hp
      have hgne : Complex.Gamma L.val ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
      have hgpos : 0 < ‖Complex.Gamma L.val‖ := norm_pos_iff.mpr hgne
      refine ⟨R₁, hR₁, ‖Complex.Gamma L.val‖ * c₁, mul_pos hgpos hc₁, M₁, fun R hR ↦ ?_⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul, hc0, hc1, zero_mul,
        add_zero, abs_zero, zero_add]
      have hev : bivFormEval L ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)) = L.val := by
        simp [bivFormEval_apply, hc0, hc1]
      rw [hev]
      have hxsR := hxs R hR
      calc (‖Complex.Gamma L.val‖ * c₁) * R ^ (-M₁) *
            Real.exp (-(Real.pi / 2) * R *
              (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum)
          = ‖Complex.Gamma L.val‖ *
              (c₁ * R ^ (-M₁) * Real.exp (-(Real.pi / 2) * R *
                (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum)) := by ring
        _ ≤ ‖Complex.Gamma L.val‖ *
              ‖(xs.map fun L' ↦ Complex.Gamma (bivFormEval L'
                ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
                ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)))).prod‖ :=
            mul_le_mul_of_nonneg_left hxsR (norm_nonneg _)

private lemma list_prod_Gamma_inv_ray_lower (l : List BivariateFoxHParam) (σ v : Fin 2 → ℝ)
    (hden : ∀ L ∈ l, L.coeff₁ = 0 → L.coeff₂ = 0 → Complex.Gamma L.val ≠ 0)
    (hv : ∀ L ∈ l, L.coeff₁ * v 0 + L.coeff₂ * v 1 ≠ 0 ∨ (L.coeff₁ = 0 ∧ L.coeff₂ = 0)) :
    ∃ R₀ ≥ (1 : ℝ), ∃ c > 0, ∃ M : ℝ, ∀ R ≥ R₀,
      c * R ^ (-M) * Real.exp ((Real.pi / 2) * R *
          (l.map fun L ↦ |L.coeff₁ * v 0 + L.coeff₂ * v 1|).sum) ≤
        ‖(l.map fun L ↦ (Complex.Gamma (bivFormEval L ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ))))⁻¹).prod‖ := by
  induction l with
  | nil =>
    refine ⟨1, le_rfl, 1, one_pos, 0, fun R _ ↦ by simp⟩
  | cons L xs ih =>
    obtain ⟨R₁, hR₁, c₁, hc₁, M₁, hxs⟩ :=
      ih (fun L' hL' ↦ hden L' (by simp [hL'])) (fun L' hL' ↦ hv L' (by simp [hL']))
    rcases hv L (by simp) with hd | ⟨hc0, hc1⟩
    · set d : ℝ := L.coeff₁ * v 0 + L.coeff₂ * v 1
      set u : ℝ := bivFormEvalRe L σ
      obtain ⟨g₁, g₂, hg₁, hg₂, hline⟩ := Complex.exists_vertical_Gamma_bounds u
      set R_L : ℝ := max 1 ((1 + |L.val.im|) / |d|)
      set K_L : ℝ := min 1 ((|L.val.im| + |d|) ^ (1 / 2 - u))
      have hK_L : 0 < K_L :=
        lt_min one_pos (Real.rpow_pos_of_pos (by positivity [abs_pos.mpr hd]) _)
      set c_L : ℝ := g₂⁻¹ * K_L * Real.exp (-Real.pi * |L.val.im| / 2)
      set M_L : ℝ := |1 / 2 - u|
      refine ⟨max R_L R₁, le_max_of_le_right hR₁, c_L * c₁, mul_pos (by positivity) hc₁,
        M_L + M₁, fun R hR ↦ ?_⟩
      have hRR_L : R_L ≤ R := (le_max_left _ _).trans hR
      have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hRR_L
      have hRd : 1 ≤ R * |d| - |L.val.im| := by
        have h1 : (1 + |L.val.im|) / |d| ≤ R := (le_max_right _ _).trans hRR_L
        linarith [(div_le_iff₀ (abs_pos.mpr hd)).mp h1]
      let Rv : Fin 2 → ℝ := fun i ↦ R * v i
      have him_eq : bivFormEvalIm L Rv = L.val.im + R * d := by
        simp only [bivFormEvalIm_apply, Rv, d]; ring
      have him_ge : 1 ≤ |bivFormEvalIm L Rv| := by
        rw [him_eq]
        have htri : |R * d| - |L.val.im| ≤ |L.val.im + R * d| := by
          simpa [add_comm] using abs_sub_abs_le_abs_sub (R * d) (-L.val.im)
        rw [abs_mul, abs_of_pos (by linarith : 0 < R)] at htri
        linarith
      have him_le : |bivFormEvalIm L Rv| ≤ (|L.val.im| + |d|) * R := by
        rw [him_eq]
        calc |L.val.im + R * d|
            ≤ |L.val.im| + |R * d| := abs_add_le _ _
          _ = |L.val.im| + R * |d| := by rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
          _ ≤ |L.val.im| * R + R * |d| := by nlinarith [abs_nonneg L.val.im]
          _ = (|L.val.im| + |d|) * R := by ring
      have hrpow_ge : K_L * R ^ (-M_L) ≤ |bivFormEvalIm L Rv| ^ (1 / 2 - u) := by
        rcases le_total 0 (1 / 2 - u) with hu | hu
        · have h1 : 1 ≤ |bivFormEvalIm L Rv| ^ (1 / 2 - u) := Real.one_le_rpow him_ge hu
          have h2 : R ^ (-M_L) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hR1 (neg_nonpos.mpr (abs_nonneg _))
          calc K_L * R ^ (-M_L) ≤ 1 * 1 :=
                mul_le_mul (min_le_left _ _) h2 (Real.rpow_nonneg (by linarith) _) zero_le_one
            _ ≤ |bivFormEvalIm L Rv| ^ (1 / 2 - u) := by linarith
        · have hM_eq : 1 / 2 - u = -M_L := by
            simp only [M_L, abs_of_nonpos hu, neg_neg]
          have h1 : ((|L.val.im| + |d|) * R) ^ (1 / 2 - u) ≤
              |bivFormEvalIm L Rv| ^ (1 / 2 - u) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) him_le hu
          rw [Real.mul_rpow (by positivity) (by linarith)] at h1
          have h1' : (|L.val.im| + |d|) ^ (1 / 2 - u) * R ^ (-M_L) ≤
              |bivFormEvalIm L Rv| ^ (1 / 2 - u) := by
            simpa only [← hM_eq] using h1
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (by linarith) _)).trans h1'
      have hexp_ge : Real.exp (-Real.pi * |L.val.im| / 2) * Real.exp ((Real.pi / 2) * R * |d|) ≤
          Real.exp (Real.pi * |bivFormEvalIm L Rv| / 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : R * |d| - |L.val.im| ≤ |bivFormEvalIm L Rv| := by
          rw [him_eq]
          have h0 : |R * d| - |L.val.im| ≤ |L.val.im + R * d| := by
            simpa [add_comm] using abs_sub_abs_le_abs_sub (R * d) (-L.val.im)
          rw [abs_mul, abs_of_pos (by linarith : 0 < R)] at h0
          linarith
        nlinarith [Real.pi_pos]
      have hst_lo := (hline (bivFormEvalIm L Rv) him_ge).1
      have hst := (hline (bivFormEvalIm L Rv) him_ge).2
      have hpos_g : 0 < ‖Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I)‖ :=
        lt_of_lt_of_le (mul_pos (mul_pos hg₁ (Real.rpow_pos_of_pos (by linarith) _))
          (Real.exp_pos _)) hst_lo
      have hinv_st : g₂⁻¹ * |bivFormEvalIm L Rv| ^ (1 / 2 - u) *
            Real.exp (Real.pi * |bivFormEvalIm L Rv| / 2) ≤
          ‖(Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I))⁻¹‖ := by
        rw [norm_inv]
        refine le_trans (le_of_eq ?_) (inv_anti₀ hpos_g hst)
        rw [mul_inv, mul_inv, ← Real.rpow_neg (by linarith), ← Real.exp_neg,
          show (1 : ℝ) / 2 - u = -(u - 1 / 2) by ring,
          show Real.pi * |bivFormEvalIm L Rv| / 2 = -(-Real.pi * |bivFormEvalIm L Rv| / 2) by ring]
      have hL_ge : c_L * R ^ (-M_L) * Real.exp ((Real.pi / 2) * R * |d|) ≤
          ‖(Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I))⁻¹‖ := by
        calc c_L * R ^ (-M_L) * Real.exp ((Real.pi / 2) * R * |d|)
            = g₂⁻¹ * (K_L * R ^ (-M_L)) *
                (Real.exp (-Real.pi * |L.val.im| / 2) *
                  Real.exp ((Real.pi / 2) * R * |d|)) := by simp only [c_L]; ring
          _ ≤ g₂⁻¹ * |bivFormEvalIm L Rv| ^ (1 / 2 - u) *
                Real.exp (Real.pi * |bivFormEvalIm L Rv| / 2) := by
              gcongr
          _ ≤ ‖(Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I))⁻¹‖ := hinv_st
      simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
      have hev : bivFormEval L ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)) =
          (u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I := by
        simpa only [u, Rv, mul_comm Complex.I] using bivFormEval_add_mul_I L σ Rv
      rw [hev]
      have hxsR := hxs R hRR₁
      calc (c_L * c₁) * R ^ (-(M_L + M₁)) *
            Real.exp ((Real.pi / 2) * R *
              (|d| + (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum))
          = (c_L * R ^ (-M_L) * Real.exp ((Real.pi / 2) * R * |d|)) *
              (c₁ * R ^ (-M₁) * Real.exp ((Real.pi / 2) * R *
                (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum)) := by
            rw [neg_add, Real.rpow_add (by linarith), mul_add, Real.exp_add]
            ring
        _ ≤ ‖(Complex.Gamma ((u : ℂ) + (bivFormEvalIm L Rv : ℂ) * Complex.I))⁻¹‖ *
              ‖(xs.map fun L' ↦ (Complex.Gamma (bivFormEval L'
                ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
                ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ))))⁻¹).prod‖ :=
            mul_le_mul hL_ge hxsR (by positivity) (norm_nonneg _)
    · have hgne : Complex.Gamma L.val ≠ 0 := hden L (by simp) hc0 hc1
      have hgpos : 0 < ‖(Complex.Gamma L.val)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hgne)
      refine ⟨R₁, hR₁, ‖(Complex.Gamma L.val)⁻¹‖ * c₁, mul_pos hgpos hc₁, M₁, fun R hR ↦ ?_⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul, hc0, hc1, zero_mul,
        add_zero, abs_zero, zero_add]
      have hev : bivFormEval L ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ)) = L.val := by
        simp [bivFormEval_apply, hc0, hc1]
      rw [hev]
      have hxsR := hxs R hR
      calc (‖(Complex.Gamma L.val)⁻¹‖ * c₁) * R ^ (-M₁) *
            Real.exp ((Real.pi / 2) * R *
              (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum)
          = ‖(Complex.Gamma L.val)⁻¹‖ *
              (c₁ * R ^ (-M₁) * Real.exp ((Real.pi / 2) * R *
                (xs.map fun L' ↦ |L'.coeff₁ * v 0 + L'.coeff₂ * v 1|).sum)) := by ring
        _ ≤ ‖(Complex.Gamma L.val)⁻¹‖ *
              ‖(xs.map fun L' ↦ (Complex.Gamma (bivFormEval L'
                ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
                ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ))))⁻¹).prod‖ :=
            mul_le_mul_of_nonneg_left hxsR (norm_nonneg _)

private lemma quadratic_roots_finite (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | c + a * t + b * t ^ 2 = 0}.Finite := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    refine (Set.finite_singleton (-c / a)).subset fun t ht ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ht
    rw [hb, zero_mul, add_zero] at ht
    rw [Set.mem_singleton_iff, eq_div_iff ha]
    linarith
  · let r : ℝ := Real.sqrt (a ^ 2 - 4 * b * c)
    refine ((Set.finite_singleton ((-a + r) / (2 * b))).union
      (Set.finite_singleton ((-a - r) / (2 * b)))).subset fun t ht ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ht
    have hsq : (2 * b * t + a) ^ 2 = r ^ 2 := by
      have h1 : (2 * b * t + a) ^ 2 = a ^ 2 - 4 * b * c := by linear_combination (4 * b) * ht
      have hnn : 0 ≤ a ^ 2 - 4 * b * c := h1 ▸ sq_nonneg _
      rw [Real.sq_sqrt hnn, h1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      rw [Set.mem_singleton_iff, eq_div_iff (mul_ne_zero two_ne_zero hb)]
      linarith
    · right
      rw [Set.mem_singleton_iff, eq_div_iff (mul_ne_zero two_ne_zero hb)]
      linarith

/-- Any separating decay contour `(σ, θ)` forces `θ 0 * |τ 0| + θ 1 * |τ 1| ≤ bivKernelHomRate P τ`
for all `τ : Fin 2 → ℝ`, provided no constant denominator form evaluates to `Gamma(val) = 0`. -/
theorem bivKernelHomRate_ge_of_decay {P : BivariateFoxHParams} {σ θ : Fin 2 → ℝ}
    (hσ : IsSeparatingDecayContour P σ θ)
    (hden : ∀ L ∈ foxHDenForms P, L.coeff₁ = 0 → L.coeff₂ = 0 → Complex.Gamma L.val ≠ 0)
    (τ : Fin 2 → ℝ) :
    θ 0 * |τ 0| + θ 1 * |τ 1| ≤ bivKernelHomRate P τ := by
  rw [isSeparatingDecayContour_def] at hσ
  obtain ⟨hsep, _, δ, hδ, C, hdecay⟩ := hσ
  have hpos_num : ∀ L ∈ foxHNumForms P, 0 < bivFormEvalRe L σ :=
    (isSeparatingAbscissa_iff_numForms P σ).mp hsep
  have hray : ∀ v : Fin 2 → ℝ,
      (∀ L ∈ foxHNumForms P ++ foxHDenForms P,
        L.coeff₁ * v 0 + L.coeff₂ * v 1 ≠ 0 ∨ (L.coeff₁ = 0 ∧ L.coeff₂ = 0)) →
      θ 0 * |v 0| + θ 1 * |v 1| ≤ bivKernelHomRate P v := fun v hv ↦ by
    obtain ⟨R₁, hR₁, c₁, hc₁, M₁, hnum⟩ := list_prod_Gamma_ray_lower (foxHNumForms P) σ v hpos_num
      fun L hL ↦ hv L (List.mem_append_left _ hL)
    obtain ⟨R₂, hR₂, c₂, hc₂, M₂, hden_lo⟩ :=
      list_prod_Gamma_inv_ray_lower (foxHDenForms P) σ v hden
        fun L hL ↦ hv L (List.mem_append_right _ hL)
    by_contra! hlt
    set Δ : ℝ := (θ 0 * |v 0| + θ 1 * |v 1|) - bivKernelHomRate P v
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    set k : ℕ := Nat.ceil (max (M₁ + M₂) 0)
    have htend : Tendsto (fun R : ℝ ↦ (Δ * R) ^ k * Real.exp (-(Δ * R))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hΔ)
    have hlim0 : Tendsto (fun R : ℝ ↦ (C / (c₁ * c₂) * Δ⁻¹ ^ k) *
        ((Δ * R) ^ k * Real.exp (-(Δ * R)))) atTop (𝓝 0) := by
      simpa using htend.const_mul (C / (c₁ * c₂) * Δ⁻¹ ^ k)
    obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds one_pos))
    set R : ℝ := max (max R₁ R₂) (max R₃ 1)
    have hR_ge1 : 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
    have hR_R₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hR_R₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hR_R₃ : R₃ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hlo : (c₁ * c₂) * R ^ (-(M₁ + M₂)) * Real.exp (-R * bivKernelHomRate P v) ≤
        ‖bivariateFoxHKernel P ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ))‖ := by
      rw [bivariateFoxHKernel_eq_list_prod, norm_mul]
      have h1 := hnum R hR_R₁
      have h2 := hden_lo R hR_R₂
      have hex : Real.exp (-R * bivKernelHomRate P v) =
          Real.exp (-(Real.pi / 2) * R *
            ((foxHNumForms P).map fun L ↦ |L.coeff₁ * v 0 + L.coeff₂ * v 1|).sum) *
          Real.exp ((Real.pi / 2) * R *
            ((foxHDenForms P).map fun L ↦ |L.coeff₁ * v 0 + L.coeff₂ * v 1|).sum) := by
        rw [← Real.exp_add]; congr 1; simp only [bivKernelHomRate_apply]; ring
      calc (c₁ * c₂) * R ^ (-(M₁ + M₂)) * Real.exp (-R * bivKernelHomRate P v)
          = (c₁ * R ^ (-M₁) * Real.exp (-(Real.pi / 2) * R *
              ((foxHNumForms P).map fun L ↦ |L.coeff₁ * v 0 + L.coeff₂ * v 1|).sum)) *
            (c₂ * R ^ (-M₂) * Real.exp ((Real.pi / 2) * R *
              ((foxHDenForms P).map fun L ↦ |L.coeff₁ * v 0 + L.coeff₂ * v 1|).sum)) := by
            rw [neg_add, Real.rpow_add hR_pos, hex]; ring
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hhi : ‖bivariateFoxHKernel P ((σ 0 : ℂ) + Complex.I * ((R * v 0 : ℝ) : ℂ))
          ((σ 1 : ℂ) + Complex.I * ((R * v 1 : ℝ) : ℂ))‖ ≤
        C * Real.exp (-R * (θ 0 * |v 0| + θ 1 * |v 1|)) := by
      have hst := hdecay σ (fun i ↦ by simpa using hδ) (fun i ↦ R * v i)
      refine hst.trans_eq ?_
      congr 2
      rw [abs_mul, abs_mul, abs_of_pos hR_pos]
      ring
    have hle_exp : (c₁ * c₂) * Real.exp (Δ * R) ≤ C * R ^ (M₁ + M₂) := by
      have h1 : (c₁ * c₂) * R ^ (-(M₁ + M₂)) * Real.exp (-R * bivKernelHomRate P v) ≤
          C * Real.exp (-R * (θ 0 * |v 0| + θ 1 * |v 1|)) := hlo.trans hhi
      have hmul : (c₁ * c₂) * Real.exp (Δ * R) =
          ((c₁ * c₂) * R ^ (-(M₁ + M₂)) * Real.exp (-R * bivKernelHomRate P v)) *
            (R ^ (M₁ + M₂) * Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|))) := by
        have hr1 : R ^ (-(M₁ + M₂)) * R ^ (M₁ + M₂) = 1 := by
          rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
        have hex1 : Real.exp (Δ * R) =
            Real.exp (-R * bivKernelHomRate P v) *
              Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|)) := by
          rw [← Real.exp_add]
          congr 1; simp only [Δ]; ring
        calc (c₁ * c₂) * Real.exp (Δ * R)
            = (c₁ * c₂) * 1 * (Real.exp (-R * bivKernelHomRate P v) *
                Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|))) := by rw [hex1, mul_one]
          _ = (c₁ * c₂) * (R ^ (-(M₁ + M₂)) * R ^ (M₁ + M₂)) *
                (Real.exp (-R * bivKernelHomRate P v) *
                  Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|))) := by rw [hr1]
          _ = _ := by ring
      rw [hmul]
      calc ((c₁ * c₂) * R ^ (-(M₁ + M₂)) * Real.exp (-R * bivKernelHomRate P v)) *
            (R ^ (M₁ + M₂) * Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|)))
          ≤ (C * Real.exp (-R * (θ 0 * |v 0| + θ 1 * |v 1|))) *
              (R ^ (M₁ + M₂) * Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C * R ^ (M₁ + M₂) *
              (Real.exp (-R * (θ 0 * |v 0| + θ 1 * |v 1|)) *
                Real.exp (R * (θ 0 * |v 0| + θ 1 * |v 1|))) := by ring
        _ = C * R ^ (M₁ + M₂) := by
            rw [← Real.exp_add,
              show -R * (θ 0 * |v 0| + θ 1 * |v 1|) + R * (θ 0 * |v 0| + θ 1 * |v 1|) = 0 by ring,
              Real.exp_zero, mul_one]
    have hC_nn : 0 ≤ C := by
      have := (norm_nonneg _).trans (hdecay σ (fun i ↦ by simpa using hδ) 0)
      simpa using this
    have hrpow_le : R ^ (M₁ + M₂) ≤ R ^ k := by
      have hk : M₁ + M₂ ≤ (k : ℝ) := (le_max_left _ 0).trans (Nat.le_ceil _)
      exact (Real.rpow_le_rpow_of_exponent_le hR_ge1 hk).trans_eq (Real.rpow_natCast R k)
    have hcontra : 1 ≤ (C / (c₁ * c₂) * Δ⁻¹ ^ k) * ((Δ * R) ^ k * Real.exp (-(Δ * R))) := by
      have h1 : c₁ * c₂ ≤ C * R ^ k * Real.exp (-(Δ * R)) := by
        calc c₁ * c₂
            = (c₁ * c₂) * Real.exp (Δ * R) * Real.exp (-(Δ * R)) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ (C * R ^ (M₁ + M₂)) * Real.exp (-(Δ * R)) :=
                mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
          _ ≤ (C * R ^ k) * Real.exp (-(Δ * R)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hC_nn)
                  (Real.exp_pos _).le
      have h2 : 1 ≤ (C * R ^ k * Real.exp (-(Δ * R))) / (c₁ * c₂) :=
        (one_le_div (mul_pos hc₁ hc₂)).mpr h1
      refine h2.trans_eq ?_
      simp only [inv_pow, mul_pow]
      have hΔne : Δ ≠ 0 := hΔ.ne'
      have hc1ne : c₁ ≠ 0 := hc₁.ne'
      have hc2ne : c₂ ≠ 0 := hc₂.ne'
      field_simp [hΔne, hc1ne, hc2ne]
    linarith [hR₃ R hR_R₃]
  let bad : Set ℝ :=
    ⋃ L ∈ (foxHNumForms P ++ foxHDenForms P).filter (fun L ↦ L.coeff₁ ≠ 0 ∨ L.coeff₂ ≠ 0),
      {t : ℝ | L.coeff₁ * τ 0 + L.coeff₂ * τ 1 + L.coeff₁ * t + L.coeff₂ * t ^ 2 = 0}
  have hbad_fin : bad.Finite := by
    refine Set.Finite.biUnion (List.finite_toSet _) fun L hL ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hL
    exact quadratic_roots_finite L.coeff₁ L.coeff₂ (L.coeff₁ * τ 0 + L.coeff₂ * τ 1) hL.2
  have hex : ∀ n : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), t ∉ bad := fun n ↦
    ((Set.Ioo_infinite (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).sdiff hbad_fin).nonempty
  choose t ht_mem ht_not using hex
  let vseq : ℕ → Fin 2 → ℝ := fun n ↦ ![τ 0 + t n, τ 1 + (t n) ^ 2]
  have hv_good : ∀ n : ℕ,
      θ 0 * |vseq n 0| + θ 1 * |vseq n 1| ≤ bivKernelHomRate P (vseq n) := fun n ↦ by
    refine hray (vseq n) fun L hL ↦ ?_
    by_cases h0 : L.coeff₁ = 0 ∧ L.coeff₂ = 0
    · exact Or.inr h0
    · left
      have hne : L.coeff₁ ≠ 0 ∨ L.coeff₂ ≠ 0 := by tauto
      have hmem : L ∈ (foxHNumForms P ++ foxHDenForms P).filter
          (fun L ↦ L.coeff₁ ≠ 0 ∨ L.coeff₂ ≠ 0) :=
        List.mem_filter.mpr ⟨hL, decide_eq_true hne⟩
      intro heq
      apply ht_not n
      refine Set.mem_iUnion₂.mpr ⟨L, hmem, ?_⟩
      change L.coeff₁ * τ 0 + L.coeff₂ * τ 1 + L.coeff₁ * t n + L.coeff₂ * (t n) ^ 2 = 0
      have h0' : vseq n 0 = τ 0 + t n := rfl
      have h1' : vseq n 1 = τ 1 + (t n) ^ 2 := rfl
      rw [h0', h1'] at heq
      linarith
  have ht_tend : Tendsto t atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
  have hv_tend : Tendsto vseq atTop (𝓝 τ) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [vseq] using tendsto_const_nhds.add ht_tend
    · simpa [vseq] using tendsto_const_nhds.add (ht_tend.pow 2)
  have hcont_lhs : Continuous (fun w : Fin 2 → ℝ ↦ θ 0 * |w 0| + θ 1 * |w 1|) := by fun_prop
  have hcont_rhs : Continuous (bivKernelHomRate P) := by
    simp only [bivKernelHomRate_def]
    refine Continuous.mul continuous_const (Continuous.sub ?_ ?_)
    · exact continuous_list_sum _ fun L _ ↦ by fun_prop
    · exact continuous_list_sum _ fun L _ ↦ by fun_prop
  exact le_of_tendsto_of_tendsto (hcont_lhs.continuousAt.tendsto.comp hv_tend)
    (hcont_rhs.continuousAt.tendsto.comp hv_tend) (.of_forall hv_good)

private lemma bivariateFoxHKernel_eq_zero_of_denForm_zero {P : BivariateFoxHParams}
    (L₀ : BivariateFoxHParam) (hL₀ : L₀ ∈ foxHDenForms P)
    (hc1 : L₀.coeff₁ = 0) (hc2 : L₀.coeff₂ = 0) (hg : Complex.Gamma L₀.val = 0)
    (s₁ s₂ : ℂ) : bivariateFoxHKernel P s₁ s₂ = 0 := by
  rw [bivariateFoxHKernel_eq_list_prod]
  have hmem : (0 : ℂ) ∈ (foxHDenForms P).map
      fun L ↦ (Complex.Gamma (bivFormEval L s₁ s₂))⁻¹ := by
    refine List.mem_map.mpr ⟨L₀, hL₀, ?_⟩
    simp [bivFormEval_apply, hc1, hc2, hg]
  rw [List.prod_eq_zero hmem, mul_zero]

private lemma one_add_abs_pow_le_mul_exp {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (1 + |t|) ^ N ≤
      (N.factorial : ℝ) * δ⁻¹ ^ N * Real.exp δ * Real.exp (δ * |t|) := by
  have harg : 0 ≤ δ * (1 + |t|) := mul_nonneg hδ.le (by positivity)
  have hpow := Real.pow_div_factorial_le_exp (δ * (1 + |t|)) harg N
  have h1 : (δ * (1 + |t|)) ^ N ≤ (N.factorial : ℝ) * Real.exp (δ * (1 + |t|)) :=
    ((div_le_iff₀ (by positivity : (0 : ℝ) < (N.factorial : ℝ))).mp hpow).trans_eq (mul_comm _ _)
  rw [mul_pow] at h1
  have h2 : (1 + |t|) ^ N ≤ (N.factorial : ℝ) * δ⁻¹ ^ N * Real.exp (δ * (1 + |t|)) := by
    have hδN : 0 < δ ^ N := pow_pos hδ N
    calc (1 + |t|) ^ N
        = (δ ^ N)⁻¹ * (δ ^ N * (1 + |t|) ^ N) := by
            rw [← mul_assoc, inv_mul_cancel₀ hδN.ne', one_mul]
      _ ≤ (δ ^ N)⁻¹ * ((N.factorial : ℝ) * Real.exp (δ * (1 + |t|))) := by gcongr
      _ = (N.factorial : ℝ) * δ⁻¹ ^ N * Real.exp (δ * (1 + |t|)) := by
            rw [inv_pow]; ring
  refine h2.trans_eq ?_
  rw [mul_add, mul_one, Real.exp_add]
  ring

private lemma exists_strip_exp_decay_of_compact_box_of_homRate {P : BivariateFoxHParams}
    {θ₀ η : Fin 2 → ℝ} (hη : ∀ i : Fin 2, 0 < η i ∧ η i < θ₀ i)
    (hrate : ∀ τ : Fin 2 → ℝ, θ₀ 0 * |τ 0| + θ₀ 1 * |τ 1| ≤ bivKernelHomRate P τ)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hsep : ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      IsSeparatingAbscissa P c) :
    ∃ M > 0, ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      ∀ τ : Fin 2 → ℝ,
        ‖bivariateFoxHKernel P ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
          ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))‖ ≤
          M * Real.exp (-∑ i : Fin 2, η i * |τ i|) := by
  obtain ⟨C, hC, N, hbox⟩ := norm_bivariateFoxHKernel_compact_box_le P ha hb hsep
  let δ : Fin 2 → ℝ := fun i ↦ θ₀ i - η i
  have hδ0 : 0 < δ 0 := sub_pos.mpr (hη 0).2
  have hδ1 : 0 < δ 1 := sub_pos.mpr (hη 1).2
  let K₀ : ℝ := (N.factorial : ℝ) * (δ 0)⁻¹ ^ N * Real.exp (δ 0)
  let K₁ : ℝ := (N.factorial : ℝ) * (δ 1)⁻¹ ^ N * Real.exp (δ 1)
  refine ⟨C * K₀ * K₁, by positivity, fun c hc0 hc1 τ ↦ ?_⟩
  have hker := hbox c hc0 hc1 τ
  have hp0 := one_add_abs_pow_le_mul_exp (N := N) hδ0 (τ 0)
  have hp1 := one_add_abs_pow_le_mul_exp (N := N) hδ1 (τ 1)
  have hexp_rate : Real.exp (-bivKernelHomRate P τ) ≤
      Real.exp (-(θ₀ 0 * |τ 0| + θ₀ 1 * |τ 1|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (hrate τ))
  calc ‖bivariateFoxHKernel P ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
        ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))‖
      ≤ C * (1 + |τ 0|) ^ N * (1 + |τ 1|) ^ N * Real.exp (-bivKernelHomRate P τ) := hker
    _ ≤ C * (K₀ * Real.exp (δ 0 * |τ 0|)) * (K₁ * Real.exp (δ 1 * |τ 1|)) *
          Real.exp (-(θ₀ 0 * |τ 0| + θ₀ 1 * |τ 1|)) := by gcongr
    _ = (C * K₀ * K₁) * (Real.exp (δ 0 * |τ 0|) * Real.exp (δ 1 * |τ 1|) *
          Real.exp (-(θ₀ 0 * |τ 0| + θ₀ 1 * |τ 1|))) := by ring
    _ = (C * K₀ * K₁) * Real.exp (-∑ i : Fin 2, η i * |τ i|) := by
        rw [← Real.exp_add, ← Real.exp_add, Fin.sum_univ_two]
        congr 2
        simp only [δ]
        ring

/-- Uniform sub-sectorial exponential decay of `bivariateFoxHKernel P` on any compact rectangle
`Icc a₀ a₁ ×ˢ Icc b₀ b₁` inside `{σ | IsSeparatingAbscissa P σ}`, given the existence of any
separating decay contour `(σ₀, θ₀)`. -/
theorem exists_strip_exp_decay_of_compact_box {P : BivariateFoxHParams} {σ₀ θ₀ : Fin 2 → ℝ}
    (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hsep : ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      IsSeparatingAbscissa P c)
    {η : Fin 2 → ℝ} (hη : ∀ i : Fin 2, 0 < η i ∧ η i < θ₀ i) :
    ∃ M > 0, ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      ∀ τ : Fin 2 → ℝ,
        ‖bivariateFoxHKernel P ((c 0 : ℂ) + Complex.I * (τ 0 : ℂ))
          ((c 1 : ℂ) + Complex.I * (τ 1 : ℂ))‖ ≤
          M * Real.exp (-∑ i : Fin 2, η i * |τ i|) := by
  by_cases hzero : ∃ L ∈ foxHDenForms P,
      L.coeff₁ = 0 ∧ L.coeff₂ = 0 ∧ Complex.Gamma L.val = 0
  · obtain ⟨L₀, hL₀, hc1, hc2, hg⟩ := hzero
    refine ⟨1, one_pos, fun c _ _ τ ↦ ?_⟩
    rw [bivariateFoxHKernel_eq_zero_of_denForm_zero L₀ hL₀ hc1 hc2 hg, norm_zero, one_mul]
    exact (Real.exp_pos _).le
  · push Not at hzero
    exact exists_strip_exp_decay_of_compact_box_of_homRate hη
      (bivKernelHomRate_ge_of_decay hσ₀ hzero) ha hb hsep

/-- Pointwise vertical exponential decay of the reflected kernel
`u ↦ bivariateFoxHKernel P (-u 0) (-u 1)` along `Re(u) = -σ` for every separating abscissa `σ`
whenever `P` admits at least one separating decay contour `(σ₀, θ₀)`. -/
theorem exists_vertical_exp_decay_of_isSeparatingAbscissa {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    {σ : Fin 2 → ℝ} (hσ : IsSeparatingAbscissa P σ)
    {η : Fin 2 → ℝ} (hη : ∀ i : Fin 2, 0 < η i ∧ η i < θ₀ i) :
    ∃ M > 0, ∀ t : Fin 2 → ℝ,
      ‖bivariateFoxHKernel P (-(((-σ : Fin 2 → ℝ) 0 : ℂ) + (t 0 : ℂ) * Complex.I))
        (-(((-σ : Fin 2 → ℝ) 1 : ℂ) + (t 1 : ℂ) * Complex.I))‖ ≤
        M * Real.exp (-∑ i : Fin 2, η i * |t i|) := by
  obtain ⟨M, hM, hbd⟩ := exists_strip_exp_decay_of_compact_box hσ₀ le_rfl le_rfl
    (fun c hc0 hc1 ↦ by
      have hc : c = σ := by
        ext i; fin_cases i
        · exact le_antisymm hc0.2 hc0.1
        · exact le_antisymm hc1.2 hc1.1
      simpa only [hc] using hσ) hη
  refine ⟨M, hM, fun t ↦ ?_⟩
  have h := hbd σ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (-t)
  have h0 : -(((-σ : Fin 2 → ℝ) 0 : ℂ) + (t 0 : ℂ) * Complex.I) =
      (σ 0 : ℂ) + Complex.I * ((-t 0 : ℝ) : ℂ) := by
    simp only [Pi.neg_apply, ofReal_neg]; ring
  have h1 : -(((-σ : Fin 2 → ℝ) 1 : ℂ) + (t 1 : ℂ) * Complex.I) =
      (σ 1 : ℂ) + Complex.I * ((-t 1 : ℝ) : ℂ) := by
    simp only [Pi.neg_apply, ofReal_neg]; ring
  rw [h0, h1]
  refine h.trans_eq ?_
  congr 2
  simp [abs_neg]

/-- Construct a separating decay contour `(σ, η)` from any separating abscissa `σ` and any
strictly positive homogeneous decay-rate lower bound `θ₀ 0 * |τ 0| + θ₀ 1 * |τ 1| ≤
bivKernelHomRate P τ` with `0 < η i < θ₀ i`. -/
theorem isSeparatingDecayContour_of_homRate_le {P : BivariateFoxHParams}
    {σ θ₀ η : Fin 2 → ℝ} (hσ : IsSeparatingAbscissa P σ)
    (hη : ∀ i : Fin 2, 0 < η i ∧ η i < θ₀ i)
    (hrate : ∀ τ : Fin 2 → ℝ, θ₀ 0 * |τ 0| + θ₀ 1 * |τ 1| ≤ bivKernelHomRate P τ) :
    IsSeparatingDecayContour P σ η := by
  rw [isSeparatingDecayContour_def]
  refine ⟨hσ, fun i ↦ (hη i).1, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_isSeparatingAbscissa P) σ hσ
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hsep : ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc (σ 0 - δ) (σ 0 + δ) →
      c 1 ∈ Set.Icc (σ 1 - δ) (σ 1 + δ) → IsSeparatingAbscissa P c := by
    intro c hc0 hc1
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, δ] at hc0 ⊢
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc0.1, hc0.2]
    · dsimp only [Fin.mk_one, Fin.isValue, δ] at hc1 ⊢
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc1.1, hc1.2]
  obtain ⟨M, _, hbd⟩ := exists_strip_exp_decay_of_compact_box_of_homRate hη hrate
    (by linarith) (by linarith) hsep
  refine ⟨δ, hδ, M, fun a ha τ ↦ ?_⟩
  have ha0 : a 0 ∈ Set.Icc (σ 0 - δ) (σ 0 + δ) := by
    have h := (abs_lt.mp (ha 0))
    exact ⟨by linarith, by linarith⟩
  have ha1 : a 1 ∈ Set.Icc (σ 1 - δ) (σ 1 + δ) := by
    have h := (abs_lt.mp (ha 1))
    exact ⟨by linarith, by linarith⟩
  refine (hbd a ha0 ha1 τ).trans_eq ?_
  congr 2
  rw [Fin.sum_univ_two]
  ring

end HomRayLowerAndTransfer

end SpecialFunctions

end
