module

public import PaperLib.Analysis.Asymptotics.KaramataInverse

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic Growth Bounds, Composition, and Generalized Inverses for Regular Variation

Extending `PaperLib.Analysis.Asymptotics.RegularVariation` and
`PaperLib.Analysis.Asymptotics.KaramataInverse` (`Asymptotics` namespace), this module develops:

1. **Logarithmic growth control** (de Haan–Ferreira Proposition B.1.9(i)): for any function $f$
   satisfying a two-variable Potter bound `HasPotterBound f ρ` (and hence for every Borel
   measurable regularly or slowly varying function), $\log f(x) / x^\delta \to 0$ as
   $x \to +\infty$ for every $\delta > 0$ (and in particular $\log f(x) / x \to 0$).
2. **Equivalence transfer**: stability $f \circ g_1 \sim f \circ g_2$ when
   $g_1 \sim g_2 \to +\infty$ along an arbitrary filter.
3. **Generalized inverse complements** (de Haan–Ferreira Proposition B.1.9(viii)): regular variation
   of `generalizedInverse f` of index $1/\rho$, asymptotic inversion when `f` is monotone on
   $[x_0, \infty)$ and bounded above on $(0, x_0)$, left-inverse equivalence
   $f^\leftarrow(f(x)) \sim x$, and monotonicity of `generalizedInverse f`, together with benchmark
   witnesses.

## Main declarations

- `Asymptotics.HasPotterBound.tendsto_log_div_rpow_atTop`,
  `Asymptotics.HasPotterBound.tendsto_log_div_id_atTop`,
  `Asymptotics.IsRegularlyVarying.tendsto_log_div_rpow_atTop`,
  `Asymptotics.IsRegularlyVarying.tendsto_log_div_id_atTop`,
  `Asymptotics.IsSlowlyVarying.tendsto_log_div_rpow_atTop`,
  `Asymptotics.IsSlowlyVarying.tendsto_log_div_id_atTop`: logarithmic growth bounds for Potter and
  regularly/slowly varying functions.
- `Asymptotics.IsRegularlyVarying.isEquivalent_comp_of_isEquivalent`: asymptotic equivalence
  preservation under composition.
- `Asymptotics.generalizedInverse_monotoneOn`,
  `Asymptotics.IsRegularlyVarying.isRegularlyVarying_generalizedInverse`,
  `Asymptotics.IsRegularlyVarying.isAsymptoticInverseAtTop_generalizedInverse_of_bddAbove`,
  `Asymptotics.IsRegularlyVarying.isRegularlyVarying_generalizedInverse_of_bddAbove`,
  `Asymptotics.IsRegularlyVarying.isAsymptoticInverse_left`: monotonicity, regular variation,
  eventually monotone extension, and two-sided asymptotic inversion of `generalizedInverse`.
- `Asymptotics.exists_tendsto_log_div_id_atTop_non_const`,
  `Asymptotics.not_tendsto_log_div_id_exp`: non-vacuity and sharpness benchmarks.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Logarithmic Growth Bounds from Potter Inequalities -/

/-- If `f` satisfies a two-variable Potter bound of index `ρ`, then `log (f x) / x ^ δ → 0`
as `x → +∞` for every `δ > 0`. -/
theorem HasPotterBound.tendsto_log_div_rpow_atTop {f : ℝ → ℝ} {ρ δ : ℝ}
    (hf : HasPotterBound f ρ) (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / x ^ δ) atTop (𝓝 0) := by
  obtain ⟨A, hA, T, hT, hpos, hpot⟩ := hf 1 zero_lt_one
  let C : ℝ := |Real.log (f T)| + |Real.log A| + (|ρ| + 1) * |Real.log T|
  have hbound : ∀ᶠ x in atTop, ‖Real.log (f x) / x ^ δ‖ ≤ (C + (|ρ| + 1) * Real.log x) / x ^ δ := by
    filter_upwards [eventually_ge_atTop (max T 1)] with x hx
    have hxT : T ≤ x := (le_max_left T 1).trans hx
    have hx1 : 1 ≤ x := (le_max_right T 1).trans hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hfx_pos : 0 < f x := hpos x hxT
    have hfT_pos : 0 < f T := hpos T le_rfl
    have h_up := hpot T le_rfl x hxT
    have h_lo := hpot x hxT T le_rfl
    have h_max_le : ∀ {u : ℝ}, 0 < u → max (u ^ (1 : ℝ)) (u ^ (-1 : ℝ)) ≤ max u u⁻¹ := by
      intro u _
      simp only [Real.rpow_one, Real.rpow_neg_one, le_refl]
    have h_upper : Real.log (f x) - Real.log (f T) ≤
        Real.log A + ρ * Real.log (x / T) + |Real.log (x / T)| := by
      have h1 : f x / f T ≤ A * (x / T) ^ ρ * max (x / T) (x / T)⁻¹ := by
        simpa only [Real.rpow_one, Real.rpow_neg_one] using h_up
      have hrhs_pos : 0 < A * (x / T) ^ ρ * max (x / T) (x / T)⁻¹ := by
        have hmx : 0 < max (x / T) (x / T)⁻¹ := lt_max_of_lt_left (div_pos hx_pos hT)
        exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos (div_pos hx_pos hT) ρ)) hmx
      have hlog := Real.log_le_log (div_pos hfx_pos hfT_pos) h1
      rw [Real.log_div hfx_pos.ne' hfT_pos.ne',
        Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos (div_pos hx_pos hT) ρ)).ne'
          (lt_max_of_lt_left (div_pos hx_pos hT)).ne',
        Real.log_mul hA.ne' (Real.rpow_pos_of_pos (div_pos hx_pos hT) ρ).ne',
        Real.log_rpow (div_pos hx_pos hT)] at hlog
      have hmax_log : Real.log (max (x / T) (x / T)⁻¹) ≤ |Real.log (x / T)| := by
        rcases le_total (x / T) (x / T)⁻¹ with hle | hle
        · rw [max_eq_right hle, Real.log_inv]; exact neg_le_abs _
        · rw [max_eq_left hle]; exact le_abs_self _
      linarith
    have h_lower : Real.log (f T) - Real.log (f x) ≤
        Real.log A + ρ * Real.log (T / x) + |Real.log (T / x)| := by
      have h1 : f T / f x ≤ A * (T / x) ^ ρ * max (T / x) (T / x)⁻¹ := by
        simpa only [Real.rpow_one, Real.rpow_neg_one] using h_lo
      have hlog := Real.log_le_log (div_pos hfT_pos hfx_pos) h1
      rw [Real.log_div hfT_pos.ne' hfx_pos.ne',
        Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos (div_pos hT hx_pos) ρ)).ne'
          (lt_max_of_lt_left (div_pos hT hx_pos)).ne',
        Real.log_mul hA.ne' (Real.rpow_pos_of_pos (div_pos hT hx_pos) ρ).ne',
        Real.log_rpow (div_pos hT hx_pos)] at hlog
      have hmax_log : Real.log (max (T / x) (T / x)⁻¹) ≤ |Real.log (T / x)| := by
        rcases le_total (T / x) (T / x)⁻¹ with hle | hle
        · rw [max_eq_right hle, Real.log_inv]; exact neg_le_abs _
        · rw [max_eq_left hle]; exact le_abs_self _
      linarith
    have h_log_div : |Real.log (x / T)| ≤ |Real.log x| + |Real.log T| := by
      rw [Real.log_div hx_pos.ne' hT.ne']
      exact abs_sub _ _
    have h_log_div' : |Real.log (T / x)| ≤ |Real.log T| + |Real.log x| := by
      rw [Real.log_div hT.ne' hx_pos.ne']
      exact abs_sub _ _
    have habs_logx : |Real.log x| = Real.log x := abs_of_nonneg (Real.log_nonneg hx1)
    have h_abs_fx : |Real.log (f x)| ≤ C + (|ρ| + 1) * Real.log x := by
      rw [abs_le]
      have hρ_xT : ρ * Real.log (x / T) ≤ |ρ| * |Real.log (x / T)| := by
        rw [← abs_mul]; exact le_abs_self _
      have hρ_Tx : ρ * Real.log (T / x) ≤ |ρ| * |Real.log (T / x)| := by
        rw [← abs_mul]; exact le_abs_self _
      have hA_le : Real.log A ≤ |Real.log A| := le_abs_self _
      have hfT_le : Real.log (f T) ≤ |Real.log (f T)| := le_abs_self _
      have hfT_neg : -Real.log (f T) ≤ |Real.log (f T)| := neg_le_abs _
      have h_mul_xT : |ρ| * |Real.log (x / T)| ≤ |ρ| * (|Real.log T| + Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith [h_log_div, habs_logx]) (abs_nonneg ρ)
      have h_mul_Tx : |ρ| * |Real.log (T / x)| ≤ |ρ| * (|Real.log T| + Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith [h_log_div', habs_logx]) (abs_nonneg ρ)
      constructor
      · have : -Real.log (f x) ≤ |Real.log (f T)| + |Real.log A| +
            (|ρ| + 1) * (|Real.log T| + Real.log x) := by
          linarith [h_lower, hρ_Tx, h_mul_Tx, h_log_div', habs_logx, hA_le, hfT_neg]
        dsimp only [C]; linarith
      · have : Real.log (f x) ≤ |Real.log (f T)| + |Real.log A| +
            (|ρ| + 1) * (|Real.log T| + Real.log x) := by
          linarith [h_upper, hρ_xT, h_mul_xT, h_log_div, habs_logx, hA_le, hfT_le]
        dsimp only [C]; linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx_pos δ)]
    exact div_le_div_of_nonneg_right h_abs_fx (Real.rpow_pos_of_pos hx_pos δ).le
  have hC_lim : Tendsto (fun x : ℝ ↦ C / x ^ δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)
  have hlog_lim : Tendsto (fun x : ℝ ↦ (|ρ| + 1) * Real.log x / x ^ δ) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.const_mul (|ρ| + 1)
    rw [mul_zero] at h
    exact h.congr fun x ↦ by ring
  have hsum : Tendsto (fun x : ℝ ↦ (C + (|ρ| + 1) * Real.log x) / x ^ δ) atTop (𝓝 0) := by
    simpa only [add_zero, add_div] using hC_lim.add hlog_lim
  exact squeeze_zero_norm' hbound hsum

/-- If `f` satisfies a two-variable Potter bound of index `ρ`, then `log (f x) / x → 0`
as `x → +∞` (de Haan–Ferreira Proposition B.1.9(i)). -/
theorem HasPotterBound.tendsto_log_div_id_atTop {f : ℝ → ℝ} {ρ : ℝ}
    (hf : HasPotterBound f ρ) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / x) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using hf.tendsto_log_div_rpow_atTop zero_lt_one

/-- For any Borel measurable regularly varying function `f` of index `ρ` and any `δ > 0`,
`log (f x) / x ^ δ → 0` as `x → +∞`. -/
theorem IsRegularlyVarying.tendsto_log_div_rpow_atTop {f : ℝ → ℝ} {ρ δ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / x ^ δ) atTop (𝓝 0) :=
  (hf.hasPotterBound hmeas).tendsto_log_div_rpow_atTop hδ

/-- For any Borel measurable regularly varying function `f` of index `ρ`,
`log (f x) / x → 0` as `x → +∞` (de Haan–Ferreira Proposition B.1.9(i)). -/
theorem IsRegularlyVarying.tendsto_log_div_id_atTop {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / x) atTop (𝓝 0) :=
  (hf.hasPotterBound hmeas).tendsto_log_div_id_atTop

/-- For any Borel measurable slowly varying function `L` and any `δ > 0`,
`log (L x) / x ^ δ → 0` as `x → +∞`. -/
theorem IsSlowlyVarying.tendsto_log_div_rpow_atTop {L : ℝ → ℝ} {δ : ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ Real.log (L x) / x ^ δ) atTop (𝓝 0) :=
  hL.isRegularlyVarying.tendsto_log_div_rpow_atTop hmeas hδ

/-- For any Borel measurable slowly varying function `L`, `log (L x) / x → 0` as `x → +∞`. -/
theorem IsSlowlyVarying.tendsto_log_div_id_atTop {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) :
    Tendsto (fun x : ℝ ↦ Real.log (L x) / x) atTop (𝓝 0) :=
  hL.isRegularlyVarying.tendsto_log_div_id_atTop hmeas

/-! ### 2. Equivalence Transfer -/

private lemma rv_tendsto_atTop_of_pos {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : 0 < ρ) :
    Tendsto f atTop atTop := by
  let L : ℝ → ℝ := fun x ↦ x ^ (-ρ) * f x
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
  have hL_meas : Measurable L := (measurable_id.pow_const (-ρ)).mul hmeas
  have h_prod : Tendsto (fun x : ℝ ↦ x ^ (ρ / 2) * (x ^ (ρ / 2) * L x)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hρ)).atTop_mul_atTop₀
      (hL.tendsto_rpow_mul_atTop hL_meas (half_pos hρ))
  refine h_prod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [L]
  have h1 : x ^ (ρ / 2) * (x ^ (ρ / 2) * (x ^ (-ρ) * f x)) =
      (x ^ (ρ / 2) * x ^ (ρ / 2) * x ^ (-ρ)) * f x := by ring
  rw [h1, ← Real.rpow_add hx, add_halves, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero,
    one_mul]

/-- If `f` is Borel measurable and regularly varying of index `ρ`, and `g₁ ~[l] g₂` with
`g₂ → +∞` along an arbitrary filter `l`, then `(f ∘ g₁) ~[l] (f ∘ g₂)`. -/
theorem IsRegularlyVarying.isEquivalent_comp_of_isEquivalent {ι : Type*} {l : Filter ι}
    {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f)
    {g₁ g₂ : ι → ℝ} (h12 : g₁ ~[l] g₂) (hg₂ : Tendsto g₂ l atTop) :
    (fun i ↦ f (g₁ i)) ~[l] (fun i ↦ f (g₂ i)) := by
  have hrat : Tendsto (fun i ↦ g₁ i / g₂ i) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg₂.eventually (eventually_gt_atTop 0) |>.mono
      fun _ h ↦ h.ne')).mp h12
  have h_unif := Metric.tendstoUniformlyOn_iff.mp
    (hf.tendstoUniformlyOn_div hmeas (by norm_num : (0 : ℝ) < 1 / 2) (b := 2))
  have h_pow : Tendsto (fun i ↦ (g₁ i / g₂ i) ^ ρ) l (𝓝 1) := by
    simpa only [Real.one_rpow] using hrat.rpow_const (Or.inl one_ne_zero)
  have h_diff : Tendsto (fun i ↦ f (g₁ i) / f (g₂ i) - (g₁ i / g₂ i) ^ ρ) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg₂.eventually (eventually_gt_atTop 0),
      hg₂.eventually (h_unif ε hε),
      hrat.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
      with i hg₂_pos huf hmem
    have hd := huf (g₁ i / g₂ i) hmem
    rw [div_mul_cancel₀ _ hg₂_pos.ne', Real.dist_eq, abs_sub_comm] at hd
    simpa only [Real.dist_eq, sub_zero] using hd
  refine isEquivalent_of_tendsto_one ?_
  simpa only [zero_add] using (h_diff.add h_pow).congr fun i ↦ by
    dsimp only [Pi.div_apply]; ring

/-! ### 3. Monotonicity, Regular Variation, and Eventually Monotone Generalized Inverses -/

/-- `generalizedInverse f` is monotone nondecreasing on `{y | ∃ x > 0, y ≤ f x}`. -/
theorem generalizedInverse_monotoneOn (f : ℝ → ℝ) :
    MonotoneOn (generalizedInverse f) {y : ℝ | ∃ x > (0 : ℝ), y ≤ f x} := by
  intro y₁ hy₁ y₂ hy₂ hy
  refine csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ hy₂ fun x hx ↦ ?_
  exact ⟨hx.1, hy.trans hx.2⟩

/-- If `f ∈ RV(ρ)` (`ρ > 0`) is Borel measurable and monotone on `(0, ∞)`, then
`generalizedInverse f ∈ RV(1 / ρ)` (de Haan–Ferreira Proposition B.1.9(viii)). -/
theorem IsRegularlyVarying.isRegularlyVarying_generalizedInverse {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : 0 < ρ)
    (hmono : MonotoneOn f (Ioi 0)) :
    IsRegularlyVarying (generalizedInverse f) (1 / ρ) :=
  hf.isRegularlyVarying_of_comp_isEquivalent_id hmeas hρ
    (hf.isAsymptoticInverseAtTop_generalizedInverse hρ hmono)

private noncomputable def clampedMonotone (f : ℝ → ℝ) (x₀ : ℝ) (x : ℝ) : ℝ :=
  if x < x₀ then f x₀ - 1 else f x

private lemma clampedMonotone_monotoneOn {f : ℝ → ℝ} {x₀ : ℝ}
    (hmono : MonotoneOn f (Ici x₀)) : MonotoneOn (clampedMonotone f x₀) (Ioi 0) := by
  intro x _ y _ hxy
  dsimp only [clampedMonotone]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact (sub_one_lt (f x₀)).le.trans (hmono le_rfl (not_lt.mp hy) (not_lt.mp hy))
  · exfalso; exact hx (hxy.trans_lt hy)
  · exact hmono (not_lt.mp hx) (not_lt.mp hy) hxy

/-- Asymptotic inversion for `generalizedInverse f` when `f` is regularly varying of index
`ρ > 0`, monotone on `[x₀, ∞)`, and bounded above on `(0, x₀)`. -/
theorem IsRegularlyVarying.isAsymptoticInverseAtTop_generalizedInverse_of_bddAbove
    {f : ℝ → ℝ} {ρ x₀ : ℝ} (hf : IsRegularlyVarying f ρ) (hρ : 0 < ρ)
    (hmono : MonotoneOn f (Ici x₀)) (hbdd : BddAbove (f '' Ioo 0 x₀)) :
    IsAsymptoticInverseAtTop f (generalizedInverse f) := by
  let g := clampedMonotone f x₀
  have hg_eq : g =ᶠ[atTop] f := eventually_atTop.mpr ⟨x₀, fun x hx ↦ by
    simp only [g, clampedMonotone, ite_eq_right (not_lt.mpr hx)]⟩
  have hg_rv : IsRegularlyVarying g ρ := hf.congr (hg_eq.mono fun _ h ↦ h.symm)
  have hinv_g := hg_rv.isAsymptoticInverseAtTop_generalizedInverse hρ
    (clampedMonotone_monotoneOn hmono)
  obtain ⟨M₀, hM₀⟩ := bddAbove_def.mp hbdd
  let M : ℝ := max (max M₀ (f x₀)) 0
  have hev : ∀ᶠ y in atTop, generalizedInverse f y = generalizedInverse g y := by
    filter_upwards [eventually_gt_atTop M] with y hy
    rw [generalizedInverse_def, generalizedInverse_def]
    congr 1; ext x
    refine and_congr_right fun hx_pos ↦ ?_
    by_cases hxx₀ : x < x₀
    · have hfx_le : f x ≤ M₀ := hM₀ (f x) (mem_image_of_mem f ⟨hx_pos, hxx₀⟩)
      have hgx_le : g x = f x₀ - 1 := ite_eq_left hxx₀
      have h1 : f x < y :=
        hfx_le.trans_lt (((le_max_left M₀ (f x₀)).trans (le_max_left _ 0)).trans_lt hy)
      have h2 : g x < y := by
        have hfx₀_le : f x₀ ≤ M := (le_max_right M₀ (f x₀)).trans (le_max_left _ 0)
        linarith [hgx_le]
      exact iff_of_false h1.not_ge h2.not_ge
    · simp only [g, clampedMonotone, ite_eq_right hxx₀]
  refine ⟨hinv_g.1.congr' (hev.mono fun _ h ↦ h.symm), ?_⟩
  refine hinv_g.2.congr_left ?_
  filter_upwards [hev, hinv_g.1.eventually (eventually_ge_atTop x₀)] with y hy hgx
  rw [hy]
  dsimp only [g, clampedMonotone]
  exact ite_eq_right (not_lt.mpr hgx)

/-- Regular variation of `generalizedInverse f` of index `1 / ρ` when `f ∈ RV(ρ)` (`ρ > 0`) is
Borel measurable, monotone on `[x₀, ∞)`, and bounded above on `(0, x₀)`. -/
theorem IsRegularlyVarying.isRegularlyVarying_generalizedInverse_of_bddAbove
    {f : ℝ → ℝ} {ρ x₀ : ℝ} (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f)
    (hρ : 0 < ρ) (hmono : MonotoneOn f (Ici x₀))
    (hbdd : BddAbove (f '' Ioo 0 x₀)) :
    IsRegularlyVarying (generalizedInverse f) (1 / ρ) :=
  hf.isRegularlyVarying_of_comp_isEquivalent_id hmeas hρ
    (hf.isAsymptoticInverseAtTop_generalizedInverse_of_bddAbove hρ hmono hbdd)

/-- Two-sided asymptotic inverse property: if `f ∈ RV(ρ)` (`ρ > 0`) is Borel measurable and `g` is
a right asymptotic inverse (`IsAsymptoticInverseAtTop f g`), then `g (f x) ~ x` as `x → +∞`. -/
theorem IsRegularlyVarying.isAsymptoticInverse_left {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : 0 < ρ)
    (hinv : IsAsymptoticInverseAtTop f g) :
    (fun x ↦ g (f x)) ~[atTop] id := by
  have hf_top : Tendsto f atTop atTop := rv_tendsto_atTop_of_pos hf hmeas hρ
  have hcomp : (fun x ↦ f (g (f x))) ~[atTop] f := hinv.2.comp_tendsto hf_top
  exact hf.isEquivalent_of_comp_isEquivalent hmeas hρ.ne'
    (hinv.1.comp hf_top) tendsto_id hcomp

/-! ### 4. Benchmarks and Sharpness Witnesses -/

/-- Non-vacuity witness: `x ↦ x * log (x + 2)` is regularly varying of index `1` and satisfies
`log (x * log (x + 2)) / x → 0` as `x → +∞`. -/
theorem exists_tendsto_log_div_id_atTop_non_const :
    ∃ f : ℝ → ℝ, IsRegularlyVarying f 1 ∧
      Tendsto (fun x : ℝ ↦ Real.log (f x) / x) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.log (x + 2)
  have hlog_sv : IsSlowlyVarying (fun x ↦ Real.log (x + 2)) := by
    refine isSlowlyVarying_log.of_isEquivalent (isEquivalent_of_tendsto_one ?_)
    have hlim : Tendsto (fun x : ℝ ↦ 1 + Real.log (1 + 2 / x) / Real.log x) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun x : ℝ ↦ 1 + (2 : ℝ) / x) atTop (𝓝 1) := by
        simpa only [add_zero, id_eq] using
          (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
      have h12 : Tendsto (fun x : ℝ ↦ Real.log (1 + 2 / x)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at h12
      simpa only [add_zero] using tendsto_const_nhds.add (h12.div_atTop Real.tendsto_log_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hadd_pos : 0 < 1 + 2 / x := by positivity
    dsimp only [Pi.div_apply]
    rw [show x + 2 = x * (1 + 2 / x) by field_simp [hx_pos.ne'],
      Real.log_mul hx_pos.ne' hadd_pos.ne', add_div, div_self (Real.log_pos hx).ne']
  have hrv : IsRegularlyVarying f 1 := by
    simpa only [Real.rpow_one] using hlog_sv.rpow_mul 1
  have hmeas : Measurable f :=
    measurable_id.mul (Real.measurable_log.comp (measurable_id.add measurable_const))
  exact ⟨f, hrv, hrv.tendsto_log_div_id_atTop hmeas⟩

/-- Sharpness witness: `Real.exp` violates `log (f x) / x → 0` (since `log (exp x) / x = 1`),
consistent with `not_hasPotterBound_exp`. -/
theorem not_tendsto_log_div_id_exp :
    ¬ Tendsto (fun x : ℝ ↦ Real.log (Real.exp x) / x) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    rw [Real.log_exp, div_self hx.ne']
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)

end Asymptotics
