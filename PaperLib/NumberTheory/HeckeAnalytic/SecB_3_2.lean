module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_2.RectangleResidue
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_2.SlowGrowth
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_2.UniformlySchwartz

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# The Asymptotic Residue Theorem on Vertical Strips

This module proves the Asymptotic Residue Theorem on an open vertical strip
`Complex.HadamardThreeLines.verticalStrip a b = {s : ℂ | a < s.re ∧ s.re < b}` together with its
supporting infrastructure for uniformly Schwartz holomorphic weights `Φ`, meromorphic functions `f`
with slow growth near their poles, and rectangular contour residue decompositions.

Given:
* `a < b` and `f` meromorphic on `verticalStrip a b` with `HasSlowGrowthNearPolesAlong f a b T`,
* `[a, b] ⊂ (a', b')` and `Φ` uniformly Schwartz on `verticalStrip a' b'`,
* `ε₁, ε₂ > 0` with `a + ε₁ < b - ε₂` and no poles of `f` on the vertical lines
  `Re s = a + ε₁` and `Re s = b - ε₂`,

let `U_k = Ioo (a + ε₁) (b - ε₂) ×ℂ Ioo (-T k) (T k)` be the open rectangle enclosed by the
expanding contour of height `2 * T k`. Then:

1. **General-order Asymptotic Residue Theorem** (`Complex.asymptoticResidueTheorem`):
   the product `y ↦ Φ (σ + y I) * f (σ + y I)` is absolutely integrable along both vertical lines
   `σ ∈ {a + ε₁, b - ε₂}`, and as `k → ∞` the finite residue sum
   `∑ ρ ∈ openRectPoles f ((a + ε₁) - T k * I) ((b - ε₂) + T k * I), residue (fun s ↦ Φ s * f s) ρ`
   converges to
   `-((2 * Real.pi)⁻¹) * (∫ y : ℝ, Φ ((a + ε₁) + y I) * f ((a + ε₁) + y I)) +`
   `((2 * Real.pi)⁻¹) * (∫ y : ℝ, Φ ((b - ε₂) + y I) * f ((b - ε₂) + y I))`
   (equivalently `-(2πi)⁻¹ ∫_{a+ε₁-i∞}^{a+ε₁+i∞} Φ f ds + (2πi)⁻¹ ∫_{b-ε₂-i∞}^{b-ε₂+i∞} Φ f ds`).
   We package both the limit existence (`∃ L, Tendsto ...`) and the exact limit identity, together
   with `∑ᶠ`-indexed and `|k| → +∞` (`k : ℤ`) forms.
2. **Simple-pole specialization** (`Complex.asymptoticResidueTheorem_of_neg_one_le`):
   when `-1 ≤ meromorphicOrderAt f ρ` throughout the open strip `Ioo (a + ε₁) (b - ε₂) ×ℂ univ`
   (in particular for logarithmic derivatives `L'/L`), each summand simplifies to
   `Φ ρ * residue f ρ`.

## Main declarations

* `Complex.asymptoticResidueTheorem`,
  `Complex.asymptoticResidueTheorem_exists_limit`,
  `Complex.asymptoticResidueTheorem_of_Icc_subset`,
  `Complex.asymptoticResidueTheorem_int_abs`,
  `Complex.asymptoticResidueTheorem_finsum`: general-order asymptotic residue theorem (arbitrary
  pole orders) in `Tendsto`, limit-existence, `[a, b] ⊂ (a', b')`, `|k| → +∞` (`k : ℤ`), and
  `∑ᶠ` forms.
* `Complex.asymptoticResidueTheorem_of_neg_one_le`,
  `Complex.asymptoticResidueTheorem_of_neg_one_le_exists_limit`,
  `Complex.asymptoticResidueTheorem_of_neg_one_le_of_Icc_subset`,
  `Complex.asymptoticResidueTheorem_of_neg_one_le_int_abs`: simple-pole form of the asymptotic
  residue theorem.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Complex

/-! ### Auxiliary Lemmas for Expanding Rectangles -/

private lemma rectangle_corners_subset_verticalStrip {a b c d h : ℝ}
    (hc : a < c) (hd : d < b) (hcd : c ≤ d) :
    Rectangle ((c : ℂ) + ((-h : ℝ) : ℂ) * I) ((d : ℂ) + (h : ℂ) * I) ⊆
      HadamardThreeLines.verticalStrip a b := by
  intro s hs
  have hre : s.re ∈ Icc c d := by
    rw [← Set.uIcc_of_le hcd]
    simpa [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] using hs.1
  exact ⟨lt_of_lt_of_le hc hre.1, lt_of_le_of_lt hre.2 hd⟩

private lemma two_pi_I_inv_mul_I_mul (v : ℂ) :
    (2 * Real.pi * I)⁻¹ * (I * v) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * v := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : I ≠ 0 := I_ne_zero
  rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; ring]
  field_simp

private lemma verticalStrip_mono_openRectPoles_corners {f : ℂ → ℂ} {a b c d : ℝ}
    (hc : a < c) (hd : d < b) (hcd : c < d) {T : ℕ → ℝ} {k : ℕ}
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((c : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((d : ℂ) + (t : ℂ) * I)) :
    let z := (c : ℂ) + ((-T k : ℝ) : ℂ) * I
    let w := (d : ℂ) + (T k : ℂ) * I
    z.re < w.re ∧ z.im < w.im ∧ Rectangle z w ⊆ HadamardThreeLines.verticalStrip a b ∧
      ∀ ζ ∈ frontier (Rectangle z w), 0 ≤ meromorphicOrderAt f ζ := by
  dsimp only
  have hre : ((c : ℂ) + ((-T k : ℝ) : ℂ) * I).re < ((d : ℂ) + (T k : ℂ) * I).re := by
    simpa using hcd
  have him : ((c : ℂ) + ((-T k : ℝ) : ℂ) * I).im < ((d : ℂ) + (T k : ℂ) * I).im := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    linarith [hf_slow.zero_lt k]
  have hrect_sub := rectangle_corners_subset_verticalStrip hc hd hcd.le (h := T k)
  refine ⟨hre, him, hrect_sub, fun ζ hζ ↦ ?_⟩
  have hζ_mem : ζ ∈ HadamardThreeLines.verticalStrip a b :=
    hrect_sub ((isClosed_rectangle _ _).frontier_subset hζ)
  rw [frontier_rectangle] at hζ
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add, mem_union, mem_reProdIm, mem_insert_iff,
    mem_singleton_iff] at hζ
  rcases hζ with ⟨_, him_ζ⟩ | ⟨hre_ζ, _⟩
  · exact hf_slow.pole_free_horizontal k hζ_mem (Or.symm him_ζ)
  · have hζ_eq : ∀ σ : ℝ, ζ.re = σ → ζ = (σ : ℂ) + (ζ.im : ℂ) * I := fun σ hσ ↦ by
      apply Complex.ext <;> simp [hσ]
    rcases hre_ζ with hcζ | hdζ
    · rw [hζ_eq c hcζ]
      exact hno_left ζ.im
    · rw [hζ_eq d hdζ]
      exact hno_right ζ.im

/-! ### General-Order Asymptotic Residue Theorem -/

/-- **Asymptotic Residue Theorem (arbitrary pole orders)**.
Let `a < b` be real numbers, `f : ℂ → ℂ` be meromorphic on `verticalStrip a b` with slow growth
near poles witnessed by `T : ℕ → ℝ`, `a' < a` and `b < b'`, and `Φ : ℂ → ℂ` be uniformly Schwartz
on `verticalStrip a' b'`. For any `ε₁, ε₂ > 0` with `a + ε₁ < b - ε₂` such that `f` has no poles
along the vertical lines `Re s = a + ε₁` and `Re s = b - ε₂`:
1. `t ↦ Φ ((a + ε₁) + t I) * f ((a + ε₁) + t I)` and
   `t ↦ Φ ((b - ε₂) + t I) * f ((b - ε₂) + t I)` are both Bochner integrable on `ℝ`;
2. as `k → ∞`, the residue sum over
   `openRectPoles f ((a + ε₁) - T k * I) ((b - ε₂) + T k * I)` converges to
   `-((2π)⁻¹ ∫ y, Φ ((a + ε₁) + y I) f ((a + ε₁) + y I)) +`
   `((2π)⁻¹ ∫ y, Φ ((b - ε₂) + y I) f ((b - ε₂) + y I))`. -/
public theorem asymptoticResidueTheorem
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) :
    Integrable
        (fun t : ℝ ↦
          Φ (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I) * f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Integrable
        (fun t : ℝ ↦
          Φ (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I) * f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f
              (((a + ε₁ : ℝ) : ℂ) + ((-T k : ℝ) : ℂ) * I) (((b - ε₂ : ℝ) : ℂ) + (T k : ℂ) * I),
            TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
        atTop
        (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) := by
  set c : ℝ := a + ε₁
  set d : ℝ := b - ε₂
  have hc_ab : c ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hd_ab : d ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hint_left :
      Integrable (fun t : ℝ ↦ Φ ((c : ℂ) + (t : ℂ) * I) * f ((c : ℂ) + (t : ℂ) * I)) :=
    integrable_mul_verticalLine ha' hb' hΦ hf_mero hf_slow hc_ab hno_left
  have hint_right :
      Integrable (fun t : ℝ ↦ Φ ((d : ℂ) + (t : ℂ) * I) * f ((d : ℂ) + (t : ℂ) * I)) :=
    integrable_mul_verticalLine ha' hb' hΦ hf_mero hf_slow hd_ab hno_right
  refine ⟨hint_left, hint_right, ?_⟩
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  have hΦ_an : ∀ h : ℝ,
      AnalyticOnNhd ℂ Φ (Rectangle ((c : ℂ) + ((-h : ℝ) : ℂ) * I) ((d : ℂ) + (h : ℂ) * I)) :=
    fun h s hs ↦ hΦ.analyticAt (by
      have hs' := rectangle_corners_subset_verticalStrip hc_ab.1 hd_ab.2 hstrip.le (h := h) hs
      exact ⟨lt_trans ha' hs'.1, lt_trans hs'.2 hb'⟩)
  have hedge : ∀ k : ℕ,
      ∑ ρ ∈ TauCeti.Contour.openRectPoles f
          ((c : ℂ) + ((-T k : ℝ) : ℂ) * I) ((d : ℂ) + (T k : ℂ) * I),
          TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ =
        ((-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ in -T k..T k, Φ ((c : ℂ) + (y : ℂ) * I) * f ((c : ℂ) + (y : ℂ) * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ in -T k..T k, Φ ((d : ℂ) + (y : ℂ) * I) * f ((d : ℂ) + (y : ℂ) * I)) -
          (2 * Real.pi * I)⁻¹ *
            ∫ x : ℝ in c..d, Φ ((x : ℂ) + (T k : ℂ) * I) * f ((x : ℂ) + (T k : ℂ) * I)) +
          (2 * Real.pi * I)⁻¹ *
            ∫ x : ℝ in c..d,
              Φ ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) := by
    intro k
    obtain ⟨hre, him, hrect_sub, hno_fr⟩ :=
      verticalStrip_mono_openRectPoles_corners hc_ab.1 hd_ab.2 hstrip hf_slow
        hno_left hno_right (k := k)
    have hrect := TauCeti.Contour.integral_rectBoundary_mul_edges_eq_sum_residue
      hre him hopen hrect_sub (hΦ_an (T k)) hf_mero hno_fr
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add] at hrect
    rw [← hrect, two_pi_I_inv_mul_I_mul, two_pi_I_inv_mul_I_mul]
  have hlim_left : Tendsto
      (fun k : ℕ ↦ -(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ in -T k..T k, Φ ((c : ℂ) + (y : ℂ) * I) * f ((c : ℂ) + (y : ℂ) * I)))
      atTop
      (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((c : ℂ) + (y : ℂ) * I) * f ((c : ℂ) + (y : ℂ) * I)))) :=
    ((intervalIntegral_tendsto_integral hint_left
      (tendsto_neg_atTop_atBot.comp hf_slow.tendsto_atTop) hf_slow.tendsto_atTop).const_mul
      _).neg
  have hlim_right : Tendsto
      (fun k : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ in -T k..T k, Φ ((d : ℂ) + (y : ℂ) * I) * f ((d : ℂ) + (y : ℂ) * I))
      atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((d : ℂ) + (y : ℂ) * I) * f ((d : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hint_right
      (tendsto_neg_atTop_atBot.comp hf_slow.tendsto_atTop) hf_slow.tendsto_atTop).const_mul _
  have hlim_top : Tendsto
      (fun k : ℕ ↦ (2 * Real.pi * I)⁻¹ *
        ∫ x : ℝ in c..d, Φ ((x : ℂ) + (T k : ℂ) * I) * f ((x : ℂ) + (T k : ℂ) * I))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (horizontalIntegral_tendsto_zero_top ha' hb' hΦ hf_slow hc_ab.1 hd_ab.2 hstrip.le).const_mul
        (2 * Real.pi * I)⁻¹
  have hlim_bot : Tendsto
      (fun k : ℕ ↦ (2 * Real.pi * I)⁻¹ *
        ∫ x : ℝ in c..d,
          Φ ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (horizontalIntegral_tendsto_zero_bot ha' hb' hΦ hf_slow hc_ab.1 hd_ab.2 hstrip.le).const_mul
        (2 * Real.pi * I)⁻¹
  have hcomb := ((hlim_left.add hlim_right).sub hlim_top).add hlim_bot
  simp only [sub_zero, add_zero] at hcomb
  exact hcomb.congr fun k ↦ (hedge k).symm

/-- Limit-existence form of `Complex.asymptoticResidueTheorem`, holding for meromorphic functions
of arbitrary pole order. -/
public theorem asymptoticResidueTheorem_exists_limit
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) :
    ∃ L : ℂ,
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f
              (((a + ε₁ : ℝ) : ℂ) + ((-T k : ℝ) : ℂ) * I) (((b - ε₂ : ℝ) : ℂ) + (T k : ℂ) * I),
            TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
        atTop (𝓝 L) :=
  ⟨_, (asymptoticResidueTheorem ha' hb' hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right).2.2⟩

/-- Variant of `Complex.asymptoticResidueTheorem` phrased with `[a, b] ⊂ (a', b')`
(`Icc a b ⊆ Ioo a' b'` and `a ≤ b`), matching the strip inclusion hypothesis literally. -/
theorem asymptoticResidueTheorem_of_Icc_subset
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (hab : a ≤ b) (ha'b' : Icc a b ⊆ Ioo a' b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) :
    Integrable
        (fun t : ℝ ↦
          Φ (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I) * f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Integrable
        (fun t : ℝ ↦
          Φ (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I) * f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f
              (((a + ε₁ : ℝ) : ℂ) + ((-T k : ℝ) : ℂ) * I) (((b - ε₂ : ℝ) : ℂ) + (T k : ℂ) * I),
            TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
        atTop
        (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) :=
  asymptoticResidueTheorem (ha'b' ⟨le_rfl, hab⟩).1 (ha'b' ⟨hab, le_rfl⟩).2
    hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right

/-- `∑ᶠ`-indexed version of `Complex.asymptoticResidueTheorem`, summing over
`ρ ∈ Ioo (a + ε₁) (b - ε₂) ×ℂ Ioo (-T k) (T k)`. -/
theorem asymptoticResidueTheorem_finsum
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) :
    Tendsto
      (fun k : ℕ ↦
        ∑ᶠ ρ ∈ Ioo (a + ε₁) (b - ε₂) ×ℂ Ioo (-T k) (T k),
          TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
      atTop
      (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
              f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
              f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) := by
  have hmain :=
    (asymptoticResidueTheorem ha' hb' hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right).2.2
  refine hmain.congr fun k ↦ ?_
  have hrect := rectangle_corners_subset_verticalStrip
    (show a < a + ε₁ by linarith) (show b - ε₂ < b by linarith) hstrip.le (h := T k)
  have hsum := TauCeti.Contour.sum_openRectPoles_eq_finsum hf_mero hrect
    (fun ρ ↦ TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
    fun ρ hρ hnonneg ↦ by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add] at hρ
      have hρ_strip : ρ ∈ HadamardThreeLines.verticalStrip a b :=
        ⟨lt_trans (by linarith) hρ.1.1, lt_trans hρ.1.2 (by linarith)⟩
      have hρ_a'b' : ρ ∈ HadamardThreeLines.verticalStrip a' b' :=
        ⟨lt_trans ha' hρ_strip.1, lt_trans hρ_strip.2 hb'⟩
      have hord : 0 ≤ meromorphicOrderAt (fun s ↦ Φ s * f s) ρ := by
        change 0 ≤ meromorphicOrderAt (Φ * f) ρ
        rw [meromorphicOrderAt_mul (hΦ.analyticAt hρ_a'b').meromorphicAt (hf_mero ρ hρ_strip)]
        exact add_nonneg (hΦ.analyticAt hρ_a'b').meromorphicOrderAt_nonneg hnonneg
      exact TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hord
  simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add] using hsum

/-- `|k| → +∞` (`k : ℤ` via `Int.natAbs`) version of `Complex.asymptoticResidueTheorem`,
matching the indexing in manuscript `(B.3.2.1)`–`(B.3.2.2)`. -/
theorem asymptoticResidueTheorem_int_abs
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) :
    Tendsto
      (fun k : ℤ ↦
        ∑ ρ ∈ TauCeti.Contour.openRectPoles f
            (((a + ε₁ : ℝ) : ℂ) + ((-T k.natAbs : ℝ) : ℂ) * I)
            (((b - ε₂ : ℝ) : ℂ) + (T k.natAbs : ℂ) * I),
          TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
      (comap Int.natAbs atTop)
      (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
              f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
              f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) := by
  have hmain :=
    (asymptoticResidueTheorem ha' hb' hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right).2.2
  exact hmain.comp (tendsto_id.comp tendsto_comap)

/-! ### Simple-Pole Specialization (`-1 ≤ meromorphicOrderAt f ρ`) -/

private lemma residue_sum_eq_mul_of_neg_one_le
    {Φ f : ℂ → ℂ} {a b a' b' c d h : ℝ}
    (ha' : a' < a) (hb' : b < b') (hc : a < c) (hd : d < b) (hcd : c ≤ d)
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hsimple : ∀ ρ ∈ Ioo c d ×ℂ (univ : Set ℝ), -1 ≤ meromorphicOrderAt f ρ) :
    ∑ ρ ∈ TauCeti.Contour.openRectPoles f ((c : ℂ) + ((-h : ℝ) : ℂ) * I) ((d : ℂ) + (h : ℂ) * I),
        TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ =
      ∑ ρ ∈ TauCeti.Contour.openRectPoles f ((c : ℂ) + ((-h : ℝ) : ℂ) * I) ((d : ℂ) + (h : ℂ) * I),
        Φ ρ * TauCeti.Contour.residue f ρ := by
  have hrect := rectangle_corners_subset_verticalStrip hc hd hcd (h := h)
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hρ_open := ((TauCeti.Contour.mem_openRectPoles_iff hf_mero hrect).1 hρ).1
  have hρ_strip : ρ ∈ HadamardThreeLines.verticalStrip a b :=
    hrect ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hρ_open.1),
      Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hρ_open.2)⟩
  have hρ_a'b' : ρ ∈ HadamardThreeLines.verticalStrip a' b' :=
    ⟨lt_trans ha' hρ_strip.1, lt_trans hρ_strip.2 hb'⟩
  have hρ_vert : ρ ∈ Ioo c d ×ℂ (univ : Set ℝ) := by
    refine ⟨?_, trivial⟩
    simpa [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] using hρ_open.1
  exact TauCeti.Contour.residue_mul_of_analyticAt_of_neg_one_le
    (hΦ.analyticAt hρ_a'b') (hf_mero ρ hρ_strip) (hsimple ρ hρ_vert)

/-- **Theorem B.3.2.1 (Asymptotic Residue Theorem, at most simple poles)**, matching manuscript
equations `(B.3.2.1)`–`(B.3.2.2)`. When `f` has at most simple poles throughout the open substrip
`Ioo (a + ε₁) (b - ε₂) ×ℂ univ`, each residue `residue (fun s ↦ Φ s * f s) ρ` simplifies to
`Φ ρ * residue f ρ`. -/
theorem asymptoticResidueTheorem_of_neg_one_le
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I))
    (hsimple : ∀ ρ ∈ Ioo (a + ε₁) (b - ε₂) ×ℂ (univ : Set ℝ), -1 ≤ meromorphicOrderAt f ρ) :
    Integrable
        (fun t : ℝ ↦
          Φ (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I) * f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Integrable
        (fun t : ℝ ↦
          Φ (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I) * f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f
              (((a + ε₁ : ℝ) : ℂ) + ((-T k : ℝ) : ℂ) * I) (((b - ε₂ : ℝ) : ℂ) + (T k : ℂ) * I),
            Φ ρ * TauCeti.Contour.residue f ρ)
        atTop
        (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) := by
  obtain ⟨hL, hR, hlim⟩ :=
    asymptoticResidueTheorem ha' hb' hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right
  refine ⟨hL, hR, hlim.congr fun k ↦ ?_⟩
  exact residue_sum_eq_mul_of_neg_one_le ha' hb' (by linarith) (by linarith) hstrip.le
    hΦ hf_mero hsimple

/-- Limit-existence form of `Complex.asymptoticResidueTheorem_of_neg_one_le` (part (1) of
Theorem B.3.2.1 in the simple-pole case). -/
theorem asymptoticResidueTheorem_of_neg_one_le_exists_limit
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I))
    (hsimple : ∀ ρ ∈ Ioo (a + ε₁) (b - ε₂) ×ℂ (univ : Set ℝ), -1 ≤ meromorphicOrderAt f ρ) :
    ∃ L : ℂ,
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f
              (((a + ε₁ : ℝ) : ℂ) + ((-T k : ℝ) : ℂ) * I) (((b - ε₂ : ℝ) : ℂ) + (T k : ℂ) * I),
            Φ ρ * TauCeti.Contour.residue f ρ)
        atTop (𝓝 L) :=
  ⟨_, (asymptoticResidueTheorem_of_neg_one_le ha' hb' hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left
    hno_right hsimple).2.2⟩

/-- Variant of `Complex.asymptoticResidueTheorem_of_neg_one_le` phrased with
`[a, b] ⊂ (a', b')`. -/
theorem asymptoticResidueTheorem_of_neg_one_le_of_Icc_subset
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (hab : a ≤ b) (ha'b' : Icc a b ⊆ Ioo a' b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I))
    (hsimple : ∀ ρ ∈ Ioo (a + ε₁) (b - ε₂) ×ℂ (univ : Set ℝ), -1 ≤ meromorphicOrderAt f ρ) :
    Integrable
        (fun t : ℝ ↦
          Φ (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I) * f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Integrable
        (fun t : ℝ ↦
          Φ (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I) * f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f
              (((a + ε₁ : ℝ) : ℂ) + ((-T k : ℝ) : ℂ) * I) (((b - ε₂ : ℝ) : ℂ) + (T k : ℂ) * I),
            Φ ρ * TauCeti.Contour.residue f ρ)
        atTop
        (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
                f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) :=
  asymptoticResidueTheorem_of_neg_one_le (ha'b' ⟨le_rfl, hab⟩).1 (ha'b' ⟨hab, le_rfl⟩).2
    hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right hsimple

/-- `|k| → +∞` (`k : ℤ` via `Int.natAbs`) version of
`Complex.asymptoticResidueTheorem_of_neg_one_le`. -/
theorem asymptoticResidueTheorem_of_neg_one_le_int_abs
    {Φ f : ℂ → ℂ} {a b a' b' ε₁ ε₂ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hstrip : a + ε₁ < b - ε₂)
    (hno_left : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((a + ε₁ : ℝ) : ℂ) + (t : ℂ) * I))
    (hno_right : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (((b - ε₂ : ℝ) : ℂ) + (t : ℂ) * I))
    (hsimple : ∀ ρ ∈ Ioo (a + ε₁) (b - ε₂) ×ℂ (univ : Set ℝ), -1 ≤ meromorphicOrderAt f ρ) :
    Tendsto
      (fun k : ℤ ↦
        ∑ ρ ∈ TauCeti.Contour.openRectPoles f
            (((a + ε₁ : ℝ) : ℂ) + ((-T k.natAbs : ℝ) : ℂ) * I)
            (((b - ε₂ : ℝ) : ℂ) + (T k.natAbs : ℂ) * I),
          Φ ρ * TauCeti.Contour.residue f ρ)
      (comap Int.natAbs atTop)
      (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, Φ (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I) *
              f (((a + ε₁ : ℝ) : ℂ) + (y : ℂ) * I)) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, Φ (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I) *
              f (((b - ε₂ : ℝ) : ℂ) + (y : ℂ) * I))) := by
  have hmain := asymptoticResidueTheorem_int_abs
    ha' hb' hΦ hf_mero hf_slow hε₁ hε₂ hstrip hno_left hno_right
  refine hmain.congr fun k ↦ ?_
  exact residue_sum_eq_mul_of_neg_one_le ha' hb' (by linarith) (by linarith) hstrip.le
    hΦ hf_mero hsimple

/-! ### Non-Vacuity Witness and Hypothesis-Sharpness Counterexample -/

private lemma analyticAt_inv_cexp_two_pi_sub_one_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    AnalyticAt ℂ (fun s : ℂ ↦ (Complex.exp (2 * Real.pi * s) - 1)⁻¹) z := by
  have hne : Complex.exp (2 * Real.pi * z) - 1 ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0)
    have hre := congrArg Complex.re hm
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      mul_im, zero_mul, add_zero, intCast_re, I_re, intCast_im, I_im] at hre
    exact hz (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (by simpa [mul_zero] using hre))
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (2 * Real.pi * s) - 1) z := by fun_prop
  exact hsub.inv hne

/-- **Non-vacuity witness** for `Complex.asymptoticResidueTheorem`: on `verticalStrip (-1) 1`
with `a' = -2`, `b' = 2`, `ε₁ = ε₂ = 1 / 2`, `Φ(s) = exp (s ^ 2)`, `f(s) = (exp (2πs) - 1)⁻¹`, and
`T k = k + 1 / 2`, all hypotheses of `Complex.asymptoticResidueTheorem` hold jointly, giving the
concrete limit formula for the residues over `i ℤ`. -/
theorem asymptoticResidueTheorem_witness_cexp_sq :
    let Φ : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2)
    let f : ℂ → ℂ := fun s ↦ (Complex.exp (2 * Real.pi * s) - 1)⁻¹
    let T : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 / 2
    Integrable (fun t : ℝ ↦ Φ ((-1 / 2 : ℝ) + (t : ℂ) * I) * f ((-1 / 2 : ℝ) + (t : ℂ) * I)) ∧
      Integrable (fun t : ℝ ↦ Φ ((1 / 2 : ℝ) + (t : ℂ) * I) * f ((1 / 2 : ℝ) + (t : ℂ) * I)) ∧
      Tendsto
        (fun k : ℕ ↦
          ∑ ρ ∈ TauCeti.Contour.openRectPoles f ((-1 / 2 : ℝ) + ((-T k : ℝ) : ℂ) * I)
              ((1 / 2 : ℝ) + (T k : ℂ) * I),
            TauCeti.Contour.residue (fun s ↦ Φ s * f s) ρ)
        atTop
        (𝓝 (-(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ ((-1 / 2 : ℝ) + (y : ℂ) * I) * f ((-1 / 2 : ℝ) + (y : ℂ) * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, Φ ((1 / 2 : ℝ) + (y : ℂ) * I) * f ((1 / 2 : ℝ) + (y : ℂ) * I))) := by
  dsimp only
  have hno_l : ∀ t : ℝ, 0 ≤ meromorphicOrderAt
      (fun s : ℂ ↦ (Complex.exp (2 * Real.pi * s) - 1)⁻¹)
      (((-1 + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := fun _ ↦
    (analyticAt_inv_cexp_two_pi_sub_one_of_re_ne_zero
      (by norm_num [add_re])).meromorphicOrderAt_nonneg
  have hno_r : ∀ t : ℝ, 0 ≤ meromorphicOrderAt
      (fun s : ℂ ↦ (Complex.exp (2 * Real.pi * s) - 1)⁻¹)
      (((1 - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := fun _ ↦
    (analyticAt_inv_cexp_two_pi_sub_one_of_re_ne_zero
      (by norm_num [add_re])).meromorphicOrderAt_nonneg
  have hmain := asymptoticResidueTheorem
    (Φ := fun s : ℂ ↦ Complex.exp (s ^ 2))
    (f := fun s : ℂ ↦ (Complex.exp (2 * Real.pi * s) - 1)⁻¹)
    (a := -1) (b := 1) (a' := -2) (b' := 2) (ε₁ := 1 / 2) (ε₂ := 1 / 2)
    (T := fun k : ℕ ↦ (k : ℝ) + 1 / 2)
    (by norm_num) (by norm_num)
    (isUniformlySchwartzOnStrip_cexp_sq (-2) 2)
    (fun z _ ↦ by fun_prop)
    hasSlowGrowthNearPoles_inv_cexp_two_pi_sub_one
    (by norm_num) (by norm_num) (by norm_num)
    hno_l hno_r
  simpa only [show (-1 + 1 / 2 : ℝ) = -1 / 2 by norm_num,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using hmain

/-- **Sharpness of the simple-pole hypothesis** in `Complex.asymptoticResidueTheorem_of_neg_one_le`:
for the double-pole slow-growth function `f(s) = (s ^ 2)⁻¹` on `verticalStrip (-1) 1` and the
uniformly Schwartz weight `Φ(s) = (s + 1) * exp (s ^ 2)`, the true residue
`residue (Φ * f) 0` equals `1` (as summed by `Complex.asymptoticResidueTheorem`), whereas
`Φ 0 * residue f 0 = 0`, showing why `-1 ≤ meromorphicOrderAt f ρ` cannot be dropped in the
`Φ ρ * residue f ρ` form. -/
theorem residue_mul_ne_of_double_pole :
    let Φ : ℂ → ℂ := fun s ↦ (s + 1) * Complex.exp (s ^ 2)
    let f : ℂ → ℂ := fun s ↦ (s ^ 2)⁻¹
    IsUniformlySchwartzOnStrip Φ (-2) 2 ∧
      HasSlowGrowthNearPolesAlong f (-1) 1 (fun k : ℕ ↦ (k : ℝ) + 1) ∧
      TauCeti.Contour.residue (fun s ↦ Φ s * f s) 0 = 1 ∧
      Φ 0 * TauCeti.Contour.residue f 0 = 0 ∧
      TauCeti.Contour.residue (fun s ↦ Φ s * f s) 0 ≠ Φ 0 * TauCeti.Contour.residue f 0 := by
  dsimp only
  set Φ : ℂ → ℂ := fun s ↦ (s + 1) * Complex.exp (s ^ 2)
  set f : ℂ → ℂ := fun s ↦ (s ^ 2)⁻¹
  have hΦ : IsUniformlySchwartzOnStrip Φ (-2) 2 := by
    have hp := isUniformlySchwartzOnStrip_polynomial_mul_cexp_sq
      (Polynomial.X + Polynomial.C 1) (-2) 2
    exact hp.congr fun s _ ↦ by simp [Φ]
  have hΦ_an : AnalyticAt ℂ Φ 0 := by fun_prop
  have hfg : f =ᶠ[𝓝[≠] 0] fun z : ℂ ↦ (z - 0) ^ (-2 : ℤ) • (1 : ℂ) :=
    Filter.Eventually.of_forall fun z ↦ by simp [f, zpow_neg]
  have hres_f : TauCeti.Contour.residue f 0 = 0 := by
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -2) (by omega)
      analyticAt_const hfg]
    simp
  have hderiv_Φ : _root_.deriv Φ 0 = 1 := by
    have hd1 : HasDerivAt (fun s : ℂ ↦ s + 1) 1 0 := (hasDerivAt_id 0).add_const 1
    have hd2 : HasDerivAt (fun s : ℂ ↦ Complex.exp (s ^ 2)) 0 0 := by
      have h := (hasDerivAt_pow 2 (0 : ℂ)).cexp
      simpa using h
    have hd : HasDerivAt Φ (1 * Complex.exp (0 ^ 2) + (0 + 1) * 0) 0 := hd1.mul hd2
    simpa using hd.deriv
  have hres_prod : TauCeti.Contour.residue (fun s ↦ Φ s * f s) 0 = 1 := by
    rw [TauCeti.Contour.residue_mul_of_analyticAt_of_order_eq_neg_two hΦ_an analyticAt_const hfg,
      hres_f, hderiv_Φ]
    ring
  refine ⟨hΦ, hasSlowGrowthNearPoles_inv_sq, hres_prod, ?_, ?_⟩
  · rw [hres_f, mul_zero]
  · rw [hres_prod, hres_f, mul_zero]
    exact one_ne_zero

end Complex
