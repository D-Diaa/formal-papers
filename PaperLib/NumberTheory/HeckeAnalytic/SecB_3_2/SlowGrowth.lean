module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_2.UniformlySchwartz
public import TauCeti.Analysis.Complex.VerticalStrip.Growth

import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_2.RectangleResidue
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Slow-Growth Meromorphic Functions and Asymptotic Horizontal Vanishing

This module formalizes *slow growth near poles* along an explicit sequence of horizontal heights
`T : ℕ → ℝ` on an open vertical strip
`Complex.HadamardThreeLines.verticalStrip a b = {s : ℂ | a < s.re ∧ s.re < b}`, proves absolute
integrability along pole-free vertical lines against any uniformly Schwartz weight `Φ`, and proves
asymptotic vanishing of the horizontal segment integrals.

## Main declarations

* `Complex.HasSlowGrowthNearPolesAlong`: predicate on `(f, a, b, T)` asserting that `T : ℕ → ℝ` is
  positive and diverges to `+∞`, `f` has no poles on the horizontal segments `Ioo a b × {± T k}`,
  and `f` satisfies uniform polynomial bounds in `T k` on every compactly contained horizontal
  segment `Icc c d × {± T k}` (`a < c`, `d < b`) and polynomial growth at large height along
  every pole-free vertical line `Re s = σ ∈ Ioo a b`.
* `Complex.hasSlowGrowthNearPolesAlong_iff`: unfolding characterization of
  `HasSlowGrowthNearPolesAlong`.
* `Complex.HasSlowGrowthNearPolesAlong.zero_lt`,
  `Complex.HasSlowGrowthNearPolesAlong.tendsto_atTop`,
  `Complex.HasSlowGrowthNearPolesAlong.pole_free_horizontal`,
  `Complex.HasSlowGrowthNearPolesAlong.horizontal_bound`,
  `Complex.HasSlowGrowthNearPolesAlong.vertical_bound`,
  `Complex.HasSlowGrowthNearPolesAlong.mono`,
  `Complex.HasSlowGrowthNearPolesAlong.congr`: projections, substrip monotonicity, and congruence.
* `HasVerticalStripGrowth.hasSlowGrowthNearPoles` and
  `Complex.HasSlowGrowthNearPolesAlong.of_hasVerticalStripGrowth`: carrier bridges from
  `TauCeti.HasVerticalStripGrowth` when `(T k)` avoids all poles on horizontal segments.
* `Complex.integrable_mul_verticalLine`: absolute Bochner integrability of
  `y ↦ Φ (σ + y I) * f (σ + y I)` on any pole-free vertical line `σ ∈ Ioo a b`.
* `Complex.horizontalIntegral_tendsto_zero_top`,
  `Complex.horizontalIntegral_tendsto_zero_bot`,
  `Complex.horizontalIntegral_tendsto_zero`: asymptotic vanishing of the top and bottom horizontal
  contour integrals as `k → +∞`.
* `Complex.hasSlowGrowthNearPoles_inv_cexp_two_pi_sub_one`,
  `Complex.hasSlowGrowthNearPoles_inv_sq`: concrete meromorphic examples on
  `verticalStrip (-1) 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Complex

/-! ### Definition, Projections, Monotonicity, and Congruence -/

/-- A function `f : ℂ → ℂ` has *slow growth near its poles* along `T : ℕ → ℝ` on
`verticalStrip a b` if:
1. `0 < T k` for all `k` and `T k → +∞` as `k → ∞`,
2. `f` has no poles (`0 ≤ meromorphicOrderAt f s`) on horizontal segments in `verticalStrip a b`
   at heights `± T k`,
3. for every compact subinterval `[c, d] ⊂ (a, b)`, `‖f (x ± T k * I)‖ ≤ C * (1 + T k) ^ A`
   uniformly on `x ∈ [c, d]` for all sufficiently large `k`, and
4. along every pole-free vertical line `Re s = σ ∈ (a, b)`, `‖f (σ + t * I)‖ ≤ C * (1 + |t|) ^ A`
   for `|t| ≥ T₀`. -/
def HasSlowGrowthNearPolesAlong (f : ℂ → ℂ) (a b : ℝ) (T : ℕ → ℝ) : Prop :=
  ((∀ k, 0 < T k) ∧ Tendsto T atTop atTop) ∧
    (∀ k (s : ℂ), s ∈ HadamardThreeLines.verticalStrip a b →
      (s.im = T k ∨ s.im = -T k) → 0 ≤ meromorphicOrderAt f s) ∧
    (∀ c d : ℝ, a < c → d < b → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Icc c d,
        ‖f ((x : ℂ) + (T k : ℂ) * I)‖ ≤ C * (1 + T k) ^ A ∧
          ‖f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤ C * (1 + T k) ^ A) ∧
    (∀ σ ∈ Ioo a b, (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I)) →
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A)

/-- Unfolding characterization of `Complex.HasSlowGrowthNearPolesAlong`. -/
theorem hasSlowGrowthNearPolesAlong_iff {f : ℂ → ℂ} {a b : ℝ} {T : ℕ → ℝ} :
    HasSlowGrowthNearPolesAlong f a b T ↔
      ((∀ k, 0 < T k) ∧ Tendsto T atTop atTop) ∧
        (∀ k (s : ℂ), s ∈ HadamardThreeLines.verticalStrip a b →
          (s.im = T k ∨ s.im = -T k) → 0 ≤ meromorphicOrderAt f s) ∧
        (∀ c d : ℝ, a < c → d < b → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop,
          ∀ x ∈ Icc c d,
            ‖f ((x : ℂ) + (T k : ℂ) * I)‖ ≤ C * (1 + T k) ^ A ∧
              ‖f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤ C * (1 + T k) ^ A) ∧
        (∀ σ ∈ Ioo a b, (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I)) →
          ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
            ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A) :=
  Iff.rfl

/-- Compatibility forwarding lemma for `Complex.hasSlowGrowthNearPolesAlong_iff`. -/
theorem hasSlowGrowthNearPoles_iff {f : ℂ → ℂ} {a b : ℝ} {T : ℕ → ℝ} :
    HasSlowGrowthNearPolesAlong f a b T ↔
      ((∀ k, 0 < T k) ∧ Tendsto T atTop atTop) ∧
        (∀ k (s : ℂ), s ∈ HadamardThreeLines.verticalStrip a b →
          (s.im = T k ∨ s.im = -T k) → 0 ≤ meromorphicOrderAt f s) ∧
        (∀ c d : ℝ, a < c → d < b → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop,
          ∀ x ∈ Icc c d,
            ‖f ((x : ℂ) + (T k : ℂ) * I)‖ ≤ C * (1 + T k) ^ A ∧
              ‖f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤ C * (1 + T k) ^ A) ∧
        (∀ σ ∈ Ioo a b, (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I)) →
          ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
            ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A) :=
  hasSlowGrowthNearPolesAlong_iff

namespace HasSlowGrowthNearPolesAlong

variable {f g : ℂ → ℂ} {a b : ℝ} {T : ℕ → ℝ}

/-- Every height `T k` in a slow-growth sequence is strictly positive. -/
theorem zero_lt (hf : HasSlowGrowthNearPolesAlong f a b T) (k : ℕ) : 0 < T k :=
  hf.1.1 k

/-- The horizontal height sequence `T k` diverges to `+∞`. -/
theorem tendsto_atTop (hf : HasSlowGrowthNearPolesAlong f a b T) : Tendsto T atTop atTop :=
  hf.1.2

/-- The function `f` has no poles along the horizontal segments `Ioo a b × {± T k}`. -/
theorem pole_free_horizontal (hf : HasSlowGrowthNearPolesAlong f a b T) (k : ℕ) {s : ℂ}
    (hs : s ∈ HadamardThreeLines.verticalStrip a b) (him : s.im = T k ∨ s.im = -T k) :
    0 ≤ meromorphicOrderAt f s :=
  hf.2.1 k s hs him

/-- Uniform polynomial growth of `f` along compactly contained horizontal segments at `± T k`. -/
theorem horizontal_bound (hf : HasSlowGrowthNearPolesAlong f a b T) {c d : ℝ}
    (hc : a < c) (hd : d < b) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Icc c d,
        ‖f ((x : ℂ) + (T k : ℂ) * I)‖ ≤ C * (1 + T k) ^ A ∧
          ‖f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤ C * (1 + T k) ^ A :=
  hf.2.2.1 c d hc hd

/-- Polynomial vertical growth of `f` along any pole-free vertical line `Re s = σ ∈ Ioo a b`. -/
theorem vertical_bound (hf : HasSlowGrowthNearPolesAlong f a b T) {σ : ℝ} (hσ : σ ∈ Ioo a b)
    (hno_poles : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A :=
  hf.2.2.2 σ hσ hno_poles

/-- Slow growth near poles restricts monotonically to narrower vertical strips. -/
theorem mono {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (hf : HasSlowGrowthNearPolesAlong f a b T) :
    HasSlowGrowthNearPolesAlong f a' b' T := by
  refine ⟨hf.1, fun k s hs him ↦ ?_, fun c d hc hd ↦ ?_, fun σ hσ hno ↦ ?_⟩
  · exact hf.pole_free_horizontal k ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩ him
  · exact hf.horizontal_bound (lt_of_le_of_lt ha hc) (lt_of_lt_of_le hd hb)
  · exact hf.vertical_bound ⟨lt_of_le_of_lt ha hσ.1, lt_of_lt_of_le hσ.2 hb⟩ hno

/-- Functions agreeing on `verticalStrip a b` have the same slow-growth property. -/
theorem congr (hf : HasSlowGrowthNearPolesAlong f a b T)
    (h : Set.EqOn f g (HadamardThreeLines.verticalStrip a b)) :
    HasSlowGrowthNearPolesAlong g a b T := by
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  have hord : ∀ s ∈ HadamardThreeLines.verticalStrip a b,
      meromorphicOrderAt f s = meromorphicOrderAt g s := fun s hs ↦
    meromorphicOrderAt_congr (Filter.EventuallyEq.filter_mono
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) h) nhdsWithin_le_nhds)
  refine ⟨hf.1, fun k s hs him ↦ ?_, fun c d hc hd ↦ ?_, fun σ hσ hno ↦ ?_⟩
  · rw [← hord s hs]
    exact hf.pole_free_horizontal k hs him
  · obtain ⟨C, hC, A, hA, hev⟩ := hf.horizontal_bound hc hd
    refine ⟨C, hC, A, hA, hev.mono fun k hk x hx ↦ ?_⟩
    have hx_ab : x ∈ Ioo a b := ⟨lt_of_lt_of_le hc hx.1, lt_of_le_of_lt hx.2 hd⟩
    have h1 : (x : ℂ) + (T k : ℂ) * I ∈ HadamardThreeLines.verticalStrip a b := by
      simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hx_ab
    have h2 : (x : ℂ) + ((-T k : ℝ) : ℂ) * I ∈ HadamardThreeLines.verticalStrip a b := by
      simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hx_ab
    rw [← h h1, ← h h2]
    exact hk x hx
  · have hno_f : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I) := fun t ↦ by
      have hz : (σ : ℂ) + (t : ℂ) * I ∈ HadamardThreeLines.verticalStrip a b := by
        simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hσ
      rw [hord _ hz]
      exact hno t
    obtain ⟨C, hC, A, hA, T₀, hT₀, hb⟩ := hf.vertical_bound hσ hno_f
    refine ⟨C, hC, A, hA, T₀, hT₀, fun t ht ↦ ?_⟩
    have hz : (σ : ℂ) + (t : ℂ) * I ∈ HadamardThreeLines.verticalStrip a b := by
      simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hσ
    rw [← h hz]
    exact hb t ht

end HasSlowGrowthNearPolesAlong

namespace HasSlowGrowthNearPoles

variable {f g : ℂ → ℂ} {a b : ℝ} {T : ℕ → ℝ}

/-- Compatibility forwarding lemma for `Complex.HasSlowGrowthNearPolesAlong.zero_lt`. -/
theorem zero_lt (hf : HasSlowGrowthNearPolesAlong f a b T) (k : ℕ) : 0 < T k :=
  hf.zero_lt k

/-- Compatibility forwarding lemma for `Complex.HasSlowGrowthNearPolesAlong.tendsto_atTop`. -/
theorem tendsto_atTop (hf : HasSlowGrowthNearPolesAlong f a b T) : Tendsto T atTop atTop :=
  hf.tendsto_atTop

/-- Compatibility forwarding lemma for
`Complex.HasSlowGrowthNearPolesAlong.pole_free_horizontal`. -/
theorem pole_free_horizontal (hf : HasSlowGrowthNearPolesAlong f a b T) (k : ℕ) {s : ℂ}
    (hs : s ∈ HadamardThreeLines.verticalStrip a b) (him : s.im = T k ∨ s.im = -T k) :
    0 ≤ meromorphicOrderAt f s :=
  hf.pole_free_horizontal k hs him

/-- Compatibility forwarding lemma for `Complex.HasSlowGrowthNearPolesAlong.horizontal_bound`. -/
theorem horizontal_bound (hf : HasSlowGrowthNearPolesAlong f a b T) {c d : ℝ}
    (hc : a < c) (hd : d < b) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Icc c d,
        ‖f ((x : ℂ) + (T k : ℂ) * I)‖ ≤ C * (1 + T k) ^ A ∧
          ‖f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤ C * (1 + T k) ^ A :=
  hf.horizontal_bound hc hd

/-- Compatibility forwarding lemma for `Complex.HasSlowGrowthNearPolesAlong.vertical_bound`. -/
theorem vertical_bound (hf : HasSlowGrowthNearPolesAlong f a b T) {σ : ℝ} (hσ : σ ∈ Ioo a b)
    (hno_poles : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A :=
  hf.vertical_bound hσ hno_poles

/-- Compatibility forwarding lemma for `Complex.HasSlowGrowthNearPolesAlong.mono`. -/
theorem mono {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (hf : HasSlowGrowthNearPolesAlong f a b T) :
    HasSlowGrowthNearPolesAlong f a' b' T :=
  hf.mono ha hb

/-- Compatibility forwarding lemma for `Complex.HasSlowGrowthNearPolesAlong.congr`. -/
theorem congr (hf : HasSlowGrowthNearPolesAlong f a b T)
    (h : Set.EqOn f g (HadamardThreeLines.verticalStrip a b)) :
    HasSlowGrowthNearPolesAlong g a b T :=
  hf.congr h

end HasSlowGrowthNearPoles

end Complex

/-! ### Upgrade from Global Vertical-Strip Polynomial Growth -/

namespace HasVerticalStripGrowth

/-- Any function `f` with `TauCeti.HasVerticalStripGrowth f` and a positive divergent sequence
`T k → +∞` avoiding poles on the horizontal segments `Ioo a b × {± T k}` satisfies
`Complex.HasSlowGrowthNearPolesAlong f a b T`. -/
theorem hasSlowGrowthNearPoles
    {f : ℂ → ℂ} (hf : TauCeti.HasVerticalStripGrowth f) {a b : ℝ} {T : ℕ → ℝ}
    (hTpos : ∀ k, 0 < T k) (hTlim : Tendsto T atTop atTop)
    (hpole : ∀ k (s : ℂ), s ∈ HadamardThreeLines.verticalStrip a b →
      (s.im = T k ∨ s.im = -T k) → 0 ≤ meromorphicOrderAt f s) :
    Complex.HasSlowGrowthNearPolesAlong f a b T := by
  refine ⟨⟨hTpos, hTlim⟩, hpole, fun c d _ _ ↦ ?_, fun σ _ _ ↦ ?_⟩
  · by_cases hcd : d < c
    · exact ⟨1, one_pos, 0, le_rfl, Eventually.of_forall fun _ x hx ↦
        False.elim (by linarith [hx.1, hx.2])⟩
    obtain ⟨C, hC, A, hA, T₀, _, hbound⟩ := hf.exists_bound (not_lt.mp hcd)
    refine ⟨C, hC, A, hA, (hTlim.eventually_ge_atTop T₀).mono fun k hk x hx ↦ ?_⟩
    have hT_abs : T₀ ≤ |T k| := by rwa [abs_of_pos (hTpos k)]
    have hneg_abs : T₀ ≤ |-T k| := by rwa [abs_neg, abs_of_pos (hTpos k)]
    have hre1 : ((x : ℂ) + (T k : ℂ) * I).re ∈ Icc c d := by simpa using hx
    have him1 : T₀ ≤ |((x : ℂ) + (T k : ℂ) * I).im| := by simpa using hT_abs
    have hre2 : ((x : ℂ) + ((-T k : ℝ) : ℂ) * I).re ∈ Icc c d := by simpa using hx
    have him2 : T₀ ≤ |((x : ℂ) + ((-T k : ℝ) : ℂ) * I).im| := by simpa using hneg_abs
    refine ⟨?_, ?_⟩
    · simpa [abs_of_pos (hTpos k)] using hbound _ hre1 him1
    · simpa [abs_of_pos (hTpos k)] using hbound _ hre2 him2
  · obtain ⟨C, hC, A, hA, T₀, hT₀, hbound⟩ := hf.exists_bound (le_refl σ)
    refine ⟨C, hC, A, hA, T₀, hT₀, fun t ht ↦ ?_⟩
    have him : |((σ : ℂ) + (t : ℂ) * I).im| = |t| := by simp
    have hre : ((σ : ℂ) + (t : ℂ) * I).re ∈ Icc σ σ := by simp
    rw [← him] at ht
    simpa [him] using hbound _ hre ht

end HasVerticalStripGrowth

namespace Complex

/-- Carrier bridge from `TauCeti.HasVerticalStripGrowth` to
`Complex.HasSlowGrowthNearPolesAlong`. -/
theorem HasSlowGrowthNearPolesAlong.of_hasVerticalStripGrowth
    {f : ℂ → ℂ} (hf : TauCeti.HasVerticalStripGrowth f) {a b : ℝ} {T : ℕ → ℝ}
    (hTpos : ∀ k, 0 < T k) (hTlim : Tendsto T atTop atTop)
    (hpole : ∀ k (s : ℂ), s ∈ HadamardThreeLines.verticalStrip a b →
      (s.im = T k ∨ s.im = -T k) → 0 ≤ meromorphicOrderAt f s) :
    HasSlowGrowthNearPolesAlong f a b T :=
  HasVerticalStripGrowth.hasSlowGrowthNearPoles hf hTpos hTlim hpole

/-! ### Absolute Integrability on Pole-Free Vertical Lines -/

private lemma one_add_abs_sq_le_two_mul (t : ℝ) :
    (1 + |t|) ^ (-2 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    have h1 : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hinv : ((1 + |t|) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ hpos hsq
  have hinv_rpow : ((1 + |t|) ^ 2)⁻¹ = (1 + |t|) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [hinv_rpow] at hinv
  have hpos_inv : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
  linarith

/-- If `Φ` is uniformly Schwartz on `verticalStrip a' b'` with `a' < a` and `b < b'`, and `f`
is meromorphic on `verticalStrip a b` with slow growth near poles, then along every pole-free
vertical line `Re s = σ ∈ Ioo a b` the product `y ↦ Φ (σ + y I) * f (σ + y I)` is absolutely
(Bochner) integrable on `ℝ`. -/
theorem integrable_mul_verticalLine
    {Φ f : ℂ → ℂ} {a b a' b' σ : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_mero : MeromorphicOn f (HadamardThreeLines.verticalStrip a b))
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hσ : σ ∈ Ioo a b)
    (hno_poles : ∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((σ : ℂ) + (t : ℂ) * I)) :
    Integrable (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * I) * f ((σ : ℂ) + (t : ℂ) * I)) := by
  set U : Set ℂ := HadamardThreeLines.verticalStrip a b
  set F : ℂ → ℂ := toMeromorphicNFOn f U
  set G : ℝ → ℂ := fun t ↦ Φ ((σ : ℂ) + (t : ℂ) * I) * F ((σ : ℂ) + (t : ℂ) * I)
  have hσU : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I ∈ U := fun t ↦ by
    simpa [U, TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hσ
  have hae_fg :
      (fun t : ℝ ↦ f ((σ : ℂ) + (t : ℂ) * I)) =ᵐ[volume]
        fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I) :=
    TauCeti.Contour.ae_eq_toMeromorphicNFOn_verticalLine hf_mero hσU
  have hae : (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * I) * f ((σ : ℂ) + (t : ℂ) * I)) =ᵐ[volume] G := by
    filter_upwards [hae_fg] with t ht
    change Φ ((σ : ℂ) + (t : ℂ) * I) * f ((σ : ℂ) + (t : ℂ) * I) =
      Φ ((σ : ℂ) + (t : ℂ) * I) * F ((σ : ℂ) + (t : ℂ) * I)
    rw [ht]
  rw [integrable_congr hae]
  have hF_nf : MeromorphicNFOn F U := meromorphicNFOn_toMeromorphicNFOn f U
  have hcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz_mem : (σ : ℂ) + (t : ℂ) * I ∈ U := hσU t
    have hz_Φ : (σ : ℂ) + (t : ℂ) * I ∈ HadamardThreeLines.verticalStrip a' b' := by
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, hre] using
        ⟨lt_trans ha' hσ.1, lt_trans hσ.2 hb'⟩
    have hΦ_at : AnalyticAt ℂ Φ ((σ : ℂ) + (t : ℂ) * I) := hΦ.analyticAt hz_Φ
    have h0 : 0 ≤ meromorphicOrderAt F ((σ : ℂ) + (t : ℂ) * I) := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hf_mero hz_mem]
      exact hno_poles t
    have hF_at : AnalyticAt ℂ F ((σ : ℂ) + (t : ℂ) * I) :=
      (hF_nf hz_mem).meromorphicOrderAt_nonneg_iff_analyticAt.1 h0
    have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := fun z : ℂ ↦ Φ z * F z) (hΦ_at.mul hF_at).continuousAt
      hline.continuousAt
  obtain ⟨C_f, hC_f_pos, A, _, T₀, _, hbound_f⟩ := hf_slow.vertical_bound hσ hno_poles
  obtain ⟨C_Φ, hC_Φ_nonneg, hbound_Φ⟩ :=
    hΦ.exists_bound_of_rpow (lt_trans ha' hσ.1) (lt_trans hσ.2 hb') (A + 2)
  have hG_tail : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc (-T₀) T₀ →
      ‖G t‖ ≤ (2 * C_Φ * C_f) * (1 + t ^ 2)⁻¹ := by
    filter_upwards [hae_fg] with t (ht : f ((σ : ℂ) + (t : ℂ) * I) = F ((σ : ℂ) + (t : ℂ) * I))
        htIcc
    have ht_abs : T₀ ≤ |t| := by
      rcases le_or_gt |t| T₀ with h | h
      · exact False.elim (htIcc (abs_le.mp h))
      · exact h.le
    have hmem_closed :
        (σ : ℂ) + (t : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip σ σ := by
      simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    have hΦt := hbound_Φ _ hmem_closed
    rw [him] at hΦt
    have h1t : (0 : ℝ) < 1 + |t| := by positivity
    have hΦ_div : ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_Φ * (1 + |t|) ^ (-(A + 2)) := by
      rw [Real.rpow_neg h1t.le, ← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos h1t _)]
      exact hΦt
    have hft := hbound_f t ht_abs
    calc ‖G t‖
        = ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ * ‖f ((σ : ℂ) + (t : ℂ) * I)‖ := by
          simp only [G, ← ht, norm_mul]
      _ ≤ (C_Φ * (1 + |t|) ^ (-(A + 2))) * (C_f * (1 + |t|) ^ A) :=
          mul_le_mul hΦ_div hft (norm_nonneg _) (mul_nonneg hC_Φ_nonneg (by positivity))
      _ = C_Φ * C_f * ((1 + |t|) ^ (-(A + 2)) * (1 + |t|) ^ A) := by ring
      _ = C_Φ * C_f * (1 + |t|) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add h1t]
          ring_nf
      _ ≤ C_Φ * C_f * (2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (one_add_abs_sq_le_two_mul t) (by positivity)
      _ = (2 * C_Φ * C_f) * (1 + t ^ 2)⁻¹ := by ring
  have hind_compact : Integrable ((Icc (-T₀) T₀).indicator G) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact hcont.continuousOn.integrableOn_Icc
  have hind_tail : Integrable ((Icc (-T₀) T₀)ᶜ.indicator G) := by
    have hdom : Integrable (fun t : ℝ ↦ (2 * C_Φ * C_f) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable.indicator measurableSet_Icc.compl) ?_
    filter_upwards [hG_tail] with t ht
    by_cases hmem : t ∈ Icc (-T₀) T₀
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), norm_zero]
      positivity
    · rw [Set.indicator_of_mem hmem]
      exact ht hmem
  have hadd : G = (Icc (-T₀) T₀).indicator G + (Icc (-T₀) T₀)ᶜ.indicator G := by
    ext t
    by_cases hmem : t ∈ Icc (-T₀) T₀ <;> simp [hmem]
  rw [hadd]
  exact hind_compact.add hind_tail

/-! ### Asymptotic Vanishing of Horizontal Segment Integrals -/

private lemma horizontalIntegral_tendsto_zero_aux
    {Φ f : ℂ → ℂ} {a b a' b' c d : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hc : a < c) (hd : d < b) (hcd : c ≤ d) (sgn : ℝ) (hsgn : |sgn| = 1)
    (hbound_sgn : ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Icc c d, ‖f ((x : ℂ) + (sgn * T k : ℂ) * I)‖ ≤ C * (1 + T k) ^ A) :
    Tendsto (fun k : ℕ ↦
        ∫ x : ℝ in c..d,
          Φ ((x : ℂ) + (sgn * T k : ℂ) * I) * f ((x : ℂ) + (sgn * T k : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨C_f, hC_f_pos, A, _, hfk⟩ := hbound_sgn
  obtain ⟨C_Φ, hC_Φ_nonneg, hΦ_bound⟩ :=
    hΦ.exists_bound_of_rpow (lt_trans ha' hc) (lt_trans hd hb') (A + 2)
  have hvan : Tendsto (fun k : ℕ ↦ C_Φ * C_f / (1 + T k) * |d - c|) atTop (𝓝 0) := by
    have h1T : Tendsto (fun k : ℕ ↦ 1 + T k) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 hf_slow.tendsto_atTop
    have hinv : Tendsto (fun k : ℕ ↦ C_Φ * C_f / (1 + T k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ C_Φ * C_f * (1 + T k)⁻¹) atTop (𝓝 (C_Φ * C_f * 0)) :=
        (tendsto_inv_atTop_zero.comp h1T).const_mul (C_Φ * C_f)
      simpa only [div_eq_mul_inv, mul_zero] using h0
    simpa only [zero_mul] using hinv.mul_const |d - c|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hvan)
  filter_upwards [hfk] with k hk
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  rw [Set.uIoc_of_le hcd] at hx
  have hx_Icc : x ∈ Icc c d := ⟨hx.1.le, hx.2⟩
  have hz_closed :
      (x : ℂ) + (sgn * T k : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip c d := by
    simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] using hx_Icc
  have him_abs : |((x : ℂ) + (sgn * T k : ℂ) * I).im| = T k := by
    have him : ((x : ℂ) + (sgn * T k : ℂ) * I).im = sgn * T k := by simp
    rw [him, abs_mul, hsgn, one_mul, abs_of_pos (hf_slow.zero_lt k)]
  have h1T_pos : 0 < 1 + T k := by linarith [hf_slow.zero_lt k]
  have h1T_le : 1 ≤ 1 + T k := by linarith [hf_slow.zero_lt k]
  have hΦk := hΦ_bound _ hz_closed
  rw [him_abs] at hΦk
  have hΦ_div :
      ‖Φ ((x : ℂ) + (sgn * T k : ℂ) * I)‖ ≤ C_Φ * (1 + T k) ^ (-(A + 2)) := by
    rw [Real.rpow_neg h1T_pos.le, ← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos h1T_pos _)]
    exact hΦk
  calc ‖Φ ((x : ℂ) + (sgn * T k : ℂ) * I) * f ((x : ℂ) + (sgn * T k : ℂ) * I)‖
      = ‖Φ ((x : ℂ) + (sgn * T k : ℂ) * I)‖ * ‖f ((x : ℂ) + (sgn * T k : ℂ) * I)‖ :=
          norm_mul _ _
    _ ≤ (C_Φ * (1 + T k) ^ (-(A + 2))) * (C_f * (1 + T k) ^ A) :=
          mul_le_mul hΦ_div (hk x hx_Icc) (norm_nonneg _)
            (mul_nonneg hC_Φ_nonneg (by positivity))
    _ = C_Φ * C_f * ((1 + T k) ^ (-(A + 2)) * (1 + T k) ^ A) := by ring
    _ = C_Φ * C_f * (1 + T k) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add h1T_pos]
          ring_nf
    _ ≤ C_Φ * C_f * (1 + T k)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le h1T_le (by norm_num)
    _ = C_Φ * C_f / (1 + T k) := by rw [div_eq_mul_inv]

/-- Under `IsUniformlySchwartzOnStrip Φ a' b'` with `a' < a`, `b < b'` and
`HasSlowGrowthNearPolesAlong f a b T`, for any `a < c ≤ d < b` the top horizontal integral
`∫ x in c..d, Φ (x + T k * I) * f (x + T k * I)` tends to `0` as `k → ∞` (without requiring
`MeromorphicOn` on the strip). -/
theorem horizontalIntegral_tendsto_zero_top
    {Φ f : ℂ → ℂ} {a b a' b' c d : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hc : a < c) (hd : d < b) (hcd : c ≤ d) :
    Tendsto (fun k : ℕ ↦
        ∫ x : ℝ in c..d,
          Φ ((x : ℂ) + (T k : ℂ) * I) * f ((x : ℂ) + (T k : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, A, hA, hev⟩ := hf_slow.horizontal_bound hc hd
  have haux := horizontalIntegral_tendsto_zero_aux ha' hb' hΦ hf_slow hc hd hcd 1 (by norm_num)
    ⟨C, hC, A, hA, hev.mono fun k hk x hx ↦ by simpa using (hk x hx).1⟩
  simpa only [ofReal_one, one_mul] using haux

/-- Under `IsUniformlySchwartzOnStrip Φ a' b'` with `a' < a`, `b < b'` and
`HasSlowGrowthNearPolesAlong f a b T`, for any `a < c ≤ d < b` the bottom horizontal integral
`∫ x in c..d, Φ (x - T k * I) * f (x - T k * I)` tends to `0` as `k → ∞` (without requiring
`MeromorphicOn` on the strip). -/
theorem horizontalIntegral_tendsto_zero_bot
    {Φ f : ℂ → ℂ} {a b a' b' c d : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hc : a < c) (hd : d < b) (hcd : c ≤ d) :
    Tendsto (fun k : ℕ ↦
        ∫ x : ℝ in c..d,
          Φ ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, A, hA, hev⟩ := hf_slow.horizontal_bound hc hd
  have haux := horizontalIntegral_tendsto_zero_aux ha' hb' hΦ hf_slow hc hd hcd (-1) (by norm_num)
    ⟨C, hC, A, hA, hev.mono fun k hk x hx ↦ by
      simpa only [ofReal_neg, ofReal_one, neg_mul, one_mul] using (hk x hx).2⟩
  simpa only [ofReal_neg, ofReal_one, neg_mul, one_mul] using haux

/-- Asymptotic vanishing of both the top (`y = +T k`) and bottom (`y = -T k`) horizontal segment
integrals as `k → ∞`. -/
theorem horizontalIntegral_tendsto_zero
    {Φ f : ℂ → ℂ} {a b a' b' c d : ℝ} {T : ℕ → ℝ}
    (ha' : a' < a) (hb' : b < b')
    (hΦ : IsUniformlySchwartzOnStrip Φ a' b')
    (hf_slow : HasSlowGrowthNearPolesAlong f a b T)
    (hc : a < c) (hd : d < b) (hcd : c ≤ d) :
    Tendsto (fun k : ℕ ↦
        ∫ x : ℝ in c..d,
          Φ ((x : ℂ) + (T k : ℂ) * I) * f ((x : ℂ) + (T k : ℂ) * I))
      atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦
        ∫ x : ℝ in c..d,
          Φ ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I))
      atTop (𝓝 0) :=
  ⟨horizontalIntegral_tendsto_zero_top ha' hb' hΦ hf_slow hc hd hcd,
    horizontalIntegral_tendsto_zero_bot ha' hb' hΦ hf_slow hc hd hcd⟩

/-! ### Concrete Meromorphic Examples -/

private lemma norm_cexp_two_pi_sub_one_ge_one_of_im_half_add_int
    (x : ℝ) (m : ℤ) :
    (1 : ℝ) ≤
      ‖Complex.exp (2 * Real.pi * ((x : ℂ) + (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * I)) - 1‖ := by
  have harg :
      (2 * Real.pi : ℂ) * ((x : ℂ) + (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * I) =
        ((2 * Real.pi * x : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * I) + Real.pi * I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one,
    Complex.exp_pi_mul_I, mul_neg_one, ← Complex.ofReal_exp]
  rw [show -(Real.exp (2 * Real.pi * x) : ℂ) - 1 =
      ((- (Real.exp (2 * Real.pi * x) + 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  linarith [Real.exp_pos (2 * Real.pi * x)]

/-- The classical cotangent-type meromorphic kernel `s ↦ (exp (2πs) - 1)⁻¹` (which has simple poles
at `i ℤ` and bounds away from the imaginary-integer lattice) satisfies
`HasSlowGrowthNearPolesAlong` on `verticalStrip (-1) 1` with `T k = (k : ℝ) + 1 / 2`. -/
theorem hasSlowGrowthNearPoles_inv_cexp_two_pi_sub_one :
    HasSlowGrowthNearPolesAlong (fun s : ℂ ↦ (Complex.exp (2 * Real.pi * s) - 1)⁻¹) (-1) 1
      (fun k : ℕ ↦ (k : ℝ) + 1 / 2) := by
  have hTpos : ∀ k : ℕ, 0 < (k : ℝ) + 1 / 2 := fun k ↦ by positivity
  have hTlim : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 / 2) tendsto_natCast_atTop_atTop
  have hno_pole : ∀ (k : ℕ) (s : ℂ), s.im = (k : ℝ) + 1 / 2 ∨ s.im = -((k : ℝ) + 1 / 2) →
      0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (Complex.exp (2 * Real.pi * z) - 1)⁻¹) s := by
    intro k s him
    have hne : Complex.exp (2 * Real.pi * s) - 1 ≠ 0 := by
      intro h0
      have hexp : Complex.exp (2 * Real.pi * s) = 1 := sub_eq_zero.mp h0
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have him_eq := congrArg Complex.im hm
      simp only [mul_im, ofReal_re, mul_re, ofReal_im, sub_zero, I_re, zero_add,
        I_im, mul_one, mul_zero, add_zero, im_ofNat, re_ofNat, intCast_re, intCast_im] at him_eq
      rcases him with hpos | hneg
      · rw [hpos] at him_eq
        have hint : ((2 * k + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
          apply mul_right_cancel₀ Real.pi_ne_zero
          push_cast
          linarith [him_eq]
        have hEq : (2 * k + 1 : ℤ) = 2 * m := Int.cast_injective hint
        omega
      · rw [hneg] at him_eq
        have hint : ((-(2 * k + 1 : ℤ) : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
          apply mul_right_cancel₀ Real.pi_ne_zero
          push_cast
          linarith [him_eq]
        have hEq : -(2 * k + 1 : ℤ) = 2 * m := Int.cast_injective hint
        omega
    have han : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.exp (2 * Real.pi * z) - 1)⁻¹) s := by
      have hnum : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (2 * Real.pi * z) - 1) s := by fun_prop
      exact hnum.inv hne
    exact han.meromorphicOrderAt_nonneg
  refine ⟨⟨hTpos, hTlim⟩, fun k s _ him ↦ hno_pole k s him, fun c d _ _ ↦ ?_,
      fun σ _ hσ_no ↦ ?_⟩
  · refine ⟨1, one_pos, 0, le_rfl, Eventually.of_forall fun k x _ ↦ ?_⟩
    have hk1 := norm_cexp_two_pi_sub_one_ge_one_of_im_half_add_int x k
    have hk2 := norm_cexp_two_pi_sub_one_ge_one_of_im_half_add_int x (-((k : ℤ) + 1))
    have hnorm1 :
        ‖(Complex.exp (2 * Real.pi * ((x : ℂ) + ((k : ℝ) + 1 / 2 : ℝ) * I)) - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hk1
    have hnorm2 :
        ‖(Complex.exp (2 * Real.pi * ((x : ℂ) + ((-((k : ℝ) + 1 / 2) : ℝ) : ℂ) * I)) - 1)⁻¹‖ ≤
          1 := by
      rw [norm_inv]
      have hcast : (-((k : ℝ) + 1 / 2) : ℝ) = ((-((k : ℤ) + 1) : ℤ) : ℝ) + 1 / 2 := by
        push_cast; ring
      rw [hcast]
      exact inv_le_one_of_one_le₀ hk2
    refine ⟨?_, ?_⟩
    · simpa [Real.rpow_zero, mul_one] using hnorm1
    · simpa [Real.rpow_zero, mul_one] using hnorm2
  · have hσ_ne : σ ≠ 0 := by
      intro h0
      subst h0
      have hord := hσ_no 0
      have hzero : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 0 := by simp
      rw [hzero] at hord
      have hmero_inv :
          MeromorphicAt (fun z : ℂ ↦ (Complex.exp (2 * Real.pi * z) - 1)⁻¹) 0 := by fun_prop
      obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hmero_inv hord
      have hg_lim : Tendsto (fun z : ℂ ↦ Complex.exp (2 * Real.pi * z) - 1) (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Continuous (fun z : ℂ ↦ Complex.exp (2 * Real.pi * z) - 1) := by fun_prop
        simpa using (hcont.continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ).tendsto
      have hprod_lim :
          Tendsto (fun z : ℂ ↦
              (Complex.exp (2 * Real.pi * z) - 1) * (Complex.exp (2 * Real.pi * z) - 1)⁻¹)
            (𝓝[≠] 0) (𝓝 (0 * c)) :=
        hg_lim.mul hc
      have hne_ev :
          ∀ᶠ z : ℂ in 𝓝[≠] 0, Complex.exp (2 * Real.pi * z) - 1 ≠ 0 := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one), self_mem_nhdsWithin] with z hz hzne h0z
        rw [Complex.dist_eq, sub_zero] at hz
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0z)
        have hzm : z = (m : ℂ) * I := by
          apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
          calc 2 * Real.pi * z = m * (2 * Real.pi * I) := hm
            _ = 2 * Real.pi * ((m : ℂ) * I) := by ring
        have hnorm_z : ‖z‖ = |(m : ℝ)| := by
          rw [hzm, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
        have hm0 : m ≠ 0 := by
          intro hm0
          apply hzne
          rw [hzm, hm0, Int.cast_zero, zero_mul]
          exact Set.mem_singleton 0
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
          have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
          exact_mod_cast this
        linarith
      have hone_lim : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (𝓝[≠] 0) (𝓝 (0 * c)) :=
        hprod_lim.congr' (hne_ev.mono fun z hz ↦ mul_inv_cancel₀ hz)
      have hzero_eq_one := tendsto_nhds_unique hone_lim tendsto_const_nhds
      rw [zero_mul] at hzero_eq_one
      exact one_ne_zero hzero_eq_one.symm
    set δ : ℝ := |Real.exp (2 * Real.pi * σ) - 1|
    have hδ_pos : 0 < δ := by
      refine abs_pos.mpr (sub_ne_zero.mpr (ne_of_apply_ne Real.log ?_))
      rw [Real.log_exp, Real.log_one]
      exact mul_ne_zero (by positivity) hσ_ne
    refine ⟨δ⁻¹, inv_pos.mpr hδ_pos, 0, le_rfl, 0, le_rfl, fun t _ ↦ ?_⟩
    have hnorm_ge : δ ≤ ‖Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I)) - 1‖ := by
      have hexp_norm :
          ‖Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I))‖ = Real.exp (2 * Real.pi * σ) := by
        rw [Complex.norm_exp]
        simp [mul_add, mul_re, add_re]
      rcases le_or_gt (Real.exp (2 * Real.pi * σ)) 1 with hle | hlt
      · calc δ = -(Real.exp (2 * Real.pi * σ) - 1) := abs_of_nonpos (sub_nonpos.mpr hle)
          _ = 1 - Real.exp (2 * Real.pi * σ) := by ring
          _ = ‖(1 : ℂ)‖ - ‖Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I))‖ := by
              rw [norm_one, hexp_norm]
          _ ≤ ‖1 - Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I))‖ :=
              norm_sub_norm_le _ _
          _ = ‖Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I)) - 1‖ := norm_sub_rev _ _
      · calc δ = Real.exp (2 * Real.pi * σ) - 1 := abs_of_pos (sub_pos.mpr hlt)
          _ = ‖Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I))‖ - ‖(1 : ℂ)‖ := by
              rw [norm_one, hexp_norm]
          _ ≤ ‖Complex.exp (2 * Real.pi * ((σ : ℂ) + (t : ℂ) * I)) - 1‖ :=
              norm_sub_norm_le _ _
    rw [norm_inv, Real.rpow_zero, mul_one]
    exact inv_anti₀ hδ_pos hnorm_ge

/-- The double-pole meromorphic function `s ↦ (s ^ 2)⁻¹` satisfies `HasSlowGrowthNearPolesAlong` on
`verticalStrip (-1) 1` with `T k = (k : ℝ) + 1`. -/
theorem hasSlowGrowthNearPoles_inv_sq :
    HasSlowGrowthNearPolesAlong (fun s : ℂ ↦ (s ^ 2)⁻¹) (-1) 1 (fun k : ℕ ↦ (k : ℝ) + 1) := by
  have hTpos : ∀ k : ℕ, 0 < (k : ℝ) + 1 := fun k ↦ by positivity
  have hTlim : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have han_ne : ∀ s : ℂ, s ≠ 0 → 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z ^ 2)⁻¹) s := by
    intro s hs
    have h : AnalyticAt ℂ (fun z : ℂ ↦ (z ^ 2)⁻¹) s := by fun_prop (disch := exact pow_ne_zero 2 hs)
    exact h.meromorphicOrderAt_nonneg
  refine ⟨⟨hTpos, hTlim⟩, fun k s _ him ↦ han_ne s ?_, fun c d _ _ ↦ ?_, fun σ _ hσ_no ↦ ?_⟩
  · intro hs0
    rw [hs0, zero_im] at him
    rcases him with h | h <;> linarith [hTpos k]
  · refine ⟨1, one_pos, 0, le_rfl, Eventually.of_forall fun k x _ ↦ ?_⟩
    have hnorm_im : ∀ y : ℝ, |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := fun y ↦ by
      have hy : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      simpa [hy] using abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 ≤ ‖(x : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * I‖ := by
      have h := hnorm_im ((k : ℝ) + 1)
      rw [abs_of_pos (hTpos k)] at h
      exact hk_ge.trans h
    have h2 : 1 ≤ ‖(x : ℂ) + ((-((k : ℝ) + 1) : ℝ) : ℂ) * I‖ := by
      have h := hnorm_im (-((k : ℝ) + 1))
      rw [abs_neg, abs_of_pos (hTpos k)] at h
      exact hk_ge.trans h
    refine ⟨?_, ?_⟩
    · rw [norm_inv, norm_pow, Real.rpow_zero, mul_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    · rw [norm_inv, norm_pow, Real.rpow_zero, mul_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h2)
  · have hσ0 : σ ≠ 0 := by
      intro h0
      subst h0
      have hord := hσ_no 0
      have hzero : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 0 := by simp
      rw [hzero] at hord
      have hfun : (fun z : ℂ ↦ (z ^ 2)⁻¹) = fun z : ℂ ↦ (z - 0) ^ (-2 : ℤ) • (1 : ℂ) := by
        ext z; simp [zpow_neg]
      have hsq : meromorphicOrderAt (fun z : ℂ ↦ (z ^ 2)⁻¹) 0 = (-2 : ℤ) := by
        rw [hfun]
        exact (meromorphicOrderAt_eq_int_iff (by fun_prop)).mpr
          ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ rfl⟩
      rw [hsq] at hord
      exact absurd hord (by decide)
    refine ⟨(σ ^ 2)⁻¹, by positivity, 0, le_rfl, 0, le_rfl, fun t _ ↦ ?_⟩
    have hσ_le : |σ| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      simpa [hre] using abs_re_le_norm ((σ : ℂ) + (t : ℂ) * I)
    have hsq_le : σ ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
      rw [← sq_abs σ]
      exact pow_le_pow_left₀ (abs_nonneg σ) hσ_le 2
    rw [norm_inv, norm_pow, Real.rpow_zero, mul_one]
    exact inv_anti₀ (sq_pos_of_ne_zero hσ0) hsq_le

end Complex

