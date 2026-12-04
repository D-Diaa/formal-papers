module

public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BoxEnvelope
public import PaperLib.Optimization.Convex.PerspectiveCut.Basic
public import PaperLib.Optimization.Convex.PowerFlow.CosineRelaxation
public import PaperLib.Optimization.Convex.TrigEnvelope.QuadraticMcCormick
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric Trigonometric and Quadratic Convex Envelopes

Reusable real convex-envelope infrastructure bridging bilinear McCormick envelopes
(`PaperLib.Optimization.IsBoxMcCormick`, `PaperLib.Optimization.IsBilinearMcCormick`),
univariate quadratic envelopes (`PaperLib.Optimization.IsQuadEnvelope`), and symmetric
trigonometric envelopes on `[-θMax, θMax]` up to `θMax ≤ Real.pi` for nonlinear optimization
and AC optimal power flow:

1. **Bilinear and quadratic envelope bridges**: exact unit-box bridge
   `PaperLib.Optimization.isBoxMcCormick_iff_isBilinearMcCormick` from
   `PaperLib.Optimization.IsBoxMcCormick` on `[0, 1] × [uLo, uHi]` to
   `PaperLib.Optimization.IsBilinearMcCormick`; endpoint exactness
   (`PaperLib.Optimization.IsQuadEnvelope.eq_sq_of_eq_lo`,
   `PaperLib.Optimization.IsQuadEnvelope.eq_sq_of_eq_hi`), interval recovery
   (`PaperLib.Optimization.IsQuadEnvelope.mem_Icc`), comparison
   `PaperLib.Optimization.IsQuadEnvelope.isBoxMcCormick` showing tightness over diagonal McCormick,
   and joint convexity `PaperLib.Optimization.convex_isQuadEnvelope_set` for
   `PaperLib.Optimization.IsQuadEnvelope`.
2. **Symmetric sine envelope and cosine-relaxation extensions**: the symmetric tangent-shifted
   strip `PaperLib.Optimization.IsSinEnvelope` for `sin θ` on `[-θMax, θMax]`
   (`PaperLib.Optimization.isSinEnvelope_neg`, `PaperLib.Optimization.convex_isSinEnvelope`, and
   unconditional validity `PaperLib.Optimization.isSinEnvelope_sin` for `0 ≤ θMax ≤ Real.pi`),
   together with parity (`PaperLib.Optimization.isCosineRelaxed_neg`) and degenerate-boundary
   validity (`PaperLib.Optimization.isCosineRelaxed_cos_of_nonneg` for `0 ≤ θMax ≤ Real.pi`) for
   canonical `PaperLib.Optimization.IsCosineRelaxed`.
3. **Sharpness and out-of-bounds results**: general out-of-interval exclusion
   (`PaperLib.Optimization.not_isQuadEnvelope_of_lt_or_gt`) and concrete sharpness witnesses for
   `PaperLib.Optimization.IsQuadEnvelope` and `PaperLib.Optimization.IsSinEnvelope`.

## Main definitions

- `PaperLib.Optimization.IsSinEnvelope`: symmetric polyhedral strip convex envelope for
  `s = Real.sin θ` on `[-θMax, θMax]`.

## Main results

- **Bilinear & quadratic envelope bridges**:
  `PaperLib.Optimization.isBoxMcCormick_iff_isBilinearMcCormick`,
  `PaperLib.Optimization.IsQuadEnvelope.eq_sq_of_eq_lo`,
  `PaperLib.Optimization.IsQuadEnvelope.eq_sq_of_eq_hi`,
  `PaperLib.Optimization.IsQuadEnvelope.mem_Icc`,
  `PaperLib.Optimization.IsQuadEnvelope.isBoxMcCormick`,
  `PaperLib.Optimization.convex_isQuadEnvelope_set`.
- **Symmetric sine envelope & `PaperLib.Optimization.IsCosineRelaxed` extensions**:
  `PaperLib.Optimization.isSinEnvelope_def`, `PaperLib.Optimization.isSinEnvelope_iff`,
  `PaperLib.Optimization.isSinEnvelope_neg`, `PaperLib.Optimization.convex_isSinEnvelope`,
  `PaperLib.Optimization.isSinEnvelope_sin`, `PaperLib.Optimization.isCosineRelaxed_neg`,
  `PaperLib.Optimization.isCosineRelaxed_cos_of_nonneg`.
- **Sharpness & out-of-bounds results**:
  `PaperLib.Optimization.not_isQuadEnvelope_of_lt_or_gt`,
  `PaperLib.Optimization.not_isQuadEnvelope_sq_outside`,
  `PaperLib.Optimization.not_isSinEnvelope_sin_outside`,
  `PaperLib.Optimization.not_isSinEnvelope_sin_above_pi`.

## References

- H. Hijazi, C. Coffrin, and P. Van Hentenryck, *Convex quadratic relaxations for mixed-integer
  nonlinear programs in power systems*, Mathematical Programming Computation 9 (2016), 321–367,
  doi:10.1007/s12532-016-0112-z.
- C. Coffrin, H. L. Hijazi, and P. Van Hentenryck, *The QC Relaxation: A Theoretical and
  Computational Study on Optimal Power Flow*, IEEE Transactions on Power Systems 31 (2015),
  3008–3018, doi:10.1109/tpwrs.2015.2463111.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175,
  doi:10.1007/bf01580665.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer (2002), doi:10.1007/978-1-4757-3532-1,
  ISBN 9781441952356.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### 1. Bilinear McCormick and quadratic envelope bridges -/

section BilinearAndQuadBridges

/-- Exact bridge between `PaperLib.Optimization.IsBoxMcCormick` on `[0, 1] × [uLo, uHi]` and
`PaperLib.Optimization.IsBilinearMcCormick`. -/
theorem isBoxMcCormick_iff_isBilinearMcCormick (z u w uLo uHi : ℝ) :
    IsBoxMcCormick 0 1 uLo uHi z u w ↔ IsBilinearMcCormick z u w uLo uHi := by
  simp only [isBoxMcCormick_iff, isBilinearMcCormick_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Endpoint exactness at `x = xLo`: `IsQuadEnvelope xLo xHi x w` forces `w = x ^ 2`. -/
theorem IsQuadEnvelope.eq_sq_of_eq_lo {xLo xHi x w : ℝ}
    (h : IsQuadEnvelope xLo xHi x w) (hx : x = xLo) : w = x ^ 2 := by
  rw [hx] at h ⊢
  have h1 := h.sq_le
  have h2 := h.le_secant
  linarith [show (xLo + xHi) * xLo - xLo * xHi = xLo ^ 2 by ring]

/-- Endpoint exactness at `x = xHi`: `IsQuadEnvelope xLo xHi x w` forces `w = x ^ 2`. -/
theorem IsQuadEnvelope.eq_sq_of_eq_hi {xLo xHi x w : ℝ}
    (h : IsQuadEnvelope xLo xHi x w) (hx : x = xHi) : w = x ^ 2 := by
  rw [hx] at h ⊢
  have h1 := h.sq_le
  have h2 := h.le_secant
  linarith [show (xLo + xHi) * xHi - xLo * xHi = xHi ^ 2 by ring]

/-- Interval membership `x ∈ [xLo, xHi]` implied by `IsQuadEnvelope xLo xHi x w` whenever
`xLo ≤ xHi`. -/
theorem IsQuadEnvelope.mem_Icc {xLo xHi x w : ℝ} (hBounds : xLo ≤ xHi)
    (h : IsQuadEnvelope xLo xHi x w) : xLo ≤ x ∧ x ≤ xHi := by
  have hprod : (x - xLo) * (x - xHi) ≤ 0 := by linarith [h.sq_le, h.le_secant]
  rcases mul_nonpos_iff.mp hprod with ⟨hxLo, hxHi⟩ | ⟨hxLo, hxHi⟩
  · exact ⟨sub_nonneg.mp hxLo, sub_nonpos.mp hxHi⟩
  · exact ⟨by linarith, by linarith⟩

/-- `IsQuadEnvelope` is at least as tight as the diagonal McCormick envelope
`IsBoxMcCormick xLo xHi xLo xHi x x w`. -/
theorem IsQuadEnvelope.isBoxMcCormick {xLo xHi x w : ℝ}
    (h : IsQuadEnvelope xLo xHi x w) : IsBoxMcCormick xLo xHi xLo xHi x x w := by
  rw [isBoxMcCormick_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h.sq_le, sq_nonneg (x - xLo)]
  · linarith [h.sq_le, sq_nonneg (x - xHi)]
  · linarith [h.le_secant]
  · linarith [h.le_secant]

/-- Joint convexity of `{p : ℝ × ℝ | IsQuadEnvelope xLo xHi p.1 p.2}` in `ℝ × ℝ`. -/
theorem convex_isQuadEnvelope_set (xLo xHi : ℝ) :
    Convex ℝ {p : ℝ × ℝ | IsQuadEnvelope xLo xHi p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isQuadEnvelope_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp₁ hp₂ ⊢
  have hb1 : b = 1 - a := by linarith
  have hsq : a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
      a * b * (p₁.1 - p₂.1) ^ 2 := by
    rw [hb1]
    ring
  have hnn : 0 ≤ a * b * (p₁.1 - p₂.1) ^ 2 := by positivity
  have hid : a * ((xLo + xHi) * p₁.1 - xLo * xHi) + b * ((xLo + xHi) * p₂.1 - xLo * xHi) =
      (xLo + xHi) * (a * p₁.1 + b * p₂.1) - xLo * xHi := by
    rw [hb1]
    ring
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp₁.1 ha, mul_le_mul_of_nonneg_left hp₂.1 hb]
  · linarith [mul_le_mul_of_nonneg_left hp₁.2 ha, mul_le_mul_of_nonneg_left hp₂.2 hb]

end BilinearAndQuadBridges

/-! ### 2. Symmetric sine envelope and cosine-relaxation extensions -/

section TrigEnvelope

/-- Polyhedral strip convex envelope for `s = Real.sin θ` on `[-θMax, θMax]`: bounded above by
the tangent-slope line through `(θMax / 2, sin (θMax / 2))` and below by its odd reflection through
`(-θMax / 2, -sin (θMax / 2))`. -/
@[expose] def IsSinEnvelope (θ s θMax : ℝ) : Prop :=
  s ≤ Real.cos (θMax / 2) * (θ - θMax / 2) + Real.sin (θMax / 2) ∧
    Real.cos (θMax / 2) * (θ + θMax / 2) - Real.sin (θMax / 2) ≤ s

/-- Defining conjunction of `IsSinEnvelope`. -/
lemma isSinEnvelope_def (θ s θMax : ℝ) :
    IsSinEnvelope θ s θMax =
      (s ≤ Real.cos (θMax / 2) * (θ - θMax / 2) + Real.sin (θMax / 2) ∧
        Real.cos (θMax / 2) * (θ + θMax / 2) - Real.sin (θMax / 2) ≤ s) := rfl

/-- Characterization of `IsSinEnvelope` as its two defining shifted-tangent inequalities. -/
@[simp, grind =]
lemma isSinEnvelope_iff (θ s θMax : ℝ) :
    IsSinEnvelope θ s θMax ↔
      s ≤ Real.cos (θMax / 2) * (θ - θMax / 2) + Real.sin (θMax / 2) ∧
        Real.cos (θMax / 2) * (θ + θMax / 2) - Real.sin (θMax / 2) ≤ s := Iff.rfl

/-- Odd symmetry of `IsSinEnvelope`: negating both `θ` and `s` preserves membership. -/
theorem isSinEnvelope_neg (θ s θMax : ℝ) :
    IsSinEnvelope (-θ) (-s) θMax ↔ IsSinEnvelope θ s θMax := by
  simp only [isSinEnvelope_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> linarith [h.1, h.2]

/-- Joint convexity of the sine envelope `{p : ℝ × ℝ | IsSinEnvelope p.1 p.2 θMax}`. -/
theorem convex_isSinEnvelope (θMax : ℝ) :
    Convex ℝ {p : ℝ × ℝ | IsSinEnvelope p.1 p.2 θMax} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isSinEnvelope_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp₁ hp₂ ⊢
  set c := Real.cos (θMax / 2)
  set s := Real.sin (θMax / 2)
  have hb1 : b = 1 - a := by linarith
  have hUpId : a * (c * (p₁.1 - θMax / 2) + s) + b * (c * (p₂.1 - θMax / 2) + s) =
      c * (a * p₁.1 + b * p₂.1 - θMax / 2) + s := by
    rw [hb1]
    ring
  have hLoId : a * (c * (p₁.1 + θMax / 2) - s) + b * (c * (p₂.1 + θMax / 2) - s) =
      c * (a * p₁.1 + b * p₂.1 + θMax / 2) - s := by
    rw [hb1]
    ring
  refine ⟨?_, ?_⟩
  · linarith [hUpId, mul_le_mul_of_nonneg_left hp₁.1 ha, mul_le_mul_of_nonneg_left hp₂.1 hb]
  · linarith [hLoId, mul_le_mul_of_nonneg_left hp₁.2 ha, mul_le_mul_of_nonneg_left hp₂.2 hb]

private lemma tan_add_two_sin_sub_three_mul_nonneg {u : ℝ} (hu0 : 0 ≤ u)
    (huPi : u < Real.pi / 2) : 0 ≤ Real.tan u + 2 * Real.sin u - 3 * u := by
  let h : ℝ → ℝ := fun v ↦ Real.tan v + 2 * Real.sin v - 3 * v
  have hcos : ∀ v ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos v := fun v hv ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have hcont : ContinuousOn h (Set.Ico 0 (Real.pi / 2)) := by
    refine ((Real.continuousOn_tan.mono fun v hv ↦ (hcos v hv).ne').add
      (Real.continuous_sin.continuousOn.const_mul 2)).sub (continuousOn_id.const_mul 3)
  have hderiv : ∀ v ∈ interior (Set.Ico 0 (Real.pi / 2)),
      HasDerivWithinAt h (1 / Real.cos v ^ 2 + 2 * Real.cos v - 3)
        (interior (Set.Ico 0 (Real.pi / 2))) v := by
    intro v hv
    rw [interior_Ico] at hv
    have hvIco : v ∈ Set.Ico 0 (Real.pi / 2) := ⟨hv.1.le, hv.2⟩
    have htv := Real.hasDerivAt_tan (hcos v hvIco).ne'
    have hsv := (Real.hasDerivAt_sin v).const_mul 2
    have hlv := (hasDerivAt_id' v).const_mul 3
    simpa [h, mul_one] using ((htv.fun_add hsv).fun_sub hlv).hasDerivWithinAt
  have hnonneg : ∀ v ∈ interior (Set.Ico 0 (Real.pi / 2)),
      0 ≤ 1 / Real.cos v ^ 2 + 2 * Real.cos v - 3 := by
    intro v hv
    rw [interior_Ico] at hv
    have hcv : 0 < Real.cos v := hcos v ⟨hv.1.le, hv.2⟩
    have hid : 1 / Real.cos v ^ 2 + 2 * Real.cos v - 3 =
        (1 - Real.cos v) ^ 2 * (1 + 2 * Real.cos v) / Real.cos v ^ 2 := by
      field_simp [hcv.ne']
      ring
    rw [hid]
    positivity
  have hmono : MonotoneOn h (Set.Ico 0 (Real.pi / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 (Real.pi / 2)) hcont hderiv hnonneg
  have h0 : h 0 ≤ h u := hmono ⟨le_rfl, Real.pi_div_two_pos⟩ ⟨hu0, huPi⟩ hu0
  simpa [h] using h0

private lemma sin_sub_cos_mul_le {u t : ℝ} (hu0 : 0 ≤ u) (huPi : u < Real.pi / 2)
    (ht : |t| ≤ 2 * u) :
    Real.sin t - Real.cos u * t ≤ Real.sin u - Real.cos u * u := by
  let g : ℝ → ℝ := fun θ ↦ Real.sin θ - Real.cos u * θ
  have hcont : Continuous g := Real.continuous_sin.sub (continuous_const.mul continuous_id)
  have hgderiv : ∀ θ : ℝ, HasDerivAt g (Real.cos θ - Real.cos u) θ := fun θ ↦ by
    simpa [g, mul_one] using
      (Real.hasDerivAt_sin θ).fun_sub ((hasDerivAt_id' θ).const_mul (Real.cos u))
  have huLePi : u ≤ Real.pi := huPi.le.trans (half_le_self Real.pi_pos.le)
  have htwoLePi : 2 * u ≤ Real.pi := by linarith
  have hmonoMid : MonotoneOn g (Set.Icc (-u) u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-u) u) hcont.continuousOn
      (fun θ _ ↦ (hgderiv θ).hasDerivWithinAt) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    have habs : |θ| ≤ u := abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩
    rw [← Real.cos_abs θ]
    exact sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) huLePi habs)
  have hantiHi : AntitoneOn g (Set.Icc u (2 * u)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u (2 * u)) hcont.continuousOn
      (fun θ _ ↦ (hgderiv θ).hasDerivWithinAt) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    exact sub_nonpos.mpr
      (Real.cos_le_cos_of_nonneg_of_le_pi hu0 (hθ.2.le.trans htwoLePi) hθ.1.le)
  have hantiLo : AntitoneOn g (Set.Icc (-(2 * u)) (-u)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-(2 * u)) (-u)) hcont.continuousOn
      (fun θ _ ↦ (hgderiv θ).hasDerivWithinAt) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [← Real.cos_neg θ]
    exact sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith [hθ.1])
      (by linarith [hθ.2]))
  have hcosPos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu0, Real.pi_pos], huPi⟩
  have htan := tan_add_two_sin_sub_three_mul_nonneg hu0 huPi
  have hmul : 0 ≤ Real.cos u * (Real.tan u + 2 * Real.sin u - 3 * u) :=
    mul_nonneg hcosPos.le htan
  have hid : Real.cos u * (Real.tan u + 2 * Real.sin u - 3 * u) = g u - g (-(2 * u)) := by
    rw [mul_sub, mul_add, mul_comm (Real.cos u) (Real.tan u), Real.tan_mul_cos hcosPos.ne']
    simp only [g, Real.sin_neg, mul_neg]
    have hsin2 : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
    linarith
  have hLeftEnd : g (-(2 * u)) ≤ g u := sub_nonneg.mp (hid ▸ hmul)
  rcases abs_le.mp ht with ⟨htLo, htHi⟩
  rcases le_total t (-u) with ht1 | ht1
  · exact (hantiLo ⟨le_rfl, by linarith⟩ ⟨htLo, ht1⟩ htLo).trans hLeftEnd
  · rcases le_total t u with ht2 | ht2
    · exact hmonoMid ⟨ht1, ht2⟩ ⟨by linarith, le_rfl⟩ ht2
    · exact hantiHi ⟨le_rfl, by linarith⟩ ⟨ht2, htHi⟩ ht2

/-- Unconditional validity of `IsSinEnvelope` on `[-θMax, θMax]` for `0 ≤ θMax ≤ Real.pi`. -/
theorem isSinEnvelope_sin {θ θMax : ℝ} (h0 : 0 ≤ θMax) (hPi : θMax ≤ Real.pi)
    (hθ : |θ| ≤ θMax) : IsSinEnvelope θ (Real.sin θ) θMax := by
  rcases eq_or_lt_of_le hPi with rfl | hlt
  · simp [isSinEnvelope_iff, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_le_one, Real.neg_one_le_sin]
  · have hu0 : 0 ≤ θMax / 2 := by linarith
    have huPi : θMax / 2 < Real.pi / 2 := by linarith
    have htwo : |θ| ≤ 2 * (θMax / 2) := by linarith [hθ]
    have htwoNeg : |-θ| ≤ 2 * (θMax / 2) := by rw [abs_neg]; linarith [hθ]
    have hUp := sin_sub_cos_mul_le hu0 huPi htwo
    have hLo := sin_sub_cos_mul_le hu0 huPi htwoNeg
    rw [Real.sin_neg, mul_neg] at hLo
    refine ⟨by linarith, by linarith⟩

/-- Even parity of `IsCosineRelaxed`: negating `θ` preserves membership. -/
theorem isCosineRelaxed_neg (θMax θ cs : ℝ) :
    IsCosineRelaxed θMax (-θ) cs ↔ IsCosineRelaxed θMax θ cs := by
  simp [isCosineRelaxed_iff]

/-- Validity of `IsCosineRelaxed` on `[-θMax, θMax]` for all `0 ≤ θMax ≤ Real.pi`,
including the degenerate boundary `θMax = 0`. -/
theorem isCosineRelaxed_cos_of_nonneg {θMax θ : ℝ} (h0 : 0 ≤ θMax)
    (hPi : θMax ≤ Real.pi) (hθ : |θ| ≤ θMax) :
    IsCosineRelaxed θMax θ (Real.cos θ) := by
  rcases eq_or_lt_of_le h0 with rfl | hPos
  · have hθ0 : θ = 0 := abs_nonpos_iff.mp hθ
    subst hθ0
    simp [isCosineRelaxed_iff]
  · exact isCosineRelaxed_cos hPos hPi hθ

end TrigEnvelope

/-! ### 3. Sharpness and out-of-bounds results -/

section Witnesses

/-- Out-of-interval exclusion for `IsQuadEnvelope`: whenever `xLo ≤ xHi` and `x ∉ [xLo, xHi]`,
no `w` satisfies `IsQuadEnvelope xLo xHi x w`. -/
theorem not_isQuadEnvelope_of_lt_or_gt {xLo xHi x w : ℝ} (hBounds : xLo ≤ xHi)
    (hx : x < xLo ∨ xHi < x) : ¬ IsQuadEnvelope xLo xHi x w := fun h ↦ by
  have hmem := h.mem_Icc hBounds
  rcases hx with hlt | hgt <;> linarith [hmem.1, hmem.2]

/-- Sharpness witness for the quadratic envelope: outside `[1, 3]`, `(4, 4 ^ 2)` violates
`IsQuadEnvelope` on `[1, 3]`. -/
theorem not_isQuadEnvelope_sq_outside :
    ¬ IsQuadEnvelope 1 3 4 (4 ^ 2) :=
  not_isQuadEnvelope_of_lt_or_gt (by norm_num) (Or.inr (by norm_num))

/-- Sharpness witness for `isSinEnvelope_sin`: outside `[-π / 3, π / 3]`, `θ = -π` fails
`IsSinEnvelope`. -/
theorem not_isSinEnvelope_sin_outside :
    ¬ IsSinEnvelope (-Real.pi) (Real.sin (-Real.pi)) (Real.pi / 3) := by
  rw [isSinEnvelope_iff, Real.sin_neg, Real.sin_pi, neg_zero]
  rintro ⟨hUp, _⟩
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_six] at hUp
  have hsqrt : (1 : ℝ) < √3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- Sharpness witness for the `θMax ≤ Real.pi` bound in `isSinEnvelope_sin`: at `θMax = 2 * π`,
`θ = 3 * π / 2` satisfies `|θ| ≤ θMax` yet violates `IsSinEnvelope`. -/
theorem not_isSinEnvelope_sin_above_pi :
    ¬ IsSinEnvelope (3 * Real.pi / 2) (Real.sin (3 * Real.pi / 2)) (2 * Real.pi) := by
  rw [isSinEnvelope_iff]
  rintro ⟨hUp, _⟩
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi,
    show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
    Real.cos_pi] at hUp
  linarith [Real.pi_gt_three]

end Witnesses

end PaperLib.Optimization
