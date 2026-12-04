module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quadratic-Convex (QC) Trigonometric Envelopes

Domain-agnostic quadratic-convex (QC) relaxation envelopes for `Real.cos` and `Real.sin` on
subintervals `[xLo, xHi] ⊆ [-π / 2, π / 2]`, together with soundness, convexity in `ℝ × ℝ`,
exact interval value bounds for trilinear lifting, and non-vacuity and sharpness witnesses.

## Main definitions

- `PaperLib.Optimization.InQCCosEnvelope`: quadratic-convex (QC) cosine envelope predicate on
  `[xLo, xHi]`, bounded below by the secant chord and above by the symmetric quadratic cap.
- `PaperLib.Optimization.InQCSinEnvelope`: quadratic-convex (QC) sine envelope predicate on
  `[xLo, xHi]`, combining symmetric tangent-shifted lines when `0 ∈ [xLo, xHi]` with one-sided
  secant bounds on nonnegative or nonpositive intervals.
- `PaperLib.Optimization.qcCosMin`, `PaperLib.Optimization.qcCosMax`: exact interval lower and
  upper bounds on the QC cosine envelope over `[xLo, xHi]`.
- `PaperLib.Optimization.qcSinMin`, `PaperLib.Optimization.qcSinMax`: exact interval lower and
  upper bounds on the QC sine envelope over `[xLo, xHi]`.

## Main results

- `PaperLib.Optimization.inQCCosEnvelope_def`, `PaperLib.Optimization.inQCCosEnvelope_iff`,
  `PaperLib.Optimization.inQCSinEnvelope_def`, `PaperLib.Optimization.inQCSinEnvelope_iff`.
- `PaperLib.Optimization.cos_mem_inQCCosEnvelope`,
  `PaperLib.Optimization.sin_mem_inQCSinEnvelope`: pointwise soundness of the QC cosine and sine
  envelopes on `[xLo, xHi] ⊆ [-π / 2, π / 2]`.
- `PaperLib.Optimization.convex_inQCCosEnvelope`, `PaperLib.Optimization.convex_inQCSinEnvelope`:
  convexity of the restricted QC envelope regions in `ℝ × ℝ`.
- `PaperLib.Optimization.qcCosMin_def`, `PaperLib.Optimization.qcCosMax_def`,
  `PaperLib.Optimization.qcSinMin_def`, `PaperLib.Optimization.qcSinMax_def`,
  `PaperLib.Optimization.qcCosMin_le_of_inQCCosEnvelope`,
  `PaperLib.Optimization.le_qcCosMax_of_inQCCosEnvelope`,
  `PaperLib.Optimization.qcCosMin_le_cos`, `PaperLib.Optimization.cos_le_qcCosMax`,
  `PaperLib.Optimization.qcCosMin_le_qcCosMax`, `PaperLib.Optimization.qcSinMin_le_sin`,
  `PaperLib.Optimization.sin_le_qcSinMax`, `PaperLib.Optimization.qcSinMin_le_qcSinMax`.
- Non-vacuity and sharpness witnesses on `[-π / 3, π / 3]` are verified as `private` theorems.

## References

- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002. DOI: `10.1007/978-1-4757-3532-1`,
  ISBN: `9781441952356`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: `10.1017/cbo9780511804441`, ISBN: `978-0-521-83378-3`.
- C. Coffrin, H. L. Hijazi, and P. Van Hentenryck, *The QC Relaxation: A Theoretical and
  Computational Study on Optimal Power Flow*, IEEE Transactions on Power Systems 31 (2015),
  3008–3018. DOI: `10.1109/tpwrs.2015.2463111`.
- H. Hijazi, C. Coffrin, and P. Van Hentenryck, *Convex quadratic relaxations for mixed-integer
  nonlinear programs in power systems*, Mathematical Programming Computation 9 (2016), 321–367.
  DOI: `10.1007/s12532-016-0112-z`.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175.
  DOI: `10.1007/bf01580665`.
-/

public section

namespace PaperLib.Optimization

private lemma affine_combo_qc {a b m x₀ y₀ x₁ x₂ : ℝ} (hab : a + b = 1) :
    a * (m * (x₁ - x₀) + y₀) + b * (m * (x₂ - x₀) + y₀) =
      m * ((a * x₁ + b * x₂) - x₀) + y₀ := by
  calc
    a * (m * (x₁ - x₀) + y₀) + b * (m * (x₂ - x₀) + y₀)
        = m * (a * x₁ + b * x₂) + (a + b) * (y₀ - m * x₀) := by ring
    _ = m * ((a * x₁ + b * x₂) - x₀) + y₀ := by rw [hab]; ring

private lemma affine_le_snd_combo_qc {a b m x₀ y₀ : ℝ} {p q : ℝ × ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : m * (p.1 - x₀) + y₀ ≤ p.2) (hq : m * (q.1 - x₀) + y₀ ≤ q.2) :
    m * ((a * p.1 + b * q.1) - x₀) + y₀ ≤ a * p.2 + b * q.2 := by
  have hid := affine_combo_qc (m := m) (x₀ := x₀) (y₀ := y₀) (x₁ := p.1) (x₂ := q.1) hab
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

private lemma snd_le_affine_combo_qc {a b m x₀ y₀ : ℝ} {p q : ℝ × ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : p.2 ≤ m * (p.1 - x₀) + y₀) (hq : q.2 ≤ m * (q.1 - x₀) + y₀) :
    a * p.2 + b * q.2 ≤ m * ((a * p.1 + b * q.1) - x₀) + y₀ := by
  have hid := affine_combo_qc (m := m) (x₀ := x₀) (y₀ := y₀) (x₁ := p.1) (x₂ := q.1) hab
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-! ### Quadratic-convex (QC) cosine and sine envelopes -/

section QCEnvelopes

/-- Quadratic-convex (QC) cosine envelope membership on `[xLo, xHi]`, bounded below by the
secant chord and above by the symmetric quadratic cap with `xm = max |xLo| |xHi|`. -/
@[expose] def InQCCosEnvelope (xLo xHi x c : ℝ) : Prop :=
  ((Real.cos xHi - Real.cos xLo) / (xHi - xLo)) * (x - xLo) + Real.cos xLo ≤ c ∧
  c ≤ 1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * x ^ 2

/-- Definitional unfolding lemma for `PaperLib.Optimization.InQCCosEnvelope`. -/
theorem inQCCosEnvelope_def (xLo xHi x c : ℝ) :
    InQCCosEnvelope xLo xHi x c =
      (((Real.cos xHi - Real.cos xLo) / (xHi - xLo)) * (x - xLo) + Real.cos xLo ≤ c ∧
      c ≤ 1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * x ^ 2) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.InQCCosEnvelope`. -/
@[simp, grind =]
theorem inQCCosEnvelope_iff (xLo xHi x c : ℝ) :
    InQCCosEnvelope xLo xHi x c ↔
      ((Real.cos xHi - Real.cos xLo) / (xHi - xLo)) * (x - xLo) + Real.cos xLo ≤ c ∧
      c ≤ 1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * x ^ 2 :=
  Iff.rfl

/-- Quadratic-convex (QC) sine envelope membership on `[xLo, xHi]`, with symmetric
`cos (xm / 2)` tangent-shifted lines when `0 ∈ [xLo, xHi]` and one-sided secant bounds on
nonnegative or nonpositive intervals. -/
@[expose] def InQCSinEnvelope (xLo xHi x s : ℝ) : Prop :=
  (xLo ≤ 0 ∧ 0 ≤ xHi →
    Real.cos (max |xLo| |xHi| / 2) * (x + max |xLo| |xHi| / 2) -
      Real.sin (max |xLo| |xHi| / 2) ≤ s ∧
    s ≤ Real.cos (max |xLo| |xHi| / 2) * (x - max |xLo| |xHi| / 2) +
      Real.sin (max |xLo| |xHi| / 2)) ∧
  (0 ≤ xLo →
    ((Real.sin xHi - Real.sin xLo) / (xHi - xLo)) * (x - xLo) + Real.sin xLo ≤ s) ∧
  (xHi ≤ 0 →
    s ≤ ((Real.sin xHi - Real.sin xLo) / (xHi - xLo)) * (x - xLo) + Real.sin xLo)

/-- Definitional unfolding lemma for `PaperLib.Optimization.InQCSinEnvelope`. -/
theorem inQCSinEnvelope_def (xLo xHi x s : ℝ) :
    InQCSinEnvelope xLo xHi x s =
      ((xLo ≤ 0 ∧ 0 ≤ xHi →
        Real.cos (max |xLo| |xHi| / 2) * (x + max |xLo| |xHi| / 2) -
          Real.sin (max |xLo| |xHi| / 2) ≤ s ∧
        s ≤ Real.cos (max |xLo| |xHi| / 2) * (x - max |xLo| |xHi| / 2) +
          Real.sin (max |xLo| |xHi| / 2)) ∧
      (0 ≤ xLo →
        ((Real.sin xHi - Real.sin xLo) / (xHi - xLo)) * (x - xLo) + Real.sin xLo ≤ s) ∧
      (xHi ≤ 0 →
        s ≤ ((Real.sin xHi - Real.sin xLo) / (xHi - xLo)) * (x - xLo) + Real.sin xLo)) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.InQCSinEnvelope`. -/
@[grind =]
theorem inQCSinEnvelope_iff (xLo xHi x s : ℝ) :
    InQCSinEnvelope xLo xHi x s ↔
      (xLo ≤ 0 ∧ 0 ≤ xHi →
        Real.cos (max |xLo| |xHi| / 2) * (x + max |xLo| |xHi| / 2) -
          Real.sin (max |xLo| |xHi| / 2) ≤ s ∧
        s ≤ Real.cos (max |xLo| |xHi| / 2) * (x - max |xLo| |xHi| / 2) +
          Real.sin (max |xLo| |xHi| / 2)) ∧
      (0 ≤ xLo →
        ((Real.sin xHi - Real.sin xLo) / (xHi - xLo)) * (x - xLo) + Real.sin xLo ≤ s) ∧
      (xHi ≤ 0 →
        s ≤ ((Real.sin xHi - Real.sin xLo) / (xHi - xLo)) * (x - xLo) + Real.sin xLo) :=
  Iff.rfl

/-- Every point `(x, cos x)` for `x ∈ [xLo, xHi] ⊆ [-π/2, π/2]` with `xLo < xHi` lies in the
QC cosine envelope `InQCCosEnvelope`. -/
theorem cos_mem_inQCCosEnvelope {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxlt : xLo < xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    InQCCosEnvelope xLo xHi x (Real.cos x) := by
  have hdiff : xHi - xLo ≠ 0 := (sub_pos.mpr hxlt).ne'
  refine ⟨?_, ?_⟩
  · set t : ℝ := (x - xLo) / (xHi - xLo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hxlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hxlt)).mpr (sub_le_sub_right hx.2 xLo)
    have hcombo : (1 - t) • xLo + t • xHi = x := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hconc := strictConcaveOn_cos_Icc.concaveOn.2
      ⟨hxLo, hxlt.le.trans hxHi⟩ ⟨hxLo.trans hxlt.le, hxHi⟩
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [hcombo] at hconc
    refine le_trans (le_of_eq ?_) hconc
    simp only [smul_eq_mul, t]; field_simp; ring
  · set xm : ℝ := max |xLo| |xHi|
    have hxm_pos : 0 < xm := by
      rcases lt_or_ge xLo 0 with hneg | hnonneg
      · exact lt_of_lt_of_le (abs_pos.mpr hneg.ne) (le_max_left _ _)
      · exact lt_of_lt_of_le (abs_pos.mpr (lt_of_le_of_lt hnonneg hxlt).ne') (le_max_right _ _)
    have hxm_le : xm ≤ Real.pi / 2 :=
      max_le (abs_le.mpr ⟨hxLo, hxlt.le.trans hxHi⟩) (abs_le.mpr ⟨hxLo.trans hxlt.le, hxHi⟩)
    have hx_le : |x| ≤ xm := by
      rw [abs_le]
      exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le xLo)).trans hx.1,
        hx.2.trans ((le_abs_self xHi).trans (le_max_right _ _))⟩
    set t : ℝ := |x| / xm
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg x) hxm_pos.le
    have ht1 : t ≤ 1 := (div_le_one hxm_pos).mpr hx_le
    have hcombo : (1 - t) • (0 : ℝ) + t • (xm / 2) = |x| / 2 := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := 0) (y := xm / 2)
      ⟨le_rfl, Real.pi_nonneg⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [hcombo, Real.sin_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconc
    have hsin_sq : (t * Real.sin (xm / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]))) hconc 2
    rw [mul_pow, Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
      show 2 * (xm / 2) = xm by ring, show 2 * (|x| / 2) = |x| by ring, Real.cos_abs] at hsin_sq
    have ht_sq : t ^ 2 = x ^ 2 / xm ^ 2 := by simp only [t, div_pow, sq_abs]
    rw [ht_sq] at hsin_sq
    linarith [show (x ^ 2 / xm ^ 2) * (1 - Real.cos xm) =
      ((1 - Real.cos xm) / xm ^ 2) * x ^ 2 by ring]

private lemma qcSinUpper_neg_endpoint_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hwpi : w ≤ Real.pi / 4) :
    0 ≤ Real.sin (2 * w) + Real.sin w - 3 * w * Real.cos w := by
  let g : ℝ → ℝ := fun t ↦ 3 * t * Real.cos (t / 2) - 2 * Real.sin (3 * t / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((3 / 2) * Real.sin (t / 2) * (4 * Real.sin t - t)) t := by
    intro t
    have h1 := ((hasDerivAt_id t).const_mul 3).mul
      ((Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2))
    have h2 := ((Real.hasDerivAt_sin (3 * t / 2)).comp t
      (((hasDerivAt_id t).const_mul 3).div_const 2)).const_mul 2
    have h3 : HasDerivAt g
        ((3 * 1 * Real.cos (t / 2) + 3 * t * (-Real.sin (t / 2) * (1 / 2))) -
          2 * (Real.cos (3 * t / 2) * (3 * 1 / 2))) t := h1.sub h2
    refine h3.congr_deriv ?_
    have htrig : Real.cos (t / 2) - Real.cos (3 * t / 2) =
        2 * Real.sin t * Real.sin (t / 2) := by
      rw [Real.cos_sub_cos, show (t / 2 + 3 * t / 2) / 2 = t by ring,
        show (t / 2 - 3 * t / 2) / 2 = -(t / 2) by ring, Real.sin_neg]
      ring
    linarith
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 ≤ g t := by
    have hmono : MonotoneOn g (Set.Icc 0 (Real.pi / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      have hsin : 0 ≤ Real.sin (t / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      have hj := Real.mul_le_sin (x := t) ht.1.le (by linarith [ht.2, Real.pi_pos])
      have hcoef : (1 : ℝ) ≤ 8 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
      have hmul := mul_le_mul_of_nonneg_right hcoef ht.1.le
      have hjordan : t ≤ 4 * Real.sin t := by
        linarith [show 8 / Real.pi * t = 4 * (2 / Real.pi * t) by ring]
      exact mul_nonneg (mul_nonneg (by positivity) hsin) (sub_nonneg.mpr hjordan)
    intro t ht
    simpa [show g 0 = 0 by simp [g]] using hmono ⟨le_rfl, by positivity⟩ ht ht.1
  let ψ : ℝ → ℝ := fun t ↦ Real.sin (2 * t) + Real.sin t - 3 * t * Real.cos t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (2 * Real.sin (t / 2) * g t) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    have h2 := Real.hasDerivAt_sin t
    have h3 := ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cos t)
    have h4 : HasDerivAt ψ (Real.cos (2 * t) * (2 * 1) + Real.cos t -
        (3 * 1 * Real.cos t + 3 * t * -Real.sin t)) t := (h1.add h2).sub h3
    refine h4.congr_deriv ?_
    have hcos : Real.cos (2 * t) - Real.cos t =
        -2 * Real.sin (3 * t / 2) * Real.sin (t / 2) := by
      rw [Real.cos_sub_cos, show (2 * t + t) / 2 = 3 * t / 2 by ring,
        show (2 * t - t) / 2 = t / 2 by ring]
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [two_mul] using Real.sin_two_mul (t / 2)
    have hgoal : Real.cos (2 * t) * (2 * 1) + Real.cos t -
          (3 * 1 * Real.cos t + 3 * t * -Real.sin t) =
        2 * (Real.cos (2 * t) - Real.cos t) + 3 * t * Real.sin t := by ring
    rw [hgoal, hcos, hsin]
    dsimp only [g]
    ring
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (Real.pi / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hψ_deriv t).deriv]
    have hsin : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    exact mul_nonneg (mul_nonneg (by positivity) hsin) (hg_nonneg t ⟨ht.1.le, ht.2.le⟩)
  simpa [ψ, show ψ 0 = 0 by simp [ψ]] using hψ_mono ⟨le_rfl, by positivity⟩ ⟨hw0, hwpi⟩ hw0

private lemma sin_le_qcUpper_of_mem_Icc {u x : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2)
    (hx : x ∈ Set.Icc (-u) u) :
    Real.sin x ≤ Real.cos (u / 2) * (x - u / 2) + Real.sin (u / 2) := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos (u / 2) * (t - u / 2) + Real.sin (u / 2) - Real.sin t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (Real.cos (u / 2) - Real.cos t) t := by
    intro t
    have h1 := ((hasDerivAt_id t).sub_const (u / 2)).const_mul (Real.cos (u / 2))
    exact ((h1.add_const (Real.sin (u / 2))).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
  have hφ_half : φ (u / 2) = 0 := by simp [φ]
  have hφ_nonneg : 0 ≤ φ x := by
    rcases le_or_gt x (-(u / 2)) with hx1 | hx1
    · have hmono : MonotoneOn φ (Set.Icc (-u) (-(u / 2))) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv, sub_nonneg, ← Real.cos_neg t]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.2])
      have hneg_u : 0 ≤ φ (-u) := by
        have hψ := qcSinUpper_neg_endpoint_nonneg (by linarith : 0 ≤ u / 2)
          (by linarith : u / 2 ≤ Real.pi / 4)
        rw [show 2 * (u / 2) = u by ring] at hψ
        have heq : φ (-u) = Real.sin u + Real.sin (u / 2) - 3 * (u / 2) * Real.cos (u / 2) := by
          dsimp only [φ]
          rw [Real.sin_neg]
          ring
        linarith
      exact hneg_u.trans (hmono ⟨le_rfl, by linarith⟩ ⟨hx.1, hx1⟩ hx.1)
    · rcases le_or_gt x (u / 2) with hx2 | hx2
      · have hanti : AntitoneOn φ (Set.Icc (-(u / 2)) (u / 2)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
          rw [interior_Icc] at ht
          rw [(hφ_deriv t).deriv, sub_nonpos, ← Real.cos_abs t]
          have htabs : |t| ≤ u / 2 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg t, htabs.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ htabs
        simpa [hφ_half] using hanti ⟨hx1.le, hx2⟩ ⟨by linarith, le_rfl⟩ hx2
      · have hmono : MonotoneOn φ (Set.Icc (u / 2) u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
          rw [interior_Icc] at ht
          rw [(hφ_deriv t).deriv, sub_nonneg]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1.le
        simpa [hφ_half] using hmono ⟨le_rfl, by linarith⟩ ⟨hx2.le, hx.2⟩ hx2.le
  dsimp only [φ] at hφ_nonneg
  linarith

/-- Every point `(x, sin x)` for `x ∈ [xLo, xHi] ⊆ [-π/2, π/2]` with `xLo < xHi` lies in the
QC sine envelope `InQCSinEnvelope`. -/
theorem sin_mem_inQCSinEnvelope {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxlt : xLo < xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    InQCSinEnvelope xLo xHi x (Real.sin x) := by
  have hdiff : xHi - xLo ≠ 0 := (sub_pos.mpr hxlt).ne'
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hxLo0, _hxHi0⟩
    set xm : ℝ := max |xLo| |xHi|
    have hxm_nonneg : 0 ≤ xm := le_max_of_le_left (abs_nonneg _)
    have hxm_le : xm ≤ Real.pi / 2 :=
      max_le (abs_le.mpr ⟨hxLo, hxLo0.trans (by linarith [Real.pi_pos])⟩)
        (abs_le.mpr ⟨by linarith [Real.pi_pos], hxHi⟩)
    have hx_mem : x ∈ Set.Icc (-xm) xm :=
      ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le xLo)).trans hx.1,
        hx.2.trans ((le_abs_self xHi).trans (le_max_right _ _))⟩
    have hup := sin_le_qcUpper_of_mem_Icc hxm_nonneg hxm_le hx_mem
    have hlo := sin_le_qcUpper_of_mem_Icc hxm_nonneg hxm_le (x := -x)
      ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
    rw [Real.sin_neg] at hlo
    exact ⟨by linarith, hup⟩
  · intro hxLo0
    set t : ℝ := (x - xLo) / (xHi - xLo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hxlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hxlt)).mpr (sub_le_sub_right hx.2 xLo)
    have hcombo : (1 - t) • xLo + t • xHi = x := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := xLo) (y := xHi)
      ⟨hxLo0, hxlt.le.trans (hxHi.trans (by linarith [Real.pi_pos]))⟩
      ⟨hxLo0.trans hxlt.le, hxHi.trans (by linarith [Real.pi_pos])⟩
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [hcombo] at hconc
    refine le_trans (le_of_eq ?_) hconc
    simp only [smul_eq_mul, t]; field_simp; ring
  · intro hxHi0
    set t : ℝ := (x - xLo) / (xHi - xLo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hxlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hxlt)).mpr (sub_le_sub_right hx.2 xLo)
    have hcombo : (1 - t) • (-xLo) + t • (-xHi) = -x := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := -xLo) (y := -xHi)
      ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    rw [hcombo, Real.sin_neg, Real.sin_neg, Real.sin_neg] at hconc
    have hle : Real.sin x ≤ (1 - t) * Real.sin xLo + t * Real.sin xHi := by
      simp only [smul_eq_mul] at hconc; linarith
    refine hle.trans_eq ?_
    simp only [t]; field_simp; ring

/-- The QC cosine envelope feasible region `{(x, c) ∈ ℝ² | xLo ≤ x ≤ xHi ∧ InQCCosEnvelope}`
is convex in `ℝ × ℝ`. -/
theorem convex_inQCCosEnvelope (xLo xHi : ℝ) :
    Convex ℝ {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ InQCCosEnvelope xLo xHi p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp_lo, hp_hi⟩
  rcases hq with ⟨hq1, hq2, hq_lo, hq_hi⟩
  have hxLo_comb : a * xLo + b * xLo = xLo := by rw [← add_mul, hab, one_mul]
  have hxHi_comb : a * xHi + b * xHi = xHi := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change xLo ≤ a * p.1 + b * q.1
    linarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
  · change a * p.1 + b * q.1 ≤ xHi
    linarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]
  · exact affine_le_snd_combo_qc ha hb hab hp_lo hq_lo
  · change a * p.2 + b * q.2 ≤
        1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * (a * p.1 + b * q.1) ^ 2
    set k : ℝ := (1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
    have hsq : (a * p.1 + b * q.1) ^ 2 ≤ a * p.1 ^ 2 + b * q.1 ^ 2 := by
      have hdiff : a * p.1 ^ 2 + b * q.1 ^ 2 - (a * p.1 + b * q.1) ^ 2 =
          a * b * (p.1 - q.1) ^ 2 := by
        calc
          a * p.1 ^ 2 + b * q.1 ^ 2 - (a * p.1 + b * q.1) ^ 2
              = (a + b) * (a * p.1 ^ 2 + b * q.1 ^ 2) - (a * p.1 + b * q.1) ^ 2 := by
            rw [hab, one_mul]
          _ = a * b * (p.1 - q.1) ^ 2 := by ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1))]
    have hk_sq := mul_le_mul_of_nonneg_left hsq hk
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hp_hi ha)
      (mul_le_mul_of_nonneg_left hq_hi hb)
    have hid : a * (1 - k * p.1 ^ 2) + b * (1 - k * q.1 ^ 2) =
        1 - k * (a * p.1 ^ 2 + b * q.1 ^ 2) := by
      calc
        a * (1 - k * p.1 ^ 2) + b * (1 - k * q.1 ^ 2)
            = (a + b) - k * (a * p.1 ^ 2 + b * q.1 ^ 2) := by ring
        _ = 1 - k * (a * p.1 ^ 2 + b * q.1 ^ 2) := by rw [hab]
    linarith [hid]

/-- The QC sine envelope feasible region `{(x, s) ∈ ℝ² | xLo ≤ x ≤ xHi ∧ InQCSinEnvelope}`
is convex in `ℝ × ℝ`. -/
theorem convex_inQCSinEnvelope (xLo xHi : ℝ) :
    Convex ℝ {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ InQCSinEnvelope xLo xHi p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp_mid, hp_pos, hp_neg⟩
  rcases hq with ⟨hq1, hq2, hq_mid, hq_pos, hq_neg⟩
  have hxLo_comb : a * xLo + b * xLo = xLo := by rw [← add_mul, hab, one_mul]
  have hxHi_comb : a * xHi + b * xHi = xHi := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change xLo ≤ a * p.1 + b * q.1
    linarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
  · change a * p.1 + b * q.1 ≤ xHi
    linarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]
  · intro hmid
    obtain ⟨hp_l, hp_u⟩ := hp_mid hmid
    obtain ⟨hq_l, hq_u⟩ := hq_mid hmid
    refine ⟨?_, snd_le_affine_combo_qc ha hb hab hp_u hq_u⟩
    simpa [sub_neg_eq_add, ← sub_eq_add_neg] using affine_le_snd_combo_qc
      (x₀ := -(max |xLo| |xHi| / 2)) (y₀ := -Real.sin (max |xLo| |xHi| / 2))
      (m := Real.cos (max |xLo| |xHi| / 2)) ha hb hab
      (by simpa [sub_neg_eq_add, ← sub_eq_add_neg] using hp_l)
      (by simpa [sub_neg_eq_add, ← sub_eq_add_neg] using hq_l)
  · intro hpos
    exact affine_le_snd_combo_qc ha hb hab (hp_pos hpos) (hq_pos hpos)
  · intro hneg
    exact snd_le_affine_combo_qc ha hb hab (hp_neg hneg) (hq_neg hneg)

end QCEnvelopes

/-! ### Interval value bounds for QC trigonometric lifting -/

section IntervalBounds

/-- Lower bound on the QC cosine envelope over `[xLo, xHi]`: `min (cos xLo) (cos xHi)`. -/
@[expose] noncomputable def qcCosMin (xLo xHi : ℝ) : ℝ :=
  min (Real.cos xLo) (Real.cos xHi)

/-- Definitional unfolding lemma for `qcCosMin`. -/
theorem qcCosMin_def (xLo xHi : ℝ) :
    qcCosMin xLo xHi = min (Real.cos xLo) (Real.cos xHi) :=
  rfl

/-- Upper bound on the QC cosine envelope over `[xLo, xHi]`, given by evaluating the
quadratic upper cap at the point of `[xLo, xHi]` closest to `0`. -/
@[expose] noncomputable def qcCosMax (xLo xHi : ℝ) : ℝ :=
  if xLo ≤ 0 ∧ 0 ≤ xHi then 1
  else if 0 < xLo then
    1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * xLo ^ 2
  else
    1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * xHi ^ 2

/-- Definitional unfolding lemma for `qcCosMax`. -/
theorem qcCosMax_def (xLo xHi : ℝ) :
    qcCosMax xLo xHi =
      (if xLo ≤ 0 ∧ 0 ≤ xHi then 1
      else if 0 < xLo then
        1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * xLo ^ 2
      else
        1 - ((1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2) * xHi ^ 2) :=
  rfl

/-- Lower bound for the QC sine envelope over `[xLo, xHi]`: the shifted lower tangent at `xLo`
when `xLo ≤ 0 ≤ xHi`, and `sin xLo` otherwise. -/
@[expose] noncomputable def qcSinMin (xLo xHi : ℝ) : ℝ :=
  if xLo ≤ 0 ∧ 0 ≤ xHi then
    Real.cos (max |xLo| |xHi| / 2) * (xLo + max |xLo| |xHi| / 2) -
      Real.sin (max |xLo| |xHi| / 2)
  else Real.sin xLo

/-- Definitional unfolding lemma for `qcSinMin`. -/
theorem qcSinMin_def (xLo xHi : ℝ) :
    qcSinMin xLo xHi =
      (if xLo ≤ 0 ∧ 0 ≤ xHi then
        Real.cos (max |xLo| |xHi| / 2) * (xLo + max |xLo| |xHi| / 2) -
          Real.sin (max |xLo| |xHi| / 2)
      else Real.sin xLo) :=
  rfl

/-- Upper bound for the QC sine envelope over `[xLo, xHi]`: the shifted upper tangent at `xHi`
when `xLo ≤ 0 ≤ xHi`, and `sin xHi` otherwise. -/
@[expose] noncomputable def qcSinMax (xLo xHi : ℝ) : ℝ :=
  if xLo ≤ 0 ∧ 0 ≤ xHi then
    Real.cos (max |xLo| |xHi| / 2) * (xHi - max |xLo| |xHi| / 2) +
      Real.sin (max |xLo| |xHi| / 2)
  else Real.sin xHi

/-- Definitional unfolding lemma for `qcSinMax`. -/
theorem qcSinMax_def (xLo xHi : ℝ) :
    qcSinMax xLo xHi =
      (if xLo ≤ 0 ∧ 0 ≤ xHi then
        Real.cos (max |xLo| |xHi| / 2) * (xHi - max |xLo| |xHi| / 2) +
          Real.sin (max |xLo| |xHi| / 2)
      else Real.sin xHi) :=
  rfl

/-- Every `(x, c)` in `InQCCosEnvelope xLo xHi` with `x ∈ [xLo, xHi]` satisfies
`qcCosMin xLo xHi ≤ c`. -/
theorem qcCosMin_le_of_inQCCosEnvelope {xLo xHi x c : ℝ} (hlt : xLo < xHi)
    (hx : x ∈ Set.Icc xLo xHi) (hc : InQCCosEnvelope xLo xHi x c) :
    qcCosMin xLo xHi ≤ c := by
  have hdiff : 0 < xHi - xLo := sub_pos.mpr hlt
  set t : ℝ := (x - xLo) / (xHi - xLo)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hdiff.le
  have ht1 : t ≤ 1 := (div_le_one hdiff).mpr (sub_le_sub_right hx.2 xLo)
  have hsec : ((Real.cos xHi - Real.cos xLo) / (xHi - xLo)) * (x - xLo) + Real.cos xLo =
      (1 - t) * Real.cos xLo + t * Real.cos xHi := by
    have hne : xHi - xLo ≠ 0 := hdiff.ne'
    dsimp only [t]; field_simp; ring
  have hmin_le : min (Real.cos xLo) (Real.cos xHi) ≤
      (1 - t) * Real.cos xLo + t * Real.cos xHi := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (Real.cos xLo) (Real.cos xHi))
      (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (Real.cos xLo) (Real.cos xHi)) ht0
    linarith
  rw [qcCosMin_def]
  linarith [hc.1, hsec]

/-- Every `(x, c)` in `InQCCosEnvelope xLo xHi` with `x ∈ [xLo, xHi]` satisfies
`c ≤ qcCosMax xLo xHi`. -/
theorem le_qcCosMax_of_inQCCosEnvelope {xLo xHi x c : ℝ}
    (hx : x ∈ Set.Icc xLo xHi) (hc : InQCCosEnvelope xLo xHi x c) :
    c ≤ qcCosMax xLo xHi := by
  set k : ℝ := (1 - Real.cos (max |xLo| |xHi|)) / (max |xLo| |xHi|) ^ 2
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hc_hi : c ≤ 1 - k * x ^ 2 := hc.2
  rw [qcCosMax_def]
  split_ifs with h0 hpos
  · exact hc_hi.trans (sub_le_self _ (mul_nonneg hk (sq_nonneg x)))
  · have hxLo_sq : xLo ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    have hmul : k * xLo ^ 2 ≤ k * x ^ 2 := mul_le_mul_of_nonneg_left hxLo_sq hk
    linarith
  · have hxHi_neg : xHi < 0 := by
      by_contra h
      push Not at h
      exact h0 ⟨by linarith [not_lt.mp hpos], h⟩
    have hxHi_sq : xHi ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
    have hmul : k * xHi ^ 2 ≤ k * x ^ 2 := mul_le_mul_of_nonneg_left hxHi_sq hk
    linarith

/-- Cosine lower bound `qcCosMin xLo xHi ≤ cos x` on `[xLo, xHi] ⊆ [-π/2, π/2]`. -/
theorem qcCosMin_le_cos {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo) (hlt : xLo < xHi)
    (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    qcCosMin xLo xHi ≤ Real.cos x :=
  qcCosMin_le_of_inQCCosEnvelope hlt hx (cos_mem_inQCCosEnvelope hxLo hlt hxHi hx)

/-- Cosine upper bound `cos x ≤ qcCosMax xLo xHi` on `[xLo, xHi] ⊆ [-π/2, π/2]`. -/
theorem cos_le_qcCosMax {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo) (hlt : xLo < xHi)
    (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Real.cos x ≤ qcCosMax xLo xHi :=
  le_qcCosMax_of_inQCCosEnvelope hx (cos_mem_inQCCosEnvelope hxLo hlt hxHi hx)

/-- Consistency `qcCosMin xLo xHi ≤ qcCosMax xLo xHi` on `[xLo, xHi] ⊆ [-π/2, π/2]`. -/
theorem qcCosMin_le_qcCosMax {xLo xHi : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo) (hlt : xLo < xHi)
    (hxHi : xHi ≤ Real.pi / 2) :
    qcCosMin xLo xHi ≤ qcCosMax xLo xHi :=
  (qcCosMin_le_cos hxLo hlt hxHi ⟨le_rfl, hlt.le⟩).trans
    (cos_le_qcCosMax hxLo hlt hxHi ⟨le_rfl, hlt.le⟩)

/-- Sine lower bound `qcSinMin xLo xHi ≤ sin x` on `[xLo, xHi] ⊆ [-π/2, π/2]`. -/
theorem qcSinMin_le_sin {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo) (hlt : xLo < xHi)
    (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    qcSinMin xLo xHi ≤ Real.sin x := by
  rw [qcSinMin_def]
  split_ifs with h0
  · have hmem := (sin_mem_inQCSinEnvelope hxLo hlt hxHi hx).1 h0
    have hxm0 : 0 ≤ max |xLo| |xHi| / 2 := by positivity
    have hxm_le : max |xLo| |xHi| / 2 ≤ Real.pi / 4 := by
      have hxm : max |xLo| |xHi| ≤ Real.pi / 2 :=
        max_le (abs_le.mpr ⟨hxLo, h0.1.trans (by linarith [Real.pi_pos])⟩)
          (abs_le.mpr ⟨by linarith [Real.pi_pos], hxHi⟩)
      linarith
    have hcos_nonneg : 0 ≤ Real.cos (max |xLo| |xHi| / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith [hx.1, hmem.1]
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨hxLo, hx.1.trans (hx.2.trans hxHi)⟩ ⟨hxLo.trans hx.1, hx.2.trans hxHi⟩ hx.1

/-- Sine upper bound `sin x ≤ qcSinMax xLo xHi` on `[xLo, xHi] ⊆ [-π/2, π/2]`. -/
theorem sin_le_qcSinMax {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo) (hlt : xLo < xHi)
    (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Real.sin x ≤ qcSinMax xLo xHi := by
  rw [qcSinMax_def]
  split_ifs with h0
  · have hmem := (sin_mem_inQCSinEnvelope hxLo hlt hxHi hx).1 h0
    have hxm0 : 0 ≤ max |xLo| |xHi| / 2 := by positivity
    have hxm_le : max |xLo| |xHi| / 2 ≤ Real.pi / 4 := by
      have hxm : max |xLo| |xHi| ≤ Real.pi / 2 :=
        max_le (abs_le.mpr ⟨hxLo, h0.1.trans (by linarith [Real.pi_pos])⟩)
          (abs_le.mpr ⟨by linarith [Real.pi_pos], hxHi⟩)
      linarith
    have hcos_nonneg : 0 ≤ Real.cos (max |xLo| |xHi| / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith [hx.2, hmem.2]
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨hxLo.trans hx.1, hx.2.trans hxHi⟩ ⟨hxLo.trans hlt.le, hxHi⟩ hx.2

/-- Consistency `qcSinMin xLo xHi ≤ qcSinMax xLo xHi` on `[xLo, xHi] ⊆ [-π/2, π/2]`. -/
theorem qcSinMin_le_qcSinMax {xLo xHi : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo) (hlt : xLo < xHi)
    (hxHi : xHi ≤ Real.pi / 2) :
    qcSinMin xLo xHi ≤ qcSinMax xLo xHi :=
  (qcSinMin_le_sin hxLo hlt hxHi ⟨le_rfl, hlt.le⟩).trans
    (sin_le_qcSinMax hxLo hlt hxHi ⟨le_rfl, hlt.le⟩)

end IntervalBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness for `InQCCosEnvelope` on `[-π/3, π/3]`: `(0, 3/4)` is a
strict-slack interior point, `(π/3, 1/2)` lies in the envelope, and `(π/3, 1)` is excluded. -/
private theorem qcCosEnvelope_witness :
    InQCCosEnvelope (-(Real.pi / 3)) (Real.pi / 3) 0 (3 / 4) ∧
    InQCCosEnvelope (-(Real.pi / 3)) (Real.pi / 3) (Real.pi / 3) (1 / 2) ∧
    ¬ InQCCosEnvelope (-(Real.pi / 3)) (Real.pi / 3) (Real.pi / 3) 1 := by
  have hmem := cos_mem_inQCCosEnvelope (xLo := -(Real.pi / 3)) (xHi := Real.pi / 3)
    (x := Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [Real.cos_pi_div_three] at hmem
  have hmax : max |-(Real.pi / 3)| |Real.pi / 3| = Real.pi / 3 := by
    simp [abs_of_pos (div_pos Real.pi_pos three_pos)]
  refine ⟨⟨?_, ?_⟩, hmem, fun h ↦ ?_⟩
  · rw [Real.cos_neg, Real.cos_pi_div_three, sub_self, zero_div, zero_mul, zero_add]; norm_num
  · rw [hmax]; norm_num
  · have hup := h.2
    rw [hmax, Real.cos_pi_div_three] at hup
    have hne : (Real.pi / 3) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos Real.pi_pos three_pos).ne'
    have hval : ((1 - (1 / 2 : ℝ)) / (Real.pi / 3) ^ 2) * (Real.pi / 3) ^ 2 = 1 / 2 := by
      field_simp; ring
    rw [hval] at hup; norm_num at hup

/-- Non-vacuity and sharpness witness for `InQCSinEnvelope` on `[-π/3, π/3]`: `(0, 0)` lies in
the envelope while `(0, 1)` is excluded. -/
private theorem qcSinEnvelope_witness :
    InQCSinEnvelope (-(Real.pi / 3)) (Real.pi / 3) 0 0 ∧
    ¬ InQCSinEnvelope (-(Real.pi / 3)) (Real.pi / 3) 0 1 := by
  have h0 := sin_mem_inQCSinEnvelope (xLo := -(Real.pi / 3)) (xHi := Real.pi / 3) (x := 0)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.sin_zero] at h0
  refine ⟨h0, fun h ↦ ?_⟩
  have hmid := (h.1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
  have hmax : max |-(Real.pi / 3)| |Real.pi / 3| = Real.pi / 3 := by
    simp [abs_of_pos (div_pos Real.pi_pos three_pos)]
  rw [hmax, zero_sub] at hmid
  have hcos_pos : 0 < Real.cos (Real.pi / 3 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_lt : Real.sin (Real.pi / 3 / 2) < 1 := by
    linarith [Real.sin_lt (show 0 < Real.pi / 3 / 2 by positivity), Real.pi_le_four]
  have hneg := mul_neg_of_pos_of_neg hcos_pos (by linarith [Real.pi_pos] : -(Real.pi / 3 / 2) < 0)
  linarith

end Witnesses

end PaperLib.Optimization
