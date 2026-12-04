module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Taylor Normal-Form Estimates and Cubic Complex Reduction

This module provides reusable quantitative estimates for local normal-form reductions near
an equilibrium of a planar or Banach-space map:

- `Dynamics.norm_equivRealProdCLM_le`, `Dynamics.norm_equivRealProdCLM_symm_le`, and
  `Dynamics.half_norm_le_equivRealProdCLM`: sharp norm comparison constants between `ℂ` and
  `ℝ × ℝ` equipped with the product max-norm.
- `Dynamics.norm_fourPoint_deg2`, `Dynamics.norm_fourPoint_deg3`, `Dynamics.polyH23`,
  `Dynamics.polyH23_fourPoint`, and `Dynamics.polyH23_lip`: four-point difference and
  Lipschitz estimates for quadratic and cubic polynomials in `z` and `z̄`.
- `Dynamics.iteratedFDeriv_three_symm`, `Dynamics.mvt_step_zero`,
  `Dynamics.mvt_quartic_remainder`, and `Dynamics.iteratedFDeriv_cubic_taylor`: symmetry and
  fourth-order Taylor remainder bounds via iterated mean-value estimates and derivative
  calculations for symmetric multilinear cubic Taylor polynomials.
- `Dynamics.near_identity_cubic_inverse` and `Dynamics.ns_cubic_normalForm_re_lyapunov`:
  Banach-contraction inversion of near-identity cubic changes of coordinates and the algebraic
  first Lyapunov coefficient identity under standard Lean axioms.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section ElementaryNorms

/-- The canonical real-linear isomorphism `Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ` is
non-expansive. -/
theorem norm_equivRealProdCLM_le (z : ℂ) :
    ‖Complex.equivRealProdCLM z‖ ≤ ‖z‖ := by
  change max ‖z.re‖ ‖z.im‖ ≤ ‖z‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

/-- The inverse `Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ` expands norms by at most `√2`. -/
theorem norm_equivRealProdCLM_symm_le (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm p‖ ≤ Real.sqrt 2 * ‖p‖ := by
  have hp1 : |p.1| ≤ ‖p‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le p
  have hp2 : |p.2| ≤ ‖p‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le p
  have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
    have h1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg p)] using hp1)
    have h2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg p)] using hp2)
    linarith
  have hnorm : ‖Complex.equivRealProdCLM.symm p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    have hns : Complex.normSq (Complex.equivRealProdCLM.symm p) = p.1 ^ 2 + p.2 ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [Complex.norm_def, hns]
  rw [hnorm]
  calc Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      ≤ Real.sqrt (2 * ‖p‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖p‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg p)]

/-- Lower norm bound for `Complex.equivRealProdCLM`. -/
theorem half_norm_le_equivRealProdCLM (z : ℂ) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖Complex.equivRealProdCLM z‖ := by
  have h1 := norm_equivRealProdCLM_symm_le (Complex.equivRealProdCLM z)
  rw [Complex.equivRealProdCLM.symm_apply_apply] at h1
  have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  nlinarith [norm_nonneg (Complex.equivRealProdCLM z)]

private lemma fourPoint_mul_identity (x₁ x₂ y₁ y₂ x'₁ x'₂ y'₁ y'₂ : ℂ) :
    (x₁ * y₁ - x'₁ * y'₁) - (x₂ * y₂ - x'₂ * y'₂) =
      ((x₁ - x'₁) - (x₂ - x'₂)) * y₁ + x₂ * ((y₁ - y'₁) - (y₂ - y'₂)) +
        (x₂ - x'₂) * (y'₁ - y'₂) + (x'₁ - x'₂) * (y₁ - y'₁) := by
  ring

private lemma norm_fourPoint_mul_gen {x₁ x₂ y₁ y₂ x'₁ x'₂ y'₁ y'₂ : ℂ}
    {rx ry dx₂ dy₁ dx dy wx wy : ℝ}
    (hx₂ : ‖x₂‖ ≤ rx) (hy₁ : ‖y₁‖ ≤ ry)
    (hdx₂ : ‖x₂ - x'₂‖ ≤ dx₂) (hdy₁ : ‖y₁ - y'₁‖ ≤ dy₁)
    (hdx : ‖(x₁ - x'₁) - (x₂ - x'₂)‖ ≤ dx)
    (hdy : ‖(y₁ - y'₁) - (y₂ - y'₂)‖ ≤ dy)
    (hwx : ‖x'₁ - x'₂‖ ≤ wx) (hwy : ‖y'₁ - y'₂‖ ≤ wy) :
    ‖(x₁ * y₁ - x'₁ * y'₁) - (x₂ * y₂ - x'₂ * y'₂)‖ ≤
      ry * dx + rx * dy + dx₂ * wy + wx * dy₁ := by
  rw [fourPoint_mul_identity]
  have h0rx : 0 ≤ rx := (norm_nonneg x₂).trans hx₂
  have h0ry : 0 ≤ ry := (norm_nonneg y₁).trans hy₁
  have h0dx₂ : 0 ≤ dx₂ := (norm_nonneg _).trans hdx₂
  have h0wx : 0 ≤ wx := (norm_nonneg _).trans hwx
  have ht1 : ‖((x₁ - x'₁) - (x₂ - x'₂)) * y₁‖ ≤ ry * dx := by
    rw [norm_mul, mul_comm]; exact mul_le_mul hy₁ hdx (norm_nonneg _) h0ry
  have ht2 : ‖x₂ * ((y₁ - y'₁) - (y₂ - y'₂))‖ ≤ rx * dy := by
    rw [norm_mul]; exact mul_le_mul hx₂ hdy (norm_nonneg _) h0rx
  have ht3 : ‖(x₂ - x'₂) * (y'₁ - y'₂)‖ ≤ dx₂ * wy := by
    rw [norm_mul]; exact mul_le_mul hdx₂ hwy (norm_nonneg _) h0dx₂
  have ht4 : ‖(x'₁ - x'₂) * (y₁ - y'₁)‖ ≤ wx * dy₁ := by
    rw [norm_mul]; exact mul_le_mul hwx hdy₁ (norm_nonneg _) h0wx
  have h12 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have h123 := (norm_add_le _ _).trans (add_le_add h12 ht3)
  exact (norm_add_le _ _).trans (add_le_add h123 ht4)

/-- Four-point difference estimate for a quadratic monomial `(p z) * (q z)` formed from
isometric real-linear maps `p, q : ℂ →L[ℝ] ℂ`. -/
theorem norm_fourPoint_deg2 (p q : ℂ →L[ℝ] ℂ)
    (hp : ∀ z, ‖p z‖ = ‖z‖) (hq : ∀ z, ‖q z‖ = ‖z‖)
    {z₁ z₂ : ℂ} (w₁ w₂ : ℂ) {ρ : ℝ}
    (hz₁ : ‖z₁‖ ≤ ρ) (hz₂ : ‖z₂‖ ≤ ρ) :
    ‖(p z₁ * q z₁ - p w₁ * q w₁) - (p z₂ * q z₂ - p w₂ * q w₂)‖ ≤
      2 * ρ * ‖(z₁ - w₁) - (z₂ - w₂)‖ +
        (‖z₁ - w₁‖ + ‖z₂ - w₂‖) * ‖w₁ - w₂‖ := by
  have h1 : ‖p z₂‖ ≤ ρ := by simpa [hp] using hz₂
  have h2 : ‖q z₁‖ ≤ ρ := by simpa [hq] using hz₁
  have h4 : ‖p z₂ - p w₂‖ ≤ ‖z₂ - w₂‖ := by rw [← map_sub, hp]
  have h5 : ‖q z₁ - q w₁‖ ≤ ‖z₁ - w₁‖ := by rw [← map_sub, hq]
  have h7 : ‖(p z₁ - p w₁) - (p z₂ - p w₂)‖ ≤ ‖(z₁ - w₁) - (z₂ - w₂)‖ := by
    rw [← map_sub, ← map_sub, ← map_sub, hp]
  have h8 : ‖(q z₁ - q w₁) - (q z₂ - q w₂)‖ ≤ ‖(z₁ - w₁) - (z₂ - w₂)‖ := by
    rw [← map_sub, ← map_sub, ← map_sub, hq]
  have h9 : ‖p w₁ - p w₂‖ ≤ ‖w₁ - w₂‖ := by rw [← map_sub, hp]
  have h10 : ‖q w₁ - q w₂‖ ≤ ‖w₁ - w₂‖ := by rw [← map_sub, hq]
  have hb := norm_fourPoint_mul_gen h1 h2 h4 h5 h7 h8 h9 h10
  linarith

/-- Four-point difference estimate for a cubic monomial `(p z) * (q z) * (s z)` formed from
isometric real-linear maps `p, q, s : ℂ →L[ℝ] ℂ` on `closedBall 0 ρ`. -/
theorem norm_fourPoint_deg3 (p q s : ℂ →L[ℝ] ℂ)
    (hp : ∀ z, ‖p z‖ = ‖z‖) (hq : ∀ z, ‖q z‖ = ‖z‖) (hs : ∀ z, ‖s z‖ = ‖z‖)
    {z₁ z₂ w₁ w₂ : ℂ} {ρ : ℝ}
    (hz₁ : ‖z₁‖ ≤ ρ) (hz₂ : ‖z₂‖ ≤ ρ) (hw₁ : ‖w₁‖ ≤ ρ) (hw₂ : ‖w₂‖ ≤ ρ) :
    ‖(p z₁ * q z₁ * s z₁ - p w₁ * q w₁ * s w₁) -
        (p z₂ * q z₂ * s z₂ - p w₂ * q w₂ * s w₂)‖ ≤
      3 * ρ ^ 2 * ‖(z₁ - w₁) - (z₂ - w₂)‖ +
        3 * ρ * (‖z₁ - w₁‖ + ‖z₂ - w₂‖) * ‖w₁ - w₂‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg z₁).trans hz₁
  have hx₂ : ‖p z₂ * q z₂‖ ≤ ρ ^ 2 := by
    rw [norm_mul, hp, hq, sq]; exact mul_le_mul hz₂ hz₂ (norm_nonneg _) hρ
  have hy₁ : ‖s z₁‖ ≤ ρ := by simpa [hs] using hz₁
  have hmul_sub : ∀ {a b : ℂ}, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      ‖p a * q a - p b * q b‖ ≤ 2 * ρ * ‖a - b‖ := by
    intro a b ha hb
    have hid : p a * q a - p b * q b = (p a - p b) * q a + p b * (q a - q b) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← map_sub, ← map_sub, hp, hq, hp, hq]
    have h1 : ‖a - b‖ * ‖a‖ ≤ ‖a - b‖ * ρ := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    have h2 : ‖b‖ * ‖a - b‖ ≤ ρ * ‖a - b‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    linarith
  have hdxy₂ := norm_fourPoint_deg2 p q hp hq w₁ w₂ hz₁ hz₂
  have hdy₁ : ‖s z₁ - s w₁‖ ≤ ‖z₁ - w₁‖ := by rw [← map_sub, hs]
  have hdy : ‖(s z₁ - s w₁) - (s z₂ - s w₂)‖ ≤ ‖(z₁ - w₁) - (z₂ - w₂)‖ := by
    rw [← map_sub, ← map_sub, ← map_sub, hs]
  have hwy : ‖s w₁ - s w₂‖ ≤ ‖w₁ - w₂‖ := by rw [← map_sub, hs]
  have hb := norm_fourPoint_mul_gen hx₂ hy₁ (hmul_sub hz₂ hw₂) hdy₁ hdxy₂ hdy
    (hmul_sub hw₁ hw₂) hwy
  linarith [show ρ * (2 * ρ * ‖(z₁ - w₁) - (z₂ - w₂)‖ +
      (‖z₁ - w₁‖ + ‖z₂ - w₂‖) * ‖w₁ - w₂‖) +
      ρ ^ 2 * ‖(z₁ - w₁) - (z₂ - w₂)‖ + 2 * ρ * ‖z₂ - w₂‖ * ‖w₁ - w₂‖ +
      2 * ρ * ‖w₁ - w₂‖ * ‖z₁ - w₁‖ =
    3 * ρ ^ 2 * ‖(z₁ - w₁) - (z₂ - w₂)‖ +
      3 * ρ * (‖z₁ - w₁‖ + ‖z₂ - w₂‖) * ‖w₁ - w₂‖ by ring]

/-- Near-identity quadratic and cubic normal-form polynomial `H₂(w) + H₃(w)`. -/
@[expose] def polyH23 (h20 h11 h02 h30 h12 h03 : ℂ) (w : ℂ) : ℂ :=
  h20 * w ^ 2 + h11 * w * starRingEnd ℂ w + h02 * (starRingEnd ℂ w) ^ 2 +
    h30 * w ^ 3 + h12 * w * (starRingEnd ℂ w) ^ 2 + h03 * (starRingEnd ℂ w) ^ 3

/-- Definitional equation for `Dynamics.polyH23`. -/
theorem polyH23_def (h20 h11 h02 h30 h12 h03 w : ℂ) :
    polyH23 h20 h11 h02 h30 h12 h03 w =
      h20 * w ^ 2 + h11 * w * starRingEnd ℂ w + h02 * (starRingEnd ℂ w) ^ 2 +
        h30 * w ^ 3 + h12 * w * (starRingEnd ℂ w) ^ 2 + h03 * (starRingEnd ℂ w) ^ 3 :=
  rfl

@[simp] theorem polyH23_zero (h20 h11 h02 h30 h12 h03 : ℂ) :
    polyH23 h20 h11 h02 h30 h12 h03 0 = 0 := by
  simp [polyH23_def]

/-- Four-point difference estimate for `Dynamics.polyH23` on `closedBall 0 ρ`. -/
theorem polyH23_fourPoint (h20 h11 h02 h30 h12 h03 : ℂ)
    {z₁ z₂ w₁ w₂ : ℂ} {ρ : ℝ}
    (hz₁ : ‖z₁‖ ≤ ρ) (hz₂ : ‖z₂‖ ≤ ρ) (hw₁ : ‖w₁‖ ≤ ρ) (hw₂ : ‖w₂‖ ≤ ρ) :
    ‖(polyH23 h20 h11 h02 h30 h12 h03 z₁ - polyH23 h20 h11 h02 h30 h12 h03 w₁) -
        (polyH23 h20 h11 h02 h30 h12 h03 z₂ - polyH23 h20 h11 h02 h30 h12 h03 w₂)‖ ≤
      (2 * (‖h20‖ + ‖h11‖ + ‖h02‖) * ρ +
        3 * (‖h30‖ + ‖h12‖ + ‖h03‖) * ρ ^ 2) * ‖(z₁ - w₁) - (z₂ - w₂)‖ +
      ((‖h20‖ + ‖h11‖ + ‖h02‖) +
        3 * (‖h30‖ + ‖h12‖ + ‖h03‖) * ρ) * (‖z₁ - w₁‖ + ‖z₂ - w₂‖) * ‖w₁ - w₂‖ := by
  let idC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  let conjC : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hid : ∀ z, ‖idC z‖ = ‖z‖ := fun _ ↦ rfl
  have hcj : ∀ z, ‖conjC z‖ = ‖z‖ := fun z ↦ Complex.norm_conj z
  have d20 := norm_fourPoint_deg2 idC idC hid hid w₁ w₂ hz₁ hz₂
  have d11 := norm_fourPoint_deg2 idC conjC hid hcj w₁ w₂ hz₁ hz₂
  have d02 := norm_fourPoint_deg2 conjC conjC hcj hcj w₁ w₂ hz₁ hz₂
  have d30 := norm_fourPoint_deg3 idC idC idC hid hid hid hz₁ hz₂ hw₁ hw₂
  have d12 := norm_fourPoint_deg3 idC conjC conjC hid hcj hcj hz₁ hz₂ hw₁ hw₂
  have d03 := norm_fourPoint_deg3 conjC conjC conjC hcj hcj hcj hz₁ hz₂ hw₁ hw₂
  let t20 := idC z₁ * idC z₁ - idC w₁ * idC w₁ - (idC z₂ * idC z₂ - idC w₂ * idC w₂)
  let t11 := idC z₁ * conjC z₁ - idC w₁ * conjC w₁ - (idC z₂ * conjC z₂ - idC w₂ * conjC w₂)
  let t02 :=
    conjC z₁ * conjC z₁ - conjC w₁ * conjC w₁ - (conjC z₂ * conjC z₂ - conjC w₂ * conjC w₂)
  let t30 := idC z₁ * idC z₁ * idC z₁ - idC w₁ * idC w₁ * idC w₁ -
    (idC z₂ * idC z₂ * idC z₂ - idC w₂ * idC w₂ * idC w₂)
  let t12 := idC z₁ * conjC z₁ * conjC z₁ - idC w₁ * conjC w₁ * conjC w₁ -
    (idC z₂ * conjC z₂ * conjC z₂ - idC w₂ * conjC w₂ * conjC w₂)
  let t03 := conjC z₁ * conjC z₁ * conjC z₁ - conjC w₁ * conjC w₁ * conjC w₁ -
    (conjC z₂ * conjC z₂ * conjC z₂ - conjC w₂ * conjC w₂ * conjC w₂)
  have hsplit :
      (polyH23 h20 h11 h02 h30 h12 h03 z₁ - polyH23 h20 h11 h02 h30 h12 h03 w₁) -
        (polyH23 h20 h11 h02 h30 h12 h03 z₂ - polyH23 h20 h11 h02 h30 h12 h03 w₂) =
      (h20 * t20 + h11 * t11 + h02 * t02) + (h30 * t30 + h12 * t12 + h03 * t03) := by
    simp only [polyH23_def, t20, t11, t02, t30, t12, t03, idC, conjC,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    ring
  rw [hsplit]
  have hb : ∀ (c x : ℂ) {b : ℝ}, ‖x‖ ≤ b → ‖c * x‖ ≤ ‖c‖ * b := fun c x b hx ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)
  have s12 := (norm_add_le _ _).trans (add_le_add (hb h20 _ d20) (hb h11 _ d11))
  have s123 := (norm_add_le _ _).trans (add_le_add s12 (hb h02 _ d02))
  have s45 := (norm_add_le _ _).trans (add_le_add (hb h30 _ d30) (hb h12 _ d12))
  have s456 := (norm_add_le _ _).trans (add_le_add s45 (hb h03 _ d03))
  refine (norm_add_le _ _).trans ?_
  linarith [s123, s456]

/-- Local Lipschitz bound for `Dynamics.polyH23` on `closedBall 0 ρ`. -/
theorem polyH23_lip (h20 h11 h02 h30 h12 h03 : ℂ)
    {z w : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖polyH23 h20 h11 h02 h30 h12 h03 z - polyH23 h20 h11 h02 h30 h12 h03 w‖ ≤
      (3 * (‖h20‖ + ‖h11‖ + ‖h02‖) * ρ +
        6 * (‖h30‖ + ‖h12‖ + ‖h03‖) * ρ ^ 2) * ‖z - w‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans hz
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  have hfp := polyH23_fourPoint h20 h11 h02 h30 h12 h03 hz h0 hw h0
  simp only [polyH23_zero, sub_zero, norm_zero, add_zero] at hfp
  have hadd1 : 0 ≤ ‖h20‖ + ‖h11‖ + ‖h02‖ := by positivity
  have hadd2 : 0 ≤ ‖h30‖ + ‖h12‖ + ‖h03‖ := by positivity
  have h1 : (‖h20‖ + ‖h11‖ + ‖h02‖ + 3 * (‖h30‖ + ‖h12‖ + ‖h03‖) * ρ) *
      ‖z - w‖ * ‖w‖ ≤
      (‖h20‖ + ‖h11‖ + ‖h02‖ + 3 * (‖h30‖ + ‖h12‖ + ‖h03‖) * ρ) * ‖z - w‖ * ρ := by
    gcongr
  linarith

end ElementaryNorms

section SmoothnessAndMVT

private lemma iteratedFDeriv_three_swap_12 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![u, w, v] := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.of_le (by norm_num)
  have heq : (fun y ↦ iteratedFDeriv ℝ 2 f y ![v, w]) =ᶠ[𝓝 x]
      (fun y ↦ iteratedFDeriv ℝ 2 f y ![w, v]) :=
    hev.mono fun y hy ↦ (hy.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    hf.differentiableAt_iteratedFDeriv (by norm_num)
  have hd1 : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 f y ![v, w])
      ((fderiv ℝ (iteratedFDeriv ℝ 2 f) x).flipMultilinear ![v, w]) x :=
    hdiff.hasFDerivAt.continuousMultilinear_apply_const ![v, w]
  have hd2 : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 f y ![w, v])
      ((fderiv ℝ (iteratedFDeriv ℝ 2 f) x).flipMultilinear ![w, v]) x :=
    hdiff.hasFDerivAt.continuousMultilinear_apply_const ![w, v]
  have hfd := heq.fderiv_eq (𝕜 := ℝ)
  rw [hd1.fderiv, hd2.fderiv] at hfd
  simpa [iteratedFDeriv_succ_apply_left] using DFunLike.congr_fun hfd u

private lemma iteratedFDeriv_three_swap_01 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![v, u, w] := by
  rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 2),
    iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 2)]
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hsym := (hfd.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons (v := u) (w := v)
  have hinit1 : Fin.init ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  have hinit2 : Fin.init ![v, u, w] = ![v, u] := by ext i; fin_cases i <;> rfl
  rw [hinit1, hinit2, hsym]
  rfl

/-- Total symmetry of the third Fréchet derivative `iteratedFDeriv ℝ 3 f x` for `C^3` maps. -/
theorem iteratedFDeriv_three_symm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![v, u, w] ∧
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![u, w, v] ∧
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![w, u, v] ∧
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![v, w, u] ∧
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![w, v, u] := by
  have s01 := iteratedFDeriv_three_swap_01 hf
  have s12 := iteratedFDeriv_three_swap_12 hf
  refine ⟨s01 u v w, s12 u v w, ?_, ?_, ?_⟩
  · rw [s12 u v w, s01 u w v]
  · rw [s01 u v w, s12 v u w]
  · rw [s12 u v w, s01 u w v, s12 w u v]

/-- Mean-value bound from `0` for maps vanishing at `0` with bounded derivative on
`closedBall 0 s`. -/
theorem mvt_step_zero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} {R s C : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (hg : ∀ y ∈ Metric.ball 0 R, DifferentiableAt ℝ g y) (hg0 : g 0 = 0)
    (hbound : ∀ z ∈ Metric.closedBall 0 s, ‖fderiv ℝ g z‖ ≤ C) :
    ∀ z ∈ Metric.closedBall 0 s, ‖g z‖ ≤ C * s := by
  intro z hz
  have hdiff : ∀ y ∈ Metric.closedBall (0 : E) s, DifferentiableAt ℝ g y :=
    fun y hy ↦ hg y (Metric.closedBall_subset_ball hsR hy)
  have hmvt := (convex_closedBall (0 : E) s).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (Metric.mem_closedBall_self hs) hz
  rw [hg0, sub_zero, sub_zero] at hmvt
  have hzn : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0 (Metric.mem_closedBall_self hs))
  exact hmvt.trans (mul_le_mul_of_nonneg_left hzn hC)

/-- Fourth-order Taylor remainder and local cubic Lipschitz estimate via iterated mean-value
bounds. -/
theorem mvt_quartic_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {R r M₄ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : ContDiffOn ℝ 4 f (Metric.ball 0 R))
    (hf0 : f 0 = 0)
    (hf1 : iteratedFDeriv ℝ 1 f 0 = 0)
    (hf2 : iteratedFDeriv ℝ 2 f 0 = 0)
    (hf3 : iteratedFDeriv ℝ 3 f 0 = 0)
    (hM4 : ∀ z ∈ Metric.closedBall 0 r, ‖iteratedFDeriv ℝ 4 f z‖ ≤ M₄) :
    (∀ s ∈ Set.Icc (0 : ℝ) r, ∀ z₁ ∈ Metric.closedBall 0 s, ∀ z₂ ∈ Metric.closedBall 0 s,
      ‖f z₁ - f z₂‖ ≤ M₄ * s ^ 3 * ‖z₁ - z₂‖) ∧
    (∀ z ∈ Metric.closedBall 0 r, ‖f z‖ ≤ M₄ * ‖z‖ ^ 4) := by
  have hdiff : ∀ k : ℕ, k < 4 → ∀ y ∈ Metric.ball (0 : E) R,
      DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y := fun k hk y hy ↦
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr hk)
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) r, ∀ z₁ ∈ Metric.closedBall 0 s,
      ∀ z₂ ∈ Metric.closedBall 0 s, ‖f z₁ - f z₂‖ ≤ M₄ * s ^ 3 * ‖z₁ - z₂‖ := by
    intro s hs z₁ hz₁ z₂ hz₂
    have hsR : s < R := lt_of_le_of_lt hs.2 hrR
    have hsub : Metric.closedBall (0 : E) s ⊆ Metric.closedBall (0 : E) r :=
      Metric.closedBall_subset_closedBall hs.2
    have h3 : ∀ z ∈ Metric.closedBall (0 : E) s, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₄ * s :=
      mvt_step_zero hs.1 hsR (hdiff 3 (by norm_num)) hf3 fun z hz ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact hM4 z (hsub hz)
    have h2 : ∀ z ∈ Metric.closedBall (0 : E) s,
        ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₄ * s * s :=
      mvt_step_zero hs.1 hsR (hdiff 2 (by norm_num)) hf2 fun z hz ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact h3 z hz
    have h1 : ∀ z ∈ Metric.closedBall (0 : E) s,
        ‖iteratedFDeriv ℝ 1 f z‖ ≤ M₄ * s * s * s :=
      mvt_step_zero hs.1 hsR (hdiff 1 (by norm_num)) hf1 fun z hz ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact h2 z hz
    have h0b : ∀ z ∈ Metric.closedBall (0 : E) s, ‖fderiv ℝ f z‖ ≤ M₄ * s ^ 3 := by
      intro z hz
      have hM4_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM4 0 (Metric.mem_closedBall_self hr.le))
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM4_nn (pow_nonneg hs.1 3))
        fun v ↦ ?_
      have happ : fderiv ℝ f z v = iteratedFDeriv ℝ 1 f z ![v] := by
        rw [iteratedFDeriv_one_apply]; rfl
      rw [happ]
      have hle := (iteratedFDeriv ℝ 1 f z).le_opNorm ![v]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at hle
      have h1z : ‖iteratedFDeriv ℝ 1 f z‖ ≤ M₄ * s ^ 3 := by
        linarith [h1 z hz, show M₄ * s * s * s = M₄ * s ^ 3 by ring]
      exact hle.trans (mul_le_mul_of_nonneg_right h1z (norm_nonneg v))
    have hdiff_f : ∀ y ∈ Metric.closedBall (0 : E) s, DifferentiableAt ℝ f y := fun y hy ↦
      (hf.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball hsR hy))).differentiableAt (by norm_num)
    exact (convex_closedBall (0 : E) s).norm_image_sub_le_of_norm_fderiv_le hdiff_f h0b hz₂ hz₁
  refine ⟨hlip, fun z hz ↦ ?_⟩
  have hzn : ‖z‖ ∈ Set.Icc (0 : ℝ) r := ⟨norm_nonneg z, by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
  have hz_mem : z ∈ Metric.closedBall (0 : E) ‖z‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hm := hlip ‖z‖ hzn z hz_mem 0 (Metric.mem_closedBall_self (norm_nonneg z))
  rw [hf0, sub_zero, sub_zero] at hm
  calc ‖f z‖ ≤ M₄ * ‖z‖ ^ 3 * ‖z‖ := hm
    _ = M₄ * ‖z‖ ^ 4 := by ring

end SmoothnessAndMVT

section TaylorPoly

private noncomputable def curry1CLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E [×1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def curry2CLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E [×2]→L[ℝ] F) →L[ℝ] (E →L[ℝ] (E [×1]→L[ℝ] F)) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E)
    F).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def curry3CLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E [×3]→L[ℝ] F) →L[ℝ] (E →L[ℝ] (E [×2]→L[ℝ] F)) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ E)
    F).toContinuousLinearEquiv.toContinuousLinearMap

private lemma curry1_curry2_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E [×2]→L[ℝ] F) (u v : E) :
    curry1CLM E F (curry2CLM E F B u) v = B ![u, v] := by
  change ((continuousMultilinearCurryFin1 ℝ E F)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) F) B u)) v = B ![u, v]
  rw [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply]
  congr 1; ext i; fin_cases i <;> rfl

private lemma curry1_curry2_curry3_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E [×3]→L[ℝ] F) (u v t : E) :
    curry1CLM E F (curry2CLM E F (curry3CLM E F T u) v) t = T ![u, v, t] := by
  change ((continuousMultilinearCurryFin1 ℝ E F)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) F)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ E) F) T u) v)) t =
    T ![u, v, t]
  rw [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply,
    continuousMultilinearCurryLeftEquiv_apply]
  congr 1; ext i; fin_cases i <;> rfl

private lemma curry1_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E [×1]→L[ℝ] F) (m : Fin 1 → E) :
    g m = curry1CLM E F g (m 0) := by
  change g m = (continuousMultilinearCurryFin1 ℝ E F g) (m 0)
  rw [continuousMultilinearCurryFin1_apply]
  congr 1; ext i; fin_cases i; rfl

private lemma iteratedFDeriv_clm_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) :
    L 0 = 0 ∧
    iteratedFDeriv ℝ 1 L 0 = (continuousMultilinearCurryFin1 ℝ E F).symm L ∧
    iteratedFDeriv ℝ 2 L 0 = 0 ∧
    iteratedFDeriv ℝ 3 L 0 = 0 := by
  have h1 : iteratedFDeriv ℝ 1 L = fun _ ↦ (continuousMultilinearCurryFin1 ℝ E F).symm L := by
    ext x m; rw [iteratedFDeriv_one_apply, L.hasFDerivAt.fderiv]; rfl
  have h2 : iteratedFDeriv ℝ 2 L = 0 := by
    ext x m; rw [iteratedFDeriv_succ_apply_left, h1, (hasFDerivAt_const _ x).fderiv]; simp
  have h3 : iteratedFDeriv ℝ 3 L = 0 := by
    ext x m
    rw [iteratedFDeriv_succ_apply_left, h2]
    change fderiv ℝ (fun _ : E ↦ (0 : E [×2]→L[ℝ] F)) x (m 0) (Fin.tail m) = 0
    rw [(hasFDerivAt_const _ x).fderiv]; simp
  exact ⟨map_zero L, congr_fun h1 0, congr_fun h2 0, congr_fun h3 0⟩

private lemma iteratedFDeriv_symm_bilin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E [×2]→L[ℝ] F) (hB : ∀ u v, B ![u, v] = B ![v, u]) :
    let f₂ : E → F := fun w ↦ (1 / 2 : ℝ) • B ![w, w]
    ContDiff ℝ ⊤ f₂ ∧ f₂ 0 = 0 ∧
    iteratedFDeriv ℝ 1 f₂ 0 = 0 ∧
    iteratedFDeriv ℝ 2 f₂ 0 = B ∧
    iteratedFDeriv ℝ 3 f₂ 0 = 0 := by
  intro f₂
  let L2 : E →L[ℝ] (E →L[ℝ] F) := (curry1CLM E F).comp (curry2CLM E F B)
  have hf_eq : f₂ = fun w ↦ (1 / 2 : ℝ) • L2 w w := by
    ext w; simp [f₂, L2, curry1_curry2_apply]
  have hcont : ContDiff ℝ ⊤ f₂ := by
    rw [hf_eq]; exact (L2.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ)
  have hf0 : f₂ 0 = 0 := by simp [hf_eq]
  have hfderiv : ∀ w, HasFDerivAt f₂ (L2 w) w := by
    intro w
    rw [hf_eq]
    refine ((L2.hasFDerivAt.clm_apply
      (ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, L2, curry1_curry2_apply]
    rw [hB h w, ← two_smul ℝ, smul_smul]; norm_num
  have h1 : iteratedFDeriv ℝ 1 f₂ = curry2CLM E F B := by
    ext w m
    rw [iteratedFDeriv_one_apply, (hfderiv w).fderiv]
    exact ((continuousMultilinearCurryFin1 ℝ E F).symm_apply_apply (curry2CLM E F B w)).symm ▸ rfl
  have hf1 : iteratedFDeriv ℝ 1 f₂ 0 = 0 := by rw [h1, map_zero]
  have h2 : iteratedFDeriv ℝ 2 f₂ = fun _ ↦ B := by
    ext w m
    rw [iteratedFDeriv_succ_apply_left, h1, (curry2CLM E F B).hasFDerivAt.fderiv]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) F) B (m 0) (Fin.tail m) =
      B m
    rw [continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
  have hf3 : iteratedFDeriv ℝ 3 f₂ 0 = 0 := by
    ext m
    rw [iteratedFDeriv_succ_apply_left, h2]
    change fderiv ℝ (fun _ : E ↦ B) 0 (m 0) (Fin.tail m) = 0
    rw [(hasFDerivAt_const _ (0 : E)).fderiv]; simp
  exact ⟨hcont, hf0, hf1, congr_fun h2 0, hf3⟩

private lemma iteratedFDeriv_symm_trilin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E [×3]→L[ℝ] F)
    (hT01 : ∀ u v t, T ![u, v, t] = T ![v, u, t])
    (hT12 : ∀ u v t, T ![u, v, t] = T ![u, t, v]) :
    let f₃ : E → F := fun w ↦ (1 / 6 : ℝ) • T ![w, w, w]
    ContDiff ℝ ⊤ f₃ ∧ f₃ 0 = 0 ∧
    iteratedFDeriv ℝ 1 f₃ 0 = 0 ∧
    iteratedFDeriv ℝ 2 f₃ 0 = 0 ∧
    iteratedFDeriv ℝ 3 f₃ 0 = T := by
  intro f₃
  let L3 : E →L[ℝ] (E [×2]→L[ℝ] F) := curry3CLM E F T
  let L32 : E →L[ℝ] (E →L[ℝ] (E [×1]→L[ℝ] F)) := (curry2CLM E F).comp L3
  let Q₃ : E → (E [×1]→L[ℝ] F) := fun w ↦ (1 / 2 : ℝ) • L32 w w
  have hQ_cont : ContDiff ℝ ⊤ Q₃ := (L32.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ)
  have hf_eq : f₃ = fun w ↦ (1 / 3 : ℝ) • curry1CLM E F (Q₃ w) w := by
    ext w; simp [f₃, Q₃, L32, L3, curry1_curry2_curry3_apply, smul_smul]; norm_num
  have hcont : ContDiff ℝ ⊤ f₃ := by
    rw [hf_eq]
    exact (((curry1CLM E F).contDiff.comp hQ_cont).clm_apply contDiff_id).const_smul (1 / 3 : ℝ)
  have hf0 : f₃ 0 = 0 := by simp [hf_eq, Q₃]
  have hQ_deriv : ∀ w, HasFDerivAt Q₃ (curry2CLM E F (L3 w)) w := by
    intro w
    refine ((L32.hasFDerivAt.clm_apply
      (ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h m
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
    change (1 / 2 : ℝ) • (L32 w h m + L32 h w m) = L32 w h m
    rw [curry1_eval (L32 w h) m, curry1_eval (L32 h w) m]
    change (1 / 2 : ℝ) • (curry1CLM E F (curry2CLM E F (curry3CLM E F T w) h) (m 0) +
        curry1CLM E F (curry2CLM E F (curry3CLM E F T h) w) (m 0)) =
      curry1CLM E F (curry2CLM E F (curry3CLM E F T w) h) (m 0)
    rw [curry1_curry2_curry3_apply, curry1_curry2_curry3_apply, hT01 h w (m 0),
      ← two_smul ℝ, smul_smul]
    norm_num
  have hfderiv : ∀ w, HasFDerivAt f₃ (curry1CLM E F (Q₃ w)) w := by
    intro w
    rw [hf_eq]
    have hcomp : HasFDerivAt (fun y ↦ curry1CLM E F (Q₃ y))
        ((curry1CLM E F).comp (curry2CLM E F (L3 w))) w :=
      (curry1CLM E F).hasFDerivAt.comp w (hQ_deriv w)
    refine ((hcomp.clm_apply (ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul
      (1 / 3 : ℝ)).congr_fderiv ?_
    ext h
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
    change (1 / 3 : ℝ) • (curry1CLM E F ((1 / 2 : ℝ) • L32 w w) h +
      curry1CLM E F (L32 w h) w) = curry1CLM E F ((1 / 2 : ℝ) • L32 w w) h
    rw [map_smul, smul_apply]
    change (1 / 3 : ℝ) • ((1 / 2 : ℝ) •
        curry1CLM E F (curry2CLM E F (curry3CLM E F T w) w) h +
        curry1CLM E F (curry2CLM E F (curry3CLM E F T w) h) w) =
      (1 / 2 : ℝ) • curry1CLM E F (curry2CLM E F (curry3CLM E F T w) w) h
    rw [curry1_curry2_curry3_apply, curry1_curry2_curry3_apply, hT12 w h w]
    module
  have h1 : iteratedFDeriv ℝ 1 f₃ = Q₃ := by
    ext w m
    rw [iteratedFDeriv_one_apply, (hfderiv w).fderiv]
    exact ((continuousMultilinearCurryFin1 ℝ E F).symm_apply_apply (Q₃ w)).symm ▸ rfl
  have hf1 : iteratedFDeriv ℝ 1 f₃ 0 = 0 := by simp [h1, Q₃]
  have h2 : iteratedFDeriv ℝ 2 f₃ = L3 := by
    ext w m
    rw [iteratedFDeriv_succ_apply_left, h1, (hQ_deriv w).fderiv]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) F) (L3 w) (m 0)
      (Fin.tail m) = L3 w m
    rw [continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
  have hf2 : iteratedFDeriv ℝ 2 f₃ 0 = 0 := by rw [h2, map_zero]
  have hf3 : iteratedFDeriv ℝ 3 f₃ 0 = T := by
    ext m
    rw [iteratedFDeriv_succ_apply_left, h2, L3.hasFDerivAt.fderiv]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ E) F) T (m 0) (Fin.tail m) =
      T m
    rw [continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
  exact ⟨hcont, hf0, hf1, hf2, hf3⟩

/-- Smoothness and iterated Fréchet derivatives at `0` up to order `3` for a symmetric cubic
Taylor polynomial `L w + (1/2) • B[w,w] + (1/6) • T[w,w,w]`. -/
theorem iteratedFDeriv_cubic_taylor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (B : E [×2]→L[ℝ] F) (T : E [×3]→L[ℝ] F)
    (hB : ∀ u v, B ![u, v] = B ![v, u])
    (hT01 : ∀ u v t, T ![u, v, t] = T ![v, u, t])
    (hT12 : ∀ u v t, T ![u, v, t] = T ![u, t, v]) :
    let P : E → F := fun w ↦ L w + (1 / 2 : ℝ) • B ![w, w] + (1 / 6 : ℝ) • T ![w, w, w]
    ContDiff ℝ ⊤ P ∧ P 0 = 0 ∧
    iteratedFDeriv ℝ 1 P 0 = (continuousMultilinearCurryFin1 ℝ E F).symm L ∧
    iteratedFDeriv ℝ 2 P 0 = B ∧
    iteratedFDeriv ℝ 3 P 0 = T := by
  intro P
  have hc1 : ContDiff ℝ ⊤ L := L.contDiff
  obtain ⟨h01, h11, h21, h31⟩ := iteratedFDeriv_clm_eq L
  obtain ⟨hc2, h02, h12, h22, h32⟩ := iteratedFDeriv_symm_bilin B hB
  obtain ⟨hc3, h03, h13, h23, h33⟩ := iteratedFDeriv_symm_trilin T hT01 hT12
  have hca : ContDiff ℝ ⊤ (fun w ↦ L w + (1 / 2 : ℝ) • B ![w, w]) := hc1.add hc2
  have hcP : ContDiff ℝ ⊤ P := hca.add hc3
  have ha : ∀ k : ℕ, k ≤ 3 →
      iteratedFDeriv ℝ k P 0 =
        iteratedFDeriv ℝ k L 0 +
          iteratedFDeriv ℝ k (fun w ↦ (1 / 2 : ℝ) • B ![w, w]) 0 +
          iteratedFDeriv ℝ k (fun w ↦ (1 / 6 : ℝ) • T ![w, w, w]) 0 := by
    intro k _
    have hp : P = (fun w ↦ L w + (1 / 2 : ℝ) • B ![w, w]) +
        (fun w ↦ (1 / 6 : ℝ) • T ![w, w, w]) := rfl
    have h12_eq : (fun w ↦ L w + (1 / 2 : ℝ) • B ![w, w]) =
        (⇑L) + (fun w ↦ (1 / 2 : ℝ) • B ![w, w]) := rfl
    rw [hp, iteratedFDeriv_add_apply (hca.contDiffAt.of_le le_top) (hc3.contDiffAt.of_le le_top),
      h12_eq, iteratedFDeriv_add_apply (hc1.contDiffAt.of_le le_top) (hc2.contDiffAt.of_le le_top)]
  refine ⟨hcP, ?_, ?_, ?_, ?_⟩
  · change L 0 + (fun w ↦ (1 / 2 : ℝ) • B ![w, w]) 0 +
      (fun w ↦ (1 / 6 : ℝ) • T ![w, w, w]) 0 = 0
    rw [h01, h02, h03, add_zero, add_zero]
  · rw [ha 1 (by norm_num), h11, h12, h13, add_zero, add_zero]
  · rw [ha 2 (by norm_num), h21, h22, h23, zero_add, add_zero]
  · rw [ha 3 (by norm_num), h31, h32, h33, zero_add, zero_add]

end TaylorPoly

section CubicNormalFormAlgebra

/-- Banach-contraction inverse `ψ` on `closedBall 0 (R / 2)` for the near-identity cubic map
`Φ w = w + polyH23 h20 h11 h02 h30 h12 h03 w`. -/
theorem near_identity_cubic_inverse (h20 h11 h02 h30 h12 h03 : ℂ) {R q : ℝ}
    (hR : 0 < R) (hq12 : q ≤ 1 / 2)
    (hbound : 3 * (‖h20‖ + ‖h11‖ + ‖h02‖) * R +
      6 * (‖h30‖ + ‖h12‖ + ‖h03‖) * R ^ 2 ≤ q) :
    let Φ : ℂ → ℂ := fun w ↦ w + polyH23 h20 h11 h02 h30 h12 h03 w
    ∃ ψ : ℂ → ℂ,
      (∀ w₁ ∈ Metric.closedBall (0 : ℂ) R, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) R,
        (1 - q) * ‖w₁ - w₂‖ ≤ ‖Φ w₁ - Φ w₂‖ ∧ ‖Φ w₁ - Φ w₂‖ ≤ (1 + q) * ‖w₁ - w₂‖) ∧
      (∀ y ∈ Metric.closedBall (0 : ℂ) (R / 2), ψ y ∈ Metric.closedBall (0 : ℂ) R) ∧
      (∀ y ∈ Metric.closedBall (0 : ℂ) (R / 2), Φ (ψ y) = y) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) R,
        Φ w ∈ Metric.closedBall (0 : ℂ) (R / 2) → ψ (Φ w) = w) := by
  classical
  intro Φ
  let H := polyH23 h20 h11 h02 h30 h12 h03
  have hH_lip : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Metric.closedBall (0 : ℂ) R,
      ‖H u - H v‖ ≤ q * ‖u - v‖ := by
    intro u hu v hv
    have h1 : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have h2 : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    exact (polyH23_lip h20 h11 h02 h30 h12 h03 h1 h2).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have hH_self : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ‖H u‖ ≤ R / 2 := by
    intro u hu
    have h1 := hH_lip u hu 0 (Metric.mem_closedBall_self hR.le)
    simp only [H, polyH23_zero, sub_zero] at h1
    have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    calc ‖H u‖ ≤ q * ‖u‖ := h1
      _ ≤ (1 / 2 : ℝ) * R := mul_le_mul hq12 huR (norm_nonneg u) (by norm_num)
      _ = R / 2 := by ring
  have hPhi_bilip : ∀ w₁ ∈ Metric.closedBall (0 : ℂ) R, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) R,
      (1 - q) * ‖w₁ - w₂‖ ≤ ‖Φ w₁ - Φ w₂‖ ∧ ‖Φ w₁ - Φ w₂‖ ≤ (1 + q) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hdiff : Φ w₁ - Φ w₂ = (w₁ - w₂) + (H w₁ - H w₂) := by
      simp only [Φ, H]; ring
    have hhl := hH_lip w₁ hw₁ w₂ hw₂
    constructor
    · have htri : ‖w₁ - w₂‖ ≤ ‖Φ w₁ - Φ w₂‖ + ‖H w₁ - H w₂‖ := by
        have hid : w₁ - w₂ = (Φ w₁ - Φ w₂) - (H w₁ - H w₂) := by rw [hdiff]; ring
        rw [hid]; exact norm_sub_le _ _
      linarith
    · rw [hdiff]
      exact (norm_add_le _ _).trans (by linarith)
  have hcomp : IsComplete (Metric.closedBall (0 : ℂ) R) := Metric.isClosed_closedBall.isComplete
  let mkFixed : ∀ y ∈ Metric.closedBall (0 : ℂ) (R / 2), ℂ := fun y hy ↦
    let T : ℂ → ℂ := fun w ↦ y - H w
    have hmaps : MapsTo T (Metric.closedBall (0 : ℂ) R) (Metric.closedBall (0 : ℂ) R) := by
      intro w hw
      have hyR : ‖y‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hwR := hH_self w hw
      have hT : ‖T w‖ ≤ R := by
        calc ‖y - H w‖ ≤ ‖y‖ + ‖H w‖ := norm_sub_le _ _
          _ ≤ R / 2 + R / 2 := add_le_add hyR hwR
          _ = R := by ring
      simpa [Metric.mem_closedBall, dist_zero_right] using hT
    have hcontr : ContractingWith (1 / 2 : NNReal)
        (MapsTo.restrict T (Metric.closedBall (0 : ℂ) R) (Metric.closedBall (0 : ℂ) R) hmaps) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
      change dist (y - H w₁.1) (y - H w₂.1) ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1
      have hdist : dist (y - H w₁.1) (y - H w₂.1) = ‖H w₁.1 - H w₂.1‖ := by
        rw [dist_eq_norm]; ring_nf; rw [← norm_neg]; ring_nf
      rw [hdist, dist_eq_norm]
      exact (hH_lip w₁.1 w₁.2 w₂.1 w₂.2).trans (mul_le_mul_of_nonneg_right hq12 (norm_nonneg _))
    ContractingWith.efixedPoint' T hcomp hmaps hcontr 0
      (Metric.mem_closedBall_self hR.le) (by simp [edist_dist])
  let ψ : ℂ → ℂ := fun y ↦ if hy : y ∈ Metric.closedBall (0 : ℂ) (R / 2) then mkFixed y hy else 0
  refine ⟨ψ, hPhi_bilip, fun y hy ↦ ?_, fun y hy ↦ ?_, fun w hw hPhi ↦ ?_⟩
  · simp only [ψ, dite_eq_left hy]
    exact ContractingWith.efixedPoint_mem' hcomp _ _ _ _
  · simp only [ψ, dite_eq_left hy]
    have hfix : Function.IsFixedPt (fun w ↦ y - H w) (mkFixed y hy) :=
      ContractingWith.efixedPoint_isFixedPt' hcomp _ _ _ _
    change y - H (mkFixed y hy) = mkFixed y hy at hfix
    change mkFixed y hy + H (mkFixed y hy) = y
    linear_combination -hfix
  · have hmem : ψ (Φ w) ∈ Metric.closedBall (0 : ℂ) R := by
      simp only [ψ, dite_eq_left hPhi]
      exact ContractingWith.efixedPoint_mem' hcomp _ _ _ _
    have hfix : Function.IsFixedPt (fun u ↦ Φ w - H u) (mkFixed (Φ w) hPhi) :=
      ContractingWith.efixedPoint_isFixedPt' hcomp _ _ _ _
    have hPhi_eq : Φ (ψ (Φ w)) = Φ w := by
      simp only [ψ, dite_eq_left hPhi]
      change Φ w - H (mkFixed (Φ w) hPhi) = mkFixed (Φ w) hPhi at hfix
      change mkFixed (Φ w) hPhi + H (mkFixed (Φ w) hPhi) = Φ w
      linear_combination -hfix
    have hbil := (hPhi_bilip (ψ (Φ w)) hmem w hw).1
    rw [hPhi_eq, sub_self, norm_zero] at hbil
    have hpos : 0 < 1 - q := by linarith
    have hn : ‖ψ (Φ w) - w‖ ≤ 0 := nonpos_of_mul_nonpos_right hbil hpos
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

private lemma unit_re_inv_sub_one {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) (hz1 : z ≠ 1) :
    (1 / (z - 1)).re = -(1 / 2 : ℝ) := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hns : Complex.normSq (z - 1) = 2 - 2 * z.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith [hz]
  have hns_ne : (2 - 2 * z.re : ℝ) ≠ 0 := by
    rw [← hns]
    exact (Complex.normSq_pos.mpr hne).ne'
  rw [one_div, Complex.inv_re, Complex.sub_re, Complex.one_re, hns]
  have h1z : (1 - z.re : ℝ) ≠ 0 := fun h ↦ hns_ne (by linarith)
  field_simp
  ring

private lemma unit_mul_conj {μ₀ : ℂ} (hunit : μ₀.re ^ 2 + μ₀.im ^ 2 = 1) :
    μ₀ * starRingEnd ℂ μ₀ = 1 := by
  rw [Complex.mul_conj]
  exact_mod_cast (show Complex.normSq μ₀ = 1 by
    simp only [Complex.normSq_apply]; linear_combination hunit)

/-- Algebraic first-Lyapunov-coefficient identity `Re(μ₀⁻¹ d₁) = a₁(0)` for the cubic complex
normal form under non-resonance up to order `4`. -/
theorem ns_cubic_normalForm_re_lyapunov (μ₀ g20 g11 g02 g21 : ℂ)
    (hunit : μ₀.re ^ 2 + μ₀.im ^ 2 = 1)
    (hnonres : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → μ₀ ^ m ≠ 1) :
    let μ₀Conj := starRingEnd ℂ μ₀
    let h20 := g20 / (μ₀ ^ 2 - μ₀)
    let h11 := g11 / (1 - μ₀)
    let h02 := g02 / (μ₀Conj ^ 2 - μ₀)
    let d₁ := 2 * g20 * h11 + g11 * starRingEnd ℂ h11 + g11 * h20 +
      2 * g02 * starRingEnd ℂ h02 + g21
    (μ₀⁻¹ * d₁).re =
      0 - (((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20).re) -
        (1 / 2 : ℝ) * Complex.normSq g11 - Complex.normSq g02 + (μ₀Conj * g21).re := by
  intro μ₀Conj h20 h11 h02 d₁
  have hmc_mul : μ₀ * μ₀Conj = 1 := unit_mul_conj hunit
  have hμ0 : μ₀ ≠ 0 := left_ne_zero_of_mul_eq_one hmc_mul
  have hmc0 : μ₀Conj ≠ 0 := right_ne_zero_of_mul_eq_one hmc_mul
  have hinv : μ₀⁻¹ = μ₀Conj := (eq_inv_of_mul_eq_one_right hmc_mul).symm
  have hd11 : 1 - μ₀ ≠ 0 :=
    sub_ne_zero.mpr (by simpa using (hnonres 1 (by norm_num) (by norm_num)).symm)
  have hd20 : μ₀ ^ 2 - μ₀ ≠ 0 := by
    rw [show μ₀ ^ 2 - μ₀ = μ₀ * (μ₀ ^ 1 - 1) by ring]
    exact mul_ne_zero hμ0 (sub_ne_zero.mpr (hnonres 1 (by norm_num) (by norm_num)))
  have hd02 : μ₀Conj ^ 2 - μ₀ ≠ 0 := by
    intro h
    have h1 : μ₀ ^ 2 * (μ₀Conj ^ 2 - μ₀) = 1 - μ₀ ^ 3 := by
      calc μ₀ ^ 2 * (μ₀Conj ^ 2 - μ₀) = (μ₀ * μ₀Conj) ^ 2 - μ₀ ^ 3 := by ring
        _ = 1 - μ₀ ^ 3 := by rw [hmc_mul, one_pow]
    rw [h, mul_zero] at h1
    exact (sub_ne_zero.mpr (hnonres 3 (by norm_num) (by norm_num))) (by linear_combination h1)
  have e11 : (1 - μ₀) * h11 = g11 := mul_div_cancel₀ _ hd11
  have e20 : (μ₀ ^ 2 - μ₀) * h20 = g20 := mul_div_cancel₀ _ hd20
  have hquad : 2 * μ₀Conj * g20 * h11 + μ₀Conj * g11 * h20 =
      -((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20) := by
    refine mul_left_cancel₀ hd11 ?_
    have h1m : 1 - μ₀ = -μ₀Conj * (μ₀ ^ 2 - μ₀) := by
      calc 1 - μ₀ = 1 - μ₀ * 1 := by ring
        _ = μ₀ * μ₀Conj - μ₀ * (μ₀ * μ₀Conj) := by rw [← hmc_mul]
        _ = -μ₀Conj * (μ₀ ^ 2 - μ₀) := by ring
    have hrhs : (1 - μ₀) * (-((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20)) =
        -((1 - 2 * μ₀) * μ₀Conj ^ 2 * g11 * g20) := by
      calc (1 - μ₀) * (-((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20))
          = -((1 - μ₀) / (1 - μ₀) * ((1 - 2 * μ₀) * μ₀Conj ^ 2 * g11 * g20)) := by ring
        _ = -((1 - 2 * μ₀) * μ₀Conj ^ 2 * g11 * g20) := by rw [div_self hd11, one_mul]
    rw [hrhs]
    calc (1 - μ₀) * (2 * μ₀Conj * g20 * h11 + μ₀Conj * g11 * h20)
        = 2 * μ₀Conj * g20 * ((1 - μ₀) * h11) + (1 - μ₀) * (μ₀Conj * g11 * h20) := by ring
      _ = 2 * μ₀Conj * g20 * g11 + (-μ₀Conj * (μ₀ ^ 2 - μ₀)) * (μ₀Conj * g11 * h20) := by
          rw [e11, h1m]
      _ = 2 * μ₀Conj * g20 * g11 - μ₀Conj ^ 2 * g11 * ((μ₀ ^ 2 - μ₀) * h20) := by ring
      _ = 2 * (μ₀ * μ₀Conj) * μ₀Conj * g11 * g20 - μ₀Conj ^ 2 * g11 * g20 := by
          rw [e20, hmc_mul]; ring
      _ = -((1 - 2 * μ₀) * μ₀Conj ^ 2 * g11 * g20) := by ring
  have h11_term : (μ₀Conj * g11 * starRingEnd ℂ h11).re = -(1 / 2 : ℝ) * Complex.normSq g11 := by
    have hden : 1 - μ₀Conj = μ₀Conj * (μ₀ - 1) := by
      calc 1 - μ₀Conj = μ₀ * μ₀Conj - μ₀Conj := by rw [hmc_mul]
        _ = μ₀Conj * (μ₀ - 1) := by ring
    have heq : μ₀Conj * g11 * starRingEnd ℂ h11 =
        (Complex.normSq g11 : ℂ) * (1 / (μ₀ - 1)) := by
      calc μ₀Conj * g11 * starRingEnd ℂ h11
          = (g11 * starRingEnd ℂ g11) * (μ₀Conj / (μ₀Conj * (μ₀ - 1))) := by
            dsimp only [h11]
            rw [map_div₀, map_sub, map_one, show starRingEnd ℂ μ₀ = μ₀Conj from rfl, hden]
            ring
        _ = (Complex.normSq g11 : ℂ) * (1 / (μ₀ - 1)) := by
            rw [Complex.mul_conj]
            nth_rw 1 [← mul_one μ₀Conj]
            rw [mul_div_mul_left _ _ hmc0]
    rw [heq, Complex.re_ofReal_mul, unit_re_inv_sub_one hunit
      (by simpa using hnonres 1 (by norm_num) (by norm_num))]
    ring
  have h02_term : (2 * μ₀Conj * g02 * starRingEnd ℂ h02).re = -Complex.normSq g02 := by
    have hden : μ₀ ^ 2 - μ₀Conj = μ₀Conj * (μ₀ ^ 3 - 1) := by
      calc μ₀ ^ 2 - μ₀Conj = (μ₀ * μ₀Conj) * μ₀ ^ 2 - μ₀Conj := by rw [hmc_mul, one_mul]
        _ = μ₀Conj * (μ₀ ^ 3 - 1) := by ring
    have heq : 2 * μ₀Conj * g02 * starRingEnd ℂ h02 =
        (2 * Complex.normSq g02 : ℝ) * (1 / (μ₀ ^ 3 - 1)) := by
      calc 2 * μ₀Conj * g02 * starRingEnd ℂ h02
          = (2 * (g02 * starRingEnd ℂ g02)) * (μ₀Conj / (μ₀Conj * (μ₀ ^ 3 - 1))) := by
            dsimp only [h02, μ₀Conj]
            rw [map_div₀, map_sub, map_pow, Complex.conj_conj, hden]
            ring
        _ = (2 * Complex.normSq g02 : ℝ) * (1 / (μ₀ ^ 3 - 1)) := by
            rw [Complex.mul_conj]
            nth_rw 1 [← mul_one μ₀Conj]
            rw [mul_div_mul_left _ _ hmc0]
            push_cast; rfl
    have hnorm3 : ‖μ₀ ^ 3‖ = 1 := by
      have hn : ‖μ₀‖ = 1 := by
        rw [Complex.norm_def, show Complex.normSq μ₀ = 1 by
          simp only [Complex.normSq_apply]; linear_combination hunit, Real.sqrt_one]
      simp [norm_pow, hn]
    have hu3 : (μ₀ ^ 3).re ^ 2 + (μ₀ ^ 3).im ^ 2 = 1 := by
      have hns : Complex.normSq (μ₀ ^ 3) = ‖μ₀ ^ 3‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [hnorm3, one_pow, Complex.normSq_apply] at hns
      linear_combination hns
    rw [heq, Complex.re_ofReal_mul, unit_re_inv_sub_one hu3
      (hnonres 3 (by norm_num) (by norm_num))]
    ring
  rw [hinv]
  have hsplit : μ₀Conj * d₁ =
      (2 * μ₀Conj * g20 * h11 + μ₀Conj * g11 * h20) +
      μ₀Conj * g11 * starRingEnd ℂ h11 +
      2 * μ₀Conj * g02 * starRingEnd ℂ h02 + μ₀Conj * g21 := by
    dsimp only [d₁]; ring
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.add_re, hquad, Complex.neg_re,
    h11_term, h02_term]
  ring
end CubicNormalFormAlgebra

end Dynamics
