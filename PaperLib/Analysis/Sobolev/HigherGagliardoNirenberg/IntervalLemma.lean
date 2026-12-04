/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Order.Separable
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order Interval Interpolation Lemmas and Level-Zero Derivative Vanishing Locus

This module formalizes one-dimensional interval interpolation on bounded open intervals `(a, b)`
(`a < b`) and the level-zero derivative vanishing locus on `ℝ`:

1. **Interval `L^p` norm and exact affine scaling**: real-valued `intervalLpNorm p a b f`
   defined as `(eLpNorm f p (volume.restrict (Ioo a b))).toReal`, with algebraic, `L^1`-control,
   and exact affine change-of-variables identities (`intervalLpNorm_comp_affine`,
   `intervalLpNorm_comp_affine_unit`).
2. **Mean-zero polynomial subtraction on `(-1/2, 1/2)`**: constructing `P ∈ Polynomial.degreeLT ℝ m`
   for `m ≥ 1` so `u₀ = g - P.eval` has vanishing mean for all derivatives `0 ≤ k < m`
   (`exists_meanZero_poly_sub`), giving inductive control by `‖u^{(m)}‖_{L^r(-1/2, 1/2)}`.
3. **Finite-dimensional polynomial norm bound on `(-1/2, 1/2)`**: by `FiniteDimensional.proper`
   and compactness of the unit sphere, controlling `sup_{[-1/2, 1/2]} |P^{(j)}|` by
   `‖P‖_{L^q(-1/2, 1/2)}` on `Polynomial.degreeLT ℝ m`.
4. **Higher-order interval interpolation**: uniform scaling-invariant interpolation on arbitrary
   `(a, b)` for `1 ≤ m`, `0 ≤ j < m`, `1 ≤ q < ∞`, `1 ≤ p, r ≤ ∞`
   (`exists_interval_interpolation_const`, `exists_interval_interpolation_const_of_ae_eq`,
   `exists_interval_interpolation_const_of_contDiff`), plus the explicit `j = 1, m = 2` constant
   `8 * (q + 1) ^ (1 / q)` (`interval_interpolation_two_one`).
5. **Level-zero derivative vanishing locus**: `{x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}` is
   countable and Lebesgue null for `1 ≤ j` and `u ∈ C^j(ℝ)`
   (`countable_zero_and_iteratedDeriv_ne_zero`, `measure_zero_and_iteratedDeriv_ne_zero`).
6. **Active positive and sharpness witnesses**: `x^2` on `(0, 1)`, necessity of the `L^q` term,
   sharpness of length scaling `|I|^{-1}`, and `Real.sin` as an infinite vanishing-locus witness.

## Main declarations

* `HigherGagliardoNirenberg.intervalLpNorm`, `HigherGagliardoNirenberg.intervalLpNorm_def`,
  `HigherGagliardoNirenberg.intervalLpNorm_nonneg`,
`HigherGagliardoNirenberg.intervalLpNorm_zero`, `HigherGagliardoNirenberg.intervalLpNorm_neg`,
  `HigherGagliardoNirenberg.intervalLpNorm_const_smul`,
`HigherGagliardoNirenberg.intervalLpNorm_const_mul`,
  `HigherGagliardoNirenberg.intervalLpNorm_add_le`,
  `HigherGagliardoNirenberg.intervalLpNorm_sub_le`, `HigherGagliardoNirenberg.intervalLpNorm_const`,
`HigherGagliardoNirenberg.intervalLpNorm_comp_affine`,
  `HigherGagliardoNirenberg.intervalLpNorm_comp_affine_unit`
* `HigherGagliardoNirenberg.exists_meanZero_poly_sub_of_contDiff`,
  `HigherGagliardoNirenberg.exists_meanZero_poly_sub`,
  `HigherGagliardoNirenberg.abs_iteratedDeriv_le_integral_of_meanZero`,
  `HigherGagliardoNirenberg.intervalLpNorm_iteratedDeriv_le_of_meanZero`
* `HigherGagliardoNirenberg.eq_zero_of_intervalLpNorm_poly_eq_zero`,
  `HigherGagliardoNirenberg.exists_poly_iteratedDeriv_bound`,
  `HigherGagliardoNirenberg.exists_poly_iteratedDeriv_intervalLpNorm_bound`
* `memLp_partialIter_of_lt`, `HigherGagliardoNirenberg.exists_interval_interpolation_const`,
  `HigherGagliardoNirenberg.exists_interval_interpolation_const_of_ae_eq`,
  `HigherGagliardoNirenberg.exists_interval_interpolation_const_of_contDiff`,
`HigherGagliardoNirenberg.intervalLpNorm_id_unit`,
  `HigherGagliardoNirenberg.interval_interpolation_two_one`,
  `HigherGagliardoNirenberg.interval_interpolation_two_one_of_ae_eq`
* `HigherGagliardoNirenberg.countable_zero_and_iteratedDeriv_ne_zero`,
  `HigherGagliardoNirenberg.measure_zero_and_iteratedDeriv_ne_zero`,
  `HigherGagliardoNirenberg.countable_zero_and_iteratedDeriv_ne_zero_of_lt`,
  `HigherGagliardoNirenberg.measure_zero_and_iteratedDeriv_ne_zero_of_lt`
* `HigherGagliardoNirenberg.exists_wkp_sq_Ioo_interpolation_witness`,
  `HigherGagliardoNirenberg.not_exists_interval_interpolation_without_lower_term`,
  `HigherGagliardoNirenberg.not_exists_interval_interpolation_uniform_in_length`,
  `HigherGagliardoNirenberg.infinite_countable_zero_and_deriv_ne_zero_sin`
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open TopologicalSpace intervalIntegral OneDimensionalSobolev TauCeti
open scoped ContDiff ENNReal Interval Topology

namespace HigherGagliardoNirenberg

/-! ### Section 1: Real-valued interval `L^p` norm and exact affine scaling -/

section IntervalLpNorm

/-- Real-valued `L^p(a, b)` seminorm `(eLpNorm f p (volume.restrict (Ioo a b))).toReal` on an
open interval `(a, b) ⊆ ℝ`. Note that `ENNReal.toReal ⊤ = 0`, so norm inequalities should always
be paired with `MemLp f p (volume.restrict (Ioo a b))`. -/
@[expose] def intervalLpNorm (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f p (volume.restrict (Ioo a b))).toReal

/-- Definitional formula for `HigherGagliardoNirenberg.intervalLpNorm`. -/
theorem intervalLpNorm_def (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → ℝ) :
    intervalLpNorm p a b f = (eLpNorm f p (volume.restrict (Ioo a b))).toReal := rfl

/-- `HigherGagliardoNirenberg.intervalLpNorm` is always nonnegative. -/
theorem intervalLpNorm_nonneg (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ intervalLpNorm p a b f :=
  ENNReal.toReal_nonneg

/-- `HigherGagliardoNirenberg.intervalLpNorm` depends only on the almost-everywhere class on `(a,
b)`. -/
theorem intervalLpNorm_congr_ae {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    intervalLpNorm p a b f = intervalLpNorm p a b g := by
  simp only [intervalLpNorm_def, eLpNorm_congr_ae h]

@[simp, grind =]
theorem intervalLpNorm_zero (p : ℝ≥0∞) (a b : ℝ) : intervalLpNorm p a b (0 : ℝ → ℝ) = 0 := by
  simp [intervalLpNorm_def]

@[simp, grind =]
theorem intervalLpNorm_fun_zero (p : ℝ≥0∞) (a b : ℝ) :
    intervalLpNorm p a b (fun _ ↦ 0) = 0 := by
  simp [intervalLpNorm_def]

@[simp, grind =]
theorem intervalLpNorm_neg (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → ℝ) :
    intervalLpNorm p a b (-f) = intervalLpNorm p a b f := by
  simp [intervalLpNorm_def]

@[simp, grind =]
theorem intervalLpNorm_const_smul (p : ℝ≥0∞) (a b c : ℝ) (f : ℝ → ℝ) :
    intervalLpNorm p a b (c • f) = |c| * intervalLpNorm p a b f := by
  rw [intervalLpNorm_def, intervalLpNorm_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Scalar multiplication homogeneity of `HigherGagliardoNirenberg.intervalLpNorm`. -/
theorem intervalLpNorm_const_mul (p : ℝ≥0∞) (a b c : ℝ) (f : ℝ → ℝ) :
    intervalLpNorm p a b (fun x ↦ c * f x) = |c| * intervalLpNorm p a b f :=
  intervalLpNorm_const_smul p a b c f

/-- Triangle inequality for `HigherGagliardoNirenberg.intervalLpNorm` for `1 ≤ p ≤ ∞` on `MemLp`
functions. -/
theorem intervalLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo a b))) (hg : MemLp g p (volume.restrict (Ioo a b))) :
    intervalLpNorm p a b (fun x ↦ f x + g x) ≤
      intervalLpNorm p a b f + intervalLpNorm p a b g := by
  rw [intervalLpNorm_def, intervalLpNorm_def, intervalLpNorm_def,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) hp)

/-- Subtraction triangle inequality for `HigherGagliardoNirenberg.intervalLpNorm` for `1 ≤ p ≤ ∞` on
`MemLp`
functions. -/
theorem intervalLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo a b))) (hg : MemLp g p (volume.restrict (Ioo a b))) :
    intervalLpNorm p a b (fun x ↦ f x - g x) ≤
      intervalLpNorm p a b f + intervalLpNorm p a b g := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, intervalLpNorm_neg] using
    intervalLpNorm_add_le hp hf hg.neg

/-- Almost-everywhere bound on `(a, b)` yields an explicit `intervalLpNorm` bound for any
`p : ℝ≥0∞`. -/
theorem intervalLpNorm_le_of_ae_bound {p : ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hle : ∀ᵐ x ∂volume.restrict (Ioo a b), |f x| ≤ C) :
    intervalLpNorm p a b f ≤ (b - a) ^ (1 / p.toReal) * C := by
  have hvol : (volume.restrict (Ioo a b)) univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  have hbound : eLpNorm f p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * ENNReal.ofReal C :=
    hvol ▸ eLpNorm_le_of_ae_bound hf (by simpa only [Real.norm_eq_abs] using hle)
  have hne : ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [intervalLpNorm_def]
  have hto := ENNReal.toReal_mono hne hbound
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal hC, ← one_div] at hto

/-- Exact `intervalLpNorm` of a constant function on `a < b` for `p ≠ 0`. -/
theorem intervalLpNorm_const {p : ℝ≥0∞} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (c : ℝ) :
    intervalLpNorm p a b (fun _ ↦ c) = (b - a) ^ (1 / p.toReal) * |c| := by
  have hne : volume.restrict (Ioo a b) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    exact sub_pos.mpr hab
  rw [intervalLpNorm_def, eLpNorm_const c hp hne, Measure.restrict_apply_univ, Real.volume_Ioo,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), mul_comm, one_div]

/-- `intervalLpNorm` of an `Lp` element equals its canonical `Lp` norm. -/
theorem intervalLpNorm_eq_norm_Lp {p : ℝ≥0∞} {a b : ℝ}
    (F : Lp ℝ p (volume.restrict (Ioo a b))) :
    intervalLpNorm p a b F = ‖F‖ := by
  rw [intervalLpNorm_def, Lp.norm_def]

/-- On `a < b` with `1 ≤ p`, `∫ x in Ioo a b, |f x|` is bounded by
`(b - a) ^ (1 - 1 / p.toReal) * intervalLpNorm p a b f`. -/
theorem integral_abs_le_mul_intervalLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo a b))) :
    ∫ x in Ioo a b, |f x| ≤ (b - a) ^ (1 - 1 / p.toReal) * intervalLpNorm p a b f := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h := hf.integral_norm_le_mul_eLpNorm hp
  simp only [Real.norm_eq_abs, Measure.restrict_apply_univ, Real.volume_Ioo] at h
  rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at h

private def affineHomeomorph {s : ℝ} (hs : s ≠ 0) (c : ℝ) : ℝ ≃ₜ ℝ where
  toFun y := s * y + c
  invFun x := s⁻¹ * (x - c)
  left_inv y := by dsimp; rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma map_affineHomeomorph_volume {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    Measure.map (affineHomeomorph hs c) volume = ENNReal.ofReal |s⁻¹| • volume := by
  have hcomp : (affineHomeomorph hs c : ℝ → ℝ) = (· + c) ∘ (s • ·) := by
    ext y; simp [affineHomeomorph, smul_eq_mul]
  rw [hcomp, ← Measure.map_map (measurable_add_const c) (measurable_const_smul s),
    Measure.map_addHaar_smul volume hs, Measure.map_smul _ (measurable_add_const c).aemeasurable,
    map_add_right_eq_self]
  simp

private lemma preimage_affineHomeomorph_Ioo {s : ℝ} (hs : 0 < s) (c a' b' : ℝ) :
    affineHomeomorph hs.ne' c ⁻¹' Ioo (s * a' + c) (s * b' + c) = Ioo a' b' := by
  ext y
  change (s * a' + c < s * y + c ∧ s * y + c < s * b' + c) ↔ (a' < y ∧ y < b')
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- Exact `eLpNorm` identity under a positive affine change of variables `y ↦ s * y + c`. -/
theorem eLpNorm_comp_affine_Ioo {s : ℝ} (hs : 0 < s) (c a' b' : ℝ) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    eLpNorm (fun y ↦ f (s * y + c)) p (volume.restrict (Ioo a' b')) =
      ENNReal.ofReal s⁻¹ ^ (1 / p).toReal *
        eLpNorm f p (volume.restrict (Ioo (s * a' + c) (s * b' + c))) := by
  let e := affineHomeomorph hs.ne' c
  have he : MeasurableEmbedding e := e.measurableEmbedding
  have hpre := preimage_affineHomeomorph_Ioo hs c a' b'
  rw [show (fun y ↦ f (s * y + c)) = f ∘ e from rfl, ← hpre, ← he.eLpNorm_map_measure,
    ← he.restrict_map, map_affineHomeomorph_volume hs.ne' c, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]

/-- Positive affine change of variables preserves `MemLp` on open intervals. -/
theorem memLp_comp_affine_Ioo_iff {s : ℝ} (hs : 0 < s) (c a' b' : ℝ) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    MemLp (fun y ↦ f (s * y + c)) p (volume.restrict (Ioo a' b')) ↔
      MemLp f p (volume.restrict (Ioo (s * a' + c) (s * b' + c))) := by
  let e := affineHomeomorph hs.ne' c
  have he : MeasurableEmbedding e := e.measurableEmbedding
  have hpre := preimage_affineHomeomorph_Ioo hs c a' b'
  have hmap : (volume.restrict (e ⁻¹' Ioo (s * a' + c) (s * b' + c))).map e =
      ENNReal.ofReal s⁻¹ • volume.restrict (Ioo (s * a' + c) (s * b' + c)) := by
    rw [← he.restrict_map, map_affineHomeomorph_volume hs.ne' c, abs_of_pos (inv_pos.mpr hs),
      Measure.restrict_smul]
  rw [show (fun y ↦ f (s * y + c)) = f ∘ e from rfl, ← hpre, ← he.memLp_map_measure_iff, hmap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure ENNReal.ofReal_ne_top⟩
  have h2 := h.smul_measure (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top
  rwa [smul_smul, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one,
    one_smul] at h2

private lemma toReal_one_div_ennreal (p : ℝ≥0∞) : (1 / p).toReal = 1 / p.toReal := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  rw [one_div, one_div, ENNReal.toReal_inv]

/-- Exact affine scaling of `HigherGagliardoNirenberg.intervalLpNorm` under `y ↦ s * y + c` (`s >
0`). -/
theorem intervalLpNorm_comp_affine {s : ℝ} (hs : 0 < s) (c a' b' : ℝ) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    intervalLpNorm p a' b' (fun y ↦ f (s * y + c)) =
      s ^ (-(1 / p.toReal)) * intervalLpNorm p (s * a' + c) (s * b' + c) f := by
  rw [intervalLpNorm_def, intervalLpNorm_def, eLpNorm_comp_affine_Ioo hs c a' b' p f,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (inv_pos.mpr hs).le,
    toReal_one_div_ennreal, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]

/-- Exact `(a, b) ↔ (-1/2, 1/2)` affine scaling of `HigherGagliardoNirenberg.intervalLpNorm` for `a
< b`. -/
theorem intervalLpNorm_comp_affine_unit {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    intervalLpNorm p (-1 / 2) (1 / 2) (fun y ↦ f ((b - a) * y + (a + b) / 2)) =
      (b - a) ^ (-(1 / p.toReal)) * intervalLpNorm p a b f := by
  have ha : (b - a) * (-1 / 2) + (a + b) / 2 = a := by ring
  have hb : (b - a) * (1 / 2) + (a + b) / 2 = b := by ring
  have h := intervalLpNorm_comp_affine (sub_pos.mpr hab) ((a + b) / 2) (-1 / 2) (1 / 2) p f
  rwa [ha, hb] at h

end IntervalLpNorm

/-! ### Section 2: Mean-zero polynomial subtraction and FTC bounds on `(-1/2, 1/2)` -/

section MeanZeroPoly

private lemma contDiff_polynomial_eval (P : Polynomial ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.add hQ
  | monomial k a =>
      simpa only [Polynomial.eval_monomial] using (by fun_prop : ContDiff ℝ n fun x : ℝ ↦ a * x ^ k)

private lemma memLp_continuous_Ioo (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Ioo a b)) :=
  (hf.continuousOn : ContinuousOn f (Icc a b)).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p

private lemma intervalIntegrable_const_vol (c a b : ℝ) :
    IntervalIntegrable (fun _ : ℝ ↦ c) volume a b :=
  intervalIntegrable_const

/-- The `k`-th classical derivative of `P.eval` on `ℝ` is `(Polynomial.derivative^[k] P).eval`. -/
theorem iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ P.eval y) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      rw [show deriv (fun y ↦ P.eval y) = fun y ↦ P.derivative.eval y from funext fun _ ↦ P.deriv]
      exact ih P.derivative x

private lemma iteratedDeriv_polynomial_eval_eq_zero {m k : ℕ} {P : Polynomial ℝ}
    (hP : P ∈ Polynomial.degreeLT ℝ m) (hk : m ≤ k) (x : ℝ) :
    iteratedDeriv k (fun y ↦ P.eval y) x = 0 := by
  rw [iteratedDeriv_polynomial_eval]
  by_cases h0 : P = 0
  · subst h0; simp
  · have hdeg : P.natDegree < m := by
      have h := Polynomial.mem_degreeLT.mp hP
      rw [Polynomial.degree_eq_natDegree h0] at h
      exact WithBot.coe_lt_coe.mp h
    rw [Polynomial.iterate_derivative_eq_zero (lt_of_lt_of_le hdeg hk), Polynomial.eval_zero]

private lemma iteratedDeriv_pow_self (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ y ^ j) x = (Nat.factorial j : ℝ) := by
  rw [show (fun y : ℝ ↦ y ^ j) = fun y ↦ (Polynomial.X ^ j : Polynomial ℝ).eval y by ext; simp,
    iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
  simp [Nat.descFactorial_self]

private lemma iteratedDeriv_pow_eq_zero_of_lt {j k : ℕ} (hjk : j < k) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ y ^ j) x = 0 := by
  have hmem : (Polynomial.X ^ j : Polynomial ℝ) ∈ Polynomial.degreeLT ℝ k := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_X_pow_le j).trans_lt (Nat.cast_lt.mpr hjk)
  rw [show (fun y : ℝ ↦ y ^ j) = fun y ↦ (Polynomial.X ^ j : Polynomial ℝ).eval y by ext; simp]
  exact iteratedDeriv_polynomial_eval_eq_zero hmem le_rfl x

private lemma hasWeakLineDerivOn_iteratedDeriv_sub_poly {m : ℕ} (hm : 1 ≤ m) {g um : ℝ → ℝ}
    (hgCD : ContDiff ℝ (m - 1 : ℕ) g)
    (hgWeak : HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv (m - 1) g) um 1)
    {P : Polynomial ℝ} (hPmem : P ∈ Polynomial.degreeLT ℝ m) :
    HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv (m - 1) (fun y ↦ g y - P.eval y)) um 1 := by
  have hP_cd := contDiff_polynomial_eval P ⊤
  have hPconst : HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv (m - 1) (fun y ↦ P.eval y)) 0 1 := by
    have hdiff := hP_cd.differentiable_iteratedDeriv (m - 1) (by simp)
    have hcont := hP_cd.continuous_iteratedDeriv (m - 1) (by simp)
    have hderiv : deriv (iteratedDeriv (m - 1) (fun y ↦ P.eval y)) = 0 := by
      ext x; rw [← iteratedDeriv_succ, Nat.sub_add_cancel hm]
      exact iteratedDeriv_polynomial_eval_eq_zero hPmem le_rfl x
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      locallyIntegrableOn_zero fun x _ ↦ ?_
    have hda := (hdiff x).hasDerivAt
    rw [hderiv] at hda
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hda.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hsub_iter : iteratedDeriv (m - 1) (fun y ↦ g y - P.eval y) =
      iteratedDeriv (m - 1) g - iteratedDeriv (m - 1) (fun y ↦ P.eval y) := funext fun x ↦
    iteratedDeriv_fun_sub (hgCD.of_le (by exact_mod_cast le_rfl)).contDiffAt
      (hP_cd.of_le le_top).contDiffAt
  rw [hsub_iter]
  simpa only [sub_zero] using hgWeak.sub hPconst

private lemma exists_meanZero_poly_sub_aux {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (m - 1 : ℕ) g) :
    ∀ n : ℕ, n ≤ m →
      ∃ P ∈ Polynomial.degreeLT ℝ m,
        ∀ k : ℕ, m - n ≤ k → k < m →
          ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k (fun y ↦ g y - P.eval y) x = 0
  | 0, _ => ⟨0, Submodule.zero_mem _, fun k h1 h2 ↦ by omega⟩
  | n + 1, hn => by
      obtain ⟨P, hPmem, hP⟩ := exists_meanZero_poly_sub_aux hg n (Nat.le_of_succ_le hn)
      let j : ℕ := m - (n + 1)
      let c : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv j (fun y ↦ g y - P.eval y) x
      let mon : Polynomial ℝ := Polynomial.C (c / (Nat.factorial j : ℝ)) * Polynomial.X ^ j
      have hmon : mon ∈ Polynomial.degreeLT ℝ m := by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_C_mul_X_pow_le j _).trans_lt (by exact_mod_cast (by omega : j < m))
      refine ⟨P + mon, Submodule.add_mem _ hPmem hmon, fun k hk_lo hk_hi ↦ ?_⟩
      have hdiff_sub : (fun y ↦ g y - (P + mon).eval y) =
          fun y ↦ (g y - P.eval y) - (c / (Nat.factorial j : ℝ)) * y ^ j := by
        ext y; simp only [mon, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]; ring
      have hCD1 : ContDiff ℝ k (fun y ↦ g y - P.eval y) :=
        (hg.sub (contDiff_polynomial_eval P _)).of_le (by exact_mod_cast (by omega : k ≤ m - 1))
      have hCD2 : ContDiff ℝ k (fun y : ℝ ↦ (c / (Nat.factorial j : ℝ)) * y ^ j) := by fun_prop
      have hiter : iteratedDeriv k (fun y ↦ g y - (P + mon).eval y) =
          fun x ↦ iteratedDeriv k (fun y ↦ g y - P.eval y) x -
            (c / (Nat.factorial j : ℝ)) * iteratedDeriv k (fun y : ℝ ↦ y ^ j) x := by
        ext x
        rw [hdiff_sub, iteratedDeriv_fun_sub hCD1.contDiffAt hCD2.contDiffAt]
        congr 1; exact iteratedDeriv_const_mul_field (c / (Nat.factorial j : ℝ)) _
      rw [hiter]
      rcases Nat.eq_or_lt_of_le hk_lo with rfl | hgt
      · have hconst : (fun x : ℝ ↦
            (c / (Nat.factorial j : ℝ)) * iteratedDeriv j (fun y : ℝ ↦ y ^ j) x) =
            fun _ ↦ c := by
          ext x; rw [iteratedDeriv_pow_self]
          have hfac : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
          field_simp [hfac]
        have hsub_fn : (fun x : ℝ ↦ iteratedDeriv j (fun y ↦ g y - P.eval y) x -
            (c / (Nat.factorial j : ℝ)) * iteratedDeriv j (fun y : ℝ ↦ y ^ j) x) =
            fun x ↦ iteratedDeriv j (fun y ↦ g y - P.eval y) x - c := by
          ext x; rw [congrFun hconst x]
        rw [hsub_fn, intervalIntegral.integral_sub
          ((hCD1.continuous_iteratedDeriv j le_rfl).intervalIntegrable _ _)
          (intervalIntegrable_const_vol c (-1 / 2) (1 / 2)),
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [c]; ring
      · have hzero : ∀ x : ℝ, (c / (Nat.factorial j : ℝ)) *
            iteratedDeriv k (fun y : ℝ ↦ y ^ j) x = 0 := fun x ↦ by
          rw [iteratedDeriv_pow_eq_zero_of_lt hgt x, mul_zero]
        simp_rw [hzero, sub_zero]
        exact hP k (by omega) hk_hi

/-- Given `1 ≤ m` and `g ∈ C^{m-1}(ℝ)`, there exists `P ∈ Polynomial.degreeLT ℝ m` such that
`iteratedDeriv k (g - P.eval)` has mean zero on `(-1/2, 1/2)` for all `0 ≤ k < m`. -/
theorem exists_meanZero_poly_sub_of_contDiff {m : ℕ} (_hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (m - 1 : ℕ) g) :
    ∃ P ∈ Polynomial.degreeLT ℝ m,
      ∀ k < m, ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k (fun y ↦ g y - P.eval y) x = 0 := by
  obtain ⟨P, hPmem, hP⟩ := exists_meanZero_poly_sub_aux hg m le_rfl
  exact ⟨P, hPmem, fun k hk ↦ hP k (by omega) hk⟩

/-- Given `1 ≤ m` and `u ∈ W^{m,r}(-1/2, 1/2)` (`1 ≤ r ≤ ∞`), there exist a canonical `C^{m-1}`
representative `g` of `u` and a polynomial `P ∈ Polynomial.degreeLT ℝ m` such that
`u₀ := g - P.eval` satisfies `∫_{-1/2}^{1/2} u₀^{(k)} = 0` for all `0 ≤ k < m` and has weak
`m`-th derivative `partialIter m m le_rfl u` on `(-1/2, 1/2)`. -/
theorem exists_meanZero_poly_sub {m : ℕ} (hm : 1 ≤ m) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (u : Wkp volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ r m) :
    ∃ (g : ℝ → ℝ) (P : Polynomial ℝ),
      ContDiff ℝ (m - 1 : ℕ) g ∧ P ∈ Polynomial.degreeLT ℝ m ∧
      (∀ (k : ℕ) (hk : k < m),
        iteratedDeriv k g =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))]
          partialIter m k (Nat.le_of_lt hk) u) ∧
      HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
        (iteratedDeriv (m - 1) (fun y ↦ g y - P.eval y)) (partialIter m m le_rfl u) 1 ∧
      (∀ k < m,
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k (fun y ↦ g y - P.eval y) x = 0) := by
  obtain ⟨g, hgCD, hgae, _, hgWeak⟩ := exists_contDiff_representative_of_wkp_interval
    (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hm u
  obtain ⟨P, hPmem, hPmean⟩ := exists_meanZero_poly_sub_of_contDiff hm hgCD
  exact ⟨g, P, hgCD, hPmem, hgae,
    hasWeakLineDerivOn_iteratedDeriv_sub_poly hm hgCD hgWeak hPmem, hPmean⟩

private lemma abs_le_integral_of_meanZero_and_osc {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Icc (-1 / 2) (1 / 2)))
    (hmean : ∫ y in (-1 / 2 : ℝ)..(1 / 2), f y = 0) {M : ℝ}
    (hosc : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), |f x - f y| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |f x| ≤ M := by
  have hint_sub : ∫ y in (-1 / 2 : ℝ)..(1 / 2), (f x - f y) = f x := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const_vol (f x) (-1 / 2) (1 / 2))
      (hfcont.intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_const, smul_eq_mul, hmean]
    ring
  calc
    |f x| = ‖∫ y in (-1 / 2 : ℝ)..(1 / 2), (f x - f y)‖ := by rw [hint_sub, Real.norm_eq_abs]
    _ ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2), ‖f x - f y‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _y in (-1 / 2 : ℝ)..(1 / 2), M :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((continuousOn_const.sub hfcont).norm.intervalIntegrable_of_Icc (by norm_num))
          (intervalIntegrable_const_vol M (-1 / 2) (1 / 2)) fun y hy ↦ by
            simpa only [Real.norm_eq_abs] using hosc x hx y hy
    _ = M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma abs_iteratedDeriv_le_integral_aux {m : ℕ} (hm : 1 ≤ m) {u₀ um : ℝ → ℝ}
    (hu₀ : ContDiff ℝ (m - 1 : ℕ) u₀)
    (hmean : ∀ k < m, ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k u₀ x = 0)
    (hweak : HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv (m - 1) u₀) um 1)
    (hum : IntegrableOn um (Ioo (-1 / 2 : ℝ) (1 / 2)) volume) :
    ∀ (d : ℕ), d < m → ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |iteratedDeriv (m - 1 - d) u₀ x| ≤ ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |um z|
  | 0, _ => fun x hx ↦ by
      rw [Nat.sub_zero]
      have hcont : ContinuousOn (iteratedDeriv (m - 1) u₀) (Icc (-1 / 2) (1 / 2)) :=
        (hu₀.continuous_iteratedDeriv (m - 1) (by exact_mod_cast le_rfl)).continuousOn
      refine abs_le_integral_of_meanZero_and_osc hcont (hmean (m - 1) (by omega))
        (fun x' hx' y hy ↦ ?_) hx
      calc
        |iteratedDeriv (m - 1) u₀ x' - iteratedDeriv (m - 1) u₀ y|
            = ‖∫ z in y..x', um z‖ := by
              rw [← hweak.integral_eq_sub hum hcont EventuallyEq.rfl hy hx', Real.norm_eq_abs]
        _ ≤ ∫ z in Ι y x', |um z| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm_uIoc (f := um)
        _ ≤ ∫ z in Icc (-1 / 2 : ℝ) (1 / 2), |um z| :=
            setIntegral_mono_set ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hum).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ hz ↦
                uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx') hz)
        _ = ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |um z| := integral_Icc_eq_integral_Ioo
  | d + 1, hd => fun x hx ↦ by
      have ih := abs_iteratedDeriv_le_integral_aux hm hu₀ hmean hweak hum d (by omega)
      let k : ℕ := m - 1 - (d + 1)
      have hk_succ : k + 1 = m - 1 - d := by omega
      have hdiff := hu₀.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < m - 1))
      have hcont : ContinuousOn (iteratedDeriv k u₀) (Icc (-1 / 2) (1 / 2)) :=
        (hu₀.continuous_iteratedDeriv k (by exact_mod_cast (by omega : k ≤ m - 1))).continuousOn
      have hcont1 := hu₀.continuous_iteratedDeriv (k + 1)
        (by exact_mod_cast (by omega : k + 1 ≤ m - 1))
      refine abs_le_integral_of_meanZero_and_osc hcont (hmean k (by omega))
        (fun x' hx' y hy ↦ ?_) hx
      have hftc : ∫ z in y..x', iteratedDeriv (k + 1) u₀ z =
          iteratedDeriv k u₀ x' - iteratedDeriv k u₀ y :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ by
          have hda := (hdiff z).hasDerivAt
          rwa [← (iteratedDeriv_succ (n := k) (f := u₀))] at hda) (hcont1.intervalIntegrable y x')
      have hnorm : ‖∫ z in y..x', iteratedDeriv (k + 1) u₀ z‖ ≤
          (∫ w in Ioo (-1 / 2 : ℝ) (1 / 2), |um w|) * |x' - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ by
          rw [Real.norm_eq_abs, hk_succ]
          exact ih z (uIcc_subset_Icc hy hx' (uIoc_subset_uIcc hz))
      have hxy : |x' - y| ≤ 1 := by
        have hx1 := hx'.1; have hx2 := hx'.2; have hy1 := hy.1; have hy2 := hy.2
        rw [abs_le]; constructor <;> linarith
      calc
        |iteratedDeriv k u₀ x' - iteratedDeriv k u₀ y|
            = ‖∫ z in y..x', iteratedDeriv (k + 1) u₀ z‖ := by rw [← hftc, Real.norm_eq_abs]
        _ ≤ (∫ w in Ioo (-1 / 2 : ℝ) (1 / 2), |um w|) * |x' - y| := hnorm
        _ ≤ (∫ w in Ioo (-1 / 2 : ℝ) (1 / 2), |um w|) * 1 :=
            mul_le_mul_of_nonneg_left hxy (integral_nonneg fun _ ↦ abs_nonneg _)
        _ = ∫ w in Ioo (-1 / 2 : ℝ) (1 / 2), |um w| := mul_one _

/-- Inductive pointwise supremum bound on `[-1/2, 1/2]` for a `C^{m-1}` function whose
derivatives of orders `0 ≤ k < m` have mean zero on `(-1/2, 1/2)`. -/
theorem abs_iteratedDeriv_le_integral_of_meanZero {m : ℕ} (hm : 1 ≤ m) {u₀ um : ℝ → ℝ}
    (hu₀ : ContDiff ℝ (m - 1 : ℕ) u₀)
    (hmean : ∀ k < m, ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k u₀ x = 0)
    (hweak : HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv (m - 1) u₀) um 1)
    (hum : IntegrableOn um (Ioo (-1 / 2 : ℝ) (1 / 2)) volume)
    {k : ℕ} (hk : k < m) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |iteratedDeriv k u₀ x| ≤ ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |um z| := by
  have hk_eq : m - 1 - (m - 1 - k) = k := by omega
  simpa only [hk_eq] using
    abs_iteratedDeriv_le_integral_aux hm hu₀ hmean hweak hum (m - 1 - k) (by omega) x hx

/-- `L^s(-1/2, 1/2)` bound by `‖um‖_{L^r(-1/2, 1/2)}` for every `0 ≤ k < m` and `1 ≤ s, r ≤ ∞`
when all derivatives of `u₀` of orders `< m` have mean zero on `(-1/2, 1/2)`. -/
theorem intervalLpNorm_iteratedDeriv_le_of_meanZero {m : ℕ} (hm : 1 ≤ m) {u₀ um : ℝ → ℝ}
    (hu₀ : ContDiff ℝ (m - 1 : ℕ) u₀)
    (hmean : ∀ k < m, ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k u₀ x = 0)
    (hweak : HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv (m - 1) u₀) um 1)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hum : MemLp um r (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))))
    {k : ℕ} (hk : k < m) (s : ℝ≥0∞) :
    intervalLpNorm s (-1 / 2) (1 / 2) (iteratedDeriv k u₀) ≤
      intervalLpNorm r (-1 / 2) (1 / 2) um := by
  have hint_le : ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |um z| ≤
      intervalLpNorm r (-1 / 2) (1 / 2) um := by
    have h := integral_abs_le_mul_intervalLpNorm hr (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hum
    rwa [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at h
  have hcont := hu₀.continuous_iteratedDeriv k (by exact_mod_cast (by omega : k ≤ m - 1))
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)),
      |iteratedDeriv k u₀ x| ≤ ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |um z| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_iteratedDeriv_le_integral_of_meanZero hm hu₀ hmean hweak (hum.integrable hr) hk
      (Ioo_subset_Icc_self hx)
  have h1 := intervalLpNorm_le_of_ae_bound (p := s) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (integral_nonneg fun _ ↦ abs_nonneg _) hcont.aestronglyMeasurable hae
  rw [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at h1
  exact h1.trans hint_le

end MeanZeroPoly

/-! ### Section 3: Finite-dimensional polynomial norm equivalence on `(-1/2, 1/2)` -/

section PolyNormEquiv

/-- On `(-1/2, 1/2)` with `q ≠ 0` (`1 ≤ q ≤ ∞`), `‖P.eval‖_{L^q(-1/2, 1/2)} = 0` implies
`P = 0`. -/
theorem eq_zero_of_intervalLpNorm_poly_eq_zero {q : ℝ≥0∞} (hq : q ≠ 0) {P : Polynomial ℝ}
    (h : intervalLpNorm q (-1 / 2) (1 / 2) (fun x ↦ P.eval x) = 0) :
    P = 0 := by
  have hcont : Continuous (fun x ↦ P.eval x) := (contDiff_polynomial_eval P 0).continuous
  have hmem := memLp_continuous_Ioo (-1 / 2) (1 / 2) hcont q
  have he0 : eLpNorm (fun x ↦ P.eval x) q (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) = 0 := by
    rwa [intervalLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hmem.eLpNorm_ne_top] at h
  have hae := (eLpNorm_eq_zero_iff (f := fun x ↦ P.eval x) hq).mp he0
  have heq : EqOn (fun x ↦ P.eval x) (0 : ℝ → ℝ) (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont.continuousOn continuousOn_const
  exact Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).mono fun x hx ↦ heq hx)

/-- Finite-dimensional norm equivalence on `Polynomial.degreeLT ℝ m`: for `1 ≤ m`, `j : ℕ`, and
`1 ≤ q ≤ ∞`, there exists `C' > 0` depending only on `(q, m, j)` such that every
`P ∈ Polynomial.degreeLT ℝ m` satisfies
`|iteratedDeriv j P.eval x| ≤ C' * ‖P.eval‖_{L^q(-1/2, 1/2)}` for all `x ∈ [-1/2, 1/2]`. -/
theorem exists_poly_iteratedDeriv_bound {q : ℝ≥0∞} (hq : 1 ≤ q) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ∃ C' > 0, ∀ P : Polynomial ℝ, P ∈ Polynomial.degreeLT ℝ m →
      ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        |iteratedDeriv j (fun y ↦ P.eval y) x| ≤
          C' * intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  let polyOfFin : (Fin m → ℝ) →ₗ[ℝ] Polynomial ℝ :=
    (Polynomial.degreeLT ℝ m).subtype.comp (Polynomial.degreeLTEquiv ℝ m).symm.toLinearMap
  have hmemLp : ∀ c : Fin m → ℝ,
      MemLp (fun x ↦ (polyOfFin c).eval x) q (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) :=
    fun c ↦ memLp_continuous_Ioo (-1 / 2) (1 / 2)
      (contDiff_polynomial_eval (polyOfFin c) 0).continuous q
  let toLpMap : (Fin m → ℝ) →ₗ[ℝ] Lp ℝ q (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) :=
    { toFun := fun c ↦ (hmemLp c).toLp (fun x ↦ (polyOfFin c).eval x)
      map_add' := fun c₁ c₂ ↦ by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ by simp)
      map_smul' := fun a c ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ by simp) }
  let toC0Map : (Fin m → ℝ) →ₗ[ℝ] C(Icc (-1 / 2 : ℝ) (1 / 2), ℝ) :=
    { toFun := fun c ↦
        ⟨fun x ↦ iteratedDeriv j (fun y ↦ (polyOfFin c).eval y) x.1,
          ((contDiff_polynomial_eval (polyOfFin c) ⊤).continuous_iteratedDeriv j (by simp)).comp
            continuous_subtype_val⟩
      map_add' := fun c₁ c₂ ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
        rw [show (fun y ↦ (polyOfFin c₁ + polyOfFin c₂).eval y) =
            (fun y ↦ (polyOfFin c₁).eval y) + (fun y ↦ (polyOfFin c₂).eval y) from
          funext fun y ↦ Polynomial.eval_add]
        exact iteratedDeriv_add
          (contDiff_polynomial_eval (polyOfFin c₁) j).contDiffAt
          (contDiff_polynomial_eval (polyOfFin c₂) j).contDiffAt
      map_smul' := fun a c ↦ by
        ext x
        simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          map_smul]
        have hsmul_eq : (fun y ↦ (a • polyOfFin c).eval y) =
            fun y ↦ a * (polyOfFin c).eval y := by
          ext y; simp [Polynomial.eval_smul]
        rw [hsmul_eq]
        exact iteratedDeriv_const_mul_field a (fun y ↦ (polyOfFin c).eval y) }
  let S : Set (Fin m → ℝ) := Metric.sphere (0 : Fin m → ℝ) 1
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simp only [S, Metric.mem_sphere, dist_zero_right, Pi.norm_def, nnNorm_one,
      Finset.sup_const Finset.univ_nonempty, NNReal.coe_one]
  obtain ⟨c₀, hc₀S, hc₀min⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hS_ne
    (continuous_norm.comp toLpMap.continuous_of_finiteDimensional).continuousOn
  have hm₀_pos : 0 < ‖toLpMap c₀‖ := by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    have hae : (toLpMap c₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))]
        fun x ↦ (polyOfFin c₀).eval x := (hmemLp c₀).coeFn_toLp
    have hn : intervalLpNorm q (-1 / 2) (1 / 2) (fun x ↦ (polyOfFin c₀).eval x) = 0 := by
      rw [← intervalLpNorm_congr_ae hae, intervalLpNorm_eq_norm_Lp, hzero, norm_zero]
    have hc₀0 : c₀ = 0 :=
      (Subtype.coe_injective.comp (Polynomial.degreeLTEquiv ℝ m).symm.injective)
        ((eq_zero_of_intervalLpNorm_poly_eq_zero hq0 hn).trans (map_zero polyOfFin).symm)
    rw [Metric.mem_sphere, dist_zero_right, hc₀0, norm_zero] at hc₀S
    norm_num at hc₀S
  let toC0CLM : (Fin m → ℝ) →L[ℝ] C(Icc (-1 / 2 : ℝ) (1 / 2), ℝ) :=
    ⟨toC0Map, toC0Map.continuous_of_finiteDimensional⟩
  let m₀ : ℝ := ‖toLpMap c₀‖
  let M : ℝ := ‖toC0CLM‖
  refine ⟨max 1 (M / m₀), by positivity, fun P hP x hx ↦ ?_⟩
  let c : Fin m → ℝ := Polynomial.degreeLTEquiv ℝ m ⟨P, hP⟩
  have hPc : polyOfFin c = P := by simp [polyOfFin, c]
  have hnorm_eq : ‖toLpMap c‖ = intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) := by
    have hae : (toLpMap c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))]
        fun y ↦ (polyOfFin c).eval y := (hmemLp c).coeFn_toLp
    rw [← intervalLpNorm_eq_norm_Lp (toLpMap c), intervalLpNorm_congr_ae hae, hPc]
  by_cases hc : c = 0
  · have hP0 : P = 0 := by rw [← hPc, hc, map_zero]
    subst hP0; simp
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmin_u : m₀ ≤ ‖toLpMap (‖c‖⁻¹ • c)‖ := hc₀min <| by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hcnorm.ne']
    rw [map_smul, norm_smul, norm_inv, norm_norm] at hmin_u
    have h1 : m₀ * ‖c‖ ≤ ‖toLpMap c‖ := by
      have hmul := mul_le_mul_of_nonneg_right hmin_u hcnorm.le
      calc
        m₀ * ‖c‖ ≤ ‖c‖⁻¹ * ‖toLpMap c‖ * ‖c‖ := hmul
        _ = ‖toLpMap c‖ := by field_simp [hcnorm.ne']
    have hbound_c : ‖c‖ ≤ m₀⁻¹ * ‖toLpMap c‖ := by
      calc
        ‖c‖ = m₀⁻¹ * (m₀ * ‖c‖) := by rw [← mul_assoc, inv_mul_cancel₀ hm₀_pos.ne', one_mul]
        _ ≤ m₀⁻¹ * ‖toLpMap c‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm₀_pos.le)
    have hpt : |iteratedDeriv j (fun y ↦ P.eval y) x| ≤ M * ‖c‖ := by
      have h1' : |iteratedDeriv j (fun y ↦ P.eval y) x| = ‖toC0CLM c ⟨x, hx⟩‖ := by
        simp only [toC0CLM, ContinuousLinearMap.coe_mk', toC0Map, LinearMap.coe_mk,
          AddHom.coe_mk, ContinuousMap.coe_mk, hPc, Real.norm_eq_abs]
      exact h1' ▸ (ContinuousMap.norm_coe_le_norm (toC0CLM c) ⟨x, hx⟩).trans (toC0CLM.le_opNorm c)
    calc
      |iteratedDeriv j (fun y ↦ P.eval y) x| ≤ M * ‖c‖ := hpt
      _ ≤ M * (m₀⁻¹ * ‖toLpMap c‖) := mul_le_mul_of_nonneg_left hbound_c (norm_nonneg toC0CLM)
      _ = (M / m₀) * intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) := by
          rw [hnorm_eq, div_eq_mul_inv]; ring
      _ ≤ max 1 (M / m₀) * intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) := by
          gcongr
          · exact intervalLpNorm_nonneg _ _ _ _
          · exact le_max_right _ _

/-- `L^p(-1/2, 1/2)` norm equivalence for polynomials of degree `< m`: for `1 ≤ m`, `j : ℕ`,
and `1 ≤ q ≤ ∞`, there exists `C' > 0` depending only on `(q, m, j)` such that every
`P ∈ Polynomial.degreeLT ℝ m` and every `p : ℝ≥0∞` satisfy
`‖iteratedDeriv j P.eval‖_{L^p(-1/2,1/2)} ≤ C' * ‖P.eval‖_{L^q(-1/2,1/2)}`. -/
theorem exists_poly_iteratedDeriv_intervalLpNorm_bound {q : ℝ≥0∞} (hq : 1 ≤ q) {m : ℕ}
    (hm : 1 ≤ m) (j : ℕ) :
    ∃ C' > 0, ∀ (p : ℝ≥0∞) (P : Polynomial ℝ), P ∈ Polynomial.degreeLT ℝ m →
      intervalLpNorm p (-1 / 2) (1 / 2) (iteratedDeriv j (fun y ↦ P.eval y)) ≤
        C' * intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) := by
  obtain ⟨C', hC', hpt⟩ := exists_poly_iteratedDeriv_bound hq hm j
  refine ⟨C', hC', fun p P hP ↦ ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)),
      |iteratedDeriv j (fun y ↦ P.eval y) x| ≤
        C' * intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hpt P hP x (Ioo_subset_Icc_self hx)
  have hbound := intervalLpNorm_le_of_ae_bound (p := p) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (mul_nonneg hC'.le (intervalLpNorm_nonneg _ _ _ _))
    ((contDiff_polynomial_eval P ⊤).continuous_iteratedDeriv j (by simp)).aestronglyMeasurable hae
  rwa [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at hbound

end PolyNormEquiv

/-! ### Section 4: Higher-order interval interpolation lemma -/

section IntervalInterpolation

/-- Every `W^{m,r}(a, b)` function on `a < b` has all derivatives `partialIter m j _ w` of order
`j < m` in `L^p(a, b)` for every `p : ℝ≥0∞` (in particular for `1 ≤ p ≤ ∞`). -/
theorem memLp_partialIter_of_lt {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j < m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m) (p : ℝ≥0∞) :
    MemLp (partialIter m j (Nat.le_of_lt hj) w) p (volume.restrict (Ioo a b)) := by
  obtain ⟨g, hgCD, hgae, -, -⟩ :=
    exists_contDiff_representative_of_wkp_interval hab (by omega : 1 ≤ m) w
  have hcont := hgCD.continuous_iteratedDeriv j (by exact_mod_cast (by omega : j ≤ m - 1))
  exact (memLp_continuous_Ioo a b hcont p).ae_eq (hgae j hj)

private lemma intervalLpNorm_wkp_unit_scale {a b : ℝ} (hab : a < b) {m k : ℕ} (hk : k ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m)
    (v : Wkp volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ r m)
    (hv : partialIter m k hk v =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))]
      fun y ↦ (b - a) ^ k * partialIter m k hk w ((b - a) * y + (a + b) / 2))
    (s : ℝ≥0∞) :
    intervalLpNorm s (-1 / 2) (1 / 2) (partialIter m k hk v) =
      (b - a) ^ ((k : ℝ) - 1 / s.toReal) * intervalLpNorm s a b (partialIter m k hk w) := by
  have hl : 0 < b - a := sub_pos.mpr hab
  rw [intervalLpNorm_congr_ae hv, intervalLpNorm_const_mul, abs_pow, abs_of_pos hl,
    intervalLpNorm_comp_affine_unit hab s (partialIter m k hk w), ← mul_assoc,
    ← Real.rpow_natCast (b - a) k, ← Real.rpow_add hl, ← sub_eq_add_neg]

private lemma interval_interpolation_scale_of_unit {C : ℝ} {q : ℝ≥0∞}
    {m j : ℕ} (hj : j < m) {a b : ℝ} (hab : a < b) {p r : ℝ≥0∞} [Fact (1 ≤ r)]
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m)
    (hunit : ∀ v : Wkp volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ r m,
      intervalLpNorm p (-1 / 2) (1 / 2) (partialIter m j (Nat.le_of_lt hj) v) ≤
        C * (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter m m le_rfl v) +
          intervalLpNorm q (-1 / 2) (1 / 2) (Wkp.value m v))) :
    intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hj) w) ≤
      C * ((b - a) ^ ((m : ℝ) - j + (1 / p.toReal - 1 / r.toReal)) *
          intervalLpNorm r a b (partialIter m m le_rfl w) +
        (b - a) ^ (-(j : ℝ) + (1 / p.toReal - 1 / q.toReal)) *
          intervalLpNorm q a b (Wkp.value m w)) := by
  have hl : 0 < b - a := sub_pos.mpr hab
  have hmaps : MapsTo (fun y : ℝ ↦ (b - a) * y + (a + b) / 2)
      (⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ : Opens ℝ)
      (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) := fun y hy ↦ by
    simp only [Opens.coe_mk, mem_Ioo] at hy ⊢; constructor <;> nlinarith
  obtain ⟨v, hv⟩ := exists_comp_affine_of_wkp m hl.ne' ((a + b) / 2) hmaps w
  have hv_j := intervalLpNorm_wkp_unit_scale hab (Nat.le_of_lt hj) w v (hv j (Nat.le_of_lt hj)) p
  have hv_m := intervalLpNorm_wkp_unit_scale hab le_rfl w v (hv m le_rfl) r
  have hv_0 : intervalLpNorm q (-1 / 2) (1 / 2) (Wkp.value m v) =
      (b - a) ^ (-(1 / q.toReal)) * intervalLpNorm q a b (Wkp.value m w) := by
    simpa only [partialIter_zero, Nat.cast_zero, zero_sub] using
      intervalLpNorm_wkp_unit_scale hab (Nat.zero_le m) w v (hv 0 (Nat.zero_le m)) q
  have hbound := hunit v
  rw [hv_j, hv_m, hv_0] at hbound
  have hpow_pos : 0 < (b - a) ^ (-(j : ℝ) + 1 / p.toReal) := Real.rpow_pos_of_pos hl _
  have hmul := mul_le_mul_of_nonneg_left hbound hpow_pos.le
  rw [← mul_assoc, ← Real.rpow_add hl,
    show (-(j : ℝ) + 1 / p.toReal) + ((j : ℝ) - 1 / p.toReal) = 0 by ring,
    Real.rpow_zero, one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [mul_left_comm, mul_add, ← mul_assoc, ← Real.rpow_add hl, ← mul_assoc, ← Real.rpow_add hl]
  congr 2 <;> [congr 2; congr 2] <;> ring

private lemma exists_interval_interpolation_unit {q : ℝ≥0∞} (hq_lo : 1 ≤ q)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∃ C > 0, ∀ {p r : ℝ≥0∞}, 1 ≤ p → ∀ [Fact (1 ≤ r)]
      (v : Wkp volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ r m),
      intervalLpNorm p (-1 / 2) (1 / 2) (partialIter m j (Nat.le_of_lt hj) v) ≤
        C * (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter m m le_rfl v) +
          intervalLpNorm q (-1 / 2) (1 / 2) (Wkp.value m v)) := by
  obtain ⟨C', hC', hpoly⟩ := exists_poly_iteratedDeriv_intervalLpNorm_bound hq_lo hm j
  refine ⟨1 + C', by positivity, fun {p r} hp _ v ↦ ?_⟩
  obtain ⟨g, P, hgCD, hPmem, hgae, hsubWeak, hPmean⟩ := exists_meanZero_poly_sub hm v
  let u₀ : ℝ → ℝ := fun y ↦ g y - P.eval y
  have hP_cd := contDiff_polynomial_eval P ⊤
  have hu₀CD : ContDiff ℝ (m - 1 : ℕ) u₀ := hgCD.sub (hP_cd.of_le le_top)
  have hr : 1 ≤ r := Fact.out
  have hu₀_j := intervalLpNorm_iteratedDeriv_le_of_meanZero hm hu₀CD hPmean hsubWeak hr
    (Lp.memLp _) hj p
  have hu₀_0 : intervalLpNorm q (-1 / 2) (1 / 2) u₀ ≤
      intervalLpNorm r (-1 / 2) (1 / 2) (partialIter m m le_rfl v) := by
    simpa only [iteratedDeriv_zero] using intervalLpNorm_iteratedDeriv_le_of_meanZero hm hu₀CD
      hPmean hsubWeak hr (Lp.memLp _) hm q
  have hP_q : intervalLpNorm q (-1 / 2) (1 / 2) (fun y ↦ P.eval y) ≤
      intervalLpNorm q (-1 / 2) (1 / 2) g + intervalLpNorm q (-1 / 2) (1 / 2) u₀ := by
    have hPe : (fun y ↦ P.eval y) = fun y ↦ g y - u₀ y := by ext y; simp [u₀]
    rw [hPe]
    exact intervalLpNorm_sub_le hq_lo
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) hgCD.continuous q)
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) hu₀CD.continuous q)
  have hP_j : intervalLpNorm p (-1 / 2) (1 / 2) (iteratedDeriv j (fun y ↦ P.eval y)) ≤
      C' * (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter m m le_rfl v) +
        intervalLpNorm q (-1 / 2) (1 / 2) g) :=
    (hpoly p P hPmem).trans (mul_le_mul_of_nonneg_left (by linarith [hP_q, hu₀_0]) hC'.le)
  have hgj_eq : iteratedDeriv j g =
      fun x ↦ iteratedDeriv j u₀ x + iteratedDeriv j (fun y ↦ P.eval y) x := funext fun x ↦ by
    have hsum_eq : g = fun y ↦ u₀ y + P.eval y := by ext y; simp [u₀]
    rw [hsum_eq]
    exact iteratedDeriv_fun_add
      (hu₀CD.of_le (by exact_mod_cast (by omega : j ≤ m - 1))).contDiffAt
      (hP_cd.of_le le_top).contDiffAt
  have hgj_bound : intervalLpNorm p (-1 / 2) (1 / 2) (iteratedDeriv j g) ≤
      (1 + C') * (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter m m le_rfl v) +
        intervalLpNorm q (-1 / 2) (1 / 2) g) := by
    rw [hgj_eq]
    have htri := intervalLpNorm_add_le hp
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) (hu₀CD.continuous_iteratedDeriv j
        (by exact_mod_cast (by omega : j ≤ m - 1))) p)
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) (hP_cd.continuous_iteratedDeriv j (by simp)) p)
    have hnn1 := intervalLpNorm_nonneg r (-1 / 2) (1 / 2) (partialIter m m le_rfl v)
    have hnn2 := intervalLpNorm_nonneg q (-1 / 2) (1 / 2) g
    nlinarith [htri, hu₀_j, hP_j]
  have hgv0 : (Wkp.value m v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))] g := by
    simpa only [iteratedDeriv_zero, partialIter_zero] using (hgae 0 hm).symm
  rw [← intervalLpNorm_congr_ae (hgae j hj), intervalLpNorm_congr_ae hgv0]
  exact hgj_bound

/-- **Higher-Order Interval Interpolation Lemma.** Let `m ≥ 1`, `0 ≤ j < m`, and `1 ≤ q < ∞`.
There exists a constant `C > 0` depending only on `(q, m, j)` (independent of `a, b, p, r`) such
that for every bounded open interval `(a, b)` (`a < b`), every `1 ≤ p ≤ ∞`, every `1 ≤ r ≤ ∞`,
and every `w ∈ W^{m,r}(a, b)`, we have `partialIter m j _ w ∈ L^p(a, b)` and
```
‖partialIter m j _ w‖_{L^p(a,b)}
  ≤ C * ((b - a)^(m - j + 1/p - 1/r) * ‖partialIter m m _ w‖_{L^r(a,b)}
         + (b - a)^(-j + 1/p - 1/q) * ‖value m w‖_{L^q(a,b)}).
``` -/
theorem exists_interval_interpolation_const {q : ℝ≥0∞} (hq_lo : 1 ≤ q) (_hq_hi : q ≠ ⊤)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ {p r : ℝ≥0∞}, 1 ≤ p → ∀ [Fact (1 ≤ r)]
      (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m),
      MemLp (partialIter m j (Nat.le_of_lt hj) w) p (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hj) w) ≤
        C * ((b - a) ^ ((m : ℝ) - j + (1 / p.toReal - 1 / r.toReal)) *
            intervalLpNorm r a b (partialIter m m le_rfl w) +
          (b - a) ^ (-(j : ℝ) + (1 / p.toReal - 1 / q.toReal)) *
            intervalLpNorm q a b (Wkp.value m w)) := by
  obtain ⟨C, hC, hunit⟩ := exists_interval_interpolation_unit hq_lo hm hj
  refine ⟨C, hC, fun {a b} hab {p r} hp _ w ↦
    ⟨memLp_partialIter_of_lt hab hj w p,
      interval_interpolation_scale_of_unit hj hab w (hunit hp)⟩⟩

/-- **Higher-Order Interval Interpolation Lemma (representative form).** Version of
`HigherGagliardoNirenberg.exists_interval_interpolation_const` for a function `u ∈ L^q(a, b)`
represented by
`w ∈ W^{m,r}(a, b)` (`Wkp.value m w =ᵐ u`). -/
theorem exists_interval_interpolation_const_of_ae_eq {q : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ {p r : ℝ≥0∞}, 1 ≤ p → ∀ [Fact (1 ≤ r)]
      {u : ℝ → ℝ}, MemLp u q (volume.restrict (Ioo a b)) →
      ∀ (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m),
      (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u →
      MemLp (partialIter m j (Nat.le_of_lt hj) w) p (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hj) w) ≤
        C * ((b - a) ^ ((m : ℝ) - j + (1 / p.toReal - 1 / r.toReal)) *
            intervalLpNorm r a b (partialIter m m le_rfl w) +
          (b - a) ^ (-(j : ℝ) + (1 / p.toReal - 1 / q.toReal)) *
            intervalLpNorm q a b u) := by
  obtain ⟨C, hC, hmain⟩ := exists_interval_interpolation_const hq_lo hq_hi hm hj
  refine ⟨C, hC, fun {a b} hab {p r} hp _ {u} _huq w hw ↦ ?_⟩
  obtain ⟨hmem, hbound⟩ := hmain hab hp w
  rw [intervalLpNorm_congr_ae hw] at hbound
  exact ⟨hmem, hbound⟩

/-- **Higher-Order Interval Interpolation Lemma (`C^{m-1}` representative form).** For `m ≥ 1`,
`0 ≤ j < m`, `1 ≤ q < ∞`, `a < b`, `1 ≤ p, r ≤ ∞`, any `g ∈ C^{m-1}(ℝ)` whose `(m - 1)`-th
derivative has weak derivative `um ∈ L^r(a, b)` on `(a, b)` satisfies the same uniform
interval interpolation inequality with `C = C(q, m, j) > 0`. -/
theorem exists_interval_interpolation_const_of_contDiff {q : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r → ∀ {g um : ℝ → ℝ},
      ContDiff ℝ (m - 1 : ℕ) g →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (iteratedDeriv (m - 1) g) um 1 →
      MemLp um r (volume.restrict (Ioo a b)) →
      MemLp (iteratedDeriv j g) p (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p a b (iteratedDeriv j g) ≤
        C * ((b - a) ^ ((m : ℝ) - j + (1 / p.toReal - 1 / r.toReal)) *
            intervalLpNorm r a b um +
          (b - a) ^ (-(j : ℝ) + (1 / p.toReal - 1 / q.toReal)) *
            intervalLpNorm q a b g) := by
  obtain ⟨C, hC, hmain⟩ := exists_interval_interpolation_const hq_lo hq_hi hm hj
  refine ⟨C, hC, fun {a b} hab {p r} hp hr g um hgCD hweak hum ↦ ?_⟩
  have : Fact (1 ≤ r) := ⟨hr⟩
  let f : Fin (m + 1) → ℝ → ℝ := fun i ↦ if i.1 < m then iteratedDeriv i.1 g else um
  have hf : ∀ i : Fin (m + 1), MemLp (f i) r (volume.restrict (Ioo a b)) := by
    intro i; dsimp only [f]; split_ifs with hi
    · exact memLp_continuous_Ioo a b
        (hgCD.continuous_iteratedDeriv i.1 (by exact_mod_cast (by omega : i.1 ≤ m - 1))) r
    · exact hum
  have hd : ∀ i : Fin m,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (f i.castSucc) (f i.succ) 1 := by
    intro i
    have hL : f i.castSucc = iteratedDeriv i.1 g := by simp [f, i.isLt]
    rw [hL]; dsimp only [f]
    split_ifs with his
    · have his' : i.1 + 1 < m := his
      have hdiff := hgCD.differentiable_iteratedDeriv i.1
        (by exact_mod_cast (by omega : i.1 < m - 1))
      have hcont := hgCD.continuous_iteratedDeriv i.1
        (by exact_mod_cast (by omega : i.1 ≤ m - 1))
      have hcont1 := hgCD.continuous_iteratedDeriv (i.1 + 1)
        (by exact_mod_cast (by omega : i.1 + 1 ≤ m - 1))
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
        (hcont1.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
      have hda := (hdiff x).hasDerivAt
      rw [← (iteratedDeriv_succ (n := i.1) (f := g))] at hda
      simpa only [Fin.val_castSucc, Fin.val_succ, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hda.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    · have him : i.1 = m - 1 := by simp only [Fin.val_succ] at his; omega
      simpa only [Fin.val_castSucc, him] using hweak
  obtain ⟨w, hw, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin m f hf hd
  have hw' (k : Fin (m + 1)) :
      (partialIter m k.1 (Nat.lt_succ_iff.mp k.2) w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        f k := hw k
  have hw0 : (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g := by
    have h0 :
        (partialIter m 0 (Nat.zero_le m) w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f 0 := by
      simpa only [Fin.val_zero] using hw' 0
    rw [partialIter_zero] at h0
    refine h0.trans (EventuallyEq.of_eq ?_)
    simp [f, (by omega : 0 < m)]
  have hwj : (partialIter m j (Nat.le_of_lt hj) w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      iteratedDeriv j g := by
    refine (hw' ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩).trans (EventuallyEq.of_eq ?_)
    simp [f, hj]
  have hwm : (partialIter m m le_rfl w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] um := by
    refine (hw' ⟨m, Nat.lt_succ_self m⟩).trans (EventuallyEq.of_eq ?_)
    simp [f]
  obtain ⟨hmem_w, hbound_w⟩ := hmain hab hp w
  refine ⟨hmem_w.ae_eq hwj, ?_⟩
  rw [intervalLpNorm_congr_ae hwj, intervalLpNorm_congr_ae hwm,
    intervalLpNorm_congr_ae hw0] at hbound_w
  exact hbound_w

/-- Exact `L^q(-1/2, 1/2)` norm of `id`:
`‖id‖_{L^q(-1/2, 1/2)} = (2 * (q.toReal + 1) ^ (1 / q.toReal))⁻¹` for `1 ≤ q < ∞`, and
`4 * (∫ x in (-1/2 : ℝ)..(1/2), |x| ^ q.toReal) ^ (-(1 / q.toReal)) =`
`8 * (q.toReal + 1) ^ (1 / q.toReal)`. -/
theorem intervalLpNorm_id_unit {q : ℝ≥0∞} (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) :
    intervalLpNorm q (-1 / 2) (1 / 2) id =
      (2 * (q.toReal + 1) ^ (1 / q.toReal))⁻¹ ∧
    4 * (∫ x in (-1 / 2 : ℝ)..(1 / 2), |x| ^ q.toReal) ^ (-(1 / q.toReal)) =
      8 * (q.toReal + 1) ^ (1 / q.toReal) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_lo).ne'
  have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_hi hq_lo
  have hq_pos : 0 < q.toReal := by linarith
  have hint_pos : ∫ x in (0 : ℝ)..(1 / 2), x ^ q.toReal =
      (1 / 2 : ℝ) ^ (q.toReal + 1) / (q.toReal + 1) := by
    have h := integral_rpow (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (r := q.toReal) (Or.inl (by linarith))
    rwa [Real.zero_rpow (by linarith), sub_zero] at h
  have hint_half : ∫ x in (0 : ℝ)..(1 / 2), |x| ^ q.toReal =
      (1 / 2 : ℝ) ^ (q.toReal + 1) / (q.toReal + 1) := by
    rw [← hint_pos]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [abs_of_pos hx.1]
  have hint_neg : ∫ x in (-1 / 2 : ℝ)..0, |x| ^ q.toReal =
      ∫ x in (0 : ℝ)..(1 / 2), |x| ^ q.toReal := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (fun x : ℝ ↦ |x| ^ q.toReal)
    simp only [neg_zero, abs_neg] at h
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
    exact h.symm
  have hint_full : ∫ x in (-1 / 2 : ℝ)..(1 / 2), |x| ^ q.toReal =
      (1 / 2 : ℝ) ^ q.toReal / (q.toReal + 1) := by
    have hc : Continuous (fun x : ℝ ↦ |x| ^ q.toReal) :=
      continuous_abs.rpow_const (fun _ ↦ Or.inr hq_pos.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1 / 2) 0) (hc.intervalIntegrable 0 (1 / 2)),
      hint_neg, hint_half, Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  have hlp : intervalLpNorm q (-1 / 2) (1 / 2) id =
      (2 * (q.toReal + 1) ^ (1 / q.toReal))⁻¹ := by
    rw [intervalLpNorm_def, MeasureTheory.toReal_eLpNorm,
      MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hq0 hq_hi
        continuous_id.aestronglyMeasurable]
    have heq : ∫ x, ‖id x‖ ^ q.toReal ∂volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), |x| ^ q.toReal := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        integral_Ioc_eq_integral_Ioo]
      simp only [id_eq, Real.norm_eq_abs]
    rw [heq, hint_full, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
      Real.inv_rpow (by positivity)]
    simp only [one_div, mul_inv, mul_comm]
  have hid2 : 4 * (∫ x in (-1 / 2 : ℝ)..(1 / 2), |x| ^ q.toReal) ^ (-(1 / q.toReal)) =
      8 * (q.toReal + 1) ^ (1 / q.toReal) := by
    rw [hint_full, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      Real.inv_rpow (by positivity), inv_inv]
    norm_num; ring
  exact ⟨hlp, hid2⟩

private lemma interval_interpolation_two_one_unit {p q r : ℝ≥0∞} (hp : 1 ≤ p)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)]
    (v : Wkp volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ r 2) :
    intervalLpNorm p (-1 / 2) (1 / 2) (partialIter 2 1 (by omega) v) ≤
      (8 * (q.toReal + 1) ^ (1 / q.toReal)) *
        (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter 2 2 le_rfl v) +
          intervalLpNorm q (-1 / 2) (1 / 2) (Wkp.value 2 v)) := by
  have hr : 1 ≤ r := Fact.out
  obtain ⟨g, hgCD, hgae, -, hgWeak⟩ := exists_contDiff_representative_of_wkp_interval
    (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by omega : 1 ≤ 2) v
  have hgCD' : ContDiff ℝ 1 g := by simpa using hgCD
  let ubar : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2), g x
  let u₀ : ℝ → ℝ := fun x ↦ g x - ubar
  let xi : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2), deriv g x
  let utilde : ℝ → ℝ := fun x ↦ u₀ x - xi * x
  have hu₀CD : ContDiff ℝ 1 u₀ := hgCD'.sub contDiff_const
  have hutildeCD : ContDiff ℝ 1 utilde := hu₀CD.sub (contDiff_const.mul contDiff_id)
  have hgMemLp := memLp_continuous_Ioo (-1 / 2) (1 / 2) hgCD'.continuous q
  have hubar_abs : |ubar| ≤ intervalLpNorm q (-1 / 2) (1 / 2) g := by
    have hubar_eq : ubar = ∫ x in Ioo (-1 / 2 : ℝ) (1 / 2), g x := by
      dsimp only [ubar]
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        integral_Ioc_eq_integral_Ioo]
    rw [hubar_eq]
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) g
    have h2 := integral_abs_le_mul_intervalLpNorm hq_lo (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hgMemLp
    rw [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at h2
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans h2
  have hu₀_q : intervalLpNorm q (-1 / 2) (1 / 2) u₀ ≤ 2 * intervalLpNorm q (-1 / 2) (1 / 2) g := by
    have hsub := intervalLpNorm_sub_le hq_lo hgMemLp
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) (continuous_const (y := ubar)) q)
    have hconst : intervalLpNorm q (-1 / 2) (1 / 2) (fun _ ↦ ubar) = |ubar| := by
      have h := intervalLpNorm_const (zero_lt_one.trans_le hq_lo).ne'
        (by norm_num : (-1 / 2 : ℝ) < 1 / 2) ubar
      rwa [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at h
    rw [hconst] at hsub; linarith
  have hmean0 : ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv 0 utilde x = 0 := by
    have hlin : ∫ x in (-1 / 2 : ℝ)..(1 / 2), xi * x = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    have hint3 : IntervalIntegrable (fun x : ℝ ↦ xi * x) volume (-1 / 2) (1 / 2) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    simp only [iteratedDeriv_zero, utilde, u₀]
    rw [intervalIntegral.integral_sub
        (hgCD'.continuous.intervalIntegrable _ _ |>.sub (intervalIntegrable_const_vol ubar _ _))
        hint3,
      intervalIntegral.integral_sub (hgCD'.continuous.intervalIntegrable _ _)
        (intervalIntegrable_const_vol ubar _ _),
      intervalIntegral.integral_const, smul_eq_mul, hlin]
    dsimp only [ubar]; ring
  have hderiv_utilde : deriv utilde = fun x ↦ deriv g x - xi := funext fun x ↦
    (((hgCD'.differentiable one_ne_zero x).hasDerivAt.sub_const ubar).sub
      (by simpa using (hasDerivAt_id x).const_mul xi)).deriv
  have hmean1 : ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv 1 utilde x = 0 := by
    rw [iteratedDeriv_one, hderiv_utilde,
      intervalIntegral.integral_sub ((hgCD'.continuous_deriv le_rfl).intervalIntegrable _ _)
        (intervalIntegrable_const_vol xi _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [xi]; ring
  have hmean_all : ∀ k < 2, ∫ x in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv k utilde x = 0 := by
    intro k hk; interval_cases k <;> assumption
  have hutilde_weak : HasWeakLineDerivOn volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
      (iteratedDeriv 1 utilde) (partialIter 2 2 le_rfl v) 1 := by
    have hPmem : (Polynomial.C ubar + Polynomial.C xi * Polynomial.X : Polynomial ℝ) ∈
        Polynomial.degreeLT ℝ 2 := by
      rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (Polynomial.degree_C_le.trans_lt (by norm_num))
        ((Polynomial.degree_C_mul_X_le xi).trans_lt (by norm_num)))
    rw [show utilde = fun x ↦
        g x - (Polynomial.C ubar + Polynomial.C xi * Polynomial.X : Polynomial ℝ).eval x from
      funext fun x ↦ by simp [utilde, u₀]; ring]
    exact hasWeakLineDerivOn_iteratedDeriv_sub_poly (by omega : 1 ≤ 2) hgCD hgWeak hPmem
  have hutilde_p := intervalLpNorm_iteratedDeriv_le_of_meanZero (by omega : 1 ≤ 2) hutildeCD
    hmean_all hutilde_weak hr (Lp.memLp _) (by omega : 1 < 2) p
  have hutilde_q : intervalLpNorm q (-1 / 2) (1 / 2) utilde ≤
      intervalLpNorm r (-1 / 2) (1 / 2) (partialIter 2 2 le_rfl v) := by
    simpa only [iteratedDeriv_zero] using intervalLpNorm_iteratedDeriv_le_of_meanZero
      (by omega : 1 ≤ 2) hutildeCD hmean_all hutilde_weak hr (Lp.memLp _) (by omega : 0 < 2) q
  have hxi_mul_le : |xi| * (2 * (q.toReal + 1) ^ (1 / q.toReal))⁻¹ ≤
      intervalLpNorm r (-1 / 2) (1 / 2) (partialIter 2 2 le_rfl v) +
        2 * intervalLpNorm q (-1 / 2) (1 / 2) g := by
    have hxi_id_eq : (fun x : ℝ ↦ xi * id x) = fun x ↦ u₀ x - utilde x := by ext x; simp [utilde]
    rw [← (intervalLpNorm_id_unit hq_lo hq_hi).1, ← intervalLpNorm_const_mul, hxi_id_eq]
    have htri := intervalLpNorm_sub_le hq_lo
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) hu₀CD.continuous q)
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) hutildeCD.continuous q)
    linarith [htri, hu₀_q, hutilde_q]
  have hA_ge : 1 ≤ (q.toReal + 1) ^ (1 / q.toReal) := by
    have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_hi hq_lo
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hxi_le : |xi| ≤ 2 * (q.toReal + 1) ^ (1 / q.toReal) *
      (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter 2 2 le_rfl v) +
        2 * intervalLpNorm q (-1 / 2) (1 / 2) g) := by
    have hpos : 0 < 2 * (q.toReal + 1) ^ (1 / q.toReal) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hxi_mul_le hpos.le
    rwa [← mul_assoc, mul_comm (2 * (q.toReal + 1) ^ (1 / q.toReal)) |xi|, mul_assoc,
      mul_inv_cancel₀ hpos.ne', mul_one] at hmul
  have hdg_le : intervalLpNorm p (-1 / 2) (1 / 2) (iteratedDeriv 1 g) ≤
      8 * (q.toReal + 1) ^ (1 / q.toReal) *
        (intervalLpNorm r (-1 / 2) (1 / 2) (partialIter 2 2 le_rfl v) +
          intervalLpNorm q (-1 / 2) (1 / 2) g) := by
    rw [show iteratedDeriv 1 g = fun x ↦ iteratedDeriv 1 utilde x + xi from
      funext fun x ↦ by rw [iteratedDeriv_one, iteratedDeriv_one, hderiv_utilde]; ring]
    have htri := intervalLpNorm_add_le hp
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) (hutildeCD.continuous_iteratedDeriv 1 le_rfl) p)
      (memLp_continuous_Ioo (-1 / 2) (1 / 2) (continuous_const (y := xi)) p)
    have hconst_xi : intervalLpNorm p (-1 / 2) (1 / 2) (fun _ ↦ xi) = |xi| := by
      have h := intervalLpNorm_const (zero_lt_one.trans_le hp).ne'
        (by norm_num : (-1 / 2 : ℝ) < 1 / 2) xi
      rwa [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at h
    rw [hconst_xi] at htri
    have h_nn_r := intervalLpNorm_nonneg r (-1 / 2) (1 / 2) (partialIter 2 2 le_rfl v)
    have h_nn_q := intervalLpNorm_nonneg q (-1 / 2) (1 / 2) g
    nlinarith [htri, hutilde_p, hxi_le, hA_ge]
  have hgv0 : (Wkp.value 2 v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))] g := by
    simpa only [iteratedDeriv_zero, partialIter_zero] using (hgae 0 (by omega)).symm
  rw [← intervalLpNorm_congr_ae (hgae 1 (by omega)), intervalLpNorm_congr_ae hgv0]
  exact hdg_le

/-- **Explicit-Constant Second-Order Interval Interpolation (`j = 1, m = 2`).**
For `a < b`, `1 ≤ p ≤ ∞`, `1 ≤ q < ∞`, `1 ≤ r ≤ ∞`, and every `w ∈ W^{2,r}(a, b)`,
```
‖partialIter 2 1 _ w‖_{L^p(a,b)}
  ≤ 8 * (q.toReal + 1)^(1/q.toReal) *
      ((b - a)^(1 + 1/p - 1/r) * ‖partialIter 2 2 _ w‖_{L^r(a,b)}
       + (b - a)^(-1 + 1/p - 1/q) * ‖value 2 w‖_{L^q(a,b)}).
``` -/
theorem interval_interpolation_two_one {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)]
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r 2) :
    MemLp (partialIter 2 1 (by omega) w) p (volume.restrict (Ioo a b)) ∧
    intervalLpNorm p a b (partialIter 2 1 (by omega) w) ≤
      (8 * (q.toReal + 1) ^ (1 / q.toReal)) *
        ((b - a) ^ ((2 : ℝ) - 1 + (1 / p.toReal - 1 / r.toReal)) *
            intervalLpNorm r a b (partialIter 2 2 le_rfl w) +
          (b - a) ^ (-(1 : ℝ) + (1 / p.toReal - 1 / q.toReal)) *
            intervalLpNorm q a b (Wkp.value 2 w)) := by
  refine ⟨memLp_partialIter_of_lt hab (by omega) w p, ?_⟩
  have h := interval_interpolation_scale_of_unit (j := 1) (m := 2) (by omega) hab w
    (interval_interpolation_two_one_unit hp hq_lo hq_hi)
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Representative version of `HigherGagliardoNirenberg.interval_interpolation_two_one` for `u ∈
L^q(a, b)`
represented by `w ∈ W^{2,r}(a, b)`. -/
theorem interval_interpolation_two_one_of_ae_eq {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)]
    {u : ℝ → ℝ} (_huq : MemLp u q (volume.restrict (Ioo a b)))
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r 2)
    (hw : (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u) :
    MemLp (partialIter 2 1 (by omega) w) p (volume.restrict (Ioo a b)) ∧
    intervalLpNorm p a b (partialIter 2 1 (by omega) w) ≤
      (8 * (q.toReal + 1) ^ (1 / q.toReal)) *
        ((b - a) ^ ((2 : ℝ) - 1 + (1 / p.toReal - 1 / r.toReal)) *
            intervalLpNorm r a b (partialIter 2 2 le_rfl w) +
          (b - a) ^ (-(1 : ℝ) + (1 / p.toReal - 1 / q.toReal)) *
            intervalLpNorm q a b u) := by
  obtain ⟨hmem, hbound⟩ := interval_interpolation_two_one hab hp hq_lo hq_hi w
  rw [intervalLpNorm_congr_ae hw] at hbound
  exact ⟨hmem, hbound⟩

end IntervalInterpolation

/-! ### Section 5: Level-zero derivative vanishing locus -/

section ZeroLocus

private lemma exists_index_iteratedDeriv_eq_zero_succ_ne_zero {u : ℝ → ℝ} {x : ℝ} :
    ∀ j : ℕ, u x = 0 → iteratedDeriv j u x ≠ 0 →
      ∃ i < j, iteratedDeriv i u x = 0 ∧ iteratedDeriv (i + 1) u x ≠ 0
  | 0, h0, hne => by simp only [iteratedDeriv_zero] at hne; exact absurd h0 hne
  | j + 1, h0, hne => by
      by_cases hj : iteratedDeriv j u x = 0
      · exact ⟨j, Nat.lt_succ_self j, hj, hne⟩
      · obtain ⟨i, hij, hi0, hi1⟩ := exists_index_iteratedDeriv_eq_zero_succ_ne_zero j h0 hj
        exact ⟨i, hij.trans (Nat.lt_succ_self j), hi0, hi1⟩

private lemma countable_zero_and_deriv_ne_zero_of_differentiable {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) :
    {x : ℝ | f x = 0 ∧ deriv f x ≠ 0}.Countable := by
  refine (countable_ofPred_isolated_within (s := {y : ℝ | f y = 0})).mono ?_
  rintro x ⟨hx0, hx'⟩
  refine ⟨hx0, ?_⟩
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hf x).hasDerivAt
  have hne : ∀ᶠ y in 𝓝[≠] x, slope f x y ≠ 0 :=
    hslope.eventually (isOpen_compl_singleton.mem_nhds hx')
  have hne_f : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
    filter_upwards [hne, self_mem_nhdsWithin] with y hy_slope _ hy0
    rw [slope_def_field, hy0, hx0, sub_zero, zero_div] at hy_slope
    exact hy_slope rfl
  rw [nhdsWithin, Filter.inf_principal_eq_bot]
  rw [eventually_nhdsWithin_iff] at hne_f
  filter_upwards [hne_f] with y hy
  rintro ⟨hy0, hyne⟩
  exact hy hyne hy0

/-- **Level-Zero Derivative Vanishing Locus (sharp regularity form).** For `1 ≤ j` and
`u ∈ C^j(ℝ)`, the set `{x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}` is countable. -/
theorem countable_zero_and_iteratedDeriv_ne_zero {j : ℕ} (_hj : 1 ≤ j) {u : ℝ → ℝ}
    (hu : ContDiff ℝ j u) :
    {x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}.Countable := by
  have hsub : {x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0} ⊆
      ⋃ i ∈ Finset.range j,
        {x : ℝ | iteratedDeriv i u x = 0 ∧ iteratedDeriv (i + 1) u x ≠ 0} := by
    intro x ⟨hx0, hxj⟩
    obtain ⟨i, hij, hi0, hi1⟩ := exists_index_iteratedDeriv_eq_zero_succ_ne_zero j hx0 hxj
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hij, hi0, hi1⟩
  refine Set.Countable.mono hsub ((Finset.finite_toSet _).countable.biUnion fun i hi ↦ ?_)
  have hdiff := hu.differentiable_iteratedDeriv i (by exact_mod_cast Finset.mem_range.mp hi)
  have hderiv : deriv (iteratedDeriv i u) = iteratedDeriv (i + 1) u :=
    (iteratedDeriv_succ (n := i) (f := u)).symm
  simpa only [hderiv] using countable_zero_and_deriv_ne_zero_of_differentiable hdiff

/-- For `1 ≤ j` and `u ∈ C^j(ℝ)`, `{x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}` has Lebesgue
measure zero. -/
theorem measure_zero_and_iteratedDeriv_ne_zero {j : ℕ} (hj : 1 ≤ j) {u : ℝ → ℝ}
    (hu : ContDiff ℝ j u) :
    volume {x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0} = 0 :=
  (countable_zero_and_iteratedDeriv_ne_zero hj hu).measure_zero volume

/-- **Level-Zero Derivative Vanishing Locus (`C^{m-1}` form).** For `m ≥ 1`, `1 ≤ j < m`, and
`u ∈ C^{m-1}(ℝ)`, the set `{x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}` is countable. -/
theorem countable_zero_and_iteratedDeriv_ne_zero_of_lt {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (m - 1 : ℕ) u) :
    {x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}.Countable :=
  countable_zero_and_iteratedDeriv_ne_zero hj
    (hu.of_le (by exact_mod_cast (by omega : j ≤ m - 1)))

/-- For `m ≥ 1`, `1 ≤ j < m`, and `u ∈ C^{m-1}(ℝ)`,
`{x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0}` has Lebesgue measure zero. -/
theorem measure_zero_and_iteratedDeriv_ne_zero_of_lt {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (m - 1 : ℕ) u) :
    volume {x : ℝ | u x = 0 ∧ iteratedDeriv j u x ≠ 0} = 0 :=
  (countable_zero_and_iteratedDeriv_ne_zero_of_lt hj hjm hu).measure_zero volume

end ZeroLocus

/-! ### Section 6: Active positive and sharpness witnesses -/

section Witnesses

private lemma intervalLpNorm_two_Ioo_eq_sqrt {a b : ℝ} (hab : a ≤ b)
    (F : Lp ℝ 2 (volume.restrict (Ioo a b))) {g : ℝ → ℝ}
    (hF : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    intervalLpNorm 2 a b F = Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hsq : ‖F‖ ^ 2 = ∫ x in a..b, g x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq F, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    simp [hx, Real.norm_eq_abs]
  rw [intervalLpNorm_eq_norm_Lp, ← hsq, Real.sqrt_sq (norm_nonneg F)]

private lemma exists_wkp_id_on_Ioo {l : ℝ} :
    ∃ w : Wkp volume ⟨Ioo (0 : ℝ) l, isOpen_Ioo⟩ 2 2,
      partialIter 2 0 (by omega) w =ᵐ[volume.restrict (Ioo (0 : ℝ) l)] (fun x ↦ x) ∧
      partialIter 2 1 (by omega) w =ᵐ[volume.restrict (Ioo (0 : ℝ) l)] (fun _ ↦ 1) ∧
      partialIter 2 2 le_rfl w =ᵐ[volume.restrict (Ioo (0 : ℝ) l)] (fun _ ↦ 0) := by
  let f : Fin 3 → ℝ → ℝ := ![id, fun _ ↦ 1, fun _ ↦ 0]
  have hf : ∀ j : Fin 3, MemLp (f j) 2 (volume.restrict (Ioo (0 : ℝ) l)) := by
    intro j; fin_cases j
    · exact memLp_continuous_Ioo 0 l continuous_id 2
    · exact memLp_continuous_Ioo 0 l continuous_const 2
    · exact memLp_continuous_Ioo 0 l continuous_const 2
  have hd : ∀ j : Fin 2,
      HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) l, isOpen_Ioo⟩ (f j.castSucc) (f j.succ) 1 := by
    intro j; fin_cases j
    · change HasWeakLineDerivOn volume ⟨Ioo 0 l, isOpen_Ioo⟩ id (fun _ ↦ 1) 1
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (continuous_id.continuousOn.locallyIntegrableOn measurableSet_Ioo)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hasDerivAt_id x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    · change HasWeakLineDerivOn volume ⟨Ioo 0 l, isOpen_Ioo⟩ (fun _ ↦ 1) (fun _ ↦ 0) 1
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (continuousOn_const.locallyIntegrableOn measurableSet_Ioo)
        locallyIntegrableOn_zero fun x _ ↦ ?_
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hasDerivAt_const x (1 : ℝ)).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨w, hw, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin 2 f hf hd
  exact ⟨w, hw 0, hw 1, hw 2⟩

/-- **Active positive witness on `(0, 1)`:** the quadratic `w ∈ W^{2,2}(0, 1)` representing
`x ↦ x ^ 2` satisfies `HigherGagliardoNirenberg.interval_interpolation_two_one` with `p = q = r =
2`, explicit
nondegenerate norms `‖w‖_{L²} = √(1/5)`, `‖w'‖_{L²} = √(4/3)`, `‖w''‖_{L²} = 2`, and
`√(4/3) ≤ 8 * √3 * (2 + √(1/5))`. -/
theorem exists_wkp_sq_Ioo_interpolation_witness :
    ∃ w : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 1 (Wkp.value 2 w) = Real.sqrt (1 / 5) ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) w) = Real.sqrt (4 / 3) ∧
      intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl w) = 2 ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) w) ≤
        8 * ((2 : ℝ≥0∞).toReal + 1) ^ (1 / (2 : ℝ≥0∞).toReal) *
          ((1 - 0 : ℝ) ^ ((2 : ℝ) - 1 + (1 / (2 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) *
              intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl w) +
            (1 - 0 : ℝ) ^ (-(1 : ℝ) + (1 / (2 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) *
              intervalLpNorm 2 0 1 (Wkp.value 2 w)) := by
  obtain ⟨w, _, hw0, hw1, hw2, -⟩ := exists_wkp_sq_Ioo_two
  have hn0 : intervalLpNorm 2 0 1 (Wkp.value 2 w) = Real.sqrt (1 / 5) := by
    rw [← partialIter_zero 2 (by omega) w, intervalLpNorm_two_Ioo_eq_sqrt (by norm_num) _ hw0]
    rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 from funext fun _ ↦ by ring,
      integral_pow]
    norm_num
  have hn1 : intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) w) = Real.sqrt (4 / 3) := by
    rw [intervalLpNorm_two_Ioo_eq_sqrt (by norm_num) _ hw1]
    rw [show (fun x : ℝ ↦ (2 * x) ^ 2) = fun x : ℝ ↦ 4 * x ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hn2 : intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl w) = 2 := by
    rw [intervalLpNorm_two_Ioo_eq_sqrt (by norm_num) _ hw2, intervalIntegral.integral_const]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨w, hn0, hn1, hn2, (interval_interpolation_two_one (by norm_num : (0 : ℝ) < 1)
    (p := 2) (q := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num) w).2⟩

/-- **Sharpness witness 1 (necessity of the lower-order `L^q` term):** on `(0, 1)`, the affine
function `x ↦ x` lies in `W^{2,2}(0, 1)` with `u'' = 0` and `‖u'‖_{L²(0,1)} = 1 > 0`, so no
interpolation bound without the `‖u‖_{L^q}` term can hold. -/
theorem not_exists_interval_interpolation_without_lower_term :
    ¬ ∃ C : ℝ, ∀ w : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) w) ≤
        C * intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl w) := by
  rintro ⟨C, hC⟩
  obtain ⟨w, _, hw1, hw2⟩ := exists_wkp_id_on_Ioo (l := 1)
  have h1 : intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) w) = 1 := by
    rw [intervalLpNorm_congr_ae hw1,
      intervalLpNorm_const (by norm_num) (by norm_num : (0 : ℝ) < 1) 1]
    norm_num
  have h2 : intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl w) = 0 := by
    rw [intervalLpNorm_congr_ae hw2, intervalLpNorm_fun_zero]
  have hbound := hC w
  rw [h1, h2, mul_zero] at hbound
  linarith

/-- **Sharpness witness 2 (necessity of the `|I|^{-1}` length factor):** rescaling `u(x) = x` on
`(0, l)` (`l > 0`) gives `u'' = 0`, `‖u'‖_{L²(0,l)} = √l`, and `‖u‖_{L²(0,l)} = √(l³ / 3)`,
showing that the `|I|^{-1}` factor cannot be omitted in `interval_interpolation_two_one`. -/
theorem not_exists_interval_interpolation_uniform_in_length :
    ¬ ∃ C : ℝ, ∀ {l : ℝ}, 0 < l → ∀ w : Wkp volume ⟨Ioo (0 : ℝ) l, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 l (partialIter 2 1 (by omega) w) ≤
        C * (intervalLpNorm 2 0 l (partialIter 2 2 le_rfl w) +
          intervalLpNorm 2 0 l (Wkp.value 2 w)) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 0 + 1
  have hC' : 0 < C' := by positivity
  let l : ℝ := 1 / C'
  have hl : 0 < l := by positivity
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_wkp_id_on_Ioo (l := l)
  have hn1 : intervalLpNorm 2 0 l (partialIter 2 1 (by omega) w) = Real.sqrt l := by
    rw [intervalLpNorm_two_Ioo_eq_sqrt hl.le _ hw1, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_pow, mul_one]
  have hn2 : intervalLpNorm 2 0 l (partialIter 2 2 le_rfl w) = 0 := by
    rw [intervalLpNorm_congr_ae hw2, intervalLpNorm_fun_zero]
  have hn0 : intervalLpNorm 2 0 l (Wkp.value 2 w) = Real.sqrt (l ^ 3 / 3) := by
    rw [← partialIter_zero 2 (by omega) w, intervalLpNorm_two_Ioo_eq_sqrt hl.le _ hw0,
      integral_pow]
    norm_num
  have hbound := hC hl w
  rw [hn1, hn2, zero_add, hn0] at hbound
  have hsq_le : l ≤ C' ^ 2 * (l ^ 3 / 3) := by
    have h1 : Real.sqrt l ≤ C' * Real.sqrt (l ^ 3 / 3) :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (by linarith))
        (Real.sqrt_nonneg _))
    have h2 : Real.sqrt l ^ 2 ≤ (C' * Real.sqrt (l ^ 3 / 3)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hl.le, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have hval : C' ^ 2 * (l ^ 3 / 3) = l / 3 := by dsimp only [l]; field_simp [hC'.ne']
  rw [hval] at hsq_le
  linarith

/-- **Non-vacuity witness for `lem:fs-gn-zero-locus`:** for `u = Real.sin` and `j = 1`, the set
`{x : ℝ | Real.sin x = 0 ∧ iteratedDeriv 1 Real.sin x ≠ 0}` is genuinely infinite (containing
`k * π` for all `k : ℤ`), yet countable and Lebesgue null by
`HigherGagliardoNirenberg.countable_zero_and_iteratedDeriv_ne_zero`. -/
theorem infinite_countable_zero_and_deriv_ne_zero_sin :
    {x : ℝ | Real.sin x = 0 ∧ iteratedDeriv 1 Real.sin x ≠ 0}.Infinite ∧
    {x : ℝ | Real.sin x = 0 ∧ iteratedDeriv 1 Real.sin x ≠ 0}.Countable ∧
    volume {x : ℝ | Real.sin x = 0 ∧ iteratedDeriv 1 Real.sin x ≠ 0} = 0 := by
  have hcd : ContDiff ℝ (1 : ℕ) Real.sin := Real.contDiff_sin.of_le le_top
  refine ⟨?_, countable_zero_and_iteratedDeriv_ne_zero le_rfl hcd,
    measure_zero_and_iteratedDeriv_ne_zero le_rfl hcd⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℤ ↦ (k : ℝ) * Real.pi)
    (fun k₁ k₂ hk ↦ Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hk))
    fun k ↦ ?_
  simp only [mem_ofPred_eq, iteratedDeriv_one, Real.deriv_sin]
  exact ⟨Real.sin_int_mul_pi k, by rw [Real.cos_int_mul_pi]; exact zpow_ne_zero k (by norm_num)⟩

end Witnesses

end HigherGagliardoNirenberg

end
