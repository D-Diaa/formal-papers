/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.Analysis.Sobolev.SymmetrizationReduction
public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Quantitative Sign-Changing Symmetrization Reduction

This module establishes the quantitative sign-changing reduction in dimension `n ≥ 2` for
`u ∈ W^{1,2}_0(Ω)` on a bounded open set `Ω ⊆ ℝⁿ` (`\label{lem:sr-sign-reduction}`):

* Sign-reduction inequality `schwarzL1Distance_le_integral_abs_add_two_min`:
  `d₁(u) ≤ ∫ ||ũ(x)| - ũ*(x - c₀)| dx + 2 min(∫_Ω u⁺, ∫_Ω u⁻)`.
* Quantitative deficit bound `min_setIntegral_posPart_negPart_le`:
  `min(∫_Ω u⁺, ∫_Ω u⁻) ≤ signReductionConst n * m₀^(1/n + 1/2) * ‖∇u*‖₂ * E(u)^(1/8)`
  whenever `0 < m₀`, `0 < ∫_{Ω*} ‖∇u*‖²`, and `E(u) ≤ 1`.

## Main definitions

* `PaperLib.Analysis.Sobolev.signReductionConst`: dimensional constant in the `E(u)^(1/8)`
  sign-changing reduction.

## Main results

* `PaperLib.Analysis.Sobolev.signReductionConst_pos`
* `PaperLib.Analysis.Sobolev.schwarzL1Distance_le_integral_abs_add_two_min`
* `PaperLib.Analysis.Sobolev.min_setIntegral_posPart_negPart_le`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### Quantitative Sign-Changing Reduction (`\label{lem:sr-sign-reduction}`) -/

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₂ : (1 : ℝ≥0∞) < 2} {q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  intro hΩ₁ f₁ p₁ q₁
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma distributionFun_zero_eq_support {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p)) 0 =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  rw [distributionFun_restrict_eq]
  congr 1; ext x
  simp only [mem_sep_iff, abs_pos]

private lemma exists_measurable_ae_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ∃ v_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable v_mk ∧
      W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm : AEMeasurable (W1p.value (u : W1p volume Ω 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩

private lemma value_posPart_ae_max {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (v : W1p volume Ω 2) :
    ⇑(W1p.value (W1p.posPart (by norm_num : (2 : ℝ≥0∞) ≠ ∞) v))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ max (W1p.value v x) 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [W1p.value_posPart]
  exact Lp.coeFn_posPart (W1p.value v)

private lemma integrable_indicator_w1p_value {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (v : W1p volume U 2) :
    Integrable ((U : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value v)) volume := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  exact (integrable_indicator_iff U.isOpen.measurableSet).2
    ((Lp.memLp (W1p.value v)).integrable one_le_two)

private lemma integrable_norm_grad_sq {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))} (v : W1p volume U 2) :
    Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h0 := (Lp.memLp (W1p.gradient v)).integrable_norm_rpow
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h0

private lemma sub_eq_deficit_mul_sq {a b d G : ℝ} (hb : b ≠ 0) (hG : G ^ 2 = b)
    (hd : d = a / b - 1) : a - b = d * G ^ 2 := by
  rw [hG, hd]; field_simp [hb]

private lemma norm_sq_indicator_le {E α : Type*} [SeminormedAddCommGroup α]
    (s : Set E) (g : E → α) (x : E) :
    ‖s.indicator g x‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, norm_zero, sq, zero_mul]; exact sq_nonneg _

private lemma norm_sq_neg_indicator_le {E α : Type*} [SeminormedAddCommGroup α]
    (s : Set E) (g : E → α) (x : E) :
    ‖-(s.indicator g x)‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
  rw [norm_neg]; exact norm_sq_indicator_le s g x

private lemma cIso_pos_of_omega {n : ℕ} (hn : 2 ≤ n) {ωₙ : ℝ} (hω_pos : 0 < ωₙ) :
    0 < 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2_lt : (2 : ℝ) ^ (-(n : ℝ)⁻¹) < 1 := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_neg_of_pos (inv_pos.2 hn_pos))
  exact mul_pos (mul_pos (mul_pos zero_lt_two (sub_pos.2 h2_lt)) hn_pos)
    (Real.rpow_pos_of_pos hω_pos _)

/-- Dimensional constant in `min_setIntegral_posPart_negPart_le`. -/
def signReductionConst (n : ℕ) : ℝ :=
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let cIso := 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
  4 + (4 * Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (cIso⁻¹ + 2) ^ (2 : ℝ)

/-- `signReductionConst n` is strictly positive for `n ≥ 2`. -/
theorem signReductionConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < signReductionConst n := by
  unfold signReductionConst
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hcIso := cIso_pos_of_omega hn hω_pos
  positivity

private lemma integral_abs_sign_reduction_core {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} (hmS : MeasurableSet S) {D : ℝ} {v vp vn gs : E → ℝ}
    (hu_int : Integrable (S.indicator v) μ)
    (hp_int : Integrable (S.indicator vp) μ)
    (hn_int : Integrable (S.indicator vn) μ)
    (hgs_int : Integrable gs μ)
    (hp_ae : ∀ᵐ x ∂μ, x ∈ S → vp x = max (v x) 0)
    (hn_ae : ∀ᵐ x ∂μ, x ∈ S → vn x = max (-v x) 0)
    (hd_neg : D ≤ ∫ x, |S.indicator v x - gs x| ∂μ)
    (hd_pos : D ≤ ∫ x, |S.indicator v x + gs x| ∂μ) :
    D ≤ (∫ x, |S.indicator (fun y ↦ |v y|) x - gs x| ∂μ) +
      2 * min (∫ x in S, vp x ∂μ) (∫ x in S, vn x ∂μ) := by
  let f_u := S.indicator v
  let f_abs := S.indicator fun y ↦ |v y|
  let f_pos := S.indicator vp
  let f_neg := S.indicator vn
  have habs_int : Integrable f_abs μ := hu_int.abs.congr (.of_forall fun x ↦ by
    dsimp only [f_u, f_abs]; by_cases hx : x ∈ S <;> simp [hx])
  have hdiff_abs_int : Integrable (fun x ↦ |f_abs x - gs x|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (habs_int.sub hgs_int).norm
  rcases le_total (∫ x in S, vn x ∂μ) (∫ x in S, vp x ∂μ) with hle | hle
  · rw [min_eq_right hle]
    have hpt : ∀ᵐ x ∂μ, |f_u x - gs x| ≤ |f_abs x - gs x| + 2 * f_neg x := by
      filter_upwards [hn_ae] with x hxn
      by_cases hxS : x ∈ S
      · simp only [f_u, f_abs, f_neg, indicator_of_mem hxS, hxn hxS]
        rcases le_or_gt 0 (v x) with h0 | h0
        · rw [abs_of_nonneg h0, max_eq_right (neg_nonpos.2 h0), mul_zero, add_zero]
        · rw [abs_of_neg h0, max_eq_left (neg_nonneg.2 h0.le)]
          have hid : v x - gs x = (-v x - gs x) + 2 * v x := by ring
          rw [hid]
          linarith [abs_add_le (-v x - gs x) (2 * v x),
            show |2 * v x| = -2 * v x by rw [abs_of_neg (by linarith : 2 * v x < 0)]; ring]
      · simp [f_u, f_abs, f_neg, indicator_of_notMem hxS]
    have hfn2 : Integrable (fun x ↦ 2 * f_neg x) μ := hn_int.const_mul 2
    calc D ≤ ∫ x, |f_u x - gs x| ∂μ := hd_neg
      _ ≤ ∫ x, (|f_abs x - gs x| + 2 * f_neg x) ∂μ :=
          integral_mono_ae (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
            (hu_int.sub hgs_int).norm) (hdiff_abs_int.add hfn2) hpt
      _ = (∫ x, |f_abs x - gs x| ∂μ) + 2 * ∫ x in S, vn x ∂μ := by
          rw [integral_add hdiff_abs_int hfn2, integral_const_mul, integral_indicator hmS]
  · rw [min_eq_left hle]
    have hpt : ∀ᵐ x ∂μ, |f_u x + gs x| ≤ |f_abs x - gs x| + 2 * f_pos x := by
      filter_upwards [hp_ae] with x hxp
      by_cases hxS : x ∈ S
      · simp only [f_u, f_abs, f_pos, indicator_of_mem hxS, hxp hxS]
        rcases le_or_gt 0 (v x) with h0 | h0
        · rw [abs_of_nonneg h0, max_eq_left h0]
          have hid : v x + gs x = -(v x - gs x) + 2 * v x := by ring
          rw [hid]
          linarith [abs_add_le (-(v x - gs x)) (2 * v x), abs_neg (v x - gs x),
            abs_of_nonneg (mul_nonneg zero_le_two h0)]
        · rw [abs_of_neg h0, max_eq_right h0.le, mul_zero, add_zero]
          have hid : v x + gs x = -(-v x - gs x) := by ring
          rw [hid, abs_neg]
      · simp [f_u, f_abs, f_pos, indicator_of_notMem hxS]
    have hfp2 : Integrable (fun x ↦ 2 * f_pos x) μ := hp_int.const_mul 2
    calc D ≤ ∫ x, |f_u x + gs x| ∂μ := hd_pos
      _ ≤ ∫ x, (|f_abs x - gs x| + 2 * f_pos x) ∂μ :=
          integral_mono_ae (by simpa only [Real.norm_eq_abs, Pi.add_apply] using
            (hu_int.add hgs_int).norm) (hdiff_abs_int.add hfp2) hpt
      _ = (∫ x, |f_abs x - gs x| ∂μ) + 2 * ∫ x in S, vp x ∂μ := by
          rw [integral_add hdiff_abs_int hfp2, integral_const_mul, integral_indicator hmS]

/-- **Sign-reduction inequality** (`\label{lem:sr-sign-reduction}`): for every `c₀ ∈ ℝⁿ`,
`d₁(u) ≤ ∫ ||ũ(x)| - ũ*(x - c₀)| dx + 2 min(∫_Ω u⁺, ∫_Ω u⁻)`. -/
theorem schwarzL1Distance_le_integral_abs_add_two_min {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (c₀ : EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let uPos := W1p.posPart (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (u : W1p volume Ω 2)
    let uNeg := W1p.negPart (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (u : W1p volume Ω 2)
    schwarzL1Distance hΩ u ≤
      (∫ x : E, |(Ω : Set E).indicator (fun y ↦ |W1p.value (u : W1p volume Ω 2) y|) x -
          (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs 2)) (x - c₀)|) +
        2 * min (∫ x in (Ω : Set E), W1p.value uPos x)
          (∫ x in (Ω : Set E), W1p.value uNeg x) := by
  intro E Ωs uStar uPos uNeg
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  clear_value uStar
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  let gs : E → ℝ := fun x ↦ (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs 2)) (x - c₀)
  have hd_neg : schwarzL1Distance hΩ u ≤
      ∫ x : E, |(Ω : Set E).indicator (W1p.value (u : W1p volume Ω 2)) x - gs x| := by
    refine (schwarzL1Distance_le hΩ u false (-c₀)).trans_eq ?_
    dsimp only [gs]; rw [huStar_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]; rfl
  have hd_pos : schwarzL1Distance hΩ u ≤
      ∫ x : E, |(Ω : Set E).indicator (W1p.value (u : W1p volume Ω 2)) x + gs x| := by
    refine (schwarzL1Distance_le hΩ u true (-c₀)).trans_eq ?_
    dsimp only [gs]; rw [huStar_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [↓reduceIte, one_mul, ← sub_eq_add_neg]; rfl
  exact integral_abs_sign_reduction_core Ω.isOpen.measurableSet
    (integrable_indicator_w1p_value hΩ (u : W1p volume Ω 2))
    (integrable_indicator_w1p_value hΩ uPos)
    (integrable_indicator_w1p_value hΩ uNeg)
    ((integrable_indicator_w1p_value hΩs_bdd (uStar : W1p volume Ωs 2)).comp_sub_right c₀)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (value_posPart_ae_max (u : W1p volume Ω 2)))
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (W1p.value_negPart_ae (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (u : W1p volume Ω 2)))
    hd_neg hd_pos

private lemma rpow_concavity_gap {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let q := ((n : ℝ) - 1) / (n : ℝ)
    2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * min a b ^ q ≤ a ^ q + b ^ q - (a + b) ^ q := by
  intro q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hq_pos : 0 < q := div_pos (by linarith) hn_pos
  have hq_sub : q - 1 = -(n : ℝ)⁻¹ := by dsimp only [q]; field_simp [hn_pos.ne']; ring
  have hcore : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * x ^ q ≤ x ^ q + y ^ q - (x + y) ^ q := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.zero_rpow hq_pos.ne', mul_zero, zero_add, zero_add, sub_self]
    let t := y / x
    have ht1 : 1 ≤ t := (one_le_div hx_pos).2 hxy
    have hy_eq : y = x * t := (mul_div_cancel₀ y hx_pos.ne').symm
    rw [hy_eq, show x + x * t = x * (1 + t) by ring, Real.mul_rpow hx_pos.le (by positivity),
      Real.mul_rpow hx_pos.le (by positivity)]
    have hfactor : x ^ q + x ^ q * t ^ q - x ^ q * (1 + t) ^ q =
        (1 + t ^ q - (1 + t) ^ q) * x ^ q := by ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
    let ϕ : ℝ → ℝ := fun s ↦ 1 + s ^ q - (1 + s) ^ q
    have hϕ1 : ϕ 1 = 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) := by
      dsimp only [ϕ]
      rw [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num]
      have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (-(n : ℝ)⁻¹) := by
        conv_rhs => lhs; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add two_pos, ← hq_sub, add_sub_cancel]
      rw [h2q]; ring
    have hmono : MonotoneOn ϕ (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ fun s hs ↦ ?_
      · exact (continuousOn_const.add (ContinuousOn.rpow_const continuousOn_id
          fun z (hz : 1 ≤ z) ↦ Or.inl (by dsimp only [id_eq]; linarith))).sub
          (ContinuousOn.rpow_const (continuousOn_id.const_add 1)
            fun z (hz : 1 ≤ z) ↦ Or.inl (by linarith))
      · intro s hs
        have hs1 : 1 < s := by rwa [interior_Ici, mem_Ioi] at hs
        have hs_pos : 0 < s := by linarith
        have hd_a : DifferentiableAt ℝ (fun z : ℝ ↦ 1 + z ^ q) s :=
          (differentiableAt_const 1).add (differentiableAt_id.rpow_const (Or.inl hs_pos.ne'))
        have hd_b : DifferentiableAt ℝ (fun z : ℝ ↦ (1 + z) ^ q) s :=
          (differentiableAt_id.const_add 1).rpow_const
            (Or.inl (by change 1 + s ≠ 0; linarith))
        exact (hd_a.sub hd_b).differentiableWithinAt
      · have hs1 : 1 < s := by rwa [interior_Ici, mem_Ioi] at hs
        have hs_pos : 0 < s := by linarith
        have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ q) (0 + q * s ^ (q - 1)) s :=
          (hasDerivAt_const s 1).add (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne'))
        have hd2 : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ q) (q * (1 + s) ^ (q - 1)) s :=
          (((hasDerivAt_id s).const_add 1).rpow_const
            (Or.inl (by change 1 + s ≠ 0; linarith))).congr_deriv (by dsimp only [id_eq]; ring)
        dsimp only [ϕ]
        rw [(hd1.fun_sub hd2).deriv, zero_add, ← mul_sub]
        refine mul_nonneg hq_pos.le (sub_nonneg.2 ?_)
        rw [hq_sub]
        exact (Real.rpow_lt_rpow_of_neg hs_pos (by linarith)
          (neg_neg_of_pos (inv_pos.2 hn_pos))).le
    rw [← hϕ1]
    exact hmono (le_rfl : (1 : ℝ) ∈ Ici 1) ht1 ht1
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]; exact hcore ha hab
  · rw [min_eq_right hba, add_comm (a ^ q), add_comm a b]; exact hcore hb hba

private lemma titu_two_guarded {A B d₁ d₂ : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hz₁ : d₁ = 0 → A = 0) (hz₂ : d₂ = 0 → B = 0) :
    (A + B) ^ 2 / (d₁ + d₂) ≤ A ^ 2 / d₁ + B ^ 2 / d₂ := by
  rcases eq_or_lt_of_le hd₁ with rfl | hd₁_pos <;> rcases eq_or_lt_of_le hd₂ with rfl | hd₂_pos
  · simp [hz₁ rfl, hz₂ rfl]
  · simp [hz₁ rfl]
  · simp [hz₂ rfl]
  · have hsum_pos : 0 < d₁ + d₂ := add_pos hd₁_pos hd₂_pos
    rw [div_add_div _ _ hd₁_pos.ne' hd₂_pos.ne',
      div_le_div_iff₀ hsum_pos (mul_pos hd₁_pos hd₂_pos)]
    nlinarith [sq_nonneg (A * d₂ - B * d₁)]

private lemma distributionFun_eq_posPart_add_negPart {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let uPos : W1p0 volume Ω 2 :=
      ⟨W1p.posPart hp_top (u : W1p volume Ω 2), W1p.posPart_mem_w1p0Submodule hp_top u.2⟩
    let uNeg : W1p0 volume Ω 2 :=
      ⟨W1p.negPart hp_top (u : W1p volume Ω 2), W1p.negPart_mem_w1p0Submodule hp_top u.2⟩
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let μp := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uPos : W1p volume Ω 2))
    let μm := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uNeg : W1p volume Ω 2))
    (∀ t : ℝ, 0 ≤ t → μu t = μp t + μm t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), -deriv μu t = -deriv μp t + -deriv μm t) := by
  intro E hp_top uPos uNeg μu μp μm
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hpv_ae : W1p.value (uPos : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (W1p.value (u : W1p volume Ω 2) x) 0 :=
    value_posPart_ae_max (u : W1p volume Ω 2)
  have hnv_ae : W1p.value (uNeg : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (-W1p.value (u : W1p volume Ω 2) x) 0 :=
    W1p.value_negPart_ae hp_top (u : W1p volume Ω 2)
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  have hpv_mk : W1p.value (uPos : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (v_mk x) 0 :=
    hpv_ae.trans (hv_ae.mono fun _ hx ↦ congrArg (fun r ↦ max r 0) hx)
  have hnv_mk : W1p.value (uNeg : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (-v_mk x) 0 :=
    hnv_ae.trans (hv_ae.mono fun _ hx ↦ congrArg (fun r ↦ max (-r) 0) hx)
  have hμ_sum : ∀ t : ℝ, 0 ≤ t → μu t = μp t + μm t := fun t ht ↦ by
    have hu_eq : μu t = volume.real {x ∈ (Ω : Set E) | t < |v_mk x|} := by
      dsimp only [μu]
      rw [distributionFun_congr_ae (volume.restrict (Ω : Set E)) hv_ae, distributionFun_restrict_eq]
    have hp_eq : μp t = volume.real {x ∈ (Ω : Set E) | t < max (v_mk x) 0} := by
      dsimp only [μp]
      rw [distributionFun_congr_ae (volume.restrict (Ω : Set E)) hpv_mk,
        distributionFun_restrict_eq]
      congr 1; ext x
      exact and_congr_right fun _ ↦ by rw [abs_of_nonneg (le_max_right (v_mk x) 0)]
    have hm_eq : μm t = volume.real {x ∈ (Ω : Set E) | t < max (-v_mk x) 0} := by
      dsimp only [μm]
      rw [distributionFun_congr_ae (volume.restrict (Ω : Set E)) hnv_mk,
        distributionFun_restrict_eq]
      congr 1; ext x
      exact and_congr_right fun _ ↦ by rw [abs_of_nonneg (le_max_right (-v_mk x) 0)]
    rw [hu_eq, hp_eq, hm_eq]
    let Sp : Set E := {x ∈ (Ω : Set E) | t < max (v_mk x) 0}
    let Sm : Set E := {x ∈ (Ω : Set E) | t < max (-v_mk x) 0}
    have hm_Sm : MeasurableSet Sm :=
      Ω.isOpen.measurableSet.inter
        (measurableSet_lt measurable_const (hv_m.neg.max measurable_const))
    have hdisj : Disjoint Sp Sm := Set.disjoint_left.2 fun x hxp hxm ↦ by
      have h1 : t < v_mk x := by
        rcases le_or_gt (v_mk x) 0 with hnp | hp
        · linarith [hxp.2, max_eq_right hnp]
        · linarith [hxp.2, max_eq_left hp.le]
      have h2 : t < -v_mk x := by
        rcases le_or_gt (-v_mk x) 0 with hnp | hp
        · linarith [hxm.2, max_eq_right hnp]
        · linarith [hxm.2, max_eq_left hp.le]
      linarith
    have hunion : {x ∈ (Ω : Set E) | t < |v_mk x|} = Sp ∪ Sm := by
      ext x; simp only [mem_sep_iff, mem_union, Sp, Sm]
      rcases le_or_gt 0 (v_mk x) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ Or.inl ⟨hx1, hx2⟩,
          fun h ↦ h.elim id fun ⟨_, hlt⟩ ↦ False.elim (ht.not_gt hlt)⟩
      · rw [abs_of_neg h0, max_eq_right h0.le, max_eq_left (neg_nonneg.2 h0.le)]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ Or.inr ⟨hx1, hx2⟩,
          fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ False.elim (ht.not_gt hlt)) id⟩
    rw [hunion, measureReal_def, measure_union hdisj hm_Sm,
      ENNReal.toReal_add (((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne)
        (((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne),
      ← measureReal_def, ← measureReal_def]
  refine ⟨hμ_sum, ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_distributionFun hΩ uPos),
    ae_restrict_of_ae (ae_hasDerivAt_distributionFun hΩ uNeg),
    ae_restrict_mem measurableSet_Ioi] with t ⟨hdp, _⟩ ⟨hdm, _⟩ (ht0 : 0 < t)
  have hloc : μu =ᶠ[𝓝 t] fun s ↦ μp s + μm s :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun s (hs : 0 < s) ↦ hμ_sum s hs.le
  rw [((hdp.add hdm).congr_of_eventuallyEq hloc).deriv]; ring

private lemma norm_sq_pos_neg_indicator_add {E α : Type*} [SeminormedAddCommGroup α]
    (v : E → ℝ) (g : E → α) {x : E} (hgz : v x = 0 → g x = 0) :
    ‖{y | 0 < v y}.indicator g x‖ ^ 2 + ‖-({y | v y < 0}.indicator g x)‖ ^ 2 = ‖g x‖ ^ 2 := by
  rcases lt_trichotomy (v x) 0 with hlt | heq | hgt
  · have hn1 : x ∉ {y | 0 < v y} := not_lt_of_gt hlt
    have hm2 : x ∈ {y | v y < 0} := hlt
    rw [indicator_of_notMem hn1, indicator_of_mem hm2, norm_zero, norm_neg, sq (0 : ℝ),
      zero_mul, zero_add]
  · have hn1 : x ∉ {y | 0 < v y} := by simp [heq]
    have hn2 : x ∉ {y | v y < 0} := by simp [heq]
    rw [indicator_of_notMem hn1, indicator_of_notMem hn2, hgz heq, norm_zero, neg_zero,
      norm_zero, sq, zero_mul, add_zero]
  · have hm1 : x ∈ {y | 0 < v y} := hgt
    have hn2 : x ∉ {y | v y < 0} := not_lt_of_gt hgt
    rw [indicator_of_mem hm1, indicator_of_notMem hn2, neg_zero, norm_zero, sq (0 : ℝ),
      zero_mul, add_zero]

private lemma grad_sq_posPart_add_negPart {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    (∫ x in (Ω : Set E), ‖W1p.gradient (W1p.posPart hp_top (u : W1p volume Ω 2)) x‖ ^ 2) +
      (∫ x in (Ω : Set E), ‖W1p.gradient (W1p.negPart hp_top (u : W1p volume Ω 2)) x‖ ^ 2) =
      ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
  intro E hp_top
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h0 := integrable_norm_grad_sq (W1p.posPart hp_top (u : W1p volume Ω 2))
  have h1 := integrable_norm_grad_sq (W1p.negPart hp_top (u : W1p volume Ω 2))
  rw [← integral_add h0 h1]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_posPart_ae hp_top (u : W1p volume Ω 2),
    W1p.gradient_negPart_ae hp_top (u : W1p volume Ω 2),
    W1p.gradient_ae_eq_zero_on_level_set hp_top (u : W1p volume Ω 2) 0] with x hgp hgn hgz
  exact (congrArg₂ (· + ·) (congrArg (· ^ 2) (congrArg norm hgp))
    (congrArg (· ^ 2) (congrArg norm hgn))).trans (norm_sq_pos_neg_indicator_add _ _ hgz)

private lemma coarea_min_integral_1d_core {n : ℕ} (hn : 2 ≤ n) {t₁ t₂ ωₙ : ℝ}
    (ht₁ : 0 < t₁) (hω_pos : 0 < ωₙ)
    {μu μp μm du dp dm Pp Pm Ps : ℝ → ℝ}
    (hμp_anti : Antitone μp) (hμm_anti : Antitone μm)
    (hμp_nn : ∀ t, 0 ≤ μp t) (hμm_nn : ∀ t, 0 ≤ μm t)
    (hμ_sum : ∀ t ≥ 0, μu t = μp t + μm t)
    (hm_du : Measurable du) (hdu_nn : ∀ t, 0 ≤ du t)
    (hdp_nn : ∀ t, 0 ≤ dp t) (hdm_nn : ∀ t, 0 ≤ dm t)
    (hd_sum_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), du t = dp t + dm t)
    (hFp_int : IntegrableOn (fun t ↦ Pp t ^ 2 / dp t) (Ioi 0) volume)
    (hFm_int : IntegrableOn (fun t ↦ Pm t ^ 2 / dm t) (Ioi 0) volume)
    (hPs_int : IntegrableOn (fun t ↦ Ps t ^ 2 / du t) (Ioi 0) volume)
    (hPs_eq : ∀ t > 0, Ps t = (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)))
    (hPp_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μp t) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ Pp t ∧
        (0 < Pp t → 0 < dp t))
    (hPm_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μm t) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ Pm t ∧
        (0 < Pm t → 0 < dm t)) :
    let cIso := 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
    let q := ((n : ℝ) - 1) / (n : ℝ)
    IntegrableOn (fun t ↦ min (μp t) (μm t) ^ (2 * q) / du t) (Ioo t₁ t₂) volume ∧
      cIso ^ 2 * (∫ t in Ioo t₁ t₂, min (μp t) (μm t) ^ (2 * q) / du t) ≤
        (∫ t in Ioi (0 : ℝ), Pp t ^ 2 / dp t) + (∫ t in Ioi (0 : ℝ), Pm t ^ 2 / dm t) -
          ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / du t := by
  intro cIso q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hcIso_pos : 0 < cIso := cIso_pos_of_omega hn hω_pos
  let κ := (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
  have hκ_pos : 0 < κ := mul_pos hn_pos (Real.rpow_pos_of_pos hω_pos _)
  let G_diff : ℝ → ℝ := fun t ↦ Pp t ^ 2 / dp t + Pm t ^ 2 / dm t - Ps t ^ 2 / du t
  have hG_int : IntegrableOn G_diff (Ioi 0) volume := (hFp_int.add hFm_int).sub hPs_int
  have hG_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      cIso ^ 2 * (min (μp t) (μm t) ^ (2 * q) / du t) ≤ G_diff t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hd_sum_ae, hPp_ae, hPm_ae]
      with t (ht0 : 0 < t) hd_sum ⟨hPp_ge, hdp_pos⟩ ⟨hPm_ge, hdm_pos⟩
    let Ap := κ * (μp t) ^ q
    let Am := κ * (μm t) ^ q
    have hAp_nn : 0 ≤ Ap := mul_nonneg hκ_pos.le (Real.rpow_nonneg (hμp_nn t) _)
    have hAm_nn : 0 ≤ Am := mul_nonneg hκ_pos.le (Real.rpow_nonneg (hμm_nn t) _)
    have hzp : dp t = 0 → Ap = 0 := fun hz ↦ by
      by_contra hne
      exact (hdp_pos ((lt_of_le_of_ne hAp_nn (Ne.symm hne)).trans_le hPp_ge)).ne' hz
    have hzm : dm t = 0 → Am = 0 := fun hz ↦ by
      by_contra hne
      exact (hdm_pos ((lt_of_le_of_ne hAm_nn (Ne.symm hne)).trans_le hPm_ge)).ne' hz
    have htitu := titu_two_guarded hAp_nn hAm_nn (hdp_nn t) (hdm_nn t) hzp hzm
    rw [← hd_sum] at htitu
    have hgap : Ps t + cIso * min (μp t) (μm t) ^ q ≤ Ap + Am := by
      rw [hPs_eq t ht0, hμ_sum t ht0.le]
      have hg := rpow_concavity_gap hn (hμp_nn t) (hμm_nn t)
      have hc_eq : cIso = 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * κ := by dsimp only [cIso, κ]; ring
      rw [hc_eq]
      have hmul := mul_le_mul_of_nonneg_left hg hκ_pos.le
      dsimp only [Ap, Am, κ] at hmul ⊢
      linarith
    have hPs_nn : 0 ≤ Ps t := by
      rw [hPs_eq t ht0, hμ_sum t ht0.le]
      exact mul_nonneg hκ_pos.le (Real.rpow_nonneg (add_nonneg (hμp_nn t) (hμm_nn t)) _)
    have hmin_nn : 0 ≤ min (μp t) (μm t) := le_min (hμp_nn t) (hμm_nn t)
    have hsq_gap : Ps t ^ 2 + cIso ^ 2 * min (μp t) (μm t) ^ (2 * q) ≤ (Ap + Am) ^ 2 := by
      have h1 := pow_le_pow_left₀ (add_nonneg hPs_nn
        (mul_nonneg hcIso_pos.le (Real.rpow_nonneg hmin_nn _))) hgap 2
      have hpow2 : (min (μp t) (μm t) ^ q) ^ 2 = min (μp t) (μm t) ^ (2 * q) := by
        rw [← Real.rpow_natCast (_ ^ q) 2, ← Real.rpow_mul hmin_nn]; ring_nf
      rw [← hpow2]
      nlinarith [mul_nonneg hcIso_pos.le (Real.rpow_nonneg hmin_nn q)]
    have hdiv_gap : cIso ^ 2 * (min (μp t) (μm t) ^ (2 * q) / du t) ≤
        (Ap + Am) ^ 2 / du t - Ps t ^ 2 / du t := by
      rw [← sub_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (hdu_nn t)
    have hp_mono : Ap ^ 2 / dp t ≤ Pp t ^ 2 / dp t :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hAp_nn hPp_ge 2) (hdp_nn t)
    have hm_mono : Am ^ 2 / dm t ≤ Pm t ^ 2 / dm t :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hAm_nn hPm_ge 2) (hdm_nn t)
    dsimp only [G_diff]; linarith
  have hm_min : Measurable fun t : ℝ ↦ min (μp t) (μm t) ^ (2 * q) / du t :=
    ((hμp_anti.measurable.min hμm_anti.measurable).pow_const (2 * q)).div hm_du
  have hIoo_sub : Ioo t₁ t₂ ⊆ Ioi 0 := fun _ hs ↦ ht₁.trans hs.1
  have hmin_int : IntegrableOn (fun t ↦ min (μp t) (μm t) ^ (2 * q) / du t)
      (Ioo t₁ t₂) volume := by
    refine ((hG_int.mono_set hIoo_sub).const_mul ((cIso ^ 2)⁻¹)).mono'
      hm_min.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hIoo_sub hG_ae] with t ht
    have hnn : 0 ≤ min (μp t) (μm t) ^ (2 * q) / du t :=
      div_nonneg (Real.rpow_nonneg (le_min (hμp_nn t) (hμm_nn t)) _) (hdu_nn t)
    rw [Real.norm_of_nonneg hnn, inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hcIso_pos)]
    exact ht
  refine ⟨hmin_int, ?_⟩
  have hint_Ioo : cIso ^ 2 * (∫ t in Ioo t₁ t₂, min (μp t) (μm t) ^ (2 * q) / du t) ≤
      ∫ t in Ioo t₁ t₂, G_diff t := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hmin_int.const_mul _) (hG_int.mono_set hIoo_sub)
      (ae_restrict_of_ae_restrict_of_subset hIoo_sub hG_ae)
  have hG_nn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ G_diff t :=
    hG_ae.mono fun t ht ↦ le_trans (mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.rpow_nonneg (le_min (hμp_nn t) (hμm_nn t)) _) (hdu_nn t))) ht
  have hint_all : ∫ t in Ioo t₁ t₂, G_diff t ≤ ∫ t in Ioi (0 : ℝ), G_diff t :=
    setIntegral_mono_set hG_int hG_nn (Eventually.of_forall hIoo_sub)
  have hG_eval : ∫ t in Ioi (0 : ℝ), G_diff t =
      (∫ t in Ioi (0 : ℝ), Pp t ^ 2 / dp t) + (∫ t in Ioi (0 : ℝ), Pm t ^ 2 / dm t) -
        ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / du t := by
    dsimp only [G_diff]
    have hsum_int : Integrable (fun t ↦ Pp t ^ 2 / dp t + Pm t ^ 2 / dm t)
        (volume.restrict (Ioi 0)) := hFp_int.add hFm_int
    rw [integral_sub hsum_int hPs_int, integral_add hFp_int hFm_int]
  exact hint_Ioo.trans (hint_all.trans_eq hG_eval)

private lemma fmp_lower_and_deriv_pos_ae {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (w : W1p0 volume Ω 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let ωₙ := volume.real (ball (0 : E) 1)
    let μw := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (w : W1p volume Ω 2))
    let Pw : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (w : W1p volume Ω 2) x|}).toReal
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μw t) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ Pw t ∧
        (0 < Pw t → 0 < -deriv μw t) := by
  intro E ωₙ μw Pw
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨vw_mk, hvw_m, hvw_ae⟩ := exists_measurable_ae_w1p0 w
  filter_upwards [ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ w,
    ae_neg_deriv_distributionFun_pos_of_perimeter_pos hp1 hp_top hΩ w] with t hPw_lt hdw_pos
  refine ⟨?_, hdw_pos⟩
  have hnm : NullMeasurableSet
      {x ∈ (Ω : Set E) | t < |W1p.value (w : W1p volume Ω 2) x|} volume :=
    (Ω.isOpen.measurableSet.inter
      (measurableSet_lt measurable_const hvw_m.norm)).nullMeasurableSet.congr
      (ae_eq_set_sep_of_ae_eq hvw_ae.symm (fun r ↦ t < |r|))
  have hfin : volume {x ∈ (Ω : Set E) | t < |W1p.value (w : W1p volume Ω 2) x|} ≠ ∞ :=
    ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  have hfmp := quantitativeIsoperimetricFMP_toReal hn hnm hfin hPw_lt.ne
  rw [← distributionFun_restrict_eq] at hfmp
  have h1 : 1 ≤ 1 + fraenkelAsymmetry volume
      {x ∈ (Ω : Set E) | t < |W1p.value (w : W1p volume Ω 2) x|} ^ 2 /
        fmpIsoperimetricConst n :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (fmpIsoperimetricConst_pos hn).le)
  exact (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hω_pos.le _))
    (Real.rpow_nonneg (distributionFun_nonneg (volume.restrict (Ω : Set E))
      (W1p.value (w : W1p volume Ω 2)) t) _)) h1).trans hfmp

private lemma symm_perimeter_sq_div_integral_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / (-deriv μu t) =
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
  intro E Ωs μu Ps
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩs_bdd uStar
    measurableSet_Ioi subset_rfl).1
  have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  have hPs_int : IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioi 0) volume := by
    refine h0.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp only [Ps, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn_uS t))]
    congr 2
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs.le
      rwa [huStar_eq] at h)
  have h := setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div hp1 hp_top hΩ u
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] at h
  rw [huStar_eq] at h
  refine ⟨hPs_int, (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans h.symm⟩
  congr 2
  exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
    have h1 := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs.le
    rwa [huStar_eq] at h1)).symm

private lemma sign_coarea_min_integral_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (_ht₁₂ : t₁ ≤ t₂) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let uPos : W1p0 volume Ω 2 :=
      ⟨W1p.posPart hp_top (u : W1p volume Ω 2), W1p.posPart_mem_w1p0Submodule hp_top u.2⟩
    let uNeg : W1p0 volume Ω 2 :=
      ⟨W1p.negPart hp_top (u : W1p volume Ω 2), W1p.negPart_mem_w1p0Submodule hp_top u.2⟩
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let μp := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uPos : W1p volume Ω 2))
    let μm := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uNeg : W1p volume Ω 2))
    let ωₙ := volume.real (ball (0 : E) 1)
    let cIso := 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
    let q := ((n : ℝ) - 1) / (n : ℝ)
    IntegrableOn (fun t ↦ min (μp t) (μm t) ^ (2 * q) / (-deriv μu t)) (Ioo t₁ t₂) volume ∧
      cIso ^ 2 * (∫ t in Ioo t₁ t₂, min (μp t) (μm t) ^ (2 * q) / (-deriv μu t)) ≤
        (∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
          ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
  intro E Ωs uStar hp_top uPos uNeg μu μp μm ωₙ cIso q
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hω_pos : 0 < ωₙ := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨hμ_sum, hd_sum_ae⟩ := distributionFun_eq_posPart_add_negPart hΩ u
  obtain ⟨hFp_int, hFp_le⟩ :=
    integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ uPos
      measurableSet_Ioi subset_rfl
  obtain ⟨hFm_int, hFm_le⟩ :=
    integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ uNeg
      measurableSet_Ioi subset_rfl
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    at hFp_int hFp_le hFm_int hFm_le
  have hFp_Ω : ∫ x in {x ∈ (Ω : Set E) | |W1p.value (uPos : W1p volume Ω 2) x| ∈ Ioi (0 : ℝ)},
      ‖W1p.gradient (uPos : W1p volume Ω 2) x‖ ^ 2 ≤
      ∫ x in (Ω : Set E), ‖W1p.gradient (uPos : W1p volume Ω 2) x‖ ^ 2 :=
    setIntegral_mono_set (integrable_norm_grad_sq (uPos : W1p volume Ω 2))
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (sep_subset _ _))
  have hFm_Ω : ∫ x in {x ∈ (Ω : Set E) | |W1p.value (uNeg : W1p volume Ω 2) x| ∈ Ioi (0 : ℝ)},
      ‖W1p.gradient (uNeg : W1p volume Ω 2) x‖ ^ 2 ≤
      ∫ x in (Ω : Set E), ‖W1p.gradient (uNeg : W1p volume Ω 2) x‖ ^ 2 :=
    setIntegral_mono_set (integrable_norm_grad_sq (uNeg : W1p volume Ω 2))
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (sep_subset _ _))
  obtain ⟨hPs_int, hPs_eq_grad⟩ := symm_perimeter_sq_div_integral_eq hΩ u uStar huStar_eq
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  have hPs_eq : ∀ t > 0, Ps t = (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ q := fun t ht ↦ by
    obtain ⟨_, hp⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
    rw [huStar_eq] at hp; exact hp
  obtain ⟨hmin_int, hcoarea⟩ := coarea_min_integral_1d_core hn ht₁ hω_pos
    (antitone_distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uPos : W1p volume Ω 2)))
    (antitone_distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uNeg : W1p volume Ω 2)))
    (fun t ↦ distributionFun_nonneg (volume.restrict (Ω : Set E))
      (W1p.value (uPos : W1p volume Ω 2)) t)
    (fun t ↦ distributionFun_nonneg (volume.restrict (Ω : Set E))
      (W1p.value (uNeg : W1p volume Ω 2)) t)
    hμ_sum (fun {s} hs ↦ (measurable_deriv μu).neg hs)
    (fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    (fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ uPos t))
    (fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ uNeg t))
    hd_sum_ae hFp_int hFm_int hPs_int hPs_eq
    (fmp_lower_and_deriv_pos_ae hn hΩ uPos)
    (fmp_lower_and_deriv_pos_ae hn hΩ uNeg)
  refine ⟨hmin_int, hcoarea.trans ?_⟩
  have hgrad_split :
      (∫ x in (Ω : Set E), ‖W1p.gradient (uPos : W1p volume Ω 2) x‖ ^ 2) +
        (∫ x in (Ω : Set E), ‖W1p.gradient (uNeg : W1p volume Ω 2) x‖ ^ 2) =
        ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 :=
    grad_sq_posPart_add_negPart u
  have hPs_eq' : ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / (-deriv μu t) =
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := hPs_eq_grad
  have hcoarea_rhs := sub_le_sub (add_le_add (hFp_le.trans hFp_Ω) (hFm_le.trans hFm_Ω))
    hPs_eq'.ge
  exact hcoarea_rhs.trans_eq (congrArg (· - _) hgrad_split)

private lemma setIntegral_min_le_mul_support {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u w0 : W1p0 volume Ω 2) {tStar : ℝ} (htS : 0 ≤ tStar)
    (hw0_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (w0 : W1p volume Ω 2))
    (hw0_supp : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (u : W1p volume Ω 2) x = 0 → W1p.value (w0 : W1p volume Ω 2) x = 0) :
    let E := EuclideanSpace ℝ (Fin n)
    ∫ x in (Ω : Set E), min (W1p.value (w0 : W1p volume Ω 2) x) tStar ≤
      tStar * volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hhead_int : Integrable (fun x : E ↦ min (W1p.value (w0 : W1p volume Ω 2) x) tStar)
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.value (w0 : W1p volume Ω 2))).integrable one_le_two).inf
      (integrable_const tStar)
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  let D_mk : Set E := {x ∈ (Ω : Set E) | v_mk x ≠ 0}
  have hm_D : MeasurableSet D_mk :=
    Ω.isOpen.measurableSet.inter (hv_m (measurableSet_singleton 0).compl)
  have hD_ae : {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0} =ᵐ[volume] D_mk :=
    ae_eq_set_sep_of_ae_eq hv_ae (· ≠ 0)
  have hind_int : Integrable (D_mk.indicator fun _ : E ↦ tStar)
      (volume.restrict (Ω : Set E)) := (integrable_const tStar).indicator hm_D
  have hle_ae : (fun x ↦ min (W1p.value (w0 : W1p volume Ω 2) x) tStar) ≤ᵐ[
      volume.restrict (Ω : Set E)] D_mk.indicator fun _ ↦ tStar := by
    filter_upwards [hw0_nn, hw0_supp, hv_ae, ae_restrict_mem Ω.isOpen.measurableSet]
      with x _ hsp0 hvx hxΩ
    by_cases hzu : v_mk x = 0
    · have hnd : x ∉ D_mk := fun hm ↦ hm.2 hzu
      rw [indicator_of_notMem hnd, hsp0 (hvx.trans hzu), min_eq_left htS]
    · have hmd : x ∈ D_mk := ⟨hxΩ, hzu⟩
      rw [indicator_of_mem hmd]; exact min_le_right _ _
  calc ∫ x in (Ω : Set E), min (W1p.value (w0 : W1p volume Ω 2) x) tStar
      ≤ ∫ x in (Ω : Set E), D_mk.indicator (fun _ ↦ tStar) x :=
        integral_mono_ae hhead_int hind_int hle_ae
    _ = tStar * volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
        rw [integral_indicator hm_D, Measure.restrict_restrict hm_D,
          inter_eq_left.2 (sep_subset _ _), setIntegral_const, smul_eq_mul, mul_comm,
          ← measureReal_congr hD_ae]

private lemma distributionFun_posPartAbove_zero_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w0 : W1p0 volume Ω 2) {tStar : ℝ} (htS : 0 ≤ tStar)
    (hw0_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (w0 : W1p volume Ω 2)) :
    let E := EuclideanSpace ℝ (Fin n)
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let wTail : W1p0 volume Ω 2 :=
      ⟨W1p.posPartAbove hp_top htS (w0 : W1p volume Ω 2),
        W1p.posPartAbove_mem_w1p0Submodule hp_top htS w0.2⟩
    distributionFun (volume.restrict (Ω : Set E)) (W1p.value (wTail : W1p volume Ω 2)) 0 =
      distributionFun (volume.restrict (Ω : Set E)) (W1p.value (w0 : W1p volume Ω 2)) tStar := by
  intro E hp_top wTail
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [distributionFun_restrict_eq, distributionFun_restrict_eq_of_nonneg hw0_nn tStar]
  refine measureReal_congr ?_
  have hval := (ae_restrict_iff' Ω.isOpen.measurableSet).1
    (W1p.value_posPartAbove_ae hp_top htS (w0 : W1p volume Ω 2))
  refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
    filter_upwards [hval] with x hx hm
  · rw [Set.mem_sdiff, mem_sep_iff, mem_sep_iff] at hm
    have h1 : 0 < |max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0| :=
      (congrArg abs (hx hm.1.1)).symm ▸ hm.1.2
    rw [abs_of_nonneg (le_max_right _ _)] at h1
    have hgt : tStar < W1p.value (w0 : W1p volume Ω 2) x := by
      by_contra hle; rw [not_lt] at hle
      exact h1.ne' (max_eq_right (sub_nonpos.2 hle))
    exact hm.2 ⟨hm.1.1, hgt⟩
  · rw [Set.mem_sdiff, mem_sep_iff, mem_sep_iff] at hm
    have hpos : 0 < |max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0| := by
      rw [abs_of_nonneg (le_max_right _ _), max_eq_left (sub_nonneg.2 hm.1.2.le)]
      exact sub_pos.2 hm.1.2
    exact hm.2 ⟨hm.1.1, (congrArg abs (hx hm.1.1)) ▸ hpos⟩

private lemma mul_sqrt_two_reassoc (A B C G : ℝ) :
    (A / B) * C * (Real.sqrt 2 * G) = (Real.sqrt 2 * A / B) * C * G := by ring

private lemma setIntegral_posPartAbove_w1p0_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w0 : W1p0 volume Ω 2) {Gstar tStar : ℝ} (_hGs_pos : 0 < Gstar) (htS : 0 ≤ tStar)
    (hw0_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (w0 : W1p volume Ω 2))
    (hw0_grad : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (w0 : W1p volume Ω 2) x‖ ^ 2 ≤ 2 * Gstar ^ 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let ωₙ := volume.real (ball (0 : E) 1)
    ∫ x in (Ω : Set E), max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0 ≤
      (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
        (distributionFun (volume.restrict (Ω : Set E))
          (W1p.value (w0 : W1p volume Ω 2)) tStar) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar := by
  intro E ωₙ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let Ωs := symmetrizedBallOpens volume Ω
  let wTail : W1p0 volume Ω 2 :=
    ⟨W1p.posPartAbove hp_top htS (w0 : W1p volume Ω 2),
      W1p.posPartAbove_mem_w1p0Submodule hp_top htS w0.2⟩
  let wTailStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
    volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) wTail
  have hwTS_eq := schwarzSymm_eq_canonical wTail wTailStar rfl
  clear_value wTailStar
  have h1 : ∫ x in (Ω : Set E), max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0 =
      ∫ x in (Ω : Set E), |W1p.value (wTail : W1p volume Ω 2) x| :=
    integral_congr_ae ((W1p.value_posPartAbove_ae hp_top htS (w0 : W1p volume Ω 2)).mono
      fun _ hx ↦ (abs_of_nonneg (le_max_right _ _)).symm.trans (congrArg abs hx.symm))
  have h2 := W1p0.setIntegral_comp_abs_schwarzSymmetrization hΩ hp1 hp_top wTail
    (F := id) measurable_id
  rw [← coe_symmetrizedBallOpens volume Ω, hwTS_eq] at h2
  simp only [id_eq] at h2
  have hnn_wT : 0 ≤ᵐ[volume.restrict (Ωs : Set E)]
      W1p.value (wTailStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top wTail
    rwa [← coe_symmetrizedBallOpens volume Ω, hwTS_eq] at h
  have htail_eq : ∫ x in (Ω : Set E), max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0 =
      ∫ x in (Ωs : Set E), max (W1p.value (wTailStar : W1p volume Ωs 2) x - 0) 0 :=
    h1.trans (h2.symm.trans (integral_congr_ae (hnn_wT.mono fun _ (hx : 0 ≤ _) ↦ by
      dsimp only; rw [sub_zero, max_eq_left hx])))
  have hps := W1p0.integral_norm_gradient_schwarzSymmetrization_rpow_le hΩ hp1 hp_top wTail
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
    ← coe_symmetrizedBallOpens volume Ω, hwTS_eq] at hps
  have hwT_le_w0 : ∫ x in (Ω : Set E), ‖W1p.gradient (wTail : W1p volume Ω 2) x‖ ^ 2 ≤
      ∫ x in (Ω : Set E), ‖W1p.gradient (w0 : W1p volume Ω 2) x‖ ^ 2 := by
    refine integral_mono_ae (integrable_norm_grad_sq (wTail : W1p volume Ω 2))
      (integrable_norm_grad_sq (w0 : W1p volume Ω 2)) ?_
    filter_upwards [W1p.gradient_posPartAbove_ae hp_top htS (w0 : W1p volume Ω 2)] with x hx
    exact (congrArg (· ^ 2) (congrArg norm hx)).le.trans (norm_sq_indicator_le _ _ x)
  have hgrad_wT : Real.sqrt
      (∫ x in (Ωs : Set E), ‖W1p.gradient (wTailStar : W1p volume Ωs 2) x‖ ^ 2) ≤
      Real.sqrt 2 * Gstar := by
    rw [← Real.sqrt_sq _hGs_pos.le, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (hps.trans (hwT_le_w0.trans hw0_grad))
  have hlem1 := setIntegral_posPartAbove_schwarzSymmetrization_le hn hΩ wTail le_rfl
  dsimp only at hlem1
  have hμ_wT := distributionFun_posPartAbove_zero_eq w0 htS hw0_nn
  dsimp only [hp_top] at hμ_wT
  rw [hwTS_eq, hμ_wT] at hlem1
  have hω_pos : 0 < ωₙ := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [htail_eq]
  exact (hlem1.trans (mul_le_mul_of_nonneg_left hgrad_wT
    (mul_nonneg (div_nonneg (Real.rpow_nonneg hω_pos.le _) (Nat.cast_nonneg n))
      (Real.rpow_nonneg (distributionFun_nonneg (volume.restrict (Ω : Set E))
        (W1p.value (w0 : W1p volume Ω 2)) tStar) _)))).trans_eq
    (mul_sqrt_two_reassoc _ _ _ _)

private lemma setIntegral_nonneg_w1p0_le_add_tail {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u w0 : W1p0 volume Ω 2) {Gstar tStar : ℝ} (hGs_pos : 0 < Gstar) (htS : 0 ≤ tStar)
    (hw0_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (w0 : W1p volume Ω 2))
    (hw0_supp : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (u : W1p volume Ω 2) x = 0 → W1p.value (w0 : W1p volume Ω 2) x = 0)
    (hw0_grad : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (w0 : W1p volume Ω 2) x‖ ^ 2 ≤ 2 * Gstar ^ 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    ∫ x in (Ω : Set E), W1p.value (w0 : W1p volume Ω 2) x ≤
      tStar * m₀ + (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
        (distributionFun (volume.restrict (Ω : Set E))
          (W1p.value (w0 : W1p volume Ω 2)) tStar) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar := by
  intro E m₀ ωₙ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hw0_int : Integrable (W1p.value (w0 : W1p volume Ω 2)) (volume.restrict (Ω : Set E)) :=
    (Lp.memLp (W1p.value (w0 : W1p volume Ω 2))).integrable one_le_two
  have hhead_int : Integrable (fun x : E ↦ min (W1p.value (w0 : W1p volume Ω 2) x) tStar)
      (volume.restrict (Ω : Set E)) := hw0_int.inf (integrable_const tStar)
  have htail_int : Integrable (fun x : E ↦ max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0)
      (volume.restrict (Ω : Set E)) := (hw0_int.sub (integrable_const tStar)).sup
    (integrable_const 0)
  have hsplit_val : ∫ x in (Ω : Set E), W1p.value (w0 : W1p volume Ω 2) x =
      (∫ x in (Ω : Set E), min (W1p.value (w0 : W1p volume Ω 2) x) tStar) +
        ∫ x in (Ω : Set E), max (W1p.value (w0 : W1p volume Ω 2) x - tStar) 0 := by
    rw [← integral_add hhead_int htail_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rcases le_total (W1p.value (w0 : W1p volume Ω 2) x) tStar with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonpos.2 hle), add_zero]
    · rw [min_eq_right hge, max_eq_left (sub_nonneg.2 hge), add_sub_cancel]
  rw [hsplit_val]
  exact add_le_add (setIntegral_min_le_mul_support hΩ u w0 htS hw0_nn hw0_supp)
    (setIntegral_posPartAbove_w1p0_le hn hΩ w0 hGs_pos htS hw0_nn hw0_grad)

private lemma exists_level_in_Ioo_min_le {n : ℕ} (hn : 2 ≤ n)
    {m₀ Gstar Eu cIso δ₁ : ℝ}
    (hm₀ : 0 < m₀) (hGs : 0 < Gstar) (hEu : 0 ≤ Eu) (hcIso : 0 < cIso) (hδ₁ : 0 < δ₁)
    {du f_min : ℝ → ℝ}
    (hm_du : Measurable du) (hdu_nn : ∀ t, 0 ≤ du t)
    (hdu_int : Integrable du (volume.restrict (Ioo (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)
      (2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)))))
    (hdu_le : ∫ t in Ioo (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)
      (2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)), du t ≤ m₀)
    (hf_nn : ∀ t, 0 ≤ f_min t)
    (hmin_int : IntegrableOn (fun t ↦ f_min t ^ (2 * (((n : ℝ) - 1) / (n : ℝ))) / du t)
      (Ioo (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)
        (2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar))) volume)
    (hmin_coarea : cIso ^ 2 *
      (∫ t in Ioo (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)
          (2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)),
        f_min t ^ (2 * (((n : ℝ) - 1) / (n : ℝ))) / du t) ≤ Eu * Gstar ^ 2)
    (hd_pos_of_f_pos : ∀ᵐ t ∂volume.restrict
      (Ioo (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)
        (2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar))), 0 < f_min t → 0 < du t) :
    let q := ((n : ℝ) - 1) / (n : ℝ)
    let t₁ := δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar
    ∃ tStar ∈ Ioo t₁ (2 * t₁),
      f_min tStar ≤ ((Real.sqrt Eu / (cIso * δ₁)) ^ q⁻¹ + δ₁ ^ 2) * m₀ := by
  intro q t₁
  let t₂ := 2 * t₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hq_pos : 0 < q := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    exact div_pos (by linarith) hn_pos
  have ht₁_pos : 0 < t₁ := mul_pos (mul_pos hδ₁ (Real.rpow_pos_of_pos hm₀ _)) hGs
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₂]; linarith
  let mStar := sInf (f_min '' Ioo t₁ t₂)
  have hmS_nn : 0 ≤ mStar := Real.sInf_nonneg (by rintro _ ⟨t, _, rfl⟩; exact hf_nn t)
  have hbdd_f : BddBelow (f_min '' Ioo t₁ t₂) :=
    ⟨0, by rintro _ ⟨s, _, rfl⟩; exact hf_nn s⟩
  have hmS_q_bound : mStar ^ q ≤ (Real.sqrt Eu / (cIso * δ₁)) * m₀ ^ q := by
    rcases eq_or_lt_of_le hmS_nn with hmS0 | hmS_pos
    · rw [← hmS0, Real.zero_rpow hq_pos.ne']; positivity
    have : IsFiniteMeasure (volume.restrict (Ioo t₁ t₂)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hm_le_on : ∀ t ∈ Ioo t₁ t₂, mStar ≤ f_min t := fun t ht ↦
      csInf_le hbdd_f ⟨t, ht, rfl⟩
    have hd_pos_ae : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), 0 < du t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hd_pos_of_f_pos] with t ht hdp
      exact hdp (hmS_pos.trans_le (hm_le_on t ht))
    let g1 : ℝ → ℝ := fun t ↦ mStar ^ q / Real.sqrt (du t)
    let g2 : ℝ → ℝ := fun t ↦ Real.sqrt (du t)
    have hg1_int_sq : Integrable (fun t ↦ g1 t ^ 2) (volume.restrict (Ioo t₁ t₂)) := by
      refine hmin_int.mono' (((measurable_const.div hm_du.sqrt).pow_const 2).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [g1]
      rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (hdu_nn t),
        ← Real.rpow_natCast (mStar ^ q) 2, ← Real.rpow_mul hmS_nn,
        show q * (2 : ℕ) = 2 * q by push_cast; ring]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hmS_nn (hm_le_on t ht) (by positivity)) (hdu_nn t)
    have hg2_int_sq : Integrable (fun t ↦ g2 t ^ 2) (volume.restrict (Ioo t₁ t₂)) :=
      hdu_int.congr (.of_forall fun t ↦ (Real.sq_sqrt (hdu_nn t)).symm)
    have hg1_lp : MemLp g1 2 (volume.restrict (Ioo t₁ t₂)) :=
      (memLp_two_iff_integrable_sq
        ((measurable_const.div hm_du.sqrt).aestronglyMeasurable)).2 hg1_int_sq
    have hg2_lp : MemLp g2 2 (volume.restrict (Ioo t₁ t₂)) :=
      (memLp_two_iff_integrable_sq hm_du.sqrt.aestronglyMeasurable).2 hg2_int_sq
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hg1_lp hg2_lp
    have hLHS_cs : ∫ t in Ioo t₁ t₂, g1 t * g2 t = t₁ * mStar ^ q := by
      have hcon : (fun t ↦ g1 t * g2 t) =ᵐ[volume.restrict (Ioo t₁ t₂)] fun _ ↦ mStar ^ q :=
        hd_pos_ae.mono fun t hdt ↦ div_mul_cancel₀ _ (Real.sqrt_pos.2 hdt).ne'
      rw [integral_congr_ae hcon, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        max_eq_left (sub_nonneg.2 ht₁₂.le), show t₂ - t₁ = t₁ by dsimp only [t₂]; ring]
    have hRHS1 : ∫ t in Ioo t₁ t₂, g1 t ^ 2 ≤ Eu * Gstar ^ 2 / cIso ^ 2 := by
      have hle_min : ∫ t in Ioo t₁ t₂, g1 t ^ 2 ≤
          ∫ t in Ioo t₁ t₂, f_min t ^ (2 * q) / du t := by
        refine integral_mono_ae hg1_int_sq hmin_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [g1]
        rw [div_pow, Real.sq_sqrt (hdu_nn t), ← Real.rpow_natCast (mStar ^ q) 2,
          ← Real.rpow_mul hmS_nn, show q * (2 : ℕ) = 2 * q by push_cast; ring]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hmS_nn (hm_le_on t ht) (by positivity)) (hdu_nn t)
      exact hle_min.trans ((le_div_iff₀' (sq_pos_of_pos hcIso)).2 hmin_coarea)
    have hRHS2 : ∫ t in Ioo t₁ t₂, g2 t ^ 2 ≤ m₀ :=
      (integral_congr_ae (.of_forall fun t ↦ Real.sq_sqrt (hdu_nn t))).trans_le hdu_le
    rw [hLHS_cs] at hcs
    have hprod_sq : (t₁ * mStar ^ q) ^ 2 ≤ ((Real.sqrt Eu / cIso) * Gstar * Real.sqrt m₀) ^ 2 := by
      calc (t₁ * mStar ^ q) ^ 2
          ≤ (Eu * Gstar ^ 2 / cIso ^ 2) * m₀ :=
            hcs.trans (mul_le_mul hRHS1 hRHS2
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
        _ = ((Real.sqrt Eu / cIso) * Gstar * Real.sqrt m₀) ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hEu, Real.sq_sqrt hm₀.le]; ring
    have hprod_le : t₁ * mStar ^ q ≤ (Real.sqrt Eu / cIso) * Gstar * Real.sqrt m₀ := by
      nlinarith [sq_nonneg (t₁ * mStar ^ q - (Real.sqrt Eu / cIso) * Gstar * Real.sqrt m₀),
        mul_nonneg ht₁_pos.le (Real.rpow_nonneg hmS_nn q),
        show 0 ≤ (Real.sqrt Eu / cIso) * Gstar * Real.sqrt m₀ by positivity]
    rw [← le_div_iff₀' ht₁_pos] at hprod_le
    refine hprod_le.trans_eq ?_
    dsimp only [t₁]; rw [Real.sqrt_eq_rpow m₀, one_div]
    have hm_pow : m₀ ^ (2 : ℝ)⁻¹ / m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) = m₀ ^ q := by
      rw [← Real.rpow_sub hm₀]; congr 1; dsimp only [q]; field_simp [hn_pos.ne']; ring
    calc Real.sqrt Eu / cIso * Gstar * m₀ ^ (2 : ℝ)⁻¹ /
          (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar)
        = (Real.sqrt Eu / (cIso * δ₁)) * (Gstar / Gstar) *
            (m₀ ^ (2 : ℝ)⁻¹ / m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹)) := by ring
      _ = (Real.sqrt Eu / (cIso * δ₁)) * m₀ ^ q := by rw [div_self hGs.ne', mul_one, hm_pow]
  have hmS_bound : mStar ≤ (Real.sqrt Eu / (cIso * δ₁)) ^ q⁻¹ * m₀ := by
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hmS_nn q) hmS_q_bound (inv_pos.2 hq_pos).le
    rwa [← Real.rpow_mul hmS_nn, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hm₀.le q),
      ← Real.rpow_mul hm₀.le, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hrp
  have hne_img : (f_min '' Ioo t₁ t₂).Nonempty :=
    ⟨f_min ((t₁ + t₂) / 2), (t₁ + t₂) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨tStar, htS_mem, rfl⟩, htS_lt⟩ := exists_lt_of_csInf_lt hne_img
    (lt_add_of_pos_right mStar (show 0 < δ₁ ^ 2 * m₀ by positivity))
  exact ⟨tStar, htS_mem, by linarith [htS_lt, hmS_bound]⟩

private lemma sign_reduction_algebraic_step {n : ℕ} (hn : 2 ≤ n)
    {M m₀ Gstar Eu : ℝ}
    (hm₀ : 0 < m₀) (hGs : 0 < Gstar) (hEu_nn : 0 ≤ Eu) (hEu_le1 : Eu ≤ 1)
    (hstep_δ : ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ ≤ 1 →
      let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      let cIso := 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
      let q := ((n : ℝ) - 1) / (n : ℝ)
      M ≤ 2 * δ₁ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar +
        (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
          ((Real.sqrt Eu / (cIso * δ₁)) ^ q⁻¹ + δ₁ ^ 2) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) :
    M ≤ signReductionConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar * Eu ^ ((1 : ℝ) / 8) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  let ωₙ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let cIso := 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
  have hcIso_pos : 0 < cIso := cIso_pos_of_omega hn hω_pos
  let q := ((n : ℝ) - 1) / (n : ℝ)
  have hq_pos : 0 < q := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    exact div_pos (by linarith) hn_pos
  have hq_inv_le2 : 1 ≤ q⁻¹ ∧ q⁻¹ ≤ 2 := by
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    dsimp only [q]; rw [inv_div]
    exact ⟨(one_le_div (by linarith)).2 (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩
  have hexp_pos : (0 : ℝ) < (n : ℝ)⁻¹ + (2 : ℝ)⁻¹ := add_pos (inv_pos.2 hn_pos) (by norm_num)
  rcases eq_or_lt_of_le hEu_nn with hEu0 | hEu_pos
  · rw [← hEu0, Real.zero_rpow (by norm_num), mul_zero]
    let dSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hd_pos : ∀ k : ℕ, 0 < dSeq k := fun _ ↦ by dsimp only [dSeq]; positivity
    have hd_le1 : ∀ k : ℕ, dSeq k ≤ 1 := fun k ↦
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)
    have hlim : Tendsto (fun k : ℕ ↦
        2 * dSeq k * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar +
          (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
            ((0 / (cIso * dSeq k)) ^ q⁻¹ + dSeq k ^ 2) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
            m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) atTop (𝓝 0) := by
      have h0 : ∀ k : ℕ, (0 / (cIso * dSeq k)) ^ q⁻¹ + dSeq k ^ 2 = dSeq k ^ 2 := fun _ ↦ by
        rw [zero_div, Real.zero_rpow (inv_pos.2 hq_pos).ne', zero_add]
      simp_rw [h0]
      have hd_lim : Tendsto dSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hd2_lim : Tendsto (fun k : ℕ ↦ dSeq k ^ 2) atTop (𝓝 0) := by
        simpa using hd_lim.pow 2
      have hrp_lim : Tendsto (fun k : ℕ ↦ (dSeq k ^ 2) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
          ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).comp hd2_lim
      have h1 := ((hd_lim.const_mul 2).mul_const (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹))).mul_const Gstar
      have h2 := ((hrp_lim.const_mul (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ))).mul_const
        (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹))).mul_const Gstar
      simpa using h1.add h2
    refine ge_of_tendsto hlim (.of_forall fun k ↦ ?_)
    have hk := hstep_δ (dSeq k) (hd_pos k) (hd_le1 k)
    dsimp only at hk
    rwa [← hEu0, Real.sqrt_zero] at hk
  · let δ₁ := Eu ^ ((1 : ℝ) / 4)
    have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos hEu_pos _
    have hδ₁_le1 : δ₁ ≤ 1 := Real.rpow_le_one hEu_nn hEu_le1 (by norm_num)
    have hmain := hstep_δ δ₁ hδ₁_pos hδ₁_le1
    dsimp only at hmain
    have hdiv_eq : Real.sqrt Eu / (cIso * δ₁) = cIso⁻¹ * δ₁ := by
      dsimp only [δ₁]
      rw [Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = (1 : ℝ) / 4 + (1 : ℝ) / 4 by norm_num,
        Real.rpow_add hEu_pos]
      field_simp [hcIso_pos.ne', hδ₁_pos.ne']
    have hq_term : (cIso⁻¹ * δ₁) ^ q⁻¹ + δ₁ ^ 2 ≤ (cIso⁻¹ + 2) ^ (2 : ℝ) * δ₁ := by
      rw [Real.mul_rpow (inv_pos.2 hcIso_pos).le hδ₁_pos.le]
      have hc_le : (cIso⁻¹) ^ q⁻¹ ≤ (cIso⁻¹ + 1) ^ (2 : ℝ) := by
        have hbase : 1 ≤ cIso⁻¹ + 1 := le_add_of_nonneg_left (inv_pos.2 hcIso_pos).le
        exact (Real.rpow_le_rpow (inv_pos.2 hcIso_pos).le (le_add_of_nonneg_right zero_le_one)
          (inv_pos.2 hq_pos).le).trans (Real.rpow_le_rpow_of_exponent_le hbase hq_inv_le2.2)
      have hδ_q : δ₁ ^ q⁻¹ ≤ δ₁ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hδ₁_pos hδ₁_le1 hq_inv_le2.1
      have hδ_sq : δ₁ ^ 2 ≤ δ₁ := by
        simpa only [sq] using mul_le_of_le_one_right hδ₁_pos.le hδ₁_le1
      have h1 : (cIso⁻¹) ^ q⁻¹ * δ₁ ^ q⁻¹ ≤ (cIso⁻¹ + 1) ^ (2 : ℝ) * δ₁ :=
        mul_le_mul hc_le hδ_q (Real.rpow_nonneg hδ₁_pos.le _) (by positivity)
      have hcoef : (cIso⁻¹ + 1) ^ (2 : ℝ) + 1 ≤ (cIso⁻¹ + 2) ^ (2 : ℝ) := by
        rw [Real.rpow_two, Real.rpow_two]; nlinarith [inv_pos.2 hcIso_pos]
      calc (cIso⁻¹) ^ q⁻¹ * δ₁ ^ q⁻¹ + δ₁ ^ 2
          ≤ (cIso⁻¹ + 1) ^ (2 : ℝ) * δ₁ + 1 * δ₁ := add_le_add h1 (by linarith)
        _ = ((cIso⁻¹ + 1) ^ (2 : ℝ) + 1) * δ₁ := by ring
        _ ≤ (cIso⁻¹ + 2) ^ (2 : ℝ) * δ₁ := mul_le_mul_of_nonneg_right hcoef hδ₁_pos.le
    have hexp_bounds : (2 : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ + (2 : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ + (2 : ℝ)⁻¹ ≤ 1 := by
      have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
      exact ⟨le_add_of_nonneg_left (inv_nonneg.2 hn_pos.le),
        by linarith [inv_le_inv₀ hn_pos (two_pos : (0 : ℝ) < 2) |>.2 hn2]⟩
    have hrp_term : ((Real.sqrt Eu / (cIso * δ₁)) ^ q⁻¹ + δ₁ ^ 2) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) ≤
        (cIso⁻¹ + 2) ^ (2 : ℝ) * Eu ^ ((1 : ℝ) / 8) := by
      rw [hdiv_eq]
      have h1 := (Real.rpow_le_rpow (z := (n : ℝ)⁻¹ + (2 : ℝ)⁻¹) (by positivity) hq_term
        hexp_pos.le).trans_eq (Real.mul_rpow (by positivity) hδ₁_pos.le)
      have hB_ge1 : 1 ≤ (cIso⁻¹ + 2) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith [inv_pos.2 hcIso_pos]
      have hB_le : ((cIso⁻¹ + 2) ^ (2 : ℝ)) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) ≤
          (cIso⁻¹ + 2) ^ (2 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hB_ge1 hexp_bounds.2
      have hδ_le : δ₁ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) ≤ Eu ^ ((1 : ℝ) / 8) := by
        calc δ₁ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹)
            ≤ δ₁ ^ (2 : ℝ)⁻¹ :=
              Real.rpow_le_rpow_of_exponent_ge hδ₁_pos hδ₁_le1 hexp_bounds.1
          _ = Eu ^ ((1 : ℝ) / 8) := by
              dsimp only [δ₁]; rw [← Real.rpow_mul hEu_nn]; norm_num
      exact h1.trans (mul_le_mul hB_le hδ_le (Real.rpow_nonneg hδ₁_pos.le _) (by positivity))
    refine hmain.trans ?_
    unfold signReductionConst
    have hm_pos := Real.rpow_pos_of_pos hm₀ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹)
    have hscale_nn : 0 ≤ m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar := mul_nonneg hm_pos.le hGs.le
    have hδ_le_18 : δ₁ ≤ Eu ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_ge hEu_pos hEu_le1 (by norm_num)
    have hterm1 : 2 * δ₁ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar ≤
        4 * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar * Eu ^ ((1 : ℝ) / 8)) := by
      have h24 : 2 * δ₁ ≤ 4 * Eu ^ ((1 : ℝ) / 8) := by
        linarith [Real.rpow_pos_of_pos hEu_pos ((1 : ℝ) / 8)]
      calc 2 * δ₁ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar
          = (2 * δ₁) * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) := by ring
        _ ≤ (4 * Eu ^ ((1 : ℝ) / 8)) * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) :=
            mul_le_mul_of_nonneg_right h24 hscale_nn
        _ = 4 * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar * Eu ^ ((1 : ℝ) / 8)) := by ring
    have hterm2 : (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
          ((Real.sqrt Eu / (cIso * δ₁)) ^ q⁻¹ + δ₁ ^ 2) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar ≤
        (4 * Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (cIso⁻¹ + 2) ^ (2 : ℝ) *
          (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar * Eu ^ ((1 : ℝ) / 8)) := by
      have h14 : Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) ≤
          4 * Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) := by
        have h0 : 0 ≤ Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) := by positivity
        linarith [show 4 * Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) =
          4 * (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) by ring]
      calc (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
            ((Real.sqrt Eu / (cIso * δ₁)) ^ q⁻¹ + δ₁ ^ 2) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
            m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar
          ≤ (4 * Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
              ((cIso⁻¹ + 2) ^ (2 : ℝ) * Eu ^ ((1 : ℝ) / 8)) *
              (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) := by
            rw [mul_assoc _ (m₀ ^ _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h14 hrp_term (Real.rpow_nonneg (by positivity) _) (by positivity))
              hscale_nn
        _ = _ := by ring
    dsimp only [ωₙ, cIso, q] at hterm2 ⊢
    linarith

private lemma posPart_negPart_tail_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {Gstar tStar : ℝ} (hGs_pos : 0 < Gstar) (htS : 0 ≤ tStar)
    (hgrad_u_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 ≤ 2 * Gstar ^ 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let uPos0 : W1p0 volume Ω 2 :=
      ⟨W1p.posPart hp_top (u : W1p volume Ω 2), W1p.posPart_mem_w1p0Submodule hp_top u.2⟩
    let uNeg0 : W1p0 volume Ω 2 :=
      ⟨W1p.negPart hp_top (u : W1p volume Ω 2), W1p.negPart_mem_w1p0Submodule hp_top u.2⟩
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    (∫ x in (Ω : Set E), W1p.value (uPos0 : W1p volume Ω 2) x ≤
        tStar * m₀ + (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
          (distributionFun (volume.restrict (Ω : Set E))
            (W1p.value (uPos0 : W1p volume Ω 2)) tStar) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) ∧
      (∫ x in (Ω : Set E), W1p.value (uNeg0 : W1p volume Ω 2) x ≤
        tStar * m₀ + (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
          (distributionFun (volume.restrict (Ω : Set E))
            (W1p.value (uNeg0 : W1p volume Ω 2)) tStar) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) := by
  intro E hp_top uPos0 uNeg0 m₀ ωₙ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp_nn : 0 ≤ᵐ[volume.restrict (Ω : Set E)] W1p.value (uPos0 : W1p volume Ω 2) :=
    (value_posPart_ae_max (u : W1p volume Ω 2)).mono fun _ hx ↦ hx.symm ▸ le_max_right _ _
  have hm_nn : 0 ≤ᵐ[volume.restrict (Ω : Set E)] W1p.value (uNeg0 : W1p volume Ω 2) :=
    (W1p.value_negPart_ae hp_top (u : W1p volume Ω 2)).mono fun _ hx ↦ hx.symm ▸ le_max_right _ _
  have hp_supp : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value (u : W1p volume Ω 2) x = 0 → W1p.value (uPos0 : W1p volume Ω 2) x = 0 :=
    (value_posPart_ae_max (u : W1p volume Ω 2)).mono fun _ hx h0 ↦
      hx.trans (by dsimp only; rw [h0, max_self])
  have hm_supp : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value (u : W1p volume Ω 2) x = 0 → W1p.value (uNeg0 : W1p volume Ω 2) x = 0 :=
    (W1p.value_negPart_ae hp_top (u : W1p volume Ω 2)).mono fun _ hx h0 ↦
      hx.trans (by dsimp only; rw [h0, neg_zero, max_self])
  have hp_grad : ∫ x in (Ω : Set E), ‖W1p.gradient (uPos0 : W1p volume Ω 2) x‖ ^ 2 ≤
      2 * Gstar ^ 2 := by
    refine (integral_mono_ae (integrable_norm_grad_sq (uPos0 : W1p volume Ω 2))
      (integrable_norm_grad_sq (u : W1p volume Ω 2)) ?_).trans hgrad_u_le
    filter_upwards [W1p.gradient_posPart_ae hp_top (u : W1p volume Ω 2)] with x hx
    exact (congrArg (· ^ 2) (congrArg norm hx)).le.trans (norm_sq_indicator_le _ _ x)
  have hm_grad : ∫ x in (Ω : Set E), ‖W1p.gradient (uNeg0 : W1p volume Ω 2) x‖ ^ 2 ≤
      2 * Gstar ^ 2 := by
    refine (integral_mono_ae (integrable_norm_grad_sq (uNeg0 : W1p volume Ω 2))
      (integrable_norm_grad_sq (u : W1p volume Ω 2)) ?_).trans hgrad_u_le
    filter_upwards [W1p.gradient_negPart_ae hp_top (u : W1p volume Ω 2)] with x hx
    exact (congrArg (· ^ 2) (congrArg norm hx)).le.trans (norm_sq_neg_indicator_le _ _ x)
  exact ⟨setIntegral_nonneg_w1p0_le_add_tail hn hΩ u uPos0 hGs_pos htS hp_nn hp_supp hp_grad,
    setIntegral_nonneg_w1p0_le_add_tail hn hΩ u uNeg0 hGs_pos htS hm_nn hm_supp hm_grad⟩

private lemma combine_tStar_tail_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ip Im m₀ ωₙ Gstar Eu cIso δ₁ tStar μp_t μm_t : ℝ}
    (hm₀ : 0 < m₀) (hω_pos : 0 < ωₙ) (hGs_pos : 0 < Gstar)
    (htS_lt : tStar < 2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar))
    (hμp_nn : 0 ≤ μp_t) (hμm_nn : 0 ≤ μm_t)
    (hfmin_le : min μp_t μm_t ≤
      ((Real.sqrt Eu / (cIso * δ₁)) ^ (((n : ℝ) - 1) / (n : ℝ))⁻¹ + δ₁ ^ 2) * m₀)
    (htail_p : Ip ≤ tStar * m₀ + (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
      μp_t ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar)
    (htail_m : Im ≤ tStar * m₀ + (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
      μm_t ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar) :
    min Ip Im ≤ 2 * δ₁ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar +
      (Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
        ((Real.sqrt Eu / (cIso * δ₁)) ^ (((n : ℝ) - 1) / (n : ℝ))⁻¹ + δ₁ ^ 2) ^
          ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
        m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have htS_le : tStar * m₀ ≤ 2 * δ₁ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar := by
    refine (mul_le_mul_of_nonneg_right htS_lt.le hm₀.le).trans_eq ?_
    have hm_mul : m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * m₀ = m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) := by
      conv_lhs => rhs; rw [← Real.rpow_one m₀]
      rw [← Real.rpow_add hm₀]; congr 1; ring
    calc 2 * (δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar) * m₀
        = 2 * δ₁ * (m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * m₀) * Gstar := by ring
      _ = 2 * δ₁ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gstar := by rw [hm_mul]
  have hexp_pos : (0 : ℝ) < (n : ℝ)⁻¹ + (2 : ℝ)⁻¹ := add_pos (inv_pos.2 hn_pos) (by norm_num)
  have hcoef_nn : 0 ≤ Real.sqrt 2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hω_pos.le _)) hn_pos.le
  let Q := (Real.sqrt Eu / (cIso * δ₁)) ^ (((n : ℝ) - 1) / (n : ℝ))⁻¹ + δ₁ ^ 2
  rcases le_total μp_t μm_t with hpm | hmp
  · have hμp_le : μp_t ≤ Q * m₀ := by simpa only [min_eq_left hpm] using hfmin_le
    have hQ_nn' : 0 ≤ Q := nonneg_of_mul_nonneg_left (hμp_nn.trans hμp_le) hm₀
    have hb := (min_le_left Ip Im).trans htail_p
    have hrp := (Real.rpow_le_rpow hμp_nn hμp_le hexp_pos.le).trans_eq
      (Real.mul_rpow hQ_nn' hm₀.le)
    exact hb.trans ((add_le_add htS_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrp hcoef_nn) hGs_pos.le)).trans_eq (by ring))
  · have hμm_le : μm_t ≤ Q * m₀ := by simpa only [min_eq_right hmp] using hfmin_le
    have hQ_nn' : 0 ≤ Q := nonneg_of_mul_nonneg_left (hμm_nn.trans hμm_le) hm₀
    have hb := (min_le_right Ip Im).trans htail_m
    have hrp := (Real.rpow_le_rpow hμm_nn hμm_le hexp_pos.le).trans_eq
      (Real.mul_rpow hQ_nn' hm₀.le)
    exact hb.trans ((add_le_add htS_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrp hcoef_nn) hGs_pos.le)).trans_eq (by ring))

private lemma neg_deriv_pos_of_min_pos_ae {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {t₁ : ℝ} (ht₁_pos : 0 < t₁) :
    let E := EuclideanSpace ℝ (Fin n)
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let uPos0 : W1p0 volume Ω 2 :=
      ⟨W1p.posPart hp_top (u : W1p volume Ω 2), W1p.posPart_mem_w1p0Submodule hp_top u.2⟩
    let uNeg0 : W1p0 volume Ω 2 :=
      ⟨W1p.negPart hp_top (u : W1p volume Ω 2), W1p.negPart_mem_w1p0Submodule hp_top u.2⟩
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let μp := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uPos0 : W1p volume Ω 2))
    let μm := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uNeg0 : W1p volume Ω 2))
    ∀ᵐ t ∂volume.restrict (Ioo t₁ (2 * t₁)), 0 < min (μp t) (μm t) → 0 < -deriv μu t := by
  intro E hp_top uPos0 uNeg0 μu μp μm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < volume.real (ball (0 : E) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨hμ_sum, _⟩ := distributionFun_eq_posPart_add_negPart hΩ u
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ht₁_pos.trans hs.1)
      (fmp_lower_and_deriv_pos_ae hn hΩ u)] with t ht ⟨hfmp, hd_pos⟩ hmin_pos
  have hμu_pos : 0 < μu t := by
    dsimp only [μu, μp, μm, uPos0, uNeg0] at hmin_pos ⊢
    rw [hμ_sum t (ht₁_pos.trans ht.1).le]
    linarith [hmin_pos.trans_le (min_le_left _ _), hmin_pos.trans_le (min_le_right _ _)]
  exact hd_pos ((mul_pos (mul_pos hn_pos (Real.rpow_pos_of_pos hω_pos _))
    (Real.rpow_pos_of_pos hμu_pos _)).trans_le hfmp)

/-- **Quantitative `E(u)^(1/8)` bound on `min(∫_Ω u⁺, ∫_Ω u⁻)`** (`\label{lem:sr-sign-reduction}`):
when `0 < m₀`, `0 < ∫_{Ω*} ‖∇u*‖²`, and `polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ≤ 1`,
`min(∫_Ω u⁺, ∫_Ω u⁻) ≤ signReductionConst n * m₀^(1/n + 1/2) * ‖∇u*‖₂ * E(u)^(1/8)`. -/
theorem min_setIntegral_posPart_negPart_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    (hdef_le : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ≤ 1) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let uPos := W1p.posPart (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (u : W1p volume Ω 2)
    let uNeg := W1p.negPart (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (u : W1p volume Ω 2)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    min (∫ x in (Ω : Set E), W1p.value uPos x) (∫ x in (Ω : Set E), W1p.value uNeg x) ≤
      signReductionConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) *
        polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ ((1 : ℝ) / 8) := by
  intro E Ωs uStar uPos uNeg m₀
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE
  clear_value uStar
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ωₙ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let Gstar := Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)
  have hGs_pos : 0 < Gstar := Real.sqrt_pos.2 hE
  have hGs_sq : Gstar ^ 2 =
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 :=
    Real.sq_sqrt hE.le
  let Eu := polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)
  have hEu_nn : 0 ≤ Eu := polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num)
  have hdef := polyaSzegoDeficit_eq_of_pos hΩ u (by norm_num) (by norm_num)
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hE_orig)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hdef
  rw [huStar_eq] at hdef
  have hdiff_energy : (∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
      (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) = Eu * Gstar ^ 2 :=
    sub_eq_deficit_mul_sq hE.ne' hGs_sq hdef
  have hgrad_u_le : ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 ≤
      2 * Gstar ^ 2 := by
    linarith [hGs_sq, hdiff_energy, mul_le_mul_of_nonneg_right hdef_le (sq_nonneg Gstar)]
  let cIso := 2 * (1 - (2 : ℝ) ^ (-(n : ℝ)⁻¹)) * (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
  have hcIso_pos : 0 < cIso := cIso_pos_of_omega hn hω_pos
  let uPos0 : W1p0 volume Ω 2 := ⟨uPos, W1p.posPart_mem_w1p0Submodule hp_top u.2⟩
  let uNeg0 : W1p0 volume Ω 2 := ⟨uNeg, W1p.negPart_mem_w1p0Submodule hp_top u.2⟩
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  let μp := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uPos0 : W1p volume Ω 2))
  let μm := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (uNeg0 : W1p volume Ω 2))
  refine sign_reduction_algebraic_step hn hsupp hGs_pos hEu_nn hdef_le fun δ₁ hδ₁_pos _hδ₁_le1 ↦ ?_
  dsimp only
  let t₁ := δ₁ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gstar
  have ht₁_pos : 0 < t₁ := mul_pos (mul_pos hδ₁_pos (Real.rpow_pos_of_pos hsupp _)) hGs_pos
  have ht₁₂ : t₁ ≤ 2 * t₁ := by linarith
  obtain ⟨hmin_int, hmin_coarea⟩ := sign_coarea_min_integral_le hn hΩ u ht₁_pos ht₁₂
  dsimp only [Ωs, hp_top] at hmin_int hmin_coarea
  rw [huStar_eq, hdiff_energy] at hmin_coarea
  have hdu_le : ∫ t in Ioo t₁ (2 * t₁), -deriv μu t ≤ m₀ := by
    have h1 := setIntegral_neg_deriv_distributionFun_le hΩ u ht₁₂
    have h2 : μu t₁ ≤ m₀ :=
      (antitone_distributionFun (volume.restrict (Ω : Set E))
        (W1p.value (u : W1p volume Ω 2)) ht₁_pos.le).trans_eq (distributionFun_zero_eq_support u)
    linarith [distributionFun_nonneg (volume.restrict (Ω : Set E))
      (W1p.value (u : W1p volume Ω 2)) (2 * t₁)]
  obtain ⟨tStar, htS_mem, hfmin_le⟩ := exists_level_in_Ioo_min_le hn hsupp hGs_pos hEu_nn
    hcIso_pos hδ₁_pos (fun {s} hs ↦ (measurable_deriv μu).neg hs)
    (fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    (integrable_neg_deriv_distributionFun hΩ u).integrableOn hdu_le
    (fun t ↦ le_min (distributionFun_nonneg _ _ t) (distributionFun_nonneg _ _ t))
    hmin_int hmin_coarea (neg_deriv_pos_of_min_pos_ae hn hΩ u ht₁_pos)
  obtain ⟨htail_p, htail_m⟩ := posPart_negPart_tail_bounds hn hΩ u hGs_pos
    (ht₁_pos.trans htS_mem.1).le hgrad_u_le
  exact combine_tStar_tail_bounds hn hsupp hω_pos hGs_pos htS_mem.2
    (distributionFun_nonneg (volume.restrict (Ω : Set E)) (W1p.value (uPos0 : W1p volume Ω 2)) _)
    (distributionFun_nonneg (volume.restrict (Ω : Set E)) (W1p.value (uNeg0 : W1p volume Ω 2)) _)
    hfmin_le htail_p htail_m

end PaperLib.Analysis.Sobolev

end
