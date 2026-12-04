module

public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall

import Mathlib.Analysis.Complex.Schwarz

/-!
# Infinite-Dimensional Hilbert-Valued Schwarz–Pick Lemma

Explicit Fréchet derivative and exact operator norm at the origin of Rudin's involutive Möbius
automorphism `Complex.unitBallMobius a` on an arbitrary complex inner product space `Y` (without
completeness or finite-dimensionality), together with the resulting infinite-dimensional
Hilbert-valued Schwarz–Pick inequalities for holomorphic maps from an arbitrary complex normed
space `X` into `Y`, scaled-ball consequences, and sharpness witnesses in dimensions `1` and `2`,
under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.unitBallMobiusDerivZero`: explicit Fréchet derivative of
  `Complex.unitBallMobius a` at `0`.

## Main results

* `PaperLib.Complex.unitBallMobiusDerivZero_def`,
  `PaperLib.Complex.unitBallMobiusDerivZero_zero`,
  `PaperLib.Complex.unitBallMobiusDerivZero_of_ne_zero`,
  `PaperLib.Complex.unitBallMobiusDerivZero_apply_of_ne_zero`,
  `PaperLib.Complex.unitBallMobiusDerivZero_self`,
  `PaperLib.Complex.unitBallMobiusDerivZero_of_inner_eq_zero`:
  evaluation and eigenspace API for `PaperLib.Complex.unitBallMobiusDerivZero`.
* `PaperLib.Complex.hasFDerivAt_unitBallMobius_zero`,
  `PaperLib.Complex.fderiv_unitBallMobius_zero`:
  Fréchet differentiability of `Complex.unitBallMobius a` at `0`.
* `PaperLib.Complex.norm_unitBallMobiusDerivZero_le_sqrt`,
  `PaperLib.Complex.norm_unitBallMobiusDerivZero_of_rank_eq_one`,
  `PaperLib.Complex.norm_unitBallMobiusDerivZero_of_two_le_rank`:
  operator norm bounds and exact values of `PaperLib.Complex.unitBallMobiusDerivZero a`
  according to `Module.rank ℂ Y`.
* `PaperLib.Complex.norm_fderiv_zero_le_one_sub_norm_sq`,
  `PaperLib.Complex.norm_fderiv_zero_le_sqrt_one_sub_norm_sq`,
  `PaperLib.Complex.norm_fderiv_zero_le_one_sub_norm_sq_complex`:
  unit-ball Schwarz–Pick inequalities in arbitrary complex normed domains and complex inner
  product codomains.
* `PaperLib.Complex.norm_fderiv_le_of_mapsTo_closedBall_rank_one`,
  `PaperLib.Complex.norm_fderiv_le_two_mul_sub_div_of_mapsTo_closedBall_rank_one`,
  `PaperLib.Complex.norm_fderiv_le_of_mapsTo_closedBall_complex`,
  `PaperLib.Complex.norm_fderiv_le_two_mul_sub_div_of_mapsTo_closedBall_complex`,
  `PaperLib.Complex.norm_fderiv_le_of_mapsTo_closedBall_hilbert`:
  scaled-ball Schwarz–Pick inequalities on `Metric.ball x r`.
* `PaperLib.Complex.norm_fderiv_unitBallMobius_zero_complex`,
  `PaperLib.Complex.schwarz_pick_sharp_complex`,
  `PaperLib.Complex.hilbert_schwarz_pick_sharp_fin_two`:
  sharpness witnesses in `ℂ` and `EuclideanSpace ℂ (Fin 2)` separating the rank-one and
  higher-rank bounds.

## References

* Lawrence A. Harris (1969), "Schwarz's Lemma in Normed Linear Spaces", *Proceedings of the
  National Academy of Sciences*, DOI: `10.1073/pnas.62.4.1014`.
* Lawrence A. Harris (1971), "A continuous form of Schwarz's lemma in normed linear spaces",
  *Pacific Journal of Mathematics*, DOI: `10.2140/pjm.1971.38.635`.
* ShaoYu Dai, HuaiHui Chen, and YiFei Pan (2010), "The high order Schwarz-Pick lemma on complex
  Hilbert balls", *Science in China Series A Mathematics*, DOI: `10.1007/s11425-010-3119-3`.
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Part 1: Fréchet Derivative of `unitBallMobius` at `0` and Its Operator Norm -/

section MobiusDerivZero

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Explicit Fréchet derivative at `0` of Rudin's involutive Möbius automorphism
`Complex.unitBallMobius a` on a complex inner product space `Y`. -/
noncomputable def unitBallMobiusDerivZero (a : Y) : Y →L[ℂ] Y :=
  @ite (Y →L[ℂ] Y) (a = 0) (Classical.propDecidable (a = 0))
    (-ContinuousLinearMap.id ℂ Y)
    (let P : Y →L[ℂ] Y := (‖a‖ ^ 2 : ℂ)⁻¹ • (innerSL ℂ a).smulRight a
     let Q : Y →L[ℂ] Y := ContinuousLinearMap.id ℂ Y - P
     (-(1 - (‖a‖ ^ 2 : ℂ))) • P - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • Q)

/-- Unfolding equation for `unitBallMobiusDerivZero`. -/
theorem unitBallMobiusDerivZero_def (a : Y) :
    unitBallMobiusDerivZero a =
      @ite (Y →L[ℂ] Y) (a = 0) (Classical.propDecidable (a = 0))
        (-ContinuousLinearMap.id ℂ Y)
        (let P : Y →L[ℂ] Y := (‖a‖ ^ 2 : ℂ)⁻¹ • (innerSL ℂ a).smulRight a
         let Q : Y →L[ℂ] Y := ContinuousLinearMap.id ℂ Y - P
         (-(1 - (‖a‖ ^ 2 : ℂ))) • P - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • Q) := by rfl

/-- At `a = 0`, `unitBallMobiusDerivZero 0` is `-ContinuousLinearMap.id ℂ Y`. -/
@[simp, grind =]
theorem unitBallMobiusDerivZero_zero :
    unitBallMobiusDerivZero (0 : Y) = -ContinuousLinearMap.id ℂ Y := by
  simp [unitBallMobiusDerivZero_def]

/-- Operator formula for `unitBallMobiusDerivZero a` when `a ≠ 0`. -/
theorem unitBallMobiusDerivZero_of_ne_zero {a : Y} (ha : a ≠ 0) :
    unitBallMobiusDerivZero a =
      let P : Y →L[ℂ] Y := (‖a‖ ^ 2 : ℂ)⁻¹ • (innerSL ℂ a).smulRight a
      let Q : Y →L[ℂ] Y := ContinuousLinearMap.id ℂ Y - P
      (-(1 - (‖a‖ ^ 2 : ℂ))) • P - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • Q := by
  simp [unitBallMobiusDerivZero_def, ha]

/-- Pointwise evaluation formula for `unitBallMobiusDerivZero a` when `a ≠ 0`. -/
theorem unitBallMobiusDerivZero_apply_of_ne_zero {a : Y} (ha : a ≠ 0) (z : Y) :
    unitBallMobiusDerivZero a z =
      (-(1 - (‖a‖ ^ 2 : ℂ))) • ((inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a) -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a) := by
  rw [unitBallMobiusDerivZero_of_ne_zero ha]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_smul, inv_mul_eq_div]
  congr 2
  ring

/-- Action of `unitBallMobiusDerivZero a` along the radial direction `a`. -/
@[simp, grind =]
theorem unitBallMobiusDerivZero_self (a : Y) :
    unitBallMobiusDerivZero a a = (-(1 - (‖a‖ ^ 2 : ℂ))) • a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha2 : (‖a‖ ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    rw [unitBallMobiusDerivZero_apply_of_ne_zero ha, inner_self_eq_norm_sq_to_K]
    simp [div_self ha2]

/-- Action of `unitBallMobiusDerivZero a` on vectors orthogonal to `a`. -/
theorem unitBallMobiusDerivZero_of_inner_eq_zero {a z : Y} (h : inner ℂ a z = 0) :
    unitBallMobiusDerivZero a z = -(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • z := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [unitBallMobiusDerivZero_apply_of_ne_zero ha, h]
    simp

private lemma inner_sub_proj_eq_zero {a : Y} (ha : a ≠ 0) (z : Y) :
    inner ℂ a (z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a) = 0 := by
  have ha2 : (‖a‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [div_mul_cancel₀ _ ha2]

private lemma norm_id_of_ne_zero {v : Y} (hv : v ≠ 0) :
    ‖ContinuousLinearMap.id ℂ Y‖ = 1 :=
  le_antisymm ContinuousLinearMap.norm_id_le <| by
    have h := (ContinuousLinearMap.id ℂ Y).ratio_le_opNorm v
    rwa [ContinuousLinearMap.id_apply, div_self (norm_ne_zero_iff.mpr hv)] at h

/-- Rudin's Möbius map `Complex.unitBallMobius a` has Fréchet derivative
`PaperLib.Complex.unitBallMobiusDerivZero a` at `0` for every `a : Y`. -/
theorem hasFDerivAt_unitBallMobius_zero (a : Y) :
    HasFDerivAt (unitBallMobius a) (unitBallMobiusDerivZero a) 0 := by
  by_cases ha : a = 0
  · subst ha
    rw [show unitBallMobius (0 : Y) = fun z : Y ↦ -z from funext unitBallMobius_zero_left,
      unitBallMobiusDerivZero_zero]
    exact (hasFDerivAt_id (0 : Y)).neg
  · let L : Y →L[ℂ] ℂ := innerSL ℂ a
    let P : Y →L[ℂ] Y := (‖a‖ ^ 2 : ℂ)⁻¹ • L.smulRight a
    let Q : Y →L[ℂ] Y := ContinuousLinearMap.id ℂ Y - P
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    let A : Y →L[ℂ] Y := -P - (s : ℂ) • Q
    have hfun : unitBallMobius a = fun z ↦ (1 - L z)⁻¹ • (a + A z) := by
      ext z
      rw [unitBallMobius_of_ne_zero ha]
      have hPz : P z = (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a := by
        simp [P, L, smul_smul, inv_mul_eq_div]
      simp only [A, Q, L, s, innerSL_apply_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.id_apply, hPz]
      abel_nf
    have h1 : HasFDerivAt (fun z : Y ↦ (1 : ℂ) - L z) (-L) 0 :=
      L.hasFDerivAt.const_sub 1
    have hinv : HasFDerivAt (fun z : Y ↦ (1 - L z)⁻¹) L 0 := by
      have h0 : (1 : ℂ) - L 0 ≠ 0 := by simp [L]
      have h2 := (hasDerivAt_inv h0).comp_hasFDerivAt (0 : Y) h1
      rwa [show (-((1 - L 0) ^ 2)⁻¹ : ℂ) • (-L) = L by simp [L]] at h2
    have hv : HasFDerivAt (fun z : Y ↦ a + A z) A 0 :=
      A.hasFDerivAt.const_add a
    have hsmul : HasFDerivAt (fun z : Y ↦ (1 - L z)⁻¹ • (a + A z))
        ((1 - L 0)⁻¹ • A + L.smulRight (a + A 0)) 0 := hinv.smul hv
    have ha2 : (‖a‖ ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hLP : L.smulRight a = (‖a‖ ^ 2 : ℂ) • P := by
      simp [P, smul_smul, mul_inv_cancel₀ ha2]
    have hderiv : (1 - L 0)⁻¹ • A + L.smulRight (a + A 0) = unitBallMobiusDerivZero a := by
      rw [unitBallMobiusDerivZero_of_ne_zero ha]
      simp only [map_zero, sub_zero, inv_one, one_smul, add_zero, hLP]
      ext z
      change (-P z - (s : ℂ) • Q z) + (‖a‖ ^ 2 : ℂ) • P z =
        (-(1 - (‖a‖ ^ 2 : ℂ))) • P z - (s : ℂ) • Q z
      rw [neg_sub, sub_smul, one_smul]
      abel
    rw [hfun, ← hderiv]
    exact hsmul

/-- The Fréchet derivative of `Complex.unitBallMobius a` at `0` equals
`PaperLib.Complex.unitBallMobiusDerivZero a`. -/
@[simp, grind =]
theorem fderiv_unitBallMobius_zero (a : Y) :
    fderiv ℂ (unitBallMobius a) 0 = unitBallMobiusDerivZero a :=
  (hasFDerivAt_unitBallMobius_zero a).fderiv

/-- On every complex inner product space `Y` (regardless of rank or completeness),
`‖unitBallMobiusDerivZero a‖ ≤ √(1 - ‖a‖ ^ 2)` for `a ∈ Metric.ball 0 1`. -/
theorem norm_unitBallMobiusDerivZero_le_sqrt {a : Y} (ha : a ∈ Metric.ball (0 : Y) 1) :
    ‖unitBallMobiusDerivZero a‖ ≤ Real.sqrt (1 - ‖a‖ ^ 2) := by
  rw [mem_ball_zero_iff] at ha
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0; simp
  · let p : Y := (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a
    let q : Y := z - p
    have horth_a : inner ℂ a q = 0 := inner_sub_proj_eq_zero ha0 z
    have horth_pq : inner ℂ p q = 0 := by
      simp only [p, inner_smul_left, horth_a, mul_zero]
    have hpyth_z : ‖z‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      conv_lhs => rw [show z = p + q by simp [q]]
      rw [@norm_add_sq ℂ, horth_pq]; simp
    have horth_T :
        inner ℂ ((-(1 - (‖a‖ ^ 2 : ℂ))) • p) ((-(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) • q) = 0 := by
      simp only [inner_smul_left, inner_smul_right, horth_pq, mul_zero]
    have hcast : (-(1 - (‖a‖ ^ 2 : ℂ))) = ((-(1 - ‖a‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    have hTz_eq :
        unitBallMobiusDerivZero a z =
          (-(1 - (‖a‖ ^ 2 : ℂ))) • p + (-(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) • q := by
      rw [unitBallMobiusDerivZero_apply_of_ne_zero ha0, sub_eq_add_neg, ← neg_smul]
    have hnorm_p : ‖(-(1 - (‖a‖ ^ 2 : ℂ))) • p‖ = (1 - ‖a‖ ^ 2) * ‖p‖ := by
      rw [hcast, norm_smul, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h1]
    have hnorm_q : ‖(-(Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) • q‖ = Real.sqrt (1 - ‖a‖ ^ 2) * ‖q‖ := by
      rw [norm_smul, norm_neg, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hTz_sq :
        ‖unitBallMobiusDerivZero a z‖ ^ 2 =
          (1 - ‖a‖ ^ 2) ^ 2 * ‖p‖ ^ 2 + (1 - ‖a‖ ^ 2) * ‖q‖ ^ 2 := by
      rw [hTz_eq, @norm_add_sq ℂ, horth_T, hnorm_p, hnorm_q, mul_pow, mul_pow, Real.sq_sqrt h1.le]
      simp
    have hsq_le : ‖unitBallMobiusDerivZero a z‖ ^ 2 ≤ (Real.sqrt (1 - ‖a‖ ^ 2) * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1.le, hTz_sq, hpyth_z]
      have hle1 : (1 - ‖a‖ ^ 2) ^ 2 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖a‖]
      nlinarith [sq_nonneg ‖p‖]
    nlinarith [norm_nonneg (unitBallMobiusDerivZero a z),
      mul_nonneg (Real.sqrt_nonneg (1 - ‖a‖ ^ 2)) (norm_nonneg z)]

/-- When `Module.rank ℂ Y = 1`, `‖unitBallMobiusDerivZero a‖ = 1 - ‖a‖ ^ 2` for every
`a ∈ Metric.ball 0 1`. -/
theorem norm_unitBallMobiusDerivZero_of_rank_eq_one {a : Y} (ha : a ∈ Metric.ball (0 : Y) 1)
    (hY : Module.rank ℂ Y = 1) :
    ‖unitBallMobiusDerivZero a‖ = 1 - ‖a‖ ^ 2 := by
  rw [mem_ball_zero_iff] at ha
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  obtain ⟨v₀, hv₀, hspan⟩ := rank_eq_one_iff.mp hY
  have hop : unitBallMobiusDerivZero a = (-(1 - (‖a‖ ^ 2 : ℂ))) • ContinuousLinearMap.id ℂ Y := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · obtain ⟨c₀, hc₀⟩ := hspan a
      have hc₀_ne : c₀ ≠ 0 := by
        rintro rfl; simp at hc₀; exact ha0 hc₀.symm
      ext z
      obtain ⟨r, rfl⟩ := hspan z
      have hrz : r • v₀ = (r * c₀⁻¹) • a := by
        rw [← hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]
      rw [hrz, map_smul, unitBallMobiusDerivZero_self, smul_apply, ContinuousLinearMap.id_apply,
        smul_comm]
  rw [hop, norm_smul, norm_id_of_ne_zero hv₀, mul_one,
    show (-(1 - (‖a‖ ^ 2 : ℂ))) = ((-(1 - ‖a‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
    norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h1]

/-- When `2 ≤ Module.rank ℂ Y`, `‖unitBallMobiusDerivZero a‖ = √(1 - ‖a‖ ^ 2)` for every
`a ∈ Metric.ball 0 1`. -/
theorem norm_unitBallMobiusDerivZero_of_two_le_rank {a : Y} (ha : a ∈ Metric.ball (0 : Y) 1)
    (hY : 2 ≤ Module.rank ℂ Y) :
    ‖unitBallMobiusDerivZero a‖ = Real.sqrt (1 - ‖a‖ ^ 2) := by
  apply le_antisymm (norm_unitBallMobiusDerivZero_le_sqrt ha)
  have hnotle : ¬ Module.rank ℂ Y ≤ 1 :=
    not_le_of_gt (lt_of_lt_of_le (by norm_num : (1 : Cardinal) < 2) hY)
  rw [rank_le_one_iff] at hnotle
  push Not at hnotle
  obtain ⟨w, hw⟩ := hnotle a
  by_cases ha0 : a = 0
  · subst ha0
    have hw0 : w ≠ 0 := fun h0 ↦ hw 0 (by simp [h0])
    simp [norm_id_of_ne_zero hw0]
  · let q : Y := w - (inner ℂ a w / (‖a‖ ^ 2 : ℂ)) • a
    have hq_ne : q ≠ 0 := fun h0 ↦
      hw (inner ℂ a w / (‖a‖ ^ 2 : ℂ)) (sub_eq_zero.mp h0).symm
    have horth : inner ℂ a q = 0 := inner_sub_proj_eq_zero ha0 w
    have hTq : ‖unitBallMobiusDerivZero a q‖ = Real.sqrt (1 - ‖a‖ ^ 2) * ‖q‖ := by
      rw [unitBallMobiusDerivZero_of_inner_eq_zero horth, norm_smul, norm_neg, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle := (unitBallMobiusDerivZero a).le_opNorm q
    rw [hTq] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hq_ne)

end MobiusDerivZero

/-! ### Part 2: Infinite-Dimensional Hilbert-Valued Schwarz–Pick Lemma -/

section SchwarzPick

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Dilation + Möbius-conjugation core estimate: for `t ∈ (0, 1)`, scaling `f` by `t` maps the
unit ball strictly into the unit ball, so conjugating by `unitBallMobius ((t : ℂ) • f 0)` and
applying the Banach-space Schwarz lemma yields
`t * ‖fderiv ℂ f 0‖ ≤ ‖unitBallMobiusDerivZero ((t : ℂ) • f 0)‖`. -/
private lemma mul_norm_fderiv_zero_le_norm_unitBallMobiusDerivZero {f : X → Y}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : X) 1, ‖f z‖ ≤ 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t : ℂ) • f 0 ∈ Metric.ball (0 : Y) 1 ∧
      t * ‖fderiv ℂ f 0‖ ≤ ‖unitBallMobiusDerivZero ((t : ℂ) • f 0)‖ := by
  let ft : X → Y := fun z ↦ (t : ℂ) • f z
  let at0 : Y := ft 0
  have hmaps_ft : MapsTo ft (Metric.ball (0 : X) 1) (Metric.ball (0 : Y) 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    calc ‖ft z‖ = t * ‖f z‖ := by simp [ft, norm_smul, Real.norm_of_nonneg ht0.le]
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hbound z hz) ht0.le
      _ < 1 := by linarith
  have hat0 : at0 ∈ Metric.ball (0 : Y) 1 := hmaps_ft (mem_ball_self zero_lt_one)
  have hft_diff : DifferentiableOn ℂ ft (Metric.ball (0 : X) 1) := hf.const_smul (t : ℂ)
  let gt : X → Y := unitBallMobius at0 ∘ ft
  have hgt0 : gt 0 = 0 := unitBallMobius_self at0
  have hgt_diff : DifferentiableOn ℂ gt (Metric.ball (0 : X) 1) :=
    (differentiableOn_unitBallMobius hat0).comp hft_diff hmaps_ft
  have hgt_maps : MapsTo gt (Metric.ball (0 : X) 1) (Metric.closedBall (gt 0) 1) := by
    intro z hz
    rw [hgt0]
    exact ball_subset_closedBall (mapsTo_unitBallMobius hat0 (hmaps_ft hz))
  have hgt_norm : ‖fderiv ℂ gt 0‖ ≤ 1 :=
    norm_fderiv_le_one_of_mapsTo_ball hgt_diff hgt_maps zero_lt_one
  have hev : (unitBallMobius at0 ∘ gt) =ᶠ[𝓝 (0 : X)] ft := by
    filter_upwards [ball_mem_nhds (0 : X) zero_lt_one] with z hz
    exact unitBallMobius_unitBallMobius hat0 (hmaps_ft hz)
  have hgt_diff_at : DifferentiableAt ℂ gt 0 :=
    hgt_diff.differentiableAt (ball_mem_nhds (0 : X) zero_lt_one)
  have hcomp_deriv :
      HasFDerivAt (unitBallMobius at0 ∘ gt)
        ((unitBallMobiusDerivZero at0).comp (fderiv ℂ gt 0)) 0 := by
    have hmob : HasFDerivAt (unitBallMobius at0) (unitBallMobiusDerivZero at0) (gt 0) := by
      rw [hgt0]; exact hasFDerivAt_unitBallMobius_zero at0
    exact hmob.comp 0 hgt_diff_at.hasFDerivAt
  have hft_fderiv : fderiv ℂ ft 0 = (unitBallMobiusDerivZero at0).comp (fderiv ℂ gt 0) :=
    (hcomp_deriv.congr_of_eventuallyEq hev.symm).fderiv
  have hf_diff_at : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (ball_mem_nhds (0 : X) zero_lt_one)
  have hft_smul : fderiv ℂ ft 0 = (t : ℂ) • fderiv ℂ f 0 :=
    fderiv_const_smul hf_diff_at (t : ℂ)
  refine ⟨hat0, ?_⟩
  calc t * ‖fderiv ℂ f 0‖
      = ‖(t : ℂ) • fderiv ℂ f 0‖ := by rw [norm_smul, norm_real, Real.norm_of_nonneg ht0.le]
    _ = ‖(unitBallMobiusDerivZero at0).comp (fderiv ℂ gt 0)‖ := by rw [← hft_smul, hft_fderiv]
    _ ≤ ‖unitBallMobiusDerivZero at0‖ * ‖fderiv ℂ gt 0‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖unitBallMobiusDerivZero at0‖ * 1 :=
        mul_le_mul_of_nonneg_left hgt_norm (norm_nonneg _)
    _ = ‖unitBallMobiusDerivZero ((t : ℂ) • f 0)‖ := by rw [mul_one]

/-- Rank-one Schwarz–Pick lemma on the unit ball of an arbitrary complex normed space `X`:
if `f : X → Y` is holomorphic on `Metric.ball 0 1` with `‖f z‖ ≤ 1` and `Module.rank ℂ Y = 1`,
then `‖fderiv ℂ f 0‖ ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem norm_fderiv_zero_le_one_sub_norm_sq {f : X → Y}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : X) 1, ‖f z‖ ≤ 1)
    (hY : Module.rank ℂ Y = 1) :
    ‖fderiv ℂ f 0‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      t * ‖fderiv ℂ f 0‖ ≤ 1 - (t * ‖f 0‖) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    obtain ⟨hat0, hstep⟩ :=
      mul_norm_fderiv_zero_le_norm_unitBallMobiusDerivZero hf hbound ht0 ht1
    rw [norm_unitBallMobiusDerivZero_of_rank_eq_one hat0 hY, norm_smul, norm_real,
      Real.norm_of_nonneg ht0.le] at hstep
    exact hstep
  have hlimL : Tendsto (fun t : ℝ ↦ t * ‖fderiv ℂ f 0‖) (𝓝[<] 1) (𝓝 (1 * ‖fderiv ℂ f 0‖)) :=
    (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
  have hlimR : Tendsto (fun t : ℝ ↦ 1 - (t * ‖f 0‖) ^ 2) (𝓝[<] 1) (𝓝 (1 - (1 * ‖f 0‖) ^ 2)) :=
    (continuous_const.sub
      ((continuous_id.mul continuous_const).pow 2)).continuousAt.continuousWithinAt
  simpa using le_of_tendsto_of_tendsto hlimL hlimR hev

/-- Infinite-dimensional Hilbert-valued Schwarz–Pick lemma on the unit ball of an arbitrary
complex normed space `X`: if `f : X → Y` is holomorphic on `Metric.ball 0 1` with `‖f z‖ ≤ 1`
into any complex inner product space `Y`, then `‖fderiv ℂ f 0‖ ≤ √(1 - ‖f 0‖ ^ 2)`. -/
theorem norm_fderiv_zero_le_sqrt_one_sub_norm_sq {f : X → Y}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : X) 1, ‖f z‖ ≤ 1) :
    ‖fderiv ℂ f 0‖ ≤ Real.sqrt (1 - ‖f 0‖ ^ 2) := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      t * ‖fderiv ℂ f 0‖ ≤ Real.sqrt (1 - (t * ‖f 0‖) ^ 2) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    obtain ⟨hat0, hstep⟩ :=
      mul_norm_fderiv_zero_le_norm_unitBallMobiusDerivZero hf hbound ht0 ht1
    have hle := hstep.trans (norm_unitBallMobiusDerivZero_le_sqrt hat0)
    rw [norm_smul, norm_real, Real.norm_of_nonneg ht0.le] at hle
    exact hle
  have hlimL : Tendsto (fun t : ℝ ↦ t * ‖fderiv ℂ f 0‖) (𝓝[<] 1) (𝓝 (1 * ‖fderiv ℂ f 0‖)) :=
    (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
  have hlimR : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - (t * ‖f 0‖) ^ 2)) (𝓝[<] 1)
      (𝓝 (Real.sqrt (1 - (1 * ‖f 0‖) ^ 2))) :=
    (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_id.mul continuous_const).pow 2))).continuousAt.continuousWithinAt
  simpa using le_of_tendsto_of_tendsto hlimL hlimR hev

/-- Complex-valued specialization of the unit-ball Schwarz–Pick lemma on an arbitrary complex
normed space `X`. -/
theorem norm_fderiv_zero_le_one_sub_norm_sq_complex {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : X) 1, ‖f z‖ ≤ 1) :
    ‖fderiv ℂ f 0‖ ≤ 1 - ‖f 0‖ ^ 2 :=
  norm_fderiv_zero_le_one_sub_norm_sq hf hbound (Module.rank_self ℂ)

/-- Helper bundling the rescaled map `g z = M⁻¹ • f (x + r • z)` on `Metric.ball 0 1` when
`0 < r` and `0 < M`. -/
private lemma rescale_ball_props {f : X → Y} {x : X} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hf : DifferentiableOn ℂ f (Metric.ball x r))
    (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) :
    let g : X → Y := fun z ↦ ((M⁻¹ : ℝ) : ℂ) • f (x + (r : ℂ) • z)
    DifferentiableOn ℂ g (Metric.ball (0 : X) 1) ∧
      (∀ z ∈ Metric.ball (0 : X) 1, ‖g z‖ ≤ 1) ∧
      ‖fderiv ℂ g 0‖ = (r / M) * ‖fderiv ℂ f x‖ ∧
      ‖g 0‖ = ‖f x‖ / M := by
  intro g
  let φ : X → X := fun z ↦ x + (r : ℂ) • z
  have hmaps_φ : MapsTo φ (Metric.ball (0 : X) 1) (Metric.ball x r) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_iff_norm]
    calc ‖φ z - x‖ = ‖(r : ℂ) • z‖ := by simp [φ]
      _ = r * ‖z‖ := by rw [norm_smul, norm_real, Real.norm_of_nonneg hr.le]
      _ < r * 1 := mul_lt_mul_of_pos_left hz hr
      _ = r := mul_one r
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : X) 1) :=
    (differentiable_const x).add (differentiable_id.const_smul (r : ℂ)) |>.differentiableOn
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : X) 1) :=
    (hf.comp hφ_diff hmaps_φ).const_smul ((M⁻¹ : ℝ) : ℂ)
  have hg_bound : ∀ z ∈ Metric.ball (0 : X) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    calc ‖g z‖ = M⁻¹ * ‖f (φ z)‖ := by
          rw [show g z = ((M⁻¹ : ℝ) : ℂ) • f (φ z) from rfl, norm_smul, norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hbound (φ z) (hmaps_φ hz)) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hf_diff_at : DifferentiableAt ℂ f x := hf.differentiableAt (ball_mem_nhds x hr)
  have hφ_deriv : HasFDerivAt φ ((r : ℂ) • ContinuousLinearMap.id ℂ X) 0 :=
    ((hasFDerivAt_id (𝕜 := ℂ) (0 : X)).const_smul (r : ℂ)).const_add x
  have hcomp_deriv : HasFDerivAt (f ∘ φ) ((r : ℂ) • fderiv ℂ f x) 0 := by
    have h0 : φ 0 = x := by simp [φ]
    have h1 := (h0 ▸ hf_diff_at.hasFDerivAt).comp (0 : X) hφ_deriv
    rw [h0] at h1
    convert h1 using 1
    ext v
    simp
  have hg_deriv : HasFDerivAt g (((r / M : ℝ) : ℂ) • fderiv ℂ f x) 0 := by
    have h1 : HasFDerivAt g (((M⁻¹ : ℝ) : ℂ) • ((r : ℂ) • fderiv ℂ f x)) 0 :=
      hcomp_deriv.const_smul ((M⁻¹ : ℝ) : ℂ)
    rw [smul_smul, show ((M⁻¹ : ℝ) : ℂ) * (r : ℂ) = ((r / M : ℝ) : ℂ) by push_cast; ring] at h1
    exact h1
  refine ⟨hg_diff, hg_bound, ?_, ?_⟩
  · rw [hg_deriv.fderiv, norm_smul, norm_real, Real.norm_of_nonneg (div_nonneg hr.le hM.le)]
  · rw [show g 0 = ((M⁻¹ : ℝ) : ℂ) • f x by simp [g], norm_smul, norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le), div_eq_inv_mul]

/-- If `‖f z‖ ≤ 0` on `Metric.ball x r` with `0 < r`, then `fderiv ℂ f x = 0` and `‖f x‖ = 0`. -/
private lemma fderiv_eq_zero_of_norm_le_zero {f : X → Y} {x : X} {r : ℝ}
    (hr : 0 < r) (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ 0) :
    fderiv ℂ f x = 0 ∧ ‖f x‖ = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : Y) := by
    filter_upwards [ball_mem_nhds x hr] with z hz
    exact norm_le_zero_iff.mp (hbound z hz)
  refine ⟨?_, le_antisymm (hbound x (mem_ball_self hr)) (norm_nonneg _)⟩
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Scaled-ball rank-one Schwarz–Pick inequality: if `f : X → Y` is holomorphic on
`Metric.ball x r` (`0 < r`) with `‖f z‖ ≤ M` (`0 < M`) and `Module.rank ℂ Y = 1`, then
`‖fderiv ℂ f x‖ ≤ (M ^ 2 - ‖f x‖ ^ 2) / (M * r)`. -/
theorem norm_fderiv_le_of_mapsTo_closedBall_rank_one {f : X → Y} {x : X} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hf : DifferentiableOn ℂ f (Metric.ball x r))
    (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) (hY : Module.rank ℂ Y = 1) :
    ‖fderiv ℂ f x‖ ≤ (M ^ 2 - ‖f x‖ ^ 2) / (M * r) := by
  obtain ⟨hg_diff, hg_bound, hg_fderiv, hg0⟩ := rescale_ball_props hr hM hf hbound
  have hsp := norm_fderiv_zero_le_one_sub_norm_sq hg_diff hg_bound hY
  rw [hg_fderiv, hg0] at hsp
  have hmul : (M / r) * ((r / M) * ‖fderiv ℂ f x‖) ≤ (M / r) * (1 - (‖f x‖ / M) ^ 2) :=
    mul_le_mul_of_nonneg_left hsp (div_nonneg hM.le hr.le)
  have hlhs : (M / r) * ((r / M) * ‖fderiv ℂ f x‖) = ‖fderiv ℂ f x‖ := by
    field_simp [hr.ne', hM.ne']
  have hrhs : (M / r) * (1 - (‖f x‖ / M) ^ 2) = (M ^ 2 - ‖f x‖ ^ 2) / (M * r) := by
    field_simp [hr.ne', hM.ne']
  rwa [hlhs, hrhs] at hmul

/-- Linearized scaled-ball rank-one Schwarz–Pick inequality (valid for all `0 ≤ M`, including
`M = 0`): if `f : X → Y` is holomorphic on `Metric.ball x r` (`0 < r`) with `‖f z‖ ≤ M` and
`Module.rank ℂ Y = 1`, then `‖fderiv ℂ f x‖ ≤ 2 * (M - ‖f x‖) / r`. -/
theorem norm_fderiv_le_two_mul_sub_div_of_mapsTo_closedBall_rank_one {f : X → Y} {x : X} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball x r))
    (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) (hY : Module.rank ℂ Y = 1) :
    ‖fderiv ℂ f x‖ ≤ 2 * (M - ‖f x‖) / r := by
  have hfxM : ‖f x‖ ≤ M := hbound x (mem_ball_self hr)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans hfxM
  rcases hM_nn.eq_or_lt with rfl | hM
  · obtain ⟨hfd, hfx0⟩ := fderiv_eq_zero_of_norm_le_zero hr hbound
    simp [hfd, hfx0]
  · refine (norm_fderiv_le_of_mapsTo_closedBall_rank_one hr hM hf hbound hY).trans ?_
    calc (M ^ 2 - ‖f x‖ ^ 2) / (M * r)
        = (M + ‖f x‖) * (M - ‖f x‖) / (M * r) := by ring
      _ ≤ (2 * M) * (M - ‖f x‖) / (M * r) := by
          gcongr
          linarith
      _ = 2 * (M - ‖f x‖) / r := by field_simp [hM.ne', hr.ne']

/-- Scaled-ball complex-valued Schwarz–Pick inequality on `Metric.ball x r` (`0 < r`, `0 < M`). -/
theorem norm_fderiv_le_of_mapsTo_closedBall_complex {f : X → ℂ} {x : X} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hf : DifferentiableOn ℂ f (Metric.ball x r))
    (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ (M ^ 2 - ‖f x‖ ^ 2) / (M * r) :=
  norm_fderiv_le_of_mapsTo_closedBall_rank_one hr hM hf hbound (Module.rank_self ℂ)

/-- Linearized scaled-ball complex-valued Schwarz–Pick inequality on `Metric.ball x r`
(`0 < r`, valid for all `0 ≤ M`). -/
theorem norm_fderiv_le_two_mul_sub_div_of_mapsTo_closedBall_complex {f : X → ℂ} {x : X} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball x r))
    (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * (M - ‖f x‖) / r :=
  norm_fderiv_le_two_mul_sub_div_of_mapsTo_closedBall_rank_one hr hf hbound (Module.rank_self ℂ)

/-- Scaled-ball Hilbert-valued Schwarz–Pick inequality (valid for arbitrary complex inner product
spaces `Y` and all `0 ≤ M`, including `M = 0`): if `f : X → Y` is holomorphic on `Metric.ball x r`
(`0 < r`) with `‖f z‖ ≤ M`, then `‖fderiv ℂ f x‖ ≤ √(M ^ 2 - ‖f x‖ ^ 2) / r`. -/
theorem norm_fderiv_le_of_mapsTo_closedBall_hilbert {f : X → Y} {x : X} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball x r))
    (hbound : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ Real.sqrt (M ^ 2 - ‖f x‖ ^ 2) / r := by
  have hfxM : ‖f x‖ ≤ M := hbound x (mem_ball_self hr)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans hfxM
  rcases hM_nn.eq_or_lt with rfl | hM
  · obtain ⟨hfd, hfx0⟩ := fderiv_eq_zero_of_norm_le_zero hr hbound
    simp [hfd, hfx0]
  · obtain ⟨hg_diff, hg_bound, hg_fderiv, hg0⟩ := rescale_ball_props hr hM hf hbound
    have hsp := norm_fderiv_zero_le_sqrt_one_sub_norm_sq hg_diff hg_bound
    rw [hg_fderiv, hg0] at hsp
    have hsq_nonneg : 0 ≤ M ^ 2 - ‖f x‖ ^ 2 := by nlinarith [norm_nonneg (f x)]
    have hsqrt_eq : Real.sqrt (1 - (‖f x‖ / M) ^ 2) = Real.sqrt (M ^ 2 - ‖f x‖ ^ 2) / M := by
      rw [show 1 - (‖f x‖ / M) ^ 2 = (M ^ 2 - ‖f x‖ ^ 2) / M ^ 2 by field_simp [hM.ne'],
        Real.sqrt_div hsq_nonneg, Real.sqrt_sq hM.le]
    rw [hsqrt_eq] at hsp
    have hmul : (M / r) * ((r / M) * ‖fderiv ℂ f x‖) ≤
        (M / r) * (Real.sqrt (M ^ 2 - ‖f x‖ ^ 2) / M) :=
      mul_le_mul_of_nonneg_left hsp (div_nonneg hM.le hr.le)
    have hlhs : (M / r) * ((r / M) * ‖fderiv ℂ f x‖) = ‖fderiv ℂ f x‖ := by
      field_simp [hr.ne', hM.ne']
    have hrhs : (M / r) * (Real.sqrt (M ^ 2 - ‖f x‖ ^ 2) / M) =
        Real.sqrt (M ^ 2 - ‖f x‖ ^ 2) / r := by
      field_simp [hr.ne', hM.ne']
    rwa [hlhs, hrhs] at hmul

end SchwarzPick

/-! ### Part 3: Concrete Sharpness Witnesses in Dimensions `1` and `2` -/

section Sharpness

/-- For `a ∈ Metric.ball (0 : ℂ) 1`, the complex Möbius automorphism `unitBallMobius a` satisfies
`‖fderiv ℂ (unitBallMobius a) 0‖ = 1 - ‖a‖ ^ 2`. -/
theorem norm_fderiv_unitBallMobius_zero_complex {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ‖fderiv ℂ (unitBallMobius a) 0‖ = 1 - ‖a‖ ^ 2 := by
  rw [fderiv_unitBallMobius_zero,
    norm_unitBallMobiusDerivZero_of_rank_eq_one ha (Module.rank_self ℂ)]

/-- Sharpness witness in dimension `1`: for every `a ∈ Metric.ball (0 : ℂ) 1`, `unitBallMobius a`
is holomorphic on `Metric.ball 0 1`, bounded in norm by `1`, and attains equality in
`norm_fderiv_zero_le_one_sub_norm_sq_complex`. -/
theorem schwarz_pick_sharp_complex {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (unitBallMobius a) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖unitBallMobius a z‖ ≤ 1) ∧
      ‖fderiv ℂ (unitBallMobius a) 0‖ = 1 - ‖unitBallMobius a 0‖ ^ 2 := by
  refine ⟨differentiableOn_unitBallMobius ha, fun z hz ↦ ?_, ?_⟩
  · exact (mem_ball_zero_iff.mp (mapsTo_unitBallMobius ha hz)).le
  · rw [unitBallMobius_zero_right, norm_fderiv_unitBallMobius_zero_complex ha]

/-- Sharpness witness in dimension `2` (`EuclideanSpace ℂ (Fin 2)`): the affine holomorphic map
`f z = !₂[1 / 2, √(3 / 4) * z]` maps `Metric.ball (0 : ℂ) 1` into the closed unit ball, attains
equality `‖fderiv ℂ f 0‖ = √(1 - ‖f 0‖ ^ 2)` in `norm_fderiv_zero_le_sqrt_one_sub_norm_sq`, and
strictly exceeds the rank-one bound `1 - ‖f 0‖ ^ 2`. -/
theorem hilbert_schwarz_pick_sharp_fin_two :
    let f : ℂ → EuclideanSpace ℂ (Fin 2) :=
      fun z ↦ !₂[(1 / 2 : ℂ), (Real.sqrt (3 / 4) : ℂ) * z]
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      ‖fderiv ℂ f 0‖ = Real.sqrt (1 - ‖f 0‖ ^ 2) ∧
      1 - ‖f 0‖ ^ 2 < ‖fderiv ℂ f 0‖ := by
  intro f
  let v₀ : EuclideanSpace ℂ (Fin 2) := !₂[(1 / 2 : ℂ), 0]
  let v₁ : EuclideanSpace ℂ (Fin 2) := !₂[(0 : ℂ), (Real.sqrt (3 / 4) : ℂ)]
  have hf_eq : f = fun z : ℂ ↦ v₀ + z • v₁ := by
    ext z i
    fin_cases i <;> simp [f, v₀, v₁, mul_comm]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
    rw [hf_eq]
    exact ((differentiable_const v₀).add (differentiable_id.smul_const v₁)).differentiableOn
  have hnorm_sq (z : ℂ) : ‖f z‖ ^ 2 = 1 / 4 + (3 / 4) * ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_div, norm_one, norm_ofNat, norm_mul,
      norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    ring
  have hf_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hsq : ‖f z‖ ^ 2 ≤ 1 := by
      rw [hnorm_sq z]
      nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (f z)]
  have hf0_sq : ‖f 0‖ ^ 2 = 1 / 4 := by
    simpa using hnorm_sq 0
  have hv₁_norm : ‖v₁‖ = Real.sqrt (3 / 4) := by
    have hv₁_sq : ‖v₁‖ ^ 2 = 3 / 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, v₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, norm_zero, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      ring
    nlinarith [norm_nonneg v₁, Real.sqrt_nonneg (3 / 4 : ℝ),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hf_deriv : HasFDerivAt f ((ContinuousLinearMap.id ℂ ℂ).smulRight v₁) 0 := by
    rw [hf_eq]
    exact ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const v₁).const_add v₀
  have hnorm_deriv : ‖fderiv ℂ f 0‖ = Real.sqrt (3 / 4) := by
    rw [hf_deriv.fderiv, ContinuousLinearMap.norm_smulRight_apply,
      ContinuousLinearMap.norm_id, one_mul, hv₁_norm]
  refine ⟨hf_diff, hf_bound, ?_, ?_⟩
  · rw [hnorm_deriv, hf0_sq]; norm_num
  · rw [hnorm_deriv, hf0_sq]
    have hlt : (3 / 4 : ℝ) < Real.sqrt (3 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

end Sharpness

end PaperLib.Complex

end
