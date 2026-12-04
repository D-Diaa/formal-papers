/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Mathlib.Basic.Real.Sign

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cauchy

/-!
# Bivariate Normal Sign Correlation and Sheppard's Arcsine Law

This module (in namespace `PaperLib.ProbabilityTheory`) develops the `{-1, 1}`-valued binary sign
function `PaperLib.ProbabilityTheory.binarySign` and proves Sheppard's arcsine law (also known in
signal processing as the Van Vleck–Middleton or Bussgang arcsine law) for standard bivariate normal
pairs and general centered multivariate Gaussian vectors, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

$$\mathbb{E}[\mathrm{sgn}_{\pm}(U)\,\mathrm{sgn}_{\pm}(V)] = \frac{2}{\pi}\arcsin(\rho),
  \qquad |\rho| \le 1.$$

## Main definitions

* `PaperLib.ProbabilityTheory.binarySign`: `{-1, 1}`-valued sign indicator (`1` for `0 ≤ x`,
  `-1` for `x < 0`).

## Main results

* `PaperLib.ProbabilityTheory.binarySign_eq_one_iff`,
  `PaperLib.ProbabilityTheory.binarySign_eq_neg_one_iff`,
  `PaperLib.ProbabilityTheory.binarySign_eq_sign_of_ne_zero`,
  `PaperLib.ProbabilityTheory.monotone_binarySign`,
  `PaperLib.ProbabilityTheory.measurable_binarySign`: semantic, algebraic, order, scaling, and
  measurability API for `binarySign`.
* `PaperLib.ProbabilityTheory.integral_binarySign_mul_bivariateStdNormal`,
  `PaperLib.ProbabilityTheory.integral_binarySign_mul_bivariateStdNormal_one`,
  `PaperLib.ProbabilityTheory.integral_binarySign_mul_bivariateStdNormal_neg_one`,
  `PaperLib.ProbabilityTheory.integral_binarySign_mul_bivariateStdNormal_zero`: Sheppard's arcsine
  law for `binarySign` under `bivariateStdNormal ρ` (`|ρ| ≤ 1`) and boundary evaluations at
  `ρ = ±1` and `ρ = 0`.
* `PaperLib.ProbabilityTheory.integral_binarySign_mul_of_hasLaw_multivariateGaussian`: sign
  correlation for any two coordinates with positive variance of a centered multivariate Gaussian
  vector.

## References

* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Third Edition,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 3 & Ch. 5,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* W. F. Sheppard, *On the application of the theory of error to cases of normal distribution and
  normal correlation*, Philosophical Transactions of the Royal Society of London, Series A
  **192** (1899), 101--167.
* J. H. Van Vleck and D. Middleton, *The spectrum of clipped noise*, Proceedings of the IEEE
  **54** (1966), no. 1, 2--19.
* [R. Vershynin, *High-dimensional probability: An introduction with applications in data
  science*][vershynin2018high] (2018), Cambridge Series in Statistical and Probabilistic Mathematics
  **47**, Cambridge University Press, Ch. 3, ISBN 9781108415194.

## Tags

bivariate normal, Gaussian distribution, binary sign, Sheppard's arcsine law,
Van Vleck–Middleton law, Bussgang theorem
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Binary Sign Function -/

section BinarySign

/-- The `{-1, 1}`-valued binary sign function, returning `1` for `0 ≤ x` and `-1` for `x < 0`. -/
def binarySign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.binarySign`. -/
theorem binarySign_def (x : ℝ) : binarySign x = if 0 ≤ x then 1 else -1 := by
  unfold binarySign
  rfl

/-- `binarySign x` equals `1` whenever `0 ≤ x`. -/
@[simp, grind =]
theorem binarySign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : binarySign x = 1 := by
  rw [binarySign_def, ite_eq_left_iff]
  exact fun h ↦ False.elim (h hx)

/-- `binarySign x` equals `-1` whenever `x < 0`. -/
@[simp, grind =]
theorem binarySign_of_neg {x : ℝ} (hx : x < 0) : binarySign x = -1 := by
  rw [binarySign_def, ite_eq_right_iff]
  exact fun h ↦ False.elim (hx.not_ge h)

/-- `binarySign 0 = 1`. -/
theorem binarySign_zero : binarySign 0 = 1 :=
  binarySign_of_nonneg le_rfl

/-- `binarySign x = 1` if and only if `0 ≤ x`. -/
@[simp]
theorem binarySign_eq_one_iff {x : ℝ} : binarySign x = 1 ↔ 0 ≤ x := by
  refine ⟨fun h ↦ by_contradiction fun hnot ↦ ?_, binarySign_of_nonneg⟩
  rw [binarySign_of_neg (not_le.mp hnot)] at h
  norm_num at h

/-- `binarySign x = -1` if and only if `x < 0`. -/
@[simp]
theorem binarySign_eq_neg_one_iff {x : ℝ} : binarySign x = -1 ↔ x < 0 := by
  refine ⟨fun h ↦ by_contradiction fun hnot ↦ ?_, binarySign_of_neg⟩
  rw [binarySign_of_nonneg (not_lt.mp hnot)] at h
  norm_num at h

/-- `binarySign x` takes values exclusively in `{1, -1}`. -/
theorem binarySign_eq_one_or_neg_one (x : ℝ) : binarySign x = 1 ∨ binarySign x = -1 := by
  by_cases hx : 0 ≤ x
  · exact Or.inl (binarySign_of_nonneg hx)
  · exact Or.inr (binarySign_of_neg (not_le.mp hx))

/-- `binarySign x` is never zero. -/
@[simp]
theorem binarySign_ne_zero (x : ℝ) : binarySign x ≠ 0 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- `binarySign x` is bounded below by `-1`. -/
theorem neg_one_le_binarySign (x : ℝ) : -1 ≤ binarySign x := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- `binarySign x` is bounded above by `1`. -/
theorem binarySign_le_one (x : ℝ) : binarySign x ≤ 1 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- The square of `binarySign x` is `1`. -/
@[simp]
theorem binarySign_sq (x : ℝ) : binarySign x ^ 2 = 1 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- Multiplying `binarySign x` by itself yields `1`. -/
@[simp]
theorem binarySign_mul_self (x : ℝ) : binarySign x * binarySign x = 1 := by
  rw [← sq, binarySign_sq]

/-- The absolute value of `binarySign x` is `1`. -/
@[simp]
theorem abs_binarySign (x : ℝ) : |binarySign x| = 1 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- The norm of `binarySign x` is `1`. -/
theorem norm_binarySign (x : ℝ) : ‖binarySign x‖ = 1 := by
  rw [Real.norm_eq_abs, abs_binarySign]

/-- `binarySign` is monotone on `ℝ`. -/
theorem monotone_binarySign : Monotone binarySign := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · rw [binarySign_of_nonneg hx, binarySign_of_nonneg (hx.trans hxy)]
  · rw [binarySign_of_neg (not_le.mp hx)]
    exact neg_one_le_binarySign y

/-- Order-preservation inequality for `binarySign`. -/
@[gcongr]
theorem binarySign_le_binarySign {x y : ℝ} (h : x ≤ y) : binarySign x ≤ binarySign y :=
  monotone_binarySign h

/-- Scaling on the left by a positive scalar preserves `binarySign`. -/
theorem binarySign_mul_of_pos_left {c : ℝ} (hc : 0 < c) (x : ℝ) :
    binarySign (c * x) = binarySign x := by
  by_cases hx : 0 ≤ x
  · rw [binarySign_of_nonneg hx, binarySign_of_nonneg (mul_nonneg hc.le hx)]
  · have hx' : x < 0 := not_le.mp hx
    rw [binarySign_of_neg hx', binarySign_of_neg (mul_neg_of_pos_of_neg hc hx')]

/-- Scaling on the right by a positive scalar preserves `binarySign`. -/
theorem binarySign_mul_of_pos_right (x : ℝ) {c : ℝ} (hc : 0 < c) :
    binarySign (x * c) = binarySign x := by
  rw [mul_comm, binarySign_mul_of_pos_left hc]

/-- Dividing by a positive scalar preserves `binarySign`. -/
theorem binarySign_div_of_pos (x : ℝ) {c : ℝ} (hc : 0 < c) :
    binarySign (x / c) = binarySign x := by
  rw [div_eq_mul_inv, binarySign_mul_of_pos_right x (inv_pos.mpr hc)]

/-- For nonzero `x`, `binarySign (-x) = -binarySign x`. -/
theorem binarySign_neg_of_ne_zero {x : ℝ} (hx : x ≠ 0) : binarySign (-x) = -binarySign x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [binarySign_of_neg hlt, binarySign_of_nonneg (neg_pos.mpr hlt).le, neg_neg]
  · rw [binarySign_of_nonneg hgt.le, binarySign_of_neg (neg_lt_zero.mpr hgt)]

/-- For nonzero `x`, `binarySign x` agrees with `Real.sign x`. -/
theorem binarySign_eq_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : binarySign x = Real.sign x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [binarySign_of_neg hlt, Real.sign_of_neg hlt]
  · rw [binarySign_of_nonneg hgt.le, Real.sign_of_pos hgt]

/-- On nonzero real numbers, `binarySign` is multiplicative. -/
theorem binarySign_mul_of_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    binarySign (x * y) = binarySign x * binarySign y := by
  rcases lt_or_gt_of_ne hx with hx_lt | hx_gt <;>
    rcases lt_or_gt_of_ne hy with hy_lt | hy_gt
  · rw [binarySign_of_neg hx_lt, binarySign_of_neg hy_lt,
      binarySign_of_nonneg (mul_pos_of_neg_of_neg hx_lt hy_lt).le]
    norm_num
  · rw [binarySign_of_neg hx_lt, binarySign_of_nonneg hy_gt.le,
      binarySign_of_neg (mul_neg_of_neg_of_pos hx_lt hy_gt)]
    norm_num
  · rw [binarySign_of_nonneg hx_gt.le, binarySign_of_neg hy_lt,
      binarySign_of_neg (mul_neg_of_pos_of_neg hx_gt hy_lt)]
    norm_num
  · rw [binarySign_of_nonneg hx_gt.le, binarySign_of_nonneg hy_gt.le,
      binarySign_of_nonneg (mul_pos hx_gt hy_gt).le, mul_one]

/-- `binarySign` is measurable. -/
@[fun_prop]
theorem measurable_binarySign : Measurable binarySign := by
  unfold binarySign
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

end BinarySign

/-! ### 2. Sheppard's Arcsine Law for Standard Bivariate Normal Laws -/

section SheppardArcsine

private lemma measurable_binarySign_prod :
    Measurable fun p : ℝ × ℝ ↦ binarySign p.1 * binarySign p.2 :=
  (measurable_binarySign.comp measurable_fst).mul (measurable_binarySign.comp measurable_snd)

private lemma norm_binarySign_prod_le_one (p : ℝ × ℝ) :
    ‖binarySign p.1 * binarySign p.2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_binarySign, abs_binarySign, mul_one]

private lemma integrable_binarySign_prod (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ ↦ binarySign p.1 * binarySign p.2) μ :=
  Integrable.of_bound measurable_binarySign_prod.aestronglyMeasurable 1
    (ae_of_all _ norm_binarySign_prod_le_one)

private lemma bivariateStdNormal_eq_map_rotation {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdNormal ρ =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          let ϕ : ℝ := π / 4 + Real.arcsin ρ / 2
          (Real.cos ϕ * p.1 + Real.sin ϕ * p.2,
           -Real.cos ϕ * p.1 + Real.sin ϕ * p.2)) := by
  -- Step 1: Express `sin ϕ^2 - cos ϕ^2 = ρ` using `ϕ = π / 4 + arcsin ρ / 2`.
  let θ : ℝ := Real.arcsin ρ
  let ϕ : ℝ := π / 4 + θ / 2
  let c : ℝ := Real.cos ϕ
  let s : ℝ := Real.sin ϕ
  have hθ_sin : Real.sin θ = ρ := Real.sin_arcsin (abs_lt.mp hρ).1.le (abs_lt.mp hρ).2.le
  have hcos_2ϕ : Real.cos (2 * ϕ) = -ρ := by
    have h2ϕ : 2 * ϕ = θ + π / 2 := by
      dsimp [ϕ]
      ring
    rw [h2ϕ, Real.cos_add_pi_div_two, hθ_sin]
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ϕ
  have hcs_diff : s ^ 2 - c ^ 2 = ρ := by
    have hcos_double : Real.cos (2 * ϕ) = c ^ 2 - s ^ 2 := Real.cos_two_mul' ϕ
    linarith [hcos_2ϕ, hcos_double]
  -- Step 2: Check `L * Lᵀ = corrMatrix ρ` and push forward `N(0, I₂)` by `L`.
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![c, s; -c, s]
  have hL_cov : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = corrMatrix ρ := by
    rw [corrMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [L, mul_one, Matrix.mul_apply, Matrix.transpose_of, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination hcs_sq
    · linear_combination hcs_diff
    · linear_combination hcs_diff
    · linear_combination hcs_sq
  have h_aff :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
          (fun x ↦ L.toEuclideanLin x + 0) =
        multivariateGaussian 0 (corrMatrix ρ) := by
    rw [map_affine_multivariateGaussian _ Matrix.PosSemidef.one L 0, hL_cov, map_zero, add_zero]
  -- Step 3: Identify `N(0, I₂)` with the product of two independent standard normals.
  have h_one :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    rw [multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
    have hpi : Measure.pi (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e.symm := by
      have hmeas : Measurable (e : (Fin 2 → ℝ) → ℝ × ℝ) := e.measurable
      have hmap : (Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)).map e =
          (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        symm
        apply Measure.prod_eq
        intro A B hA hB
        rw [Measure.map_apply hmeas (hA.prod hB)]
        have hpre : (e ⁻¹' (A ×ˢ B) : Set (Fin 2 → ℝ)) =
            Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then A else B) := by
          ext f
          simp [e, Fin.forall_fin_two]
        rw [hpre, Measure.pi_pi]
        simp [Fin.prod_univ_two]
      rw [← hmap, Measure.map_map e.symm.measurable hmeas]
      simp
    rw [hpi, Measure.map_map (by fun_prop) e.symm.measurable]
    refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
    ext p i
    fin_cases i <;> rfl
  rw [bivariateStdNormal_def, ← h_aff, h_one,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
  ext p
  · simp [L, ϕ, θ, c, s, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp [L, ϕ, θ, c, s, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma prod_gaussianReal_null_snd :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | p.2 = 0} = 0 := by
  have h := gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := (0 : ℝ)))
  have hsnd : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.snd = gaussianReal 0 1 := by
    simp
  rw [← hsnd, Measure.map_apply measurable_snd (measurableSet_singleton 0)] at h
  exact h

private lemma ae_binarySign_mul_rotation {ϕ : ℝ} (hϕ_pos : 0 < ϕ) (hϕ_lt : ϕ < π / 2) :
    ∀ᵐ p : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)),
      binarySign (Real.cos ϕ * p.1 + Real.sin ϕ * p.2) *
          binarySign (-Real.cos ϕ * p.1 + Real.sin ϕ * p.2) =
        {p : ℝ × ℝ | p.2 ≠ 0 ∧ |p.1 / p.2| ≤ Real.tan ϕ}.indicator (fun _ ↦ (2 : ℝ)) p - 1 := by
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let t : ℝ := Real.tan ϕ
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≠ 0 ∧ |p.1 / p.2| ≤ t}
  have hc_pos : 0 < Real.cos ϕ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hϕ_lt⟩
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hϕ_pos hϕ_lt
  have hnull_eq : γ₂ {p : ℝ × ℝ | |p.1 / p.2| = t} = 0 := by
    have hdiv : γ₂.map (fun p : ℝ × ℝ ↦ p.1 / p.2) = cauchyMeasure 0 1 :=
      map_div_prod_gaussianReal
    have hmeas_div : Measurable fun p : ℝ × ℝ ↦ p.1 / p.2 := measurable_fst.div measurable_snd
    have hmeas_set : MeasurableSet {x : ℝ | |x| = t} :=
      (measurableSet_singleton t).preimage measurable_norm
    have hcauchy_null : cauchyMeasure 0 1 {x : ℝ | |x| = t} = 0 := by
      rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, withDensity_apply _ hmeas_set]
      have hset : {x : ℝ | |x| = t} ⊆ ({t} ∪ {-t} : Set ℝ) := by
        intro x hx
        rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;> simp
      have hvol : volume {x : ℝ | |x| = t} = 0 :=
        measure_mono_null hset (measure_union_null Real.volume_singleton Real.volume_singleton)
      exact setLIntegral_measure_zero (s := {x : ℝ | |x| = t}) _ hvol
    rw [← hdiv, Measure.map_apply hmeas_div hmeas_set] at hcauchy_null
    exact hcauchy_null
  have hnot : {p : ℝ × ℝ | p.2 = 0}ᶜ ∩ {p : ℝ × ℝ | |p.1 / p.2| = t}ᶜ ∈ ae γ₂ :=
    inter_mem (compl_mem_ae_iff.mpr prod_gaussianReal_null_snd) (compl_mem_ae_iff.mpr hnull_eq)
  filter_upwards [hnot] with p ⟨hy0, hneq⟩
  change p.2 ≠ 0 at hy0
  change |p.1 / p.2| ≠ t at hneq
  have hprod_eq : (Real.cos ϕ * p.1 + Real.sin ϕ * p.2) *
      (-Real.cos ϕ * p.1 + Real.sin ϕ * p.2) =
      (Real.cos ϕ * p.2) ^ 2 * (t ^ 2 - (p.1 / p.2) ^ 2) := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc_pos.ne', hy0]
    ring
  have hfac_pos : 0 < (Real.cos ϕ * p.2) ^ 2 :=
    sq_pos_iff.mpr (mul_ne_zero hc_pos.ne' hy0)
  by_cases hpS : p ∈ S
  · have hlt : |p.1 / p.2| < t := lt_of_le_of_ne hpS.2 hneq
    have hsq_lt : (p.1 / p.2) ^ 2 < t ^ 2 := by
      have habs : |p.1 / p.2| < |t| := by rwa [abs_of_pos ht_pos]
      exact sq_lt_sq.mpr habs
    have hprod_pos : 0 < (Real.cos ϕ * p.1 + Real.sin ϕ * p.2) *
        (-Real.cos ϕ * p.1 + Real.sin ϕ * p.2) := by
      rw [hprod_eq]
      exact mul_pos hfac_pos (sub_pos.mpr hsq_lt)
    have h1_ne : Real.cos ϕ * p.1 + Real.sin ϕ * p.2 ≠ 0 := left_ne_zero_of_mul hprod_pos.ne'
    have h2_ne : -Real.cos ϕ * p.1 + Real.sin ϕ * p.2 ≠ 0 := right_ne_zero_of_mul hprod_pos.ne'
    rw [← binarySign_mul_of_ne_zero h1_ne h2_ne, binarySign_of_nonneg hprod_pos.le,
      indicator_of_mem hpS]
    norm_num
  · have hgt : t < |p.1 / p.2| := by
      have hnot_le : ¬ |p.1 / p.2| ≤ t := fun hle ↦ hpS ⟨hy0, hle⟩
      exact lt_of_not_ge hnot_le
    have hsq_lt : t ^ 2 < (p.1 / p.2) ^ 2 := by
      have habs : |t| < |p.1 / p.2| := by rwa [abs_of_pos ht_pos]
      exact sq_lt_sq.mpr habs
    have hprod_neg : (Real.cos ϕ * p.1 + Real.sin ϕ * p.2) *
        (-Real.cos ϕ * p.1 + Real.sin ϕ * p.2) < 0 := by
      rw [hprod_eq]
      exact mul_neg_of_pos_of_neg hfac_pos (sub_neg.mpr hsq_lt)
    have h1_ne : Real.cos ϕ * p.1 + Real.sin ϕ * p.2 ≠ 0 := left_ne_zero_of_mul hprod_neg.ne
    have h2_ne : -Real.cos ϕ * p.1 + Real.sin ϕ * p.2 ≠ 0 := right_ne_zero_of_mul hprod_neg.ne
    rw [← binarySign_mul_of_ne_zero h1_ne h2_ne, binarySign_of_neg hprod_neg,
      indicator_of_notMem hpS]
    norm_num

private lemma cauchyMeasure_real_Icc_symm {t : ℝ} (ht : 0 ≤ t) :
    (cauchyMeasure 0 1).real (Icc (-t) t) = (2 / π) * Real.arctan t := by
  have hcauchy_sing : (cauchyMeasure 0 1) {-t} = 0 := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton (-t))]
    exact setLIntegral_measure_zero (s := {-t}) _ Real.volume_singleton
  have hdecomp : Icc (-t) t = {-t} ∪ Ioc (-t) t := by
    ext x
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨h1.le, h2⟩
  have hioc : (cauchyMeasure 0 1).real (Icc (-t) t) = (cauchyMeasure 0 1).real (Ioc (-t) t) := by
    rw [hdecomp, measureReal_union (by simp) measurableSet_Ioc, measureReal_def, hcauchy_sing,
      ENNReal.toReal_zero, zero_add]
  have hcdf_diff : (cauchyMeasure 0 1).real (Ioc (-t) t) =
      cdf (cauchyMeasure 0 1) t - cdf (cauchyMeasure 0 1) (-t) := by
    have hunion := measureReal_union (μ := cauchyMeasure 0 1)
      (s₁ := Iic (-t)) (s₂ := Ioc (-t) t) (Iic_disjoint_Ioc (le_refl (-t))) measurableSet_Ioc
    rw [Iic_union_Ioc_eq_Iic (a := -t) (b := t) (by linarith),
      ← cdf_eq_real, ← cdf_eq_real] at hunion
    linarith
  rw [hioc, hcdf_diff, cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero t,
    cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (-t)]
  simp only [sub_zero, NNReal.coe_one, div_one, Real.arctan_neg]
  ring

private lemma integral_binarySign_mul_bivariateStdNormal_of_abs_lt_one
    {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p : ℝ × ℝ, binarySign p.1 * binarySign p.2 ∂bivariateStdNormal ρ =
      (2 / π) * Real.arcsin ρ := by
  -- Step 1: Rotate `(X₁, X₂) ~ N(0, 1) ⊗ N(0, 1)` by `ϕ = π / 4 + arcsin ρ / 2`.
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let θ : ℝ := Real.arcsin ρ
  let ϕ : ℝ := π / 4 + θ / 2
  have hθ_lt : |θ| < π / 2 := by
    rcases abs_lt.mp hρ with ⟨h1, h2⟩
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr h1, Real.arcsin_lt_pi_div_two.mpr h2⟩
  have hϕ_pos : 0 < ϕ := by
    have := (abs_lt.mp hθ_lt).1
    dsimp [ϕ]
    linarith
  have hϕ_lt : ϕ < π / 2 := by
    have := (abs_lt.mp hθ_lt).2
    dsimp [ϕ]
    linarith
  let t : ℝ := Real.tan ϕ
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hϕ_pos hϕ_lt
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≠ 0 ∧ |p.1 / p.2| ≤ t}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_snd |>.inter
      (measurableSet_Iic.preimage (measurable_fst.div measurable_snd).norm)
  -- Step 2: Reduce `binarySign U * binarySign V` a.e. to `2 * 1_S - 1`.
  rw [bivariateStdNormal_eq_map_rotation hρ,
    integral_map (by fun_prop) (integrable_binarySign_prod _).aestronglyMeasurable,
    integral_congr_ae (ae_binarySign_mul_rotation hϕ_pos hϕ_lt),
    integral_sub (integrable_const (2 : ℝ) |>.indicator hS_meas) (integrable_const (1 : ℝ)),
    integral_indicator_const (2 : ℝ) hS_meas, integral_const, probReal_univ, one_smul, smul_eq_mul]
  -- Step 3: Evaluate `γ₂.real S = (2 / π) * ϕ` via the standard Cauchy ratio `X₁ / X₂`.
  have hS_prob : γ₂.real S = (2 / π) * ϕ := by
    let divMap : ℝ × ℝ → ℝ := fun p ↦ p.1 / p.2
    have hS_pre : S = divMap ⁻¹' Icc (-t) t \ {p : ℝ × ℝ | p.2 = 0} := by
      ext p
      simp only [S, divMap, Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨hy0, habs⟩
        exact ⟨abs_le.mp habs, hy0⟩
      · rintro ⟨hcc, hy0⟩
        exact ⟨hy0, abs_le.mpr hcc⟩
    have hdiff_ae : S =ᵐ[γ₂] divMap ⁻¹' Icc (-t) t := by
      rw [hS_pre]
      exact sdiff_ae_eq_self.mpr
        (measure_mono_null Set.inter_subset_right prod_gaussianReal_null_snd)
    rw [measureReal_congr hdiff_ae,
      ← map_measureReal_apply (by fun_prop : Measurable divMap) measurableSet_Icc,
      show γ₂.map divMap = cauchyMeasure 0 1 from map_div_prod_gaussianReal,
      cauchyMeasure_real_Icc_symm ht_pos.le,
      show Real.arctan t = ϕ from Real.arctan_tan (by linarith) hϕ_lt]
  rw [hS_prob]
  dsimp [ϕ, θ]
  field_simp [Real.pi_ne_zero]
  ring

/-- Boundary evaluation of Sheppard's arcsine law at `ρ = 1`:
`𝔼[binarySign U * binarySign V] = 1` under `bivariateStdNormal 1`. -/
@[simp]
theorem integral_binarySign_mul_bivariateStdNormal_one :
    ∫ p : ℝ × ℝ, binarySign p.1 * binarySign p.2 ∂bivariateStdNormal 1 = 1 := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal h1,
    integral_map (by fun_prop) (integrable_binarySign_prod _).aestronglyMeasurable]
  have hae : ∀ᵐ p : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)),
      binarySign p.1 * binarySign (1 * p.1 + √(1 - (1 : ℝ) ^ 2) * p.2) = 1 :=
    ae_of_all _ fun p ↦ by simp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Boundary evaluation of Sheppard's arcsine law at `ρ = -1`:
`𝔼[binarySign U * binarySign V] = -1` under `bivariateStdNormal (-1)`. -/
@[simp]
theorem integral_binarySign_mul_bivariateStdNormal_neg_one :
    ∫ p : ℝ × ℝ, binarySign p.1 * binarySign p.2 ∂bivariateStdNormal (-1) = -1 := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal h1,
    integral_map (by fun_prop) (integrable_binarySign_prod _).aestronglyMeasurable]
  have hnull0 : ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | p.1 = 0} = 0 := by
    have h := gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := (0 : ℝ)))
    have hfst : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = gaussianReal 0 1 := by
      simp
    rw [← hfst, Measure.map_apply measurable_fst (measurableSet_singleton 0)] at h
    exact h
  have hae : ∀ᵐ p : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)),
      binarySign p.1 * binarySign (-1 * p.1 + √(1 - (-1 : ℝ) ^ 2) * p.2) = -1 := by
    filter_upwards [compl_mem_ae_iff.mpr hnull0] with p hp
    change p.1 ≠ 0 at hp
    simp only [neg_mul, one_mul, even_two, Even.neg_pow, one_pow, sub_self, Real.sqrt_zero,
      zero_mul, add_zero, binarySign_neg_of_ne_zero hp, mul_neg, binarySign_mul_self]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Sheppard's Arcsine Law (`binarySign`)**: for `(U, V) ~ bivariateStdNormal ρ` with `|ρ| ≤ 1`,
`𝔼[binarySign U * binarySign V] = (2 / π) * arcsin ρ`. -/
theorem integral_binarySign_mul_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∫ p : ℝ × ℝ, binarySign p.1 * binarySign p.2 ∂bivariateStdNormal ρ =
      (2 / π) * Real.arcsin ρ := by
  rcases eq_or_lt_of_le hρ with h_eq | h_lt
  · rcases eq_or_eq_neg_of_abs_eq h_eq with rfl | rfl
    · rw [integral_binarySign_mul_bivariateStdNormal_one, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    · rw [integral_binarySign_mul_bivariateStdNormal_neg_one, Real.arcsin_neg, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
  · exact integral_binarySign_mul_bivariateStdNormal_of_abs_lt_one h_lt

/-- At zero correlation `ρ = 0`, `𝔼[binarySign U * binarySign V] = 0`. -/
@[simp]
theorem integral_binarySign_mul_bivariateStdNormal_zero :
    ∫ p : ℝ × ℝ, binarySign p.1 * binarySign p.2 ∂bivariateStdNormal 0 = 0 := by
  rw [integral_binarySign_mul_bivariateStdNormal (by norm_num), Real.arcsin_zero, mul_zero]

end SheppardArcsine

/-! ### 3. Sign Correlation for Centered Multivariate Gaussians -/

section MultivariateSignCorrelation

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- **Multivariate Gaussian Sign Correlation (`binarySign`)**: for any centered multivariate
Gaussian vector `W ~ N(0, S)` with `S.PosSemidef` and any coordinates `i, j` with positive
variances `0 < S i i` and `0 < S j j`,
`𝔼[binarySign (W i) * binarySign (W j)] = (2 / π) * arcsin (S i j / (√(S i i) * √(S j j)))`. -/
theorem integral_binarySign_mul_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (i j : ι)
    (hi : 0 < S i i) (hj : 0 < S j j) :
    ∫ ω, binarySign (W ω i) * binarySign (W ω j) ∂P =
      (2 / π) * Real.arcsin (S i j / (√(S i i) * √(S j j))) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hσ₁ : 0 < √(S i i) := Real.sqrt_pos.mpr hi
  have hσ₂ : 0 < √(S j j) := Real.sqrt_pos.mpr hj
  have hρ : |S i j / (√(S i i) * √(S j j))| ≤ 1 := abs_corr_le_one_of_posSemidef hS i j hi hj
  have hpair := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  simp only [PiLp.zero_apply, sub_zero] at hpair
  have hsign_eq : ∀ ω, binarySign (W ω i) * binarySign (W ω j) =
      binarySign (W ω i / √(S i i)) * binarySign (W ω j / √(S j j)) := fun ω ↦ by
    rw [binarySign_div_of_pos _ hσ₁, binarySign_div_of_pos _ hσ₂]
  simp_rw [hsign_eq]
  rw [← integral_map hpair.aemeasurable (integrable_binarySign_prod _).aestronglyMeasurable,
    hpair.map_eq, integral_binarySign_mul_bivariateStdNormal hρ]

end MultivariateSignCorrelation

/-! ### 4. Non-Vacuity Examples -/

section Examples

-- Non-vacuity check: at correlation `ρ = 1 / 2`, the expected binary sign product under
-- `bivariateStdNormal (1 / 2)` equals `(2 / π) * (π / 6) = 1 / 3`.
example :
    ∫ p : ℝ × ℝ, binarySign p.1 * binarySign p.2 ∂bivariateStdNormal (1 / 2) = 1 / 3 := by
  have harcsin : Real.arcsin (1 / 2) = π / 6 :=
    Real.arcsin_eq_of_sin_eq (by rw [Real.sin_pi_div_six])
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [integral_binarySign_mul_bivariateStdNormal (by norm_num), harcsin]
  field_simp [Real.pi_ne_zero]
  ring

-- Non-vacuity check: instantiating `integral_binarySign_mul_of_hasLaw_multivariateGaussian` on
-- `bivariateStdNormal` via `multivariateGaussian 0 (corrMatrix (1 / 2))`.
example :
    ∫ x : EuclideanSpace ℝ (Fin 2), binarySign (x 0) * binarySign (x 1)
        ∂multivariateGaussian 0 (corrMatrix (1 / 2)) = 1 / 3 := by
  have hS : (corrMatrix (1 / 2)).PosSemidef := posSemidef_corrMatrix_iff.mpr (by norm_num)
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (corrMatrix (1 / 2)))
      (multivariateGaussian 0 (corrMatrix (1 / 2))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := integral_binarySign_mul_of_hasLaw_multivariateGaussian hW hS 0 1
    (by simp) (by simp)
  have harcsin : Real.arcsin (1 / 2) = π / 6 :=
    Real.arcsin_eq_of_sin_eq (by rw [Real.sin_pi_div_six])
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp only [id_eq, corrMatrix_zero_zero, corrMatrix_one_one, corrMatrix_zero_one,
    Real.sqrt_one, mul_one, div_one, harcsin] at h
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

end Examples

end PaperLib.ProbabilityTheory
