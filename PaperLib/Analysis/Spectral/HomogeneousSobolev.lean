/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.MeanInequalities

/-!
# Homogeneous Spectral Sobolev Norms and Interpolation

Given an arbitrary index type `ι` and a family of real spectral weights `lam : ι → ℝ`, this module
defines the homogeneous spectral Sobolev norm
`‖c‖_{\dot{H}^q_\lambda} = (∑' j, (lam j) ^ q * ‖c j‖ ^ 2) ^ (1 / 2)` on complex coefficient
families `c : ι → ℂ` and establishes its identification with weighted `ℓ²(ι, ℂ)` norms,
intermediate-order summability, and the log-convex interpolation inequality on `q ∈ [0, 2]` under
standard Lean axioms.

## Main definitions

* `PaperLib.Spectral.homogeneousSobolevNorm`: homogeneous spectral Sobolev norm of order `q : ℝ`
  with spectral weights `lam : ι → ℝ` on coefficient families `c : ι → ℂ`.

## Main results

* `PaperLib.Spectral.homogeneousSobolevNorm_def`,
  `PaperLib.Spectral.homogeneousSobolevNorm_nonneg`,
  `PaperLib.Spectral.homogeneousSobolevNorm_zero`: defining formula, nonnegativity, and order-zero
  reduction.
* `PaperLib.Spectral.homogeneousSobolevNorm_zero_eq_norm_l2`,
  `PaperLib.Spectral.homogeneousSobolevNorm_eq_norm_l2`: identification with the `ℓ²(ι, ℂ)` norm at
  order `0` and under spectral multiplication by `lam j ^ (q / 2)`.
* `PaperLib.Spectral.summable_rpow_mul_norm_sq`: intermediate-order summability for `q ∈ [0, 2]`
  from order-`0` and order-`2` summability.
* `PaperLib.Spectral.homogeneousSobolevNorm_le_interp`: log-convex interpolation bound
  `‖c‖_{\dot{H}^q} ≤ ‖c‖_{\dot{H}^2} ^ (q / 2) * ‖c‖_{\dot{H}^0} ^ (1 - q / 2)` for `q ∈ [0, 2]`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, Springer Series in
  Computational Mathematics **25**, Springer-Verlag, Berlin, 1997,
  DOI: `10.1007/978-3-662-03359-3`.
* C. Lubich, I. H. Sloan, and V. Thomée, *Nonsmooth data error estimates for approximations of an
  evolution equation with a positive-type memory term*, Math. Comp. **65** (1996), no. 213, 1–17,
  DOI: `10.1090/s0025-5718-96-00677-1`.

## Tags

homogeneous Sobolev norm, spectral scale, interpolation, Hölder inequality
-/

public section

namespace PaperLib.Spectral

/-- Homogeneous spectral Sobolev norm of real order `q` with spectral weights `lam : ι → ℝ` on a
complex coefficient family `c : ι → ℂ`:
`(∑' j : ι, (lam j) ^ q * ‖c j‖ ^ 2) ^ (1 / 2)`. -/
noncomputable def homogeneousSobolevNorm {ι : Type*} (lam : ι → ℝ) (q : ℝ) (c : ι → ℂ) : ℝ :=
  Real.sqrt (∑' j : ι, (lam j) ^ q * ‖c j‖ ^ 2)

/-- Unfolding formula for `homogeneousSobolevNorm`. -/
lemma homogeneousSobolevNorm_def {ι : Type*} (lam : ι → ℝ) (q : ℝ) (c : ι → ℂ) :
    homogeneousSobolevNorm lam q c = Real.sqrt (∑' j : ι, (lam j) ^ q * ‖c j‖ ^ 2) := by
  rfl

/-- The homogeneous spectral Sobolev norm is always nonnegative. -/
lemma homogeneousSobolevNorm_nonneg {ι : Type*} (lam : ι → ℝ) (q : ℝ) (c : ι → ℂ) :
    0 ≤ homogeneousSobolevNorm lam q c := by
  rw [homogeneousSobolevNorm_def]
  exact Real.sqrt_nonneg _

/-- At order `q = 0`, `homogeneousSobolevNorm` reduces to the unweighted `ℓ²` coordinate sum. -/
@[simp]
lemma homogeneousSobolevNorm_zero {ι : Type*} (lam : ι → ℝ) (c : ι → ℂ) :
    homogeneousSobolevNorm lam 0 c = Real.sqrt (∑' j : ι, ‖c j‖ ^ 2) := by
  simp [homogeneousSobolevNorm]

/-- At order `0`, the homogeneous spectral Sobolev norm of an `ℓ²(ι, ℂ)` sequence equals its
`ℓ²` norm. -/
theorem homogeneousSobolevNorm_zero_eq_norm_l2 {ι : Type*} (lam : ι → ℝ)
    (v : lp (fun _ : ι ↦ ℂ) 2) :
    homogeneousSobolevNorm lam 0 (fun j ↦ v j) = ‖v‖ := by
  rw [homogeneousSobolevNorm_zero]
  have hnorm : ‖v‖ ^ 2 = ∑' j : ι, ‖v j‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
  rw [← hnorm, Real.sqrt_sq (norm_nonneg v)]

/-- For nonnegative spectral weights `lam`, if `w ∈ ℓ²(ι, ℂ)` has coordinates
`w j = (lam j ^ (q / 2)) * u j`, then the order-`q` homogeneous spectral Sobolev norm of `u`
equals `‖w‖`. -/
theorem homogeneousSobolevNorm_eq_norm_l2 {ι : Type*} {lam : ι → ℝ} {q : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (u w : lp (fun _ : ι ↦ ℂ) 2)
    (hw : ∀ j, w j = ((lam j ^ (q / 2) : ℝ) : ℂ) * u j) :
    homogeneousSobolevNorm lam q (fun j ↦ u j) = ‖w‖ := by
  rw [homogeneousSobolevNorm_def]
  have hterm : (fun j : ι ↦ (lam j) ^ q * ‖u j‖ ^ 2) = fun j : ι ↦ ‖w j‖ ^ 2 := by
    ext j
    rw [hw j, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Real.rpow_two (lam j ^ (q / 2)), ← Real.rpow_mul (hlam j), div_mul_cancel₀ q two_ne_zero]
  have hnorm : ‖w‖ ^ 2 = ∑' j : ι, ‖w j‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) w
  rw [hterm, ← hnorm, Real.sqrt_sq (norm_nonneg w)]

private lemma rpow_le_one_add_sq {x q : ℝ} (hx : 0 ≤ x) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    x ^ q ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with hx1 | hx1
  · linarith [Real.rpow_le_one hx hx1 hq0, sq_nonneg x]
  · have hle : x ^ q ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hq2
    rw [Real.rpow_two] at hle
    linarith

/-- If `lam ≥ 0` and `q ∈ [0, 2]`, then order-`0` and order-`2` weighted square-summability imply
order-`q` weighted square-summability. -/
lemma summable_rpow_mul_norm_sq {ι : Type*} {lam : ι → ℝ} {c : ι → ℂ} {q : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hq : q ∈ Set.Icc 0 2)
    (h0 : Summable (fun j ↦ ‖c j‖ ^ 2))
    (h2 : Summable (fun j ↦ (lam j) ^ 2 * ‖c j‖ ^ 2)) :
    Summable (fun j ↦ (lam j) ^ q * ‖c j‖ ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (hlam j) q) (sq_nonneg _))
    (fun j ↦ ?_) (h0.add h2)
  calc
    (lam j) ^ q * ‖c j‖ ^ 2 ≤ (1 + (lam j) ^ 2) * ‖c j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (rpow_le_one_add_sq (hlam j) hq.left hq.right) (sq_nonneg _)
    _ = ‖c j‖ ^ 2 + (lam j) ^ 2 * ‖c j‖ ^ 2 := by ring

private lemma rpow_mul_rpow_one_sub {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) :
    x ^ θ * x ^ (1 - θ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [Real.zero_rpow hθ0.ne', zero_mul]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- Log-convex interpolation inequality for homogeneous spectral Sobolev norms on `q ∈ [0, 2]`:
`‖c‖_{\dot{H}^q} ≤ ‖c‖_{\dot{H}^2} ^ (q / 2) * ‖c‖_{\dot{H}^0} ^ (1 - q / 2)`. -/
theorem homogeneousSobolevNorm_le_interp {ι : Type*} {lam : ι → ℝ} {c : ι → ℂ} {q : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hq : q ∈ Set.Icc 0 2)
    (h0 : Summable (fun j ↦ ‖c j‖ ^ 2))
    (h2 : Summable (fun j ↦ (lam j) ^ 2 * ‖c j‖ ^ 2)) :
    homogeneousSobolevNorm lam q c ≤
      (homogeneousSobolevNorm lam 2 c) ^ (q / 2) *
        (homogeneousSobolevNorm lam 0 c) ^ (1 - q / 2) := by
  rcases eq_or_lt_of_le hq.left with rfl | hq_pos
  · simp [Real.rpow_zero, Real.rpow_one]
  rcases eq_or_lt_of_le hq.right with rfl | hq_lt
  · simp [Real.rpow_zero, Real.rpow_one]
  set θ : ℝ := q / 2
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set p : ℝ := 1 / θ
  set p' : ℝ := 1 / (1 - θ)
  have hpq : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [p]
      exact one_lt_one_div hθ0 hθ1
    · dsimp only [p, p']
      simp only [one_div, inv_inv]
      ring
  set S₂ : ℝ := ∑' j : ι, (lam j) ^ 2 * ‖c j‖ ^ 2
  set S₀ : ℝ := ∑' j : ι, ‖c j‖ ^ 2
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun j ↦ sq_nonneg _
  have hfin : ∀ s : Finset ι,
      ∑ j ∈ s, (lam j) ^ q * ‖c j‖ ^ 2 ≤ S₂ ^ θ * S₀ ^ (1 - θ) := by
    intro s
    let a : ι → ℝ := fun j ↦ ((lam j) ^ 2 * ‖c j‖ ^ 2) ^ θ
    let b : ι → ℝ := fun j ↦ (‖c j‖ ^ 2) ^ (1 - θ)
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦
      Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) θ
    have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ Real.rpow_nonneg (sq_nonneg _) (1 - θ)
    have hab : ∀ j, (lam j) ^ q * ‖c j‖ ^ 2 = a j * b j := by
      intro j
      dsimp only [a, b]
      rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), mul_assoc,
        rpow_mul_rpow_one_sub (sq_nonneg _) hθ0, ← Real.rpow_two (lam j),
        ← Real.rpow_mul (hlam j)]
      have h2θ : (2 : ℝ) * θ = q := by
        dsimp only [θ]
        ring
      rw [h2θ]
    have ha_pow : ∀ j, |a j| ^ p = (lam j) ^ 2 * ‖c j‖ ^ 2 := by
      intro j
      rw [abs_of_nonneg (ha_nn j)]
      dsimp only [a, p]
      rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        mul_one_div_cancel hθ0.ne', Real.rpow_one]
    have hb_pow : ∀ j, |b j| ^ p' = ‖c j‖ ^ 2 := by
      intro j
      rw [abs_of_nonneg (hb_nn j)]
      dsimp only [b, p']
      rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel h1θ.ne', Real.rpow_one]
    have hholder := Real.inner_le_Lp_mul_Lq s a b hpq
    have hsum_eq : ∑ j ∈ s, (lam j) ^ q * ‖c j‖ ^ 2 = ∑ j ∈ s, a j * b j :=
      Finset.sum_congr rfl fun j _ ↦ hab j
    have hsum_a : ∑ j ∈ s, |a j| ^ p = ∑ j ∈ s, (lam j) ^ 2 * ‖c j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ ha_pow j
    have hsum_b : ∑ j ∈ s, |b j| ^ p' = ∑ j ∈ s, ‖c j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ hb_pow j
    rw [hsum_eq]
    refine hholder.trans ?_
    rw [hsum_a, hsum_b]
    have hp_inv : 1 / p = θ := by
      dsimp only [p]
      rw [one_div_one_div]
    have hp'_inv : 1 / p' = 1 - θ := by
      dsimp only [p']
      rw [one_div_one_div]
    rw [hp_inv, hp'_inv]
    have hle₂ : ∑ j ∈ s, (lam j) ^ 2 * ‖c j‖ ^ 2 ≤ S₂ :=
      h2.sum_le_tsum s fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hle₀ : ∑ j ∈ s, ‖c j‖ ^ 2 ≤ S₀ :=
      h0.sum_le_tsum s fun j _ ↦ sq_nonneg _
    exact mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        hle₂ hθ0.le)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hle₀ h1θ.le)
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (1 - θ))
      (Real.rpow_nonneg hS₂_nn θ)
  have htsum : ∑' j : ι, (lam j) ^ q * ‖c j‖ ^ 2 ≤ S₂ ^ θ * S₀ ^ (1 - θ) :=
    le_of_tendsto (summable_rpow_mul_norm_sq hlam hq h0 h2).hasSum
      (Filter.Eventually.of_forall hfin)
  have hnorm2 : homogeneousSobolevNorm lam 2 c = Real.sqrt S₂ := by
    rw [homogeneousSobolevNorm_def]
    congr 1
    exact tsum_congr fun j ↦ by rw [Real.rpow_two]
  have hnorm0 : homogeneousSobolevNorm lam 0 c = Real.sqrt S₀ :=
    homogeneousSobolevNorm_zero lam c
  rw [homogeneousSobolevNorm_def, hnorm2, hnorm0]
  calc
    Real.sqrt (∑' j : ι, (lam j) ^ q * ‖c j‖ ^ 2)
        ≤ Real.sqrt (S₂ ^ θ * S₀ ^ (1 - θ)) := Real.sqrt_le_sqrt htsum
    _ = Real.sqrt (S₂ ^ θ) * Real.sqrt (S₀ ^ (1 - θ)) :=
        Real.sqrt_mul (Real.rpow_nonneg hS₂_nn θ) _
    _ = (Real.sqrt S₂) ^ θ * (Real.sqrt S₀) ^ (1 - θ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hS₂_nn, ← Real.rpow_mul hS₂_nn,
          ← Real.rpow_mul hS₀_nn, ← Real.rpow_mul hS₀_nn,
          mul_comm θ (1 / 2 : ℝ), mul_comm (1 - θ) (1 / 2 : ℝ)]

/-! ### Non-vacuity check on a concrete two-mode spectral sequence -/

example :
    let lam : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 4
    let c : Fin 2 → ℂ := fun _ ↦ 1
    homogeneousSobolevNorm lam 1 c = Real.sqrt 5 ∧
      homogeneousSobolevNorm lam 1 c ≤
        (homogeneousSobolevNorm lam 2 c) ^ ((1 : ℝ) / 2) *
          (homogeneousSobolevNorm lam 0 c) ^ (1 - (1 : ℝ) / 2) := by
  intro lam c
  have hlam : ∀ j : Fin 2, 0 ≤ lam j := fun j ↦ by
    fin_cases j <;> norm_num [lam]
  refine ⟨?_, homogeneousSobolevNorm_le_interp hlam (by norm_num) (hasSum_fintype _).summable
    (hasSum_fintype _).summable⟩
  rw [homogeneousSobolevNorm_def, tsum_fintype, Fin.sum_univ_two]
  norm_num [lam, c]

end PaperLib.Spectral
