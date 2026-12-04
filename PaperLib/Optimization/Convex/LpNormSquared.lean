/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AnisotropicProximal.PowerNorm
public import PaperLib.Optimization.Convex.NormedConvexDuality

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Half-Squared $\ell_p$ Norms: Gradients, Conjugacy, Smoothness, and Strong Convexity

Convex-analytic and variational calculus of the separable $\ell_p$ norm `Optimization.lpNorm` and
its half-squared potential `Optimization.lpNormSqHalf`
$$\varphi_p(x) = \frac{1}{2} \|x\|_p^2 = \frac{1}{2} \left(\sum_{i=1}^m |x_i|^p\right)^{2/p}$$
on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin m)` under standard Lean axioms:

1. **Separable $\ell_p$ norm (`lpNorm`) and dual-norm pairing**: coordinate-sum formula, bridges
   to `PaperLib.Optimization.powerNorm .lp (p - 1)` and `PiLp` norms, homogeneity, subadditivity,
   Euclidean norm bound, Hölder's inequality, and exact `TauCeti.IsDualNormPair` duality.
2. **Half-squared $\ell_p$ potential (`lpNormSqHalf`) and gradient (`lpNormSqHalfGrad`)**:
   everywhere Hilbert-gradient and Fréchet differentiability for $1 < p$, Euler and dual-norm
   gradient identities, convexity for $1 \le p$, exact Legendre–Fenchel conjugacy
   $(\frac{1}{2}\|\cdot\|_p^2)^\star = \frac{1}{2}\|\cdot\|_q^2$, and mutual gradient inversion.
3. **Sharp $(q - 1)$-smoothness and $(p - 1)$-strong convexity**: global $(q - 1)$-smoothness of
   $\frac{1}{2}\|\cdot\|_q^2$ wrt $\|\cdot\|_q$ for $2 \le q$, global $(p - 1)$-strong convexity of
   $\frac{1}{2}\|\cdot\|_p^2$ wrt $\|\cdot\|_p$ for $1 < p \le 2$ by Fenchel duality, Bregman
   divergence bounds, and sharpness of both moduli on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Optimization.lpNorm`, `Optimization.lpNorm_eq_piLp_norm`, `Optimization.inner_le_lpNorm_mul`,
  `Optimization.isDualNormPair_lpNorm`.
* `Optimization.lpNormSqHalf`, `Optimization.lpNormSqHalfGrad`,
  `Optimization.hasGradientAt_lpNormSqHalf`, `Optimization.gradient_lpNormSqHalf`,
  `Optimization.differentiable_lpNormSqHalf`, `Optimization.fenchelConjugate_lpNormSqHalf`,
  `Optimization.lpNormSqHalfGrad_comp_dual`.
* `Optimization.isSmoothWrt_lpNormSqHalf`, `Optimization.bregmanDivergence_lpNormSqHalf_le`,
  `Optimization.isStronglyConvexWrt_lpNormSqHalf`, `Optimization.bregmanDivergence_lpNormSqHalf_ge`,
  `Optimization.not_isSmoothWrt_lpNormSqHalf_of_lt`,
  `Optimization.not_isStronglyConvexWrt_lpNormSqHalf_of_gt`,
  `Optimization.lpNormSqHalf_nontrivial_witnesses`.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Optimization

open PaperLib.Optimization

/-! ### Separable $\ell_p$ norm and Hölder dual-norm pairing -/

section LpNorm

variable {m : ℕ}

/-- The separable $\ell_p$ norm `(∑ i : Fin m, |x i| ^ p) ^ p⁻¹` on `EuclideanSpace ℝ (Fin m)`,
defined via `PaperLib.Optimization.powerNorm .lp (p - 1)`. -/
noncomputable def lpNorm (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  powerNorm .lp (p - 1) x

/-- Definitional relation between `Optimization.lpNorm` and `PaperLib.Optimization.powerNorm`. -/
theorem lpNorm_def (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNorm p x = powerNorm .lp (p - 1) x := by rfl

/-- Coordinate-sum formula for `Optimization.lpNorm`. -/
theorem lpNorm_eq_sum (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNorm p x = (∑ i : Fin m, |x i| ^ p) ^ p⁻¹ := by
  rw [lpNorm_def, powerNorm_lp, sub_add_cancel]

private lemma holderConjugate_eq_powerDualParam {p q : ℝ} (hpq : p.HolderConjugate q) :
    q = powerDualParam (p - 1) + 1 ∧ q - 1 = (p - 1)⁻¹ := by
  have hconj := holderConjugate_add_one (sub_pos.2 hpq.lt)
  rw [sub_add_cancel] at hconj
  have hinv := hpq.inv_add_inv_eq_one.trans hconj.inv_add_inv_eq_one.symm
  have hq_eq : q = powerDualParam (p - 1) + 1 := inv_inj.1 (add_left_cancel hinv)
  exact ⟨hq_eq, by rw [hq_eq, powerDualParam_def, add_sub_cancel_right]⟩

/-- For Hölder conjugate `(p, q)`, `lpNorm q` coincides with `powerDualNorm .lp (p - 1)`. -/
theorem lpNorm_eq_powerDualNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (y : EuclideanSpace ℝ (Fin m)) :
    lpNorm q y = powerDualNorm .lp (p - 1) y := by
  rw [lpNorm_eq_sum, powerDualNorm_lp, (holderConjugate_eq_powerDualParam hpq).1,
    powerDualParam_def]

/-- Identification of `Optimization.lpNorm p x` with the `PiLp` norm for `0 < p`. -/
theorem lpNorm_eq_piLp_norm {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin m)) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x.ofLp‖ := by
  rw [lpNorm_def, powerNorm_lp_eq_piLp_norm (by linarith), sub_add_cancel]

/-- At exponent `p = 2`, `Optimization.lpNorm 2` equals the ambient Euclidean norm. -/
@[simp, grind =]
theorem lpNorm_two (x : EuclideanSpace ℝ (Fin m)) : lpNorm 2 x = ‖x‖ := by
  rw [lpNorm_eq_sum, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, one_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two]

/-- Nonnegativity of `Optimization.lpNorm`. -/
theorem lpNorm_nonneg (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ lpNorm p x :=
  powerNorm_nonneg .lp (p - 1) x

@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  powerNorm_zero .lp (by linarith)

@[simp, grind =]
theorem lpNorm_neg (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) : lpNorm p (-x) = lpNorm p x :=
  powerNorm_neg .lp (p - 1) x

/-- Absolute homogeneity of `Optimization.lpNorm` for `0 < p`. -/
theorem lpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNorm p (c • x) = |c| * lpNorm p x :=
  powerNorm_smul .lp (by linarith) c x

@[simp]
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin m)} :
    lpNorm p x = 0 ↔ x = 0 :=
  powerNorm_eq_zero_iff .lp (by linarith)

/-- Strict positivity equivalence for `Optimization.lpNorm` when `0 < p`. -/
theorem lpNorm_pos_iff {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin m)} :
    0 < lpNorm p x ↔ x ≠ 0 :=
  powerNorm_pos_iff .lp (by linarith)

/-- Minkowski triangle inequality for `Optimization.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin m)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y :=
  powerNorm_add_le .lp (sub_nonneg.2 hp) x y

/-- Continuity of `Optimization.lpNorm p` for `0 < p`. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  continuous_powerNorm .lp (by linarith)

/-- Explicit upper bound `lpNorm p x ≤ m ^ p⁻¹ * ‖x‖` valid for all `0 < p`. -/
theorem lpNorm_le_rpow_card_mul_norm {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin m)) :
    lpNorm p x ≤ (m : ℝ) ^ p⁻¹ * ‖x‖ := by
  rw [lpNorm_eq_sum]
  have hsum : ∑ i : Fin m, |x i| ^ p ≤ (m : ℝ) * ‖x‖ ^ p := by
    calc ∑ i : Fin m, |x i| ^ p
        ≤ ∑ _i : Fin m, ‖x‖ ^ p := Finset.sum_le_sum fun i _ ↦
          Real.rpow_le_rpow (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hp.le
      _ = (m : ℝ) * ‖x‖ ^ p := by simp
  calc (∑ i : Fin m, |x i| ^ p) ^ p⁻¹
      ≤ ((m : ℝ) * ‖x‖ ^ p) ^ p⁻¹ := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum (inv_pos.2 hp).le
    _ = (m : ℝ) ^ p⁻¹ * ‖x‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Real.rpow_nonneg (norm_nonneg x) p),
          Real.rpow_rpow_inv (norm_nonneg x) hp.ne']

/-- **Hölder's inequality** for `Optimization.lpNorm` under `p.HolderConjugate q`. -/
theorem abs_inner_le_lpNorm_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : EuclideanSpace ℝ (Fin m)) :
    |⟪x, y⟫_ℝ| ≤ lpNorm p x * lpNorm q y := by
  rw [lpNorm_def, lpNorm_eq_powerDualNorm hpq]
  exact abs_inner_le_powerNorm_mul_powerDualNorm .lp (sub_pos.2 hpq.lt) x y

/-- Signed **Hölder's inequality** `⟪x, y⟫_ℝ ≤ lpNorm p x * lpNorm q y` for conjugate `(p, q)`. -/
theorem inner_le_lpNorm_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ ≤ lpNorm p x * lpNorm q y :=
  (le_abs_self _).trans (abs_inner_le_lpNorm_mul hpq x y)

end LpNorm

/-! ### Half-squared $\ell_p$ potential, gradient calculus, and Fenchel conjugacy -/

section LpNormSqHalf

variable {m : ℕ}

/-- The half-squared $\ell_p$ norm potential `(1 / 2) * lpNorm p x ^ 2` on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def lpNormSqHalf (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * lpNorm p x ^ 2

/-- Definitional formula of `Optimization.lpNormSqHalf`. -/
theorem lpNormSqHalf_def (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalf p x = (1 / 2 : ℝ) * lpNorm p x ^ 2 := by rfl

/-- Nonnegativity of `Optimization.lpNormSqHalf`. -/
theorem lpNormSqHalf_nonneg (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ lpNormSqHalf p x :=
  mul_nonneg (by norm_num) (sq_nonneg _)

@[simp]
theorem lpNormSqHalf_zero {p : ℝ} (hp : 0 < p) :
    lpNormSqHalf p (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [lpNormSqHalf_def, lpNorm_zero hp]

@[simp, grind =]
theorem lpNormSqHalf_neg (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalf p (-x) = lpNormSqHalf p x := by simp [lpNormSqHalf_def]

/-- At exponent `p = 2`, `lpNormSqHalf 2 x = (1 / 2) * ‖x‖ ^ 2`. -/
theorem lpNormSqHalf_two (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalf 2 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by simp [lpNormSqHalf_def]

/-- Quadratic homogeneity of `Optimization.lpNormSqHalf` for `0 < p`. -/
theorem lpNormSqHalf_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalf p (c • x) = c ^ 2 * lpNormSqHalf p x := by
  rw [lpNormSqHalf_def, lpNorm_smul hp, mul_pow, sq_abs, lpNormSqHalf_def]; ring

/-- Global convexity of `Optimization.lpNormSqHalf p` on `EuclideanSpace ℝ (Fin m)` for `1 ≤ p`. -/
theorem convexOn_lpNormSqHalf {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNormSqHalf p : EuclideanSpace ℝ (Fin m) → ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : lpNorm p (a • x + b • y) ≤ a * lpNorm p x + b * lpNorm p y :=
    (lpNorm_add_le hp _ _).trans_eq <| by
      rw [lpNorm_smul hp0, lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb]
  have _hrhs_nn : 0 ≤ a * lpNorm p x + b * lpNorm p y :=
    add_nonneg (mul_nonneg ha (lpNorm_nonneg p x)) (mul_nonneg hb (lpNorm_nonneg p y))
  have hsq : lpNorm p (a • x + b • y) ^ 2 ≤ (a * lpNorm p x + b * lpNorm p y) ^ 2 :=
    pow_le_pow_left₀ (lpNorm_nonneg p _) htri 2
  have hb_eq : b = 1 - a := by linarith
  have hquad : (1 / 2 : ℝ) * (a * lpNorm p x + b * lpNorm p y) ^ 2 ≤
      a * ((1 / 2 : ℝ) * lpNorm p x ^ 2) + b * ((1 / 2 : ℝ) * lpNorm p y ^ 2) := by
    rw [hb_eq]
    have _hid : a * ((1 / 2 : ℝ) * lpNorm p x ^ 2) + (1 - a) * ((1 / 2 : ℝ) * lpNorm p y ^ 2) -
        (1 / 2 : ℝ) * (a * lpNorm p x + (1 - a) * lpNorm p y) ^ 2 =
        (1 / 2 : ℝ) * (a * (1 - a)) * (lpNorm p x - lpNorm p y) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (a * (1 - a)) * (lpNorm p x - lpNorm p y) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha (by linarith))) (sq_nonneg _)
    linarith
  simp only [lpNormSqHalf_def, smul_eq_mul]
  linarith

/-- Continuity of `Optimization.lpNormSqHalf p` for `0 < p`. -/
theorem continuous_lpNormSqHalf {p : ℝ} (hp : 0 < p) :
    Continuous (lpNormSqHalf p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  continuous_const.mul ((continuous_lpNorm hp).pow 2)

/-- The gradient map of `Optimization.lpNormSqHalf p`, given by
`lpNorm p x ^ (2 - p) • powerKernelGrad .lp (p - 1) x` (with `i`-th coordinate
`lpNorm p x ^ (2 - p) * (|x i| ^ (p - 2) * x i)`). -/
noncomputable def lpNormSqHalfGrad (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lpNorm p x ^ (2 - p) • powerKernelGrad .lp (p - 1) x

/-- Definitional formula of `Optimization.lpNormSqHalfGrad`. -/
theorem lpNormSqHalfGrad_def (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalfGrad p x = lpNorm p x ^ (2 - p) • powerKernelGrad .lp (p - 1) x := by rfl

@[simp, grind =]
theorem lpNormSqHalfGrad_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    lpNormSqHalfGrad p x i = lpNorm p x ^ (2 - p) * (|x i| ^ (p - 2) * x i) := by
  rw [lpNormSqHalfGrad_def, PiLp.smul_apply, powerKernelGrad_lp, PiLp.toLp_apply, smul_eq_mul,
    show p - 1 - 1 = p - 2 by ring]

@[simp, grind =]
theorem lpNormSqHalfGrad_zero (p : ℝ) :
    lpNormSqHalfGrad p (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  rw [lpNormSqHalfGrad_def, powerKernelGrad_zero, smul_zero]

@[simp, grind =]
theorem lpNormSqHalfGrad_neg (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalfGrad p (-x) = -lpNormSqHalfGrad p x := by
  rw [lpNormSqHalfGrad_def, lpNorm_neg, powerKernelGrad_neg, smul_neg, ← lpNormSqHalfGrad_def]

@[simp, grind =]
theorem lpNormSqHalfGrad_two (x : EuclideanSpace ℝ (Fin m)) : lpNormSqHalfGrad 2 x = x := by
  ext i; simp

/-- Linear homogeneity `lpNormSqHalfGrad p (c • x) = c • lpNormSqHalfGrad p x` for `1 < p`. -/
theorem lpNormSqHalfGrad_smul {p : ℝ} (hp : 1 < p) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalfGrad p (c • x) = c • lpNormSqHalfGrad p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hnonneg : ∀ {r : ℝ}, 0 ≤ r →
      ∀ z : EuclideanSpace ℝ (Fin m), lpNormSqHalfGrad p (r • z) = r • lpNormSqHalfGrad p z := by
    intro r hr z
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp
    by_cases hz : z = 0
    · simp [hz]
    · rw [lpNormSqHalfGrad_def, lpNorm_smul hp0, abs_of_nonneg hr,
        Real.mul_rpow hr (lpNorm_nonneg p z), powerKernelGrad_smul_of_nonneg .lp hp1 hr,
        smul_smul, mul_right_comm (r ^ (2 - p)), ← smul_smul, ← Real.rpow_add hr_pos,
        show 2 - p + (p - 1) = 1 by ring, Real.rpow_one, ← lpNormSqHalfGrad_def]
  rcases le_or_gt 0 c with hc | hc
  · exact hnonneg hc x
  · rw [show c • x = -((-c) • x) by simp [neg_smul], lpNormSqHalfGrad_neg,
      hnonneg (neg_nonneg.2 hc.le), neg_smul, neg_neg]

/-- Euler identity `⟪x, lpNormSqHalfGrad p x⟫_ℝ = lpNorm p x ^ 2` for `1 < p`. -/
theorem inner_self_lpNormSqHalfGrad {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, lpNormSqHalfGrad p x⟫_ℝ = lpNorm p x ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hx : x = 0
  · simp [hx, lpNorm_zero hp0]
  · have hpos : 0 < lpNorm p x := (lpNorm_pos_iff hp0).2 hx
    rw [lpNormSqHalfGrad_def, inner_smul_right, inner_self_powerKernelGrad .lp (sub_pos.2 hp),
      ← lpNorm_def, sub_add_cancel, ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two]

/-- Dual-norm preservation `lpNorm q (lpNormSqHalfGrad p x) = lpNorm p x` under
`p.HolderConjugate q`. -/
theorem lpNorm_dual_lpNormSqHalfGrad {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : EuclideanSpace ℝ (Fin m)) :
    lpNorm q (lpNormSqHalfGrad p x) = lpNorm p x := by
  by_cases hx : x = 0
  · simp [hx, lpNorm_zero hpq.pos, lpNorm_zero hpq.symm.pos]
  · have hpos : 0 < lpNorm p x := (lpNorm_pos_iff hpq.pos).2 hx
    rw [lpNormSqHalfGrad_def, lpNorm_smul hpq.symm.pos,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _), lpNorm_eq_powerDualNorm hpq,
      powerDualNorm_powerKernelGrad .lp (sub_pos.2 hpq.lt), ← lpNorm_def,
      ← Real.rpow_add hpos, show 2 - p + (p - 1) = 1 by ring, Real.rpow_one]

/-- Exact `TauCeti.IsDualNormPair` duality of `(lpNorm p, lpNorm q)` on
`EuclideanSpace ℝ (Fin m)` for Hölder conjugate exponents `p.HolderConjugate q`. -/
theorem isDualNormPair_lpNorm {p q : ℝ} (hpq : p.HolderConjugate q) :
    TauCeti.IsDualNormPair (lpNorm p : EuclideanSpace ℝ (Fin m) → ℝ) (lpNorm q) := by
  have hatt : ∀ {r s : ℝ}, r.HolderConjugate s →
      ∀ x : EuclideanSpace ℝ (Fin m), ∃ v, lpNorm s v ≤ 1 ∧ ⟪x, v⟫_ℝ = lpNorm r x := by
    intro r s hrs x
    by_cases hx : x = 0
    · exact ⟨0, by simp [lpNorm_zero hrs.symm.pos], by simp [hx, lpNorm_zero hrs.pos]⟩
    · have hpos : 0 < lpNorm r x := (lpNorm_pos_iff hrs.pos).2 hx
      refine ⟨(lpNorm r x)⁻¹ • lpNormSqHalfGrad r x, ?_, ?_⟩
      · rw [lpNorm_smul hrs.symm.pos, abs_of_nonneg (inv_nonneg.2 hpos.le),
          lpNorm_dual_lpNormSqHalfGrad hrs, inv_mul_cancel₀ hpos.ne']
      · rw [inner_smul_right, inner_self_lpNormSqHalfGrad hrs.lt, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
  exact TauCeti.IsDualNormPair.of_exists_dual_eq (lpNorm_nonneg p) (lpNorm_nonneg q)
    (lpNorm_smul hpq.pos) (lpNorm_smul hpq.symm.pos) (inner_le_lpNorm_mul hpq) (hatt hpq)
    fun v ↦ let ⟨x, hx, heq⟩ := hatt hpq.symm v; ⟨x, hx, by rwa [real_inner_comm]⟩

/-- Everywhere Hilbert-gradient differentiability of `Optimization.lpNormSqHalf p` on
`EuclideanSpace ℝ (Fin m)` for all `1 < p`. -/
theorem hasGradientAt_lpNormSqHalf {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (lpNormSqHalf p) (lpNormSqHalfGrad p x) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  rw [hasGradientAt_iff_hasFDerivAt]
  by_cases hx : x = 0
  · subst hx
    rw [lpNormSqHalfGrad_zero, map_zero, hasFDerivAt_iff_tendsto]
    let C : ℝ := (1 / 2 : ℝ) * ((m : ℝ) ^ p⁻¹) ^ 2
    have hupper : ∀ y : EuclideanSpace ℝ (Fin m),
        ‖y - 0‖⁻¹ * ‖lpNormSqHalf p y - lpNormSqHalf p (0 : EuclideanSpace ℝ (Fin m)) -
          (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (y - 0)‖ ≤ C * ‖y‖ := fun y ↦ by
      simp only [sub_zero, lpNormSqHalf_zero hp0, zero_apply,
        Real.norm_of_nonneg (lpNormSqHalf_nonneg p y)]
      by_cases hy : y = 0
      · simp [hy, lpNormSqHalf_zero hp0]
      · have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy
        have hlp := lpNorm_le_rpow_card_mul_norm hp0 y
        have hsq : lpNormSqHalf p y ≤ C * ‖y‖ ^ 2 := by
          have hmle := mul_self_le_mul_self (lpNorm_nonneg p y) hlp
          have hid : (1 / 2 : ℝ) * ((m : ℝ) ^ p⁻¹ * ‖y‖ * ((m : ℝ) ^ p⁻¹ * ‖y‖)) =
              C * ‖y‖ ^ 2 := by dsimp [C]; ring
          rw [lpNormSqHalf_def, sq]
          linarith
        calc ‖y‖⁻¹ * lpNormSqHalf p y
            ≤ ‖y‖⁻¹ * (C * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hnorm.le)
          _ = C * ‖y‖ := by field_simp [hnorm.ne']
    have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin m) ↦ C * ‖y‖) (𝓝 0) (𝓝 0) := by
      have h0 : C * ‖(0 : EuclideanSpace ℝ (Fin m))‖ = 0 := by simp
      rw [← h0]
      exact (continuous_const.mul continuous_norm).tendsto (0 : EuclideanSpace ℝ (Fin m))
    exact squeeze_zero (fun _ ↦ by positivity) hupper hlim
  · have hpos : 0 < lpNorm p x := (lpNorm_pos_iff hp0).2 hx
    let u : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ p * powerKernel .lp (p - 1) z
    have hu_eq : ∀ z, u z = lpNorm p z ^ p := fun z ↦ by
      simp only [u, powerKernel_def, ← lpNorm_def, sub_add_cancel]
      rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
    have hfun : lpNormSqHalf p = fun z ↦ (1 / 2 : ℝ) * (u z) ^ (2 / p) := by
      ext z
      rw [lpNormSqHalf_def, hu_eq, ← Real.rpow_mul (lpNorm_nonneg p z),
        mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hu_pos : 0 < u x := by rw [hu_eq]; exact Real.rpow_pos_of_pos hpos p
    have hu_fderiv : HasFDerivAt u
        (p • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          (powerKernelGrad .lp (p - 1) x))) x :=
      (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_powerKernel .lp hp1 x)).const_mul p
    have h1d : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ (2 / p))
        (p⁻¹ * lpNorm p x ^ (2 - p)) (u x) := by
      refine ((Real.hasDerivAt_rpow_const (p := 2 / p) (Or.inl hu_pos.ne')).const_mul
        (1 / 2 : ℝ)).congr_deriv ?_
      rw [hu_eq, ← Real.rpow_mul hpos.le,
        show p * (2 / p - 1) = 2 - p by field_simp [hp0.ne']]
      field_simp [hp0.ne']
    rw [hfun]
    refine (h1d.comp_hasFDerivAt x hu_fderiv).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      lpNormSqHalfGrad_def, real_inner_smul_left]
    field_simp [hp0.ne']

/-- Fréchet derivative of `Optimization.lpNormSqHalf p` in `innerSL` form for `1 < p`. -/
theorem hasFDerivAt_lpNormSqHalf {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (lpNormSqHalf p) (innerSL ℝ (lpNormSqHalfGrad p x)) x :=
  (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_lpNormSqHalf hp x)).congr_fderiv <| by
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Pointwise Fréchet differentiability of `Optimization.lpNormSqHalf p` for `1 < p`. -/
theorem differentiableAt_lpNormSqHalf {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (lpNormSqHalf p) x :=
  (hasFDerivAt_lpNormSqHalf hp x).differentiableAt

/-- Global Fréchet differentiability of `Optimization.lpNormSqHalf p` for `1 < p`. -/
theorem differentiable_lpNormSqHalf {p : ℝ} (hp : 1 < p) :
    Differentiable ℝ (lpNormSqHalf p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  fun x ↦ differentiableAt_lpNormSqHalf hp x

@[simp, grind =]
theorem gradient_lpNormSqHalf {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin m)) :
    gradient (lpNormSqHalf p) x = lpNormSqHalfGrad p x :=
  (hasGradientAt_lpNormSqHalf hp x).gradient

/-- Explicit Bregman divergence formula for `Optimization.lpNormSqHalf p` (`1 < p`). -/
theorem bregmanDivergence_lpNormSqHalf_eq {p : ℝ} (hp : 1 < p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    bregmanDivergence (lpNormSqHalf p) x y =
      lpNormSqHalf p x - lpNormSqHalf p y - ⟪lpNormSqHalfGrad p y, x - y⟫_ℝ := by
  rw [(hasFDerivAt_lpNormSqHalf hp y).bregmanDivergence_eq, innerSL_apply_apply]

/-- **Legendre–Fenchel conjugate of `lpNormSqHalf`**: for `p.HolderConjugate q`,
`fenchelConjugate (innerₗ _) (fun x ↦ (lpNormSqHalf p x : EReal)) y = (lpNormSqHalf q y : EReal)`.
-/
theorem fenchelConjugate_lpNormSqHalf {p q : ℝ} (hpq : p.HolderConjugate q)
    (y : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun x ↦ (lpNormSqHalf p x : EReal)) y =
      (lpNormSqHalf q y : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, lpNormSqHalf_def,
      lpNormSqHalf_def]
    nlinarith [inner_le_lpNorm_mul hpq x y, sq_nonneg (lpNorm p x - lpNorm q y)]
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun x ↦ (lpNormSqHalf p x : EReal)) (lpNormSqHalfGrad q y) y
    rw [innerₗ_apply_apply, ← EReal.coe_sub, real_inner_comm,
      inner_self_lpNormSqHalfGrad hpq.symm.lt, lpNormSqHalf_def,
      lpNorm_dual_lpNormSqHalfGrad hpq.symm] at hsub
    exact le_trans (le_of_eq (by congr 1; rw [lpNormSqHalf_def]; ring)) hsub

/-- Mutual gradient inversion `lpNormSqHalfGrad q (lpNormSqHalfGrad p x) = x` under
`p.HolderConjugate q`. -/
theorem lpNormSqHalfGrad_comp_dual {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : EuclideanSpace ℝ (Fin m)) :
    lpNormSqHalfGrad q (lpNormSqHalfGrad p x) = x := by
  simpa only [gradient_lpNormSqHalf hpq.lt, gradient_lpNormSqHalf hpq.symm.lt] using
    TauCeti.gradient_fenchelConjugate_comp_gradient (convexOn_lpNormSqHalf hpq.lt.le)
      (fun y ↦ (fenchelConjugate_lpNormSqHalf hpq y).symm)
      (differentiableAt_lpNormSqHalf hpq.lt x)
      (differentiableAt_lpNormSqHalf hpq.symm.lt (gradient (lpNormSqHalf p) x))

end LpNormSqHalf

/-! ### Sharp $(q - 1)$-smoothness, $(p - 1)$-strong convexity, and Bregman bounds -/

section SmoothAndStronglyConvex

variable {m : ℕ}

private lemma hasDerivAt_abs_rpow_mul_self {q : ℝ} (hq : 2 ≤ q) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (q - 2) * t) ((q - 1) * |s| ^ (q - 2)) s := by
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · have hfun : (fun t : ℝ ↦ |t| ^ ((2 : ℝ) - 2) * t) = id := by ext t; simp
    have h1 : ((2 : ℝ) - 1) * |s| ^ ((2 : ℝ) - 2) = 1 := by norm_num
    rw [hfun, h1]
    exact hasDerivAt_id s
  · have hr : 0 < q - 2 := sub_pos.2 hq_gt
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hpos : 0 < -s := neg_pos.2 hs_neg
      have hev : (fun t : ℝ ↦ |t| ^ (q - 2) * t) =ᶠ[𝓝 s] fun t : ℝ ↦ -((-t) ^ (q - 1)) := by
        filter_upwards [Iio_mem_nhds hs_neg] with t ht
        have hnt : 0 < -t := neg_pos.2 ht
        calc |t| ^ (q - 2) * t
            = (-t) ^ (q - 2) * (-(-t)) := by rw [abs_of_neg ht, neg_neg]
          _ = -((-t) ^ (q - 2) * (-t)) := by ring
          _ = -((-t) ^ (q - 1)) := by
              rw [← Real.rpow_add_one hnt.ne', show q - 2 + 1 = q - 1 by ring]
      have hd : HasDerivAt (fun t : ℝ ↦ -((-t) ^ (q - 1))) ((q - 1) * |s| ^ (q - 2)) s := by
        refine (((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hpos.ne')).comp s
          (hasDerivAt_id s).neg).neg).congr_deriv ?_
        rw [abs_of_neg hs_neg, show q - 1 - 1 = q - 2 by ring]; ring
      exact hd.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : (q - 1) * |(0 : ℝ)| ^ (q - 2) = 0 := by simp [Real.zero_rpow hr.ne']
      have h00 : |(0 : ℝ)| ^ (q - 2) = 0 := by simp [Real.zero_rpow hr.ne']
      rw [h0]
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (q - 2)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hr.le
      have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hct : Tendsto (fun t : ℝ ↦ |t| ^ (q - 2)) (𝓝 0) (𝓝 (|0| ^ (q - 2))) :=
          (hcont.continuousAt (x := (0 : ℝ))).tendsto
        rw [h00] at hct
        exact hct.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [smul_eq_mul, mul_comm (|t| ^ (q - 2)) t, inv_mul_cancel_left₀ ht]
    · have hev : (fun t : ℝ ↦ |t| ^ (q - 2) * t) =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ (q - 1) := by
        filter_upwards [Ioi_mem_nhds hs_pos] with t ht
        rw [abs_of_pos ht, ← Real.rpow_add_one ht.ne', show q - 2 + 1 = q - 1 by ring]
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (q - 1)) ((q - 1) * |s| ^ (q - 2)) s :=
        (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hs_pos.ne')).congr_deriv <| by
          rw [abs_of_pos hs_pos, show q - 1 - 1 = q - 2 by ring]
      exact hd.congr_of_eventuallyEq hev

private noncomputable def lineSum (q : ℝ) (x h : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∑ i : Fin m, |x i + t * h i| ^ q

private noncomputable def lineSumDeriv1 (q : ℝ) (x h : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∑ i : Fin m, q * |x i + t * h i| ^ (q - 2) * (x i + t * h i) * h i

private noncomputable def lineSumDeriv2 (q : ℝ) (x h : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∑ i : Fin m, q * (q - 1) * |x i + t * h i| ^ (q - 2) * h i ^ 2

private noncomputable def linePhiDeriv1 (q : ℝ) (x h : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  q⁻¹ * lineSum q x h t ^ (2 / q - 1) * lineSumDeriv1 q x h t

private noncomputable def linePhiDeriv2 (q : ℝ) (x h : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  q⁻¹ * ((2 / q - 1) * lineSum q x h t ^ (2 / q - 2) * lineSumDeriv1 q x h t ^ 2 +
    lineSum q x h t ^ (2 / q - 1) * lineSumDeriv2 q x h t)

private lemma hasDerivAt_linePhi {q : ℝ} (hq : 2 ≤ q) (x h : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (hzt : x + t • h ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ lpNormSqHalf q (x + r • h)) (linePhiDeriv1 q x h t) t ∧
      HasDerivAt (linePhiDeriv1 q x h) (linePhiDeriv2 q x h t) t := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hS_eq : ∀ r : ℝ, lineSum q x h r = lpNorm q (x + r • h) ^ q := fun r ↦ by
    rw [lineSum, lpNorm_eq_sum,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq0.ne']
    rfl
  have hS_pos : 0 < lineSum q x h t := by
    rw [hS_eq]; exact Real.rpow_pos_of_pos ((lpNorm_pos_iff hq0).2 hzt) q
  have hphi_eq : (fun r : ℝ ↦ lpNormSqHalf q (x + r • h)) =
      fun r : ℝ ↦ (1 / 2 : ℝ) * lineSum q x h r ^ (2 / q) := by
    ext r
    rw [lpNormSqHalf_def, hS_eq, ← Real.rpow_mul (lpNorm_nonneg q _),
      mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  have hdS1 : ∀ r : ℝ, HasDerivAt (lineSum q x h) (lineSumDeriv1 q x h r) r := fun r ↦ by
    unfold lineSum lineSumDeriv1
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ x i + u * h i) (h i) r := by
      simpa using ((hasDerivAt_id r).mul_const (h i)).const_add (x i)
    exact (hasDerivAt_abs_rpow (x i + r * h i) hq1).comp r hlin
  have hdS2 : HasDerivAt (lineSumDeriv1 q x h) (lineSumDeriv2 q x h t) t := by
    unfold lineSumDeriv1 lineSumDeriv2
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ x i + u * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (x i)
    have hcomp := (((hasDerivAt_abs_rpow_mul_self hq (x i + t * h i)).comp t hlin).const_mul
      q).mul_const (h i)
    have hfn : (fun u : ℝ ↦ q * |x i + u * h i| ^ (q - 2) * (x i + u * h i) * h i) =
        fun u : ℝ ↦ q * (|x i + u * h i| ^ (q - 2) * (x i + u * h i)) * h i := by ext u; ring
    rw [hfn]
    exact hcomp.congr_deriv (by ring)
  have hd_phi : HasDerivAt (fun r : ℝ ↦ lpNormSqHalf q (x + r • h))
      (linePhiDeriv1 q x h t) t := by
    rw [hphi_eq, linePhiDeriv1]
    exact (((Real.hasDerivAt_rpow_const (p := 2 / q) (Or.inl hS_pos.ne')).const_mul
      (1 / 2 : ℝ)).comp t (hdS1 t)).congr_deriv (by field_simp [hq0.ne'])
  have hd_phi' : HasDerivAt (linePhiDeriv1 q x h) (linePhiDeriv2 q x h t) t := by
    have hpow : HasDerivAt (fun r : ℝ ↦ lineSum q x h r ^ (2 / q - 1))
        ((2 / q - 1) * lineSum q x h t ^ (2 / q - 2) * lineSumDeriv1 q x h t) t :=
      ((Real.hasDerivAt_rpow_const (p := 2 / q - 1) (Or.inl hS_pos.ne')).comp t
        (hdS1 t)).congr_deriv (by rw [show 2 / q - 1 - 1 = 2 / q - 2 by ring])
    have hfn : linePhiDeriv1 q x h =
        fun r : ℝ ↦ q⁻¹ * (lineSum q x h r ^ (2 / q - 1) * lineSumDeriv1 q x h r) := by
      ext r; unfold linePhiDeriv1; ring
    rw [hfn, linePhiDeriv2]
    exact ((hpow.mul hdS2).const_mul q⁻¹).congr_deriv (by ring)
  exact ⟨hd_phi, hd_phi'⟩

private lemma linePhiDeriv2_le {q : ℝ} (hq : 2 ≤ q) (x h : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (hzt : x + t • h ≠ 0) :
    linePhiDeriv2 q x h t ≤ (q - 1) * (lpNorm q h) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hS_pos : 0 < lineSum q x h t := by
    have : lineSum q x h t = lpNorm q (x + t • h) ^ q := by
      rw [lineSum, lpNorm_eq_sum,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq0.ne']
      rfl
    rw [this]; exact Real.rpow_pos_of_pos ((lpNorm_pos_iff hq0).2 hzt) q
  have hterm1 : (2 / q - 1) * lineSum q x h t ^ (2 / q - 2) * lineSumDeriv1 q x h t ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ((div_le_one hq0).2 hq)) (Real.rpow_nonneg hS_pos.le _)) (sq_nonneg _)
  have hstep1 : linePhiDeriv2 q x h t ≤
      (q - 1) * lineSum q x h t ^ (2 / q - 1) *
        ∑ i : Fin m, |x i + t * h i| ^ (q - 2) * |h i| ^ (2 : ℝ) := by
    unfold linePhiDeriv2 lineSumDeriv2
    have hsum_eq : ∑ i : Fin m, q * (q - 1) * |x i + t * h i| ^ (q - 2) * h i ^ 2 =
        q * (q - 1) * ∑ i : Fin m, |x i + t * h i| ^ (q - 2) * |h i| ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, sq_abs]; ring
    rw [hsum_eq]
    have hle1 : (2 / q - 1) * lineSum q x h t ^ (2 / q - 2) * lineSumDeriv1 q x h t ^ 2 +
        lineSum q x h t ^ (2 / q - 1) *
          (q * (q - 1) * ∑ i : Fin m, |x i + t * h i| ^ (q - 2) * |h i| ^ (2 : ℝ)) ≤
        lineSum q x h t ^ (2 / q - 1) *
          (q * (q - 1) * ∑ i : Fin m, |x i + t * h i| ^ (q - 2) * |h i| ^ (2 : ℝ)) := by
      linarith
    refine (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.2 hq0.le)).trans_eq ?_
    field_simp [hq0.ne']
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · refine hstep1.trans_eq ?_
    have h1 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [h1, Real.rpow_zero, lpNorm_two, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]
  · have hq2 : q - 2 ≠ 0 := (sub_pos.2 hq_gt).ne'
    have hconj : (q / (q - 2)).HolderConjugate (q / 2) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div (sub_pos.2 hq_gt)).2 (by linarith), ?_⟩
      field_simp [hq0.ne', hq2]
      ring
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i + t * h i)) (q - 2))
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (h i)) 2)
    have hA : (∑ i : Fin m, (|x i + t * h i| ^ (q - 2)) ^ (q / (q - 2))) ^
        (1 / (q / (q - 2))) = lineSum q x h t ^ (1 - 2 / q) := by
      have hsum_A : ∑ i : Fin m, (|x i + t * h i| ^ (q - 2)) ^ (q / (q - 2)) =
          lineSum q x h t := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq2]
      rw [hsum_A, show 1 / (q / (q - 2)) = 1 - 2 / q by field_simp [hq0.ne', hq2]]
    have hB : (∑ i : Fin m, (|h i| ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / (q / 2)) = (lpNorm q h) ^ 2 := by
      have hsum_B : ∑ i : Fin m, (|h i| ^ (2 : ℝ)) ^ (q / 2) = ∑ i : Fin m, |h i| ^ q :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      rw [hsum_B, show 1 / (q / 2) = q⁻¹ * 2 by field_simp [hq0.ne'], lpNorm_eq_sum,
        Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        Real.rpow_two]
    rw [hA, hB] at hhold
    have hcoef_nn : 0 ≤ (q - 1) * lineSum q x h t ^ (2 / q - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hS_pos.le _)
    calc linePhiDeriv2 q x h t
        ≤ (q - 1) * lineSum q x h t ^ (2 / q - 1) *
            (lineSum q x h t ^ (1 - 2 / q) * (lpNorm q h) ^ 2) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hhold hcoef_nn)
      _ = (q - 1) * (lineSum q x h t ^ (2 / q - 1) * lineSum q x h t ^ (1 - 2 / q)) *
            (lpNorm q h) ^ 2 := by ring
      _ = (q - 1) * (lpNorm q h) ^ 2 := by
          rw [← Real.rpow_add hS_pos, show 2 / q - 1 + (1 - 2 / q) = 0 by ring, Real.rpow_zero,
            mul_one]

/-- **Global $(q - 1)$-smoothness of `lpNormSqHalf q`** with respect to `lpNorm q` on
`EuclideanSpace ℝ (Fin m)` for all `2 ≤ q`. -/
theorem isSmoothWrt_lpNormSqHalf {q : ℝ} (hq : 2 ≤ q) :
    TauCeti.IsSmoothWrt Set.univ (lpNorm q : EuclideanSpace ℝ (Fin m) → ℝ) (q - 1)
      (lpNormSqHalf q) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  rw [TauCeti.isSmoothWrt_iff]
  refine ⟨fun x _ ↦ differentiableAt_lpNormSqHalf hq1 x, fun x _ y _ ↦ ?_⟩
  by_cases hseg : ∃ t₀ ∈ Icc (0 : ℝ) 1, x + t₀ • (y - x) = 0
  · rcases hseg with ⟨t₀, _, hzero⟩
    by_cases hx0 : x = 0
    · subst hx0
      rw [bregmanDivergence_lpNormSqHalf_eq hq1, lpNormSqHalf_zero hq0, lpNormSqHalfGrad_zero,
        inner_zero_left, sub_zero, sub_zero, sub_zero, lpNormSqHalf_def]
      nlinarith [sq_nonneg (lpNorm q y)]
    · have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by subst h0; simp [hx0] at hzero
      let c : ℝ := 1 - t₀⁻¹
      have hy_eq : y = c • x := by
        have h1 : t₀ • (y - x) = -x := eq_neg_of_add_eq_zero_right hzero
        have h2 : y - x = -(t₀⁻¹ • x) := by
          simpa [smul_smul, inv_mul_cancel₀ ht₀_ne] using congrArg (fun v ↦ t₀⁻¹ • v) h1
        calc y = x + (y - x) := (add_sub_cancel x y).symm
          _ = (1 : ℝ) • x - t₀⁻¹ • x := by rw [h2, one_smul, sub_eq_add_neg]
          _ = c • x := (sub_smul 1 t₀⁻¹ x).symm
      have hsub : y - x = (c - 1) • x := by rw [hy_eq]; module
      rw [bregmanDivergence_lpNormSqHalf_eq hq1, hsub, hy_eq, lpNormSqHalf_smul hq0,
        inner_smul_right, real_inner_comm, inner_self_lpNormSqHalfGrad hq1, lpNormSqHalf_def,
        lpNorm_smul hq0, mul_pow, sq_abs]
      nlinarith [sq_nonneg ((c - 1) * lpNorm q x)]
  · push Not at hseg
    let h := y - x
    have hx_ne : x ≠ 0 := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
    have hx_pos : 0 < lpNorm q x := (lpNorm_pos_iff hq0).2 hx_ne
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r : ℝ ↦ lpNormSqHalf q (x + r • h)) (linePhiDeriv1 q x h t)
          (Icc 0 1) t := fun t ht ↦ (hasDerivAt_linePhi hq x h (hseg t ht)).1.hasDerivWithinAt
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (linePhiDeriv1 q x h) (linePhiDeriv2 q x h t) (Icc 0 1) t :=
      fun t ht ↦ (hasDerivAt_linePhi hq x h (hseg t ht)).2.hasDerivWithinAt
    have hle := TauCeti.sub_sub_deriv_le_of_second_deriv_le h1 h2
      fun t ht ↦ linePhiDeriv2_le hq x h (hseg t ht)
    have hS0 : lineSum q x h 0 = lpNorm q x ^ q := by
      rw [lpNorm_eq_sum,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq0.ne']
      simp [lineSum]
    have hderiv0 : linePhiDeriv1 q x h 0 = ⟪lpNormSqHalfGrad q x, h⟫_ℝ := by
      unfold linePhiDeriv1 lineSumDeriv1
      rw [hS0, ← Real.rpow_mul hx_pos.le,
        show q * (2 / q - 1) = 2 - q by field_simp [hq0.ne'],
        PiLp.inner_apply]
      simp only [zero_mul, add_zero, RCLike.inner_apply, conj_trivial, lpNormSqHalfGrad_apply]
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hq0.ne']
    have h0 : x + (0 : ℝ) • h = x := by simp
    have h1_pt : x + (1 : ℝ) • h = y := by simp [h]
    rw [h0, h1_pt, hderiv0] at hle
    rw [bregmanDivergence_lpNormSqHalf_eq hq1]
    linarith

/-- Bregman divergence upper bound for `Optimization.lpNormSqHalf q` when `2 ≤ q`. -/
theorem bregmanDivergence_lpNormSqHalf_le {q : ℝ} (hq : 2 ≤ q)
    (x y : EuclideanSpace ℝ (Fin m)) :
    bregmanDivergence (lpNormSqHalf q) y x ≤ (q - 1) / 2 * (lpNorm q (y - x)) ^ 2 :=
  (isSmoothWrt_lpNormSqHalf hq).bregmanDivergence_le (mem_univ x) (mem_univ y)

/-- **Global $(p - 1)$-strong convexity of `lpNormSqHalf p`** with respect to `lpNorm p` on
`EuclideanSpace ℝ (Fin m)` for all `1 < p ≤ 2`, proved by Fenchel smoothness–strong-convexity
duality from `Optimization.isSmoothWrt_lpNormSqHalf`. -/
theorem isStronglyConvexWrt_lpNormSqHalf {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    TauCeti.IsStronglyConvexWrt Set.univ (lpNorm p : EuclideanSpace ℝ (Fin m) → ℝ) (p - 1)
      (lpNormSqHalf p) := by
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let q : ℝ := powerDualParam (p - 1) + 1
  have hpq : p.HolderConjugate q := by
    simpa only [sub_add_cancel] using holderConjugate_add_one hp_sub
  have hq_sub : q - 1 = (p - 1)⁻¹ := by simp [q, powerDualParam_def]
  have hq2 : 2 ≤ q := by
    have hinv : 1 ≤ (p - 1)⁻¹ := (one_le_inv₀ hp_sub).2 (by linarith)
    linarith [hq_sub]
  have hsc := TauCeti.isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt
    (E := EuclideanSpace ℝ (Fin m)) convex_univ (isDualNormPair_lpNorm hpq)
    (by linarith : 0 < q - 1) (isSmoothWrt_lpNormSqHalf hq2)
    (fun x _ ↦ (fenchelConjugate_lpNormSqHalf hpq.symm x).symm)
  rwa [hq_sub, one_div, inv_inv] at hsc

/-- Bregman divergence lower bound for `Optimization.lpNormSqHalf p` when `1 < p ≤ 2`. -/
theorem bregmanDivergence_lpNormSqHalf_ge {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (x y : EuclideanSpace ℝ (Fin m)) :
    (p - 1) / 2 * (lpNorm p (x - y)) ^ 2 ≤ bregmanDivergence (lpNormSqHalf p) x y :=
  (isStronglyConvexWrt_lpNormSqHalf hp1 hp2).bregmanDivergence_ge (lpNorm_neg p) (mem_univ x)
    (mem_univ y) (differentiableAt_lpNormSqHalf hp1 y)

/-- **Sharpness of $(q - 1)$-smoothness** on `EuclideanSpace ℝ (Fin 2)`: for `2 ≤ q`, no
constant `L < q - 1` satisfies `TauCeti.IsSmoothWrt Set.univ (lpNorm q) L (lpNormSqHalf q)`. -/
theorem not_isSmoothWrt_lpNormSqHalf_of_lt {q L : ℝ} (hq : 2 ≤ q) (hL : L < q - 1) :
    ¬ TauCeti.IsSmoothWrt Set.univ (lpNorm q : EuclideanSpace ℝ (Fin 2) → ℝ) L
      (lpNormSqHalf q) := by
  intro hsm
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have : h 0 = 0 := by rw [h0]; rfl
    simp [h] at this
  have hh_pos : 0 < (lpNorm q h) ^ 2 := sq_pos_of_pos ((lpNorm_pos_iff hq0).2 hh_ne)
  have hzt : ∀ t : ℝ, |t| < 1 → x + t • h ≠ 0 := fun t ht h0 ↦ by
    have hcoord : (x + t • h) 0 = 0 := by rw [h0]; rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, h, Matrix.cons_val_zero,
      mul_one] at hcoord
    linarith [(abs_lt.1 ht).1]
  have hS0 : lineSum q x h 0 = 2 := by simp [lineSum, x]
  have hdS1_0 : lineSumDeriv1 q x h 0 = 0 := by simp [lineSumDeriv1, Fin.sum_univ_two, x, h]
  have hdS2_0 : lineSumDeriv2 q x h 0 = 2 * (q * (q - 1)) := by
    simp [lineSumDeriv2, Fin.sum_univ_two, x, h]; ring
  have hnorm_h_sq : (lpNorm q h) ^ 2 = (2 : ℝ) ^ (2 / q) := by
    rw [lpNorm_eq_sum, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    simp [Fin.sum_univ_two, h, inv_mul_eq_div]
    norm_num
  have hval0 : linePhiDeriv2 q x h 0 = (q - 1) * (lpNorm q h) ^ 2 := by
    unfold linePhiDeriv2
    rw [hS0, hdS1_0, hdS2_0, hnorm_h_sq]
    have h2pow : (2 : ℝ) ^ (2 / q - 1) * 2 = (2 : ℝ) ^ (2 / q) := by
      rw [← Real.rpow_add_one (two_ne_zero' ℝ), sub_add_cancel]
    calc q⁻¹ * ((2 / q - 1) * (2 : ℝ) ^ (2 / q - 2) * 0 ^ 2 +
          (2 : ℝ) ^ (2 / q - 1) * (2 * (q * (q - 1))))
        = (q⁻¹ * q) * (q - 1) * ((2 : ℝ) ^ (2 / q - 1) * 2) := by ring
      _ = (q - 1) * (2 : ℝ) ^ (2 / q) := by rw [inv_mul_cancel₀ hq0.ne', one_mul, h2pow]
  have hc_lin : ∀ i : Fin 2, Continuous (fun t : ℝ ↦ x i + t * h i) := fun _ ↦
    continuous_const.add (continuous_id.mul continuous_const)
  have hcont_sum : ∀ f : Fin 2 → ℝ → ℝ, (∀ i, Continuous (f i)) →
      Continuous (fun t : ℝ ↦ ∑ i : Fin 2, f i t) := fun f hf ↦ by
    have hadd : Continuous (fun t : ℝ ↦ f 0 t + f 1 t) := (hf 0).add (hf 1)
    simpa only [Fin.sum_univ_two] using hadd
  have hcontS : ContinuousAt (lineSum q x h) 0 :=
    (hcont_sum _ fun i ↦ (hc_lin i).abs.rpow_const fun _ ↦ Or.inr hq0.le).continuousAt
  have hcontS1 : ContinuousAt (lineSumDeriv1 q x h) 0 :=
    (hcont_sum _ fun i ↦
      ((continuous_const.mul ((hc_lin i).abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hq))).mul
        (hc_lin i)).mul continuous_const).continuousAt
  have hcontS2 : ContinuousAt (lineSumDeriv2 q x h) 0 :=
    (hcont_sum _ fun i ↦
      (continuous_const.mul ((hc_lin i).abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hq))).mul
        continuous_const).continuousAt
  have hS0_ne : lineSum q x h 0 ≠ 0 := by rw [hS0]; norm_num
  have hcont2 : ContinuousAt (linePhiDeriv2 q x h) 0 := by
    unfold linePhiDeriv2
    exact continuousAt_const.mul
      (((continuousAt_const.mul (hcontS.rpow_const (Or.inl hS0_ne))).mul (hcontS1.pow 2)).add
        ((hcontS.rpow_const (Or.inl hS0_ne)).mul hcontS2))
  let M : ℝ := (L + (q - 1)) / 2
  have hML : L * (lpNorm q h) ^ 2 < M * (lpNorm q h) ^ 2 :=
    mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hh_pos
  have hM_lt : M * (lpNorm q h) ^ 2 < linePhiDeriv2 q x h 0 := by
    rw [hval0]; exact mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hh_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont2
    (linePhiDeriv2 q x h 0 - M * (lpNorm q h) ^ 2) (sub_pos.2 hM_lt)
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
  have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_ltδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hg1 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ lpNormSqHalf q (x + (r * u) • h))
        (r * linePhiDeriv1 q x h (r * s)) (Icc 0 1) s := fun s hs ↦ by
    have habs : |r * s| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hr_pos.le hs.1)]
      exact (mul_le_of_le_one_right hr_pos.le hs.2).trans_lt hr_lt1
    have hd : HasDerivAt (fun u : ℝ ↦ lpNormSqHalf q (x + (r * u) • h))
        (r * linePhiDeriv1 q x h (r * s)) s :=
      (((hasDerivAt_linePhi hq x h (hzt (r * s) habs)).1).comp s
        ((hasDerivAt_id s).const_mul r)).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have hg2 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ r * linePhiDeriv1 q x h (r * u))
        (r ^ 2 * linePhiDeriv2 q x h (r * s)) (Icc 0 1) s := fun s hs ↦ by
    have habs : |r * s| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hr_pos.le hs.1)]
      exact (mul_le_of_le_one_right hr_pos.le hs.2).trans_lt hr_lt1
    have hd : HasDerivAt (fun u : ℝ ↦ r * linePhiDeriv1 q x h (r * u))
        (r ^ 2 * linePhiDeriv2 q x h (r * s)) s :=
      ((((hasDerivAt_linePhi hq x h (hzt (r * s) habs)).2).comp s
        ((hasDerivAt_id s).const_mul r)).const_mul r).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have hg_ge : ∀ s ∈ Icc (0 : ℝ) 1,
      r ^ 2 * (M * (lpNorm q h) ^ 2) ≤ r ^ 2 * linePhiDeriv2 q x h (r * s) := fun s hs ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have hdist : dist (r * s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr_pos.le hs.1)]
      exact (mul_le_of_le_one_right hr_pos.le hs.2).trans_lt hr_ltδ
    have hnear := abs_lt.1 (by simpa [Real.dist_eq] using hδ_ball hdist)
    linarith [hnear.1]
  have hlower := TauCeti.le_sub_sub_deriv_of_le_second_deriv hg1 hg2 hg_ge
  have hderiv0 : linePhiDeriv1 q x h 0 = 0 := by unfold linePhiDeriv1; rw [hdS1_0, mul_zero]
  simp only [mul_zero, zero_smul, add_zero, mul_one, hderiv0] at hlower
  have hupper := hsm.bregmanDivergence_le (mem_univ x) (mem_univ (x + r • h))
  have hgrad_orth : ⟪lpNormSqHalfGrad q x, r • h⟫_ℝ = 0 := by
    rw [inner_smul_right]; simp [PiLp.inner_apply, Fin.sum_univ_two, x, h]
  rw [bregmanDivergence_lpNormSqHalf_eq hq1, add_sub_cancel_left, hgrad_orth, sub_zero,
    lpNorm_smul hq0, abs_of_pos hr_pos, mul_pow] at hupper
  have hlt : r ^ 2 * (L * (lpNorm q h) ^ 2) < r ^ 2 * (M * (lpNorm q h) ^ 2) :=
    mul_lt_mul_of_pos_left hML (sq_pos_of_pos hr_pos)
  linarith

/-- **Sharpness of $(p - 1)$-strong convexity** on `EuclideanSpace ℝ (Fin 2)`: for `1 < p ≤ 2`,
no constant `σ > p - 1` satisfies
`TauCeti.IsStronglyConvexWrt Set.univ (lpNorm p) σ (lpNormSqHalf p)`. -/
theorem not_isStronglyConvexWrt_lpNormSqHalf_of_gt {p σ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hσ : p - 1 < σ) :
    ¬ TauCeti.IsStronglyConvexWrt Set.univ (lpNorm p : EuclideanSpace ℝ (Fin 2) → ℝ) σ
      (lpNormSqHalf p) := by
  intro hsc
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hσ_pos : 0 < σ := hp_sub.trans hσ
  let q : ℝ := powerDualParam (p - 1) + 1
  have hpq : p.HolderConjugate q := by
    simpa only [sub_add_cancel] using holderConjugate_add_one hp_sub
  have hq_sub : q - 1 = (p - 1)⁻¹ := by simp [q, powerDualParam_def]
  have hq2 : 2 ≤ q := by
    have hinv : 1 ≤ (p - 1)⁻¹ := (one_le_inv₀ hp_sub).2 (by linarith)
    linarith [hq_sub]
  have hsm := TauCeti.isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt
    (isDualNormPair_lpNorm hpq) hσ_pos hsc (continuous_lpNormSqHalf hpq.pos).lowerSemicontinuous
    (fun y ↦ (fenchelConjugate_lpNormSqHalf hpq y).symm) (differentiable_lpNormSqHalf hpq.symm.lt)
  have hlt : 1 / σ < q - 1 := by rw [hq_sub, one_div]; exact inv_strictAnti₀ hp_sub hσ
  exact not_isSmoothWrt_lpNormSqHalf_of_lt hq2 hlt hsm

/-- Concrete non-vacuity and sharpness witnesses for `lpNorm`, `lpNormSqHalf`, Fenchel conjugacy,
`IsSmoothWrt`, and `IsStronglyConvexWrt` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lpNormSqHalf_nontrivial_witnesses :
    TauCeti.IsDualNormPair (lpNorm (3 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) (lpNorm 3) ∧
    TauCeti.IsStronglyConvexWrt Set.univ (lpNorm (3 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)
      (1 / 2) (lpNormSqHalf (3 / 2)) ∧
    ¬ TauCeti.IsStronglyConvexWrt Set.univ (lpNorm (3 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)
      1 (lpNormSqHalf (3 / 2)) ∧
    TauCeti.IsSmoothWrt Set.univ (lpNorm (3 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)
      2 (lpNormSqHalf 3) ∧
    ¬ TauCeti.IsSmoothWrt Set.univ (lpNorm (3 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)
      1 (lpNormSqHalf 3) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (lpNormSqHalf (3 / 2) x : EReal)) y = (lpNormSqHalf 3 y : EReal)) := by
  have hpq : ((3 / 2 : ℝ)).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  refine ⟨isDualNormPair_lpNorm hpq, ?_, ?_, ?_, ?_, fenchelConjugate_lpNormSqHalf hpq⟩
  · convert isStronglyConvexWrt_lpNormSqHalf (m := 2) (p := 3 / 2) (by norm_num) (by norm_num)
      using 2; norm_num
  · exact not_isStronglyConvexWrt_lpNormSqHalf_of_gt (by norm_num) (by norm_num) (by norm_num)
  · convert isSmoothWrt_lpNormSqHalf (m := 2) (q := 3) (by norm_num) using 2; norm_num
  · exact not_isSmoothWrt_lpNormSqHalf_of_lt (by norm_num) (by norm_num)

end SmoothAndStronglyConvex

end Optimization
