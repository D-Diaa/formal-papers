/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Three-Dimensional Maxwellian Moments, Burnett Orthogonality, and the Shakhov S-Model

Normalized Maxwellian `maxwellian3D`, Burnett thermal factor `burnettThermalFactor`, exact Gaussian
and Burnett moments, axial velocity moments, the linearized Shakhov S-model collision operators
`shakhovCollisionPr` and `shakhovCollision` on `EuclideanSpace ℝ (Fin 3)`, weighted
$L^2(f_{\mathrm{eq}}^{-1})$ symmetry and linearized $H$-theorem dissipativity, and the Lebesgue
cylindrical velocity change-of-variables formula `integral_cylVelocity`.

## Main declarations

- Maxwellian and Burnett factor: `maxwellian3D`, `maxwellian3D_eq_inv_pi_mul_sqrt`,
  `maxwellian3D_pos`, `maxwellian3D_comp_linearIsometryEquiv`, `integrable_maxwellian3D`,
  `integral_maxwellian3D`, `burnettThermalFactor`.
- Gaussian and Burnett moments: `integrable_prod_coord_pow_mul_maxwellian3D`,
  `integrable_coord_pow_mul_maxwellian3D`, `integral_coord_mul_maxwellian3D`,
  `integral_coord_sq_mul_maxwellian3D`, `integral_coord_pow_four_mul_maxwellian3D`,
  `integral_coord_pow_six_mul_maxwellian3D`, `integral_norm_sq_mul_maxwellian3D`,
  `integral_coord_mul_coord_mul_maxwellian3D`,
  `integral_coord_mul_burnettThermalFactor_mul_maxwellian3D`,
  `integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D`,
  `integral_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D`.
- Shakhov S-model and dissipativity: `axialFlowMoment`, `axialHeatMoment`, `shakhovCollisionPr`,
  `shakhovCollision`, `shakhovCollision_eq_shakhovCollisionPr`, `shakhovCollision_comp_neg`,
  `axialFlowMoment_shakhovCollision`, `axialHeatMoment_shakhovCollision`,
  `integral_mul_shakhovCollision_div_maxwellian3D_comm`,
  `bessel_burnett_le_integral_sq_div_maxwellian3D`,
  `integral_mul_shakhovCollision_div_maxwellian3D_le`.
- Cylindrical coordinates and witnesses: `cylVelocity`, `norm_sq_cylVelocity`,
  `integral_cylVelocity`, `shakhovCollision_coord_mul_maxwellian3D`,
  `shakhovCollision_burnett_mul_maxwellian3D`,
  `integral_burnett_mul_shakhovCollision_div_maxwellian3D`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace KineticTransport

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Three-dimensional normalized Maxwellian and Burnett thermal factor -/

section Maxwellian

/-- The three-dimensional normalized Maxwellian `(π ^ (3 / 2))⁻¹ * exp (-‖v‖ ^ 2)` on `ℝ³`. -/
def maxwellian3D (v : R3) : ℝ := (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * Real.exp (-‖v‖ ^ 2)

/-- Unfolding lemma for `maxwellian3D`. -/
theorem maxwellian3D_def (v : R3) :
    maxwellian3D v = (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * Real.exp (-‖v‖ ^ 2) := by rw [maxwellian3D]

/-- Representation of `maxwellian3D` with normalization constant `(π * √π)⁻¹`. -/
theorem maxwellian3D_eq_inv_pi_mul_sqrt (v : R3) :
    maxwellian3D v = (Real.pi * √Real.pi)⁻¹ * Real.exp (-‖v‖ ^ 2) := by
  rw [maxwellian3D_def, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]

@[simp, grind =] theorem maxwellian3D_zero : maxwellian3D 0 = (Real.pi ^ ((3 : ℝ) / 2))⁻¹ := by
  simp [maxwellian3D_def]

@[simp, grind =] theorem maxwellian3D_neg (v : R3) : maxwellian3D (-v) = maxwellian3D v := by
  simp [maxwellian3D_def]

/-- `maxwellian3D` is strictly positive everywhere on `ℝ³`. -/
theorem maxwellian3D_pos (v : R3) : 0 < maxwellian3D v :=
  maxwellian3D_def v ▸ mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.exp_pos _)

/-- `maxwellian3D` is nonnegative everywhere on `ℝ³`. -/
theorem maxwellian3D_nonneg (v : R3) : 0 ≤ maxwellian3D v := (maxwellian3D_pos v).le

/-- `maxwellian3D` is invariant under every linear isometric equivalence of `ℝ³`. -/
@[simp, grind =] theorem maxwellian3D_comp_linearIsometryEquiv (U : R3 ≃ₗᵢ[ℝ] R3) (v : R3) :
    maxwellian3D (U v) = maxwellian3D v := by simp [maxwellian3D_def]

private lemma continuous_maxwellian3D : Continuous maxwellian3D := by
  rw [show maxwellian3D = fun v : R3 ↦ (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * Real.exp (-‖v‖ ^ 2) from
      funext maxwellian3D_def]; fun_prop

/-- The Burnett thermal factor `B(v) = ‖v‖ ^ 2 - 5 / 2` on `EuclideanSpace ℝ (Fin 3)`. -/
def burnettThermalFactor (v : R3) : ℝ := ‖v‖ ^ 2 - 5 / 2

/-- Unfolding lemma for `burnettThermalFactor`. -/
theorem burnettThermalFactor_def (v : R3) : burnettThermalFactor v = ‖v‖ ^ 2 - 5 / 2 := by
  rw [burnettThermalFactor]

@[simp, grind =] theorem burnettThermalFactor_neg (v : R3) :
    burnettThermalFactor (-v) = burnettThermalFactor v := by simp [burnettThermalFactor_def]

@[simp, grind =] theorem burnettThermalFactor_zero : burnettThermalFactor 0 = -(5 / 2) := by
  simp [burnettThermalFactor_def]

/-- `burnettThermalFactor` is invariant under every linear isometric equivalence of `ℝ³`. -/
@[simp, grind =] theorem burnettThermalFactor_comp_linearIsometryEquiv (U : R3 ≃ₗᵢ[ℝ] R3)
    (v : R3) : burnettThermalFactor (U v) = burnettThermalFactor v := by
  simp [burnettThermalFactor_def]

private lemma continuous_burnettThermalFactor : Continuous burnettThermalFactor := by
  rw [show burnettThermalFactor = fun v : R3 ↦ ‖v‖ ^ 2 - 5 / 2 from
      funext burnettThermalFactor_def]; fun_prop

end Maxwellian

/-! ### 2. One-dimensional Gaussian moments and three-dimensional Burnett moments -/

section Moments

private def gauss1D (t : ℝ) : ℝ := (√Real.pi)⁻¹ * Real.exp (-t ^ 2)

private lemma maxwellian3D_eq_prod_gauss1D (v : R3) :
    maxwellian3D v = ∏ l : Fin 3, gauss1D (v l) := by
  have hpi : ((√Real.pi)⁻¹) ^ 3 = (Real.pi * √Real.pi)⁻¹ := by
    rw [inv_pow, show ((√Real.pi) ^ 3 : ℝ) = (√Real.pi) ^ 2 * √Real.pi by ring,
      Real.sq_sqrt Real.pi_pos.le]
  rw [maxwellian3D_eq_inv_pi_mul_sqrt, EuclideanSpace.real_norm_sq_eq]
  simp only [gauss1D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_neg_distrib, hpi]

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k * Real.exp (-t ^ 2)) volume :=
  (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr
    (ae_of_all _ fun _ ↦ by simp [Real.rpow_natCast])

private lemma integrable_pow_mul_gauss1D (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k * gauss1D t) volume :=
  ((integrable_pow_mul_exp_neg_sq k).const_mul (√Real.pi)⁻¹).congr
    (ae_of_all _ fun _ ↦ by dsimp only [gauss1D]; ring)

private lemma integral_gauss1D : ∫ t : ℝ, gauss1D t = 1 := by
  have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi := by simpa using integral_gaussian 1
  simp only [gauss1D, integral_const_mul, hg, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

private lemma integral_mul_gauss1D : ∫ t : ℝ, t * gauss1D t = 0 := by
  have hodd : ∫ t : ℝ, (-t) * gauss1D (-t) = ∫ t : ℝ, t * gauss1D t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding fun t ↦ t * gauss1D t
  simp only [gauss1D, neg_sq, neg_mul, integral_neg] at hodd ⊢; linarith

private lemma integral_pow_add_two_mul_exp_neg_sq (k : ℕ) :
    ∫ t : ℝ, t ^ (k + 2) * Real.exp (-t ^ 2) =
      ((k : ℝ) + 1) / 2 * ∫ t : ℝ, t ^ k * Real.exp (-t ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (k + 1) * Real.exp (-t ^ 2)
  let f' : ℝ → ℝ := fun t ↦
    ((k : ℝ) + 1) * (t ^ k * Real.exp (-t ^ 2)) - 2 * (t ^ (k + 2) * Real.exp (-t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Real.exp (-t ^ 2) * (-(2 * t))) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t ^ 1)) t := (hasDerivAt_pow 2 t).neg
      convert hp.exp using 1; ring
    convert h1.mul h2 using 1; simp only [f', Nat.cast_add, Nat.cast_one]; ring
  have hi1 := (integrable_pow_mul_exp_neg_sq k).const_mul ((k : ℝ) + 1)
  have hi2 := (integrable_pow_mul_exp_neg_sq (k + 2)).const_mul 2
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hi1.sub hi2)
    (integrable_pow_mul_exp_neg_sq (k + 1))
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hzero; linarith

private lemma integral_pow_add_two_mul_gauss1D (k : ℕ) :
    ∫ t : ℝ, t ^ (k + 2) * gauss1D t = ((k : ℝ) + 1) / 2 * ∫ t : ℝ, t ^ k * gauss1D t := by
  have heq : ∀ m : ℕ, (fun t : ℝ ↦ t ^ m * gauss1D t) =
      fun t ↦ (√Real.pi)⁻¹ * (t ^ m * Real.exp (-t ^ 2)) := fun _ ↦ funext fun _ ↦ by
    dsimp only [gauss1D]; ring
  rw [heq (k + 2), heq k, integral_const_mul, integral_const_mul,
    integral_pow_add_two_mul_exp_neg_sq]; ring

private lemma integral_sq_mul_gauss1D : ∫ t : ℝ, t ^ 2 * gauss1D t = 1 / 2 := by
  simpa using (integral_pow_add_two_mul_gauss1D 0).trans (by simp [integral_gauss1D])

private lemma integral_pow_four_mul_gauss1D : ∫ t : ℝ, t ^ 4 * gauss1D t = 3 / 4 :=
  (integral_pow_add_two_mul_gauss1D 2).trans (by rw [integral_sq_mul_gauss1D]; norm_num)

private lemma integral_pow_six_mul_gauss1D : ∫ t : ℝ, t ^ 6 * gauss1D t = 15 / 8 :=
  (integral_pow_add_two_mul_gauss1D 4).trans (by rw [integral_pow_four_mul_gauss1D]; norm_num)

/-- Every mixed monomial multiple `(∏ l, v l ^ k l) * maxwellian3D v` is integrable on `ℝ³`. -/
theorem integrable_prod_coord_pow_mul_maxwellian3D (k : Fin 3 → ℕ) :
    Integrable (fun v : R3 ↦ (∏ l : Fin 3, v l ^ k l) * maxwellian3D v) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  exact (Integrable.fintype_prod_dep (μ := fun _ ↦ volume) fun l ↦
    integrable_pow_mul_gauss1D (k l)).congr (ae_of_all _ fun _ ↦ by
      simp only [Function.comp_def, maxwellian3D_eq_prod_gauss1D, Finset.prod_mul_distrib])

/-- Every coordinate power `v i ^ k * maxwellian3D v` is Lebesgue integrable on `ℝ³`. -/
theorem integrable_coord_pow_mul_maxwellian3D (i : Fin 3) (k : ℕ) :
    Integrable (fun v : R3 ↦ v i ^ k * maxwellian3D v) volume := by
  refine (integrable_prod_coord_pow_mul_maxwellian3D (Pi.single i k)).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only; congr 1; rw [Finset.prod_eq_single i]
  · simp
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `maxwellian3D` is Lebesgue integrable on `ℝ³`. -/
theorem integrable_maxwellian3D : Integrable maxwellian3D volume := by
  simpa using integrable_coord_pow_mul_maxwellian3D 0 0

private lemma integral_prod_coord_pow_mul_maxwellian3D (k : Fin 3 → ℕ) :
    ∫ v : R3, (∏ l : Fin 3, v l ^ k l) * maxwellian3D v =
      ∏ l : Fin 3, ∫ t : ℝ, t ^ k l * gauss1D t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin 3 → ℝ ↦
      (∏ l : Fin 3, (WithLp.toLp 2 x) l ^ k l) * maxwellian3D (WithLp.toLp 2 x)) =
      fun x : Fin 3 → ℝ ↦ ∏ l : Fin 3, (x l ^ k l * gauss1D (x l)) := by
    ext x; simp only [maxwellian3D_eq_prod_gauss1D, Finset.prod_mul_distrib]
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod (fun l t ↦ t ^ k l * gauss1D t)]

private def monom3 (a b c : ℕ) (v : R3) : ℝ := v 0 ^ a * v 1 ^ b * v 2 ^ c * maxwellian3D v

private lemma integrable_monom3 (a b c : ℕ) : Integrable (monom3 a b c) volume :=
  (integrable_prod_coord_pow_mul_maxwellian3D ![a, b, c]).congr
    (ae_of_all _ fun _ ↦ by simp [monom3, Fin.prod_univ_three, mul_assoc])

private lemma integral_monom3 (a b c : ℕ) :
    ∫ v : R3, monom3 a b c v = (∫ t : ℝ, t ^ a * gauss1D t) *
      (∫ t : ℝ, t ^ b * gauss1D t) * (∫ t : ℝ, t ^ c * gauss1D t) := by
  have heq : monom3 a b c = fun v ↦ (∏ l : Fin 3, v l ^ (![a, b, c] l)) * maxwellian3D v := by
    ext v; simp [monom3, Fin.prod_univ_three, mul_assoc]
  rw [heq, integral_prod_coord_pow_mul_maxwellian3D, Fin.prod_univ_three]; simp [mul_assoc]

private lemma coord_swap_transfer (i : Fin 3) (Φ : ℝ → R3 → ℝ)
    (hU : ∀ (U : R3 ≃ₗᵢ[ℝ] R3) (t : ℝ) (v : R3), Φ t (U v) = Φ t v)
    (h0 : Integrable (fun v ↦ Φ (v 0) v) volume) :
    Integrable (fun v ↦ Φ (v i) v) volume ∧ ∫ v : R3, Φ (v i) v = ∫ v : R3, Φ (v 0) v := by
  let U : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 0)
  have hcomp : (fun v : R3 ↦ Φ ((U v) i) (U v)) = fun v ↦ Φ (v 0) v := by
    ext v; have hUi : (U v) i = v 0 := by
      simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    rw [hUi, hU U (v 0) v]
  exact ⟨(U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding).mp
    (h0.congr (ae_of_all _ fun v ↦ (congrFun hcomp v).symm)),
    (U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding _).symm.trans
      (congrArg (∫ v, · v) hcomp)⟩

private lemma integral_coord_pow_mul_maxwellian3D_eq (i : Fin 3) (r : ℕ) :
    ∫ v : R3, v i ^ r * maxwellian3D v = ∫ t : ℝ, t ^ r * gauss1D t := by
  rw [(coord_swap_transfer i (fun t v ↦ t ^ r * maxwellian3D v) (fun _ _ _ ↦ by simp)
    (integrable_coord_pow_mul_maxwellian3D 0 r)).2]
  simpa [monom3, integral_gauss1D] using integral_monom3 r 0 0

/-- The three-dimensional Maxwellian `maxwellian3D` integrates to `1` over `ℝ³`. -/
theorem integral_maxwellian3D : ∫ v : R3, maxwellian3D v = 1 := by
  simpa using (integral_coord_pow_mul_maxwellian3D_eq 0 0).trans (by simp [integral_gauss1D])

/-- First coordinate moment: `∫ v, v i * maxwellian3D v = 0`. -/
theorem integral_coord_mul_maxwellian3D (i : Fin 3) : ∫ v : R3, v i * maxwellian3D v = 0 := by
  simpa using (integral_coord_pow_mul_maxwellian3D_eq i 1).trans
    (by simpa using integral_mul_gauss1D)

/-- Second coordinate moment: `∫ v, v i ^ 2 * maxwellian3D v = 1 / 2`. -/
theorem integral_coord_sq_mul_maxwellian3D (i : Fin 3) :
    ∫ v : R3, v i ^ 2 * maxwellian3D v = 1 / 2 :=
  (integral_coord_pow_mul_maxwellian3D_eq i 2).trans integral_sq_mul_gauss1D

/-- Fourth coordinate moment: `∫ v, v i ^ 4 * maxwellian3D v = 3 / 4`. -/
theorem integral_coord_pow_four_mul_maxwellian3D (i : Fin 3) :
    ∫ v : R3, v i ^ 4 * maxwellian3D v = 3 / 4 :=
  (integral_coord_pow_mul_maxwellian3D_eq i 4).trans integral_pow_four_mul_gauss1D

/-- Sixth coordinate moment: `∫ v, v i ^ 6 * maxwellian3D v = 15 / 8`. -/
theorem integral_coord_pow_six_mul_maxwellian3D (i : Fin 3) :
    ∫ v : R3, v i ^ 6 * maxwellian3D v = 15 / 8 :=
  (integral_coord_pow_mul_maxwellian3D_eq i 6).trans integral_pow_six_mul_gauss1D

/-- Total speed-squared moment: `∫ v, ‖v‖ ^ 2 * maxwellian3D v = 3 / 2`. -/
theorem integral_norm_sq_mul_maxwellian3D : ∫ v : R3, ‖v‖ ^ 2 * maxwellian3D v = 3 / 2 := by
  have heq : (fun v : R3 ↦ ‖v‖ ^ 2 * maxwellian3D v) =
      fun v ↦ ∑ i : Fin 3, v i ^ 2 * maxwellian3D v := by
    ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_coord_pow_mul_maxwellian3D i 2]
  simp [integral_coord_sq_mul_maxwellian3D]; norm_num

private lemma integrable_and_integral_lin3 (c0 c1 c2 : ℝ) (f0 f1 f2 : R3 → ℝ)
    (h0 : Integrable f0 volume) (h1 : Integrable f1 volume) (h2 : Integrable f2 volume) :
    Integrable (fun v ↦ c0 * f0 v + c1 * f1 v + c2 * f2 v) volume ∧
      ∫ v, (c0 * f0 v + c1 * f1 v + c2 * f2 v) =
        c0 * (∫ v, f0 v) + c1 * (∫ v, f1 v) + c2 * (∫ v, f2 v) := by
  have hc0 : Integrable (fun v ↦ c0 * f0 v) volume := h0.const_mul c0
  have hc1 : Integrable (fun v ↦ c1 * f1 v) volume := h1.const_mul c1
  have hc2 : Integrable (fun v ↦ c2 * f2 v) volume := h2.const_mul c2
  have h01 : Integrable (fun v ↦ c0 * f0 v + c1 * f1 v) volume := hc0.add hc1
  exact ⟨h01.add hc2, by rw [integral_add h01 hc2, integral_add hc0 hc1, integral_const_mul,
    integral_const_mul, integral_const_mul]⟩

/-- Second-order covariance moment: `∫ v, v i * v j * maxwellian3D v = if i = j then 1/2 else 0`. -/
theorem integral_coord_mul_coord_mul_maxwellian3D (i j : Fin 3) :
    ∫ v : R3, v i * v j * maxwellian3D v = if i = j then 1 / 2 else 0 := by
  by_cases hij : i = j
  · subst hij; simpa [sq] using integral_coord_sq_mul_maxwellian3D i
  · simp only [hij, ↓reduceIte]
    have heq : (fun v : R3 ↦ v i * v j * maxwellian3D v) = fun v ↦
        (∏ l : Fin 3, v l ^ ((if l = i then 1 else 0) + (if l = j then 1 else 0))) *
          maxwellian3D v := by
      ext v; congr 1
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Fin.prod_univ_three] <;> ring
    rw [heq, integral_prod_coord_pow_mul_maxwellian3D, Fin.prod_univ_three]
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [pow_one, integral_mul_gauss1D]

private lemma integral_odd_eq_zero {g : R3 → ℝ} (hodd : ∀ v, g (-v) = -g v) : ∫ v, g v = 0 := by
  let U : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
  have hmp : ∫ v, g (U v) = ∫ v, g v :=
    U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding g
  have hneg : ∫ v, g (U v) = -∫ v, g v := by
    change ∫ v, g (-v) = -∫ v, g v; simp_rw [hodd, integral_neg]
  linarith

/-- First Burnett moment vanishes by oddness: `∫ v, v i * B v * maxwellian3D v = 0`. -/
theorem integral_coord_mul_burnettThermalFactor_mul_maxwellian3D (i : Fin 3) :
    ∫ v : R3, v i * burnettThermalFactor v * maxwellian3D v = 0 :=
  integral_odd_eq_zero fun _ ↦ by simp

private lemma burnett_sq_zero_decomp :
    Integrable (fun v : R3 ↦ v 0 ^ 2 * burnettThermalFactor v * maxwellian3D v) volume ∧
      ∫ v : R3, v 0 ^ 2 * burnettThermalFactor v * maxwellian3D v = 0 := by
  obtain ⟨hiA, heA⟩ := integrable_and_integral_lin3 1 1 1 (monom3 4 0 0) (monom3 2 2 0)
    (monom3 2 0 2) (integrable_monom3 4 0 0) (integrable_monom3 2 2 0) (integrable_monom3 2 0 2)
  have hiB := (integrable_monom3 2 0 0).const_mul (5 / 2)
  have heq : (fun v : R3 ↦ v 0 ^ 2 * burnettThermalFactor v * maxwellian3D v) = fun v ↦
      (1 * monom3 4 0 0 v + 1 * monom3 2 2 0 v + 1 * monom3 2 0 2 v) -
      (5 / 2 : ℝ) * monom3 2 0 0 v := by
    ext v; simp only [monom3, burnettThermalFactor_def, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]; ring
  refine ⟨(hiA.sub hiB).congr (ae_of_all _ fun v ↦ (congrFun heq v).symm), ?_⟩
  rw [heq, integral_sub hiA hiB, heA, integral_const_mul]; simp_rw [integral_monom3]
  simp only [pow_zero, one_mul, integral_gauss1D, integral_sq_mul_gauss1D,
    integral_pow_four_mul_gauss1D]; norm_num

private lemma integrable_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D (i : Fin 3) :
    Integrable (fun v : R3 ↦ v i ^ 2 * burnettThermalFactor v * maxwellian3D v) volume :=
  (coord_swap_transfer i (fun t v ↦ t ^ 2 * burnettThermalFactor v * maxwellian3D v)
    (fun _ _ _ ↦ by simp) burnett_sq_zero_decomp.1).1

/-- Burnett orthogonality: `∫ v, v i ^ 2 * burnettThermalFactor v * maxwellian3D v = 0`. -/
theorem integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D (i : Fin 3) :
    ∫ v : R3, v i ^ 2 * burnettThermalFactor v * maxwellian3D v = 0 :=
  (coord_swap_transfer i (fun t v ↦ t ^ 2 * burnettThermalFactor v * maxwellian3D v)
    (fun _ _ _ ↦ by simp) burnett_sq_zero_decomp.1).2.trans burnett_sq_zero_decomp.2

private lemma burnett_sq_sq_zero_decomp :
    Integrable (fun v : R3 ↦ v 0 ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v) volume ∧
      ∫ v : R3, v 0 ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v = 5 / 4 := by
  obtain ⟨hi1, he1⟩ := integrable_and_integral_lin3 1 2 2 (monom3 6 0 0) (monom3 4 2 0)
    (monom3 4 0 2) (integrable_monom3 6 0 0) (integrable_monom3 4 2 0) (integrable_monom3 4 0 2)
  obtain ⟨hi2, he2⟩ := integrable_and_integral_lin3 (-5) 1 1 (monom3 4 0 0) (monom3 2 4 0)
    (monom3 2 0 4) (integrable_monom3 4 0 0) (integrable_monom3 2 4 0) (integrable_monom3 2 0 4)
  obtain ⟨hi3, he3⟩ := integrable_and_integral_lin3 2 (-5) (-5) (monom3 2 2 2) (monom3 2 2 0)
    (monom3 2 0 2) (integrable_monom3 2 2 2) (integrable_monom3 2 2 0) (integrable_monom3 2 0 2)
  have hi12 : Integrable (fun v : R3 ↦
      (1 * monom3 6 0 0 v + 2 * monom3 4 2 0 v + 2 * monom3 4 0 2 v) +
      ((-5) * monom3 4 0 0 v + 1 * monom3 2 4 0 v + 1 * monom3 2 0 4 v)) volume := hi1.add hi2
  obtain ⟨hitot, hetot⟩ := integrable_and_integral_lin3 1 1 (25 / 4) _ _ (monom3 2 0 0)
    hi12 hi3 (integrable_monom3 2 0 0)
  have heq : (fun v : R3 ↦ v 0 ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v) = fun v ↦
      1 * ((1 * monom3 6 0 0 v + 2 * monom3 4 2 0 v + 2 * monom3 4 0 2 v) +
        ((-5) * monom3 4 0 0 v + 1 * monom3 2 4 0 v + 1 * monom3 2 0 4 v)) +
      1 * (2 * monom3 2 2 2 v + (-5) * monom3 2 2 0 v + (-5) * monom3 2 0 2 v) +
      (25 / 4 : ℝ) * monom3 2 0 0 v := by
    ext v; simp only [monom3, burnettThermalFactor_def, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]; ring
  refine ⟨hitot.congr (ae_of_all _ fun v ↦ (congrFun heq v).symm), ?_⟩
  rw [heq, hetot, integral_add hi1 hi2, he1, he2, he3]; simp_rw [integral_monom3]
  simp only [pow_zero, one_mul, integral_gauss1D, integral_sq_mul_gauss1D,
    integral_pow_four_mul_gauss1D, integral_pow_six_mul_gauss1D]; norm_num

private lemma integrable_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D (i : Fin 3) :
    Integrable (fun v : R3 ↦ v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v) volume :=
  (coord_swap_transfer i (fun t v ↦ t ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v)
    (fun _ _ _ ↦ by simp) burnett_sq_sq_zero_decomp.1).1

/-- Burnett thermal square norm: `∫ v, v i ^ 2 * B v ^ 2 * maxwellian3D v = 5 / 4`. -/
theorem integral_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D (i : Fin 3) :
    ∫ v : R3, v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v = 5 / 4 :=
  (coord_swap_transfer i (fun t v ↦ t ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v)
    (fun _ _ _ ↦ by simp) burnett_sq_sq_zero_decomp.1).2.trans burnett_sq_sq_zero_decomp.2

end Moments

/-! ### 3. Axial velocity moments and linearized Shakhov S-model collision operator -/

section Shakhov

/-- The `i`-th axial flow (momentum) velocity moment `∫ v, v i * h v` on `ℝ³`. -/
def axialFlowMoment (i : Fin 3) (h : R3 → ℝ) : ℝ := ∫ v, v i * h v

/-- Unfolding lemma for `axialFlowMoment`. -/
theorem axialFlowMoment_def (i : Fin 3) (h : R3 → ℝ) : axialFlowMoment i h = ∫ v, v i * h v := by
  rw [axialFlowMoment]

@[simp, grind =] theorem axialFlowMoment_zero (i : Fin 3) :
    axialFlowMoment i (0 : R3 → ℝ) = 0 := by simp [axialFlowMoment_def]

@[simp, grind =] theorem axialFlowMoment_maxwellian3D (i : Fin 3) :
    axialFlowMoment i maxwellian3D = 0 := integral_coord_mul_maxwellian3D i

private lemma axialFlowMoment_const_mul (i : Fin 3) (c : ℝ) (h : R3 → ℝ) :
    axialFlowMoment i (fun v ↦ c * h v) = c * axialFlowMoment i h := by
  simp only [axialFlowMoment_def,
    show (fun v : R3 ↦ v i * (c * h v)) = fun v ↦ c * (v i * h v) from funext fun _ ↦ by ring,
    integral_const_mul]

private lemma axialFlowMoment_add {i : Fin 3} {h₁ h₂ : R3 → ℝ}
    (hh₁ : Integrable (fun v ↦ v i * h₁ v) volume)
    (hh₂ : Integrable (fun v ↦ v i * h₂ v) volume) :
    axialFlowMoment i (fun v ↦ h₁ v + h₂ v) = axialFlowMoment i h₁ + axialFlowMoment i h₂ := by
  simp only [axialFlowMoment_def, mul_add]; exact integral_add hh₁ hh₂

private lemma axialFlowMoment_comp_neg (i : Fin 3) (h : R3 → ℝ) :
    axialFlowMoment i (fun w ↦ h (-w)) = -axialFlowMoment i h := by
  let U : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
  rw [axialFlowMoment_def, axialFlowMoment_def,
    ← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (fun v ↦ v i * h (-v))]
  change ∫ v, (-v) i * h (- -v) = -∫ v, v i * h v; simp [integral_neg]

/-- The `i`-th axial heat-flux velocity moment `∫ v, v i * burnettThermalFactor v * h v` on `ℝ³`. -/
def axialHeatMoment (i : Fin 3) (h : R3 → ℝ) : ℝ := ∫ v, v i * burnettThermalFactor v * h v

/-- Unfolding lemma for `axialHeatMoment`. -/
theorem axialHeatMoment_def (i : Fin 3) (h : R3 → ℝ) :
    axialHeatMoment i h = ∫ v, v i * burnettThermalFactor v * h v := by rw [axialHeatMoment]

@[simp, grind =] theorem axialHeatMoment_zero (i : Fin 3) :
    axialHeatMoment i (0 : R3 → ℝ) = 0 := by simp [axialHeatMoment_def]

@[simp, grind =] theorem axialHeatMoment_maxwellian3D (i : Fin 3) :
    axialHeatMoment i maxwellian3D = 0 := integral_coord_mul_burnettThermalFactor_mul_maxwellian3D i

private lemma axialHeatMoment_const_mul (i : Fin 3) (c : ℝ) (h : R3 → ℝ) :
    axialHeatMoment i (fun v ↦ c * h v) = c * axialHeatMoment i h := by
  simp only [axialHeatMoment_def,
    show (fun v : R3 ↦ v i * burnettThermalFactor v * (c * h v)) =
      fun v ↦ c * (v i * burnettThermalFactor v * h v) from funext fun _ ↦ by ring,
    integral_const_mul]

private lemma axialHeatMoment_add {i : Fin 3} {h₁ h₂ : R3 → ℝ}
    (hh₁ : Integrable (fun v ↦ v i * burnettThermalFactor v * h₁ v) volume)
    (hh₂ : Integrable (fun v ↦ v i * burnettThermalFactor v * h₂ v) volume) :
    axialHeatMoment i (fun v ↦ h₁ v + h₂ v) = axialHeatMoment i h₁ + axialHeatMoment i h₂ := by
  simp only [axialHeatMoment_def, mul_add]; exact integral_add hh₁ hh₂

private lemma axialHeatMoment_comp_neg (i : Fin 3) (h : R3 → ℝ) :
    axialHeatMoment i (fun w ↦ h (-w)) = -axialHeatMoment i h := by
  let U : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
  rw [axialHeatMoment_def, axialHeatMoment_def, ← U.measurePreserving.integral_comp
    U.toHomeomorph.measurableEmbedding (fun v ↦ v i * burnettThermalFactor v * h (-v))]
  change ∫ v, (-v) i * burnettThermalFactor (-v) * h (- -v) =
    -∫ v, v i * burnettThermalFactor v * h v; simp [integral_neg]

/-- Axial flow moment of `v ↦ v i * maxwellian3D v` equals `1 / 2`. -/
theorem axialFlowMoment_coord_mul_maxwellian3D (i : Fin 3) :
    axialFlowMoment i (fun v ↦ v i * maxwellian3D v) = 1 / 2 := by
  rw [axialFlowMoment_def, show (fun v : R3 ↦ v i * (v i * maxwellian3D v)) =
      fun v ↦ v i ^ 2 * maxwellian3D v from funext fun _ ↦ by ring]
  exact integral_coord_sq_mul_maxwellian3D i

/-- Axial heat moment of `v ↦ v i * maxwellian3D v` vanishes. -/
theorem axialHeatMoment_coord_mul_maxwellian3D (i : Fin 3) :
    axialHeatMoment i (fun v ↦ v i * maxwellian3D v) = 0 := by
  rw [axialHeatMoment_def,
    show (fun v : R3 ↦ v i * burnettThermalFactor v * (v i * maxwellian3D v)) =
      fun v ↦ v i ^ 2 * burnettThermalFactor v * maxwellian3D v from funext fun _ ↦ by ring]
  exact integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D i

/-- Axial flow moment of `v ↦ v i * burnettThermalFactor v * maxwellian3D v` vanishes. -/
theorem axialFlowMoment_burnett_mul_maxwellian3D (i : Fin 3) :
    axialFlowMoment i (fun v ↦ v i * burnettThermalFactor v * maxwellian3D v) = 0 := by
  rw [axialFlowMoment_def,
    show (fun v : R3 ↦ v i * (v i * burnettThermalFactor v * maxwellian3D v)) =
      fun v ↦ v i ^ 2 * burnettThermalFactor v * maxwellian3D v from funext fun _ ↦ by ring]
  exact integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D i

/-- Axial heat moment of `v ↦ v i * burnettThermalFactor v * maxwellian3D v` equals `5 / 4`. -/
theorem axialHeatMoment_burnett_mul_maxwellian3D (i : Fin 3) :
    axialHeatMoment i (fun v ↦ v i * burnettThermalFactor v * maxwellian3D v) = 5 / 4 := by
  rw [axialHeatMoment_def,
    show (fun v : R3 ↦
        v i * burnettThermalFactor v * (v i * burnettThermalFactor v * maxwellian3D v)) =
      fun v ↦ v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v from funext fun _ ↦ by ring]
  exact integral_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D i

/-- The general-Prandtl linearized Shakhov S-model collision operator along coordinate axis `i`. -/
def shakhovCollisionPr (Pr δ : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) : ℝ :=
  δ * (2 * axialFlowMoment i h * v i * maxwellian3D v +
    (4 / 5) * (1 - Pr) * axialHeatMoment i h * v i * burnettThermalFactor v * maxwellian3D v - h v)

/-- Unfolding lemma for `shakhovCollisionPr`. -/
theorem shakhovCollisionPr_def (Pr δ : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollisionPr Pr δ i h v = δ * (2 * axialFlowMoment i h * v i * maxwellian3D v +
      (4 / 5) * (1 - Pr) * axialHeatMoment i h * v i * burnettThermalFactor v * maxwellian3D v -
      h v) := by rw [shakhovCollisionPr]

/-- The monatomic (`Pr = 2 / 3`) linearized Shakhov S-model collision operator along axis `i`. -/
def shakhovCollision (δ : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) : ℝ :=
  δ * (2 * axialFlowMoment i h * v i * maxwellian3D v +
    (4 / 15) * axialHeatMoment i h * v i * burnettThermalFactor v * maxwellian3D v - h v)

/-- Unfolding lemma for `shakhovCollision`. -/
theorem shakhovCollision_def (δ : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollision δ i h v = δ * (2 * axialFlowMoment i h * v i * maxwellian3D v +
      (4 / 15) * axialHeatMoment i h * v i * burnettThermalFactor v * maxwellian3D v - h v) := by
  rw [shakhovCollision]

/-- The monatomic Shakhov operator `shakhovCollision` is `shakhovCollisionPr` at `Pr = 2 / 3`. -/
theorem shakhovCollision_eq_shakhovCollisionPr (δ : ℝ) (i : Fin 3) (h : R3 → ℝ) :
    shakhovCollision δ i h = shakhovCollisionPr (2 / 3) δ i h := by
  ext v; rw [shakhovCollision_def, shakhovCollisionPr_def]; ring

@[simp, grind =] theorem shakhovCollision_zero_right (δ : ℝ) (i : Fin 3) (v : R3) :
    shakhovCollision δ i (0 : R3 → ℝ) v = 0 := by simp [shakhovCollision_def]

@[simp, grind =] theorem shakhovCollision_zero_rate (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollision 0 i h v = 0 := by simp [shakhovCollision_def]

private lemma shakhovCollisionPr_const_mul (Pr δ c : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollisionPr Pr δ i (fun w ↦ c * h w) v = c * shakhovCollisionPr Pr δ i h v := by
  rw [shakhovCollisionPr_def, shakhovCollisionPr_def, axialFlowMoment_const_mul,
    axialHeatMoment_const_mul]; ring

private lemma shakhovCollisionPr_add {Pr δ : ℝ} {i : Fin 3} {h₁ h₂ : R3 → ℝ}
    (hf₁ : Integrable (fun w ↦ w i * h₁ w) volume) (hf₂ : Integrable (fun w ↦ w i * h₂ w) volume)
    (hq₁ : Integrable (fun w ↦ w i * burnettThermalFactor w * h₁ w) volume)
    (hq₂ : Integrable (fun w ↦ w i * burnettThermalFactor w * h₂ w) volume) (v : R3) :
    shakhovCollisionPr Pr δ i (fun w ↦ h₁ w + h₂ w) v =
      shakhovCollisionPr Pr δ i h₁ v + shakhovCollisionPr Pr δ i h₂ v := by
  rw [shakhovCollisionPr_def, shakhovCollisionPr_def, shakhovCollisionPr_def,
    axialFlowMoment_add hf₁ hf₂, axialHeatMoment_add hq₁ hq₂]; ring

private lemma shakhovCollisionPr_comp_neg (Pr δ : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollisionPr Pr δ i (fun w ↦ h (-w)) v = shakhovCollisionPr Pr δ i h (-v) := by
  rw [shakhovCollisionPr_def, shakhovCollisionPr_def, axialFlowMoment_comp_neg,
    axialHeatMoment_comp_neg]
  simp only [PiLp.neg_apply, maxwellian3D_neg, burnettThermalFactor_neg]; ring

/-- Scalar homogeneity of `shakhovCollision`. -/
theorem shakhovCollision_const_mul (δ c : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollision δ i (fun w ↦ c * h w) v = c * shakhovCollision δ i h v := by
  simp only [shakhovCollision_eq_shakhovCollisionPr]
  exact shakhovCollisionPr_const_mul (2 / 3) δ c i h v

/-- Additivity of `shakhovCollision` for perturbations with integrable axial moments. -/
theorem shakhovCollision_add {δ : ℝ} {i : Fin 3} {h₁ h₂ : R3 → ℝ}
    (hf₁ : Integrable (fun w ↦ w i * h₁ w) volume) (hf₂ : Integrable (fun w ↦ w i * h₂ w) volume)
    (hq₁ : Integrable (fun w ↦ w i * burnettThermalFactor w * h₁ w) volume)
    (hq₂ : Integrable (fun w ↦ w i * burnettThermalFactor w * h₂ w) volume) (v : R3) :
    shakhovCollision δ i (fun w ↦ h₁ w + h₂ w) v =
      shakhovCollision δ i h₁ v + shakhovCollision δ i h₂ v := by
  simp only [shakhovCollision_eq_shakhovCollisionPr]
  exact shakhovCollisionPr_add hf₁ hf₂ hq₁ hq₂ v

/-- Velocity-reversal equivariance of `shakhovCollision`. -/
theorem shakhovCollision_comp_neg (δ : ℝ) (i : Fin 3) (h : R3 → ℝ) (v : R3) :
    shakhovCollision δ i (fun w ↦ h (-w)) v = shakhovCollision δ i h (-v) := by
  simp only [shakhovCollision_eq_shakhovCollisionPr]
  exact shakhovCollisionPr_comp_neg (2 / 3) δ i h v

/-- Axial momentum conservation for the general-Prandtl Shakhov operator `shakhovCollisionPr`. -/
theorem axialFlowMoment_shakhovCollisionPr (Pr δ : ℝ) {i : Fin 3} {h : R3 → ℝ}
    (hh : Integrable (fun v ↦ v i * h v) volume) :
    axialFlowMoment i (shakhovCollisionPr Pr δ i h) = 0 := by
  obtain ⟨_, heval⟩ := integrable_and_integral_lin3 (δ * 2 * axialFlowMoment i h)
    (δ * (4 / 5) * (1 - Pr) * axialHeatMoment i h) (-δ) (fun v ↦ v i ^ 2 * maxwellian3D v)
    (fun v ↦ v i ^ 2 * burnettThermalFactor v * maxwellian3D v) (fun v ↦ v i * h v)
    (integrable_coord_pow_mul_maxwellian3D i 2)
    (integrable_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D i) hh
  have heq : (fun v : R3 ↦ v i * shakhovCollisionPr Pr δ i h v) = fun v ↦
      (δ * 2 * axialFlowMoment i h) * (v i ^ 2 * maxwellian3D v) +
      (δ * (4 / 5) * (1 - Pr) * axialHeatMoment i h) *
        (v i ^ 2 * burnettThermalFactor v * maxwellian3D v) + (-δ) * (v i * h v) := by
    ext v; rw [shakhovCollisionPr_def]; ring
  rw [axialFlowMoment_def, heq, heval, integral_coord_sq_mul_maxwellian3D,
    integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D, ← axialFlowMoment_def]; ring

/-- Axial momentum conservation for the monatomic Shakhov operator `shakhovCollision`. -/
theorem axialFlowMoment_shakhovCollision (δ : ℝ) {i : Fin 3} {h : R3 → ℝ}
    (hh : Integrable (fun v ↦ v i * h v) volume) :
    axialFlowMoment i (shakhovCollision δ i h) = 0 :=
  shakhovCollision_eq_shakhovCollisionPr δ i h ▸ axialFlowMoment_shakhovCollisionPr (2 / 3) δ hh

/-- Axial heat-flux relaxation for `shakhovCollisionPr`: rate `-Pr * δ`. -/
theorem axialHeatMoment_shakhovCollisionPr (Pr δ : ℝ) {i : Fin 3} {h : R3 → ℝ}
    (hh : Integrable (fun v ↦ v i * burnettThermalFactor v * h v) volume) :
    axialHeatMoment i (shakhovCollisionPr Pr δ i h) = -Pr * δ * axialHeatMoment i h := by
  obtain ⟨_, heval⟩ := integrable_and_integral_lin3 (δ * 2 * axialFlowMoment i h)
    (δ * (4 / 5) * (1 - Pr) * axialHeatMoment i h) (-δ)
    (fun v ↦ v i ^ 2 * burnettThermalFactor v * maxwellian3D v)
    (fun v ↦ v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v)
    (fun v ↦ v i * burnettThermalFactor v * h v)
    (integrable_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D i)
    (integrable_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D i) hh
  have heq : (fun v : R3 ↦ v i * burnettThermalFactor v * shakhovCollisionPr Pr δ i h v) = fun v ↦
      (δ * 2 * axialFlowMoment i h) * (v i ^ 2 * burnettThermalFactor v * maxwellian3D v) +
      (δ * (4 / 5) * (1 - Pr) * axialHeatMoment i h) *
        (v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v) +
      (-δ) * (v i * burnettThermalFactor v * h v) := by ext v; rw [shakhovCollisionPr_def]; ring
  rw [axialHeatMoment_def, heq, heval, integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D,
    integral_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D, ← axialHeatMoment_def]; ring

/-- Axial heat-flux relaxation for `shakhovCollision` (`Pr = 2 / 3`): rate `-(2 / 3) * δ`. -/
theorem axialHeatMoment_shakhovCollision (δ : ℝ) {i : Fin 3} {h : R3 → ℝ}
    (hh : Integrable (fun v ↦ v i * burnettThermalFactor v * h v) volume) :
    axialHeatMoment i (shakhovCollision δ i h) = -(2 / 3) * δ * axialHeatMoment i h := by
  rw [shakhovCollision_eq_shakhovCollisionPr, axialHeatMoment_shakhovCollisionPr (2 / 3) δ hh]

/-! ### 4. Weighted $L^2(f_{\mathrm{eq}}^{-1})$ symmetry, Bessel bound, and dissipativity -/

private lemma integrable_mul_of_integrable_sq_div_maxwellian3D {w h : R3 → ℝ}
    (hw_meas : AEStronglyMeasurable w volume)
    (hw_int : Integrable (fun v ↦ w v ^ 2 * maxwellian3D v) volume)
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    Integrable (fun v ↦ w v * h v) volume := by
  refine ((hw_int.add hh_int).const_mul (1 / 2)).mono' (hw_meas.mul hh_meas)
    (ae_of_all _ fun v ↦ ?_)
  have hm : 0 < maxwellian3D v := maxwellian3D_pos v
  have hsq : 0 ≤ (|w v| * maxwellian3D v - |h v|) ^ 2 / (2 * maxwellian3D v) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid : (1 / 2 : ℝ) * (w v ^ 2 * maxwellian3D v + h v ^ 2 / maxwellian3D v) - |w v * h v| =
      (|w v| * maxwellian3D v - |h v|) ^ 2 / (2 * maxwellian3D v) := by
    have hm_ne : maxwellian3D v ≠ 0 := hm.ne'
    rw [abs_mul]; field_simp; nlinarith [sq_abs (w v), sq_abs (h v)]
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; linarith

private lemma integrable_coord_mul_of_sq_div {i : Fin 3} {h : R3 → ℝ}
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    Integrable (fun v ↦ v i * h v) volume :=
  integrable_mul_of_integrable_sq_div_maxwellian3D
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (integrable_coord_pow_mul_maxwellian3D i 2) hh_meas hh_int

private lemma integrable_coord_burnett_mul_of_sq_div {i : Fin 3} {h : R3 → ℝ}
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    Integrable (fun v ↦ v i * burnettThermalFactor v * h v) volume :=
  integrable_mul_of_integrable_sq_div_maxwellian3D
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      continuous_burnettThermalFactor).aestronglyMeasurable
    ((integrable_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D i).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)) hh_meas hh_int

private lemma integrable_mul_div_maxwellian3D {g h : R3 → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun v ↦ g v ^ 2 / maxwellian3D v) volume)
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    Integrable (fun v ↦ g v * h v / maxwellian3D v) volume :=
  (integrable_mul_of_integrable_sq_div_maxwellian3D
    (hg_meas.mul
      (continuous_maxwellian3D.inv₀ fun v ↦ (maxwellian3D_pos v).ne').aestronglyMeasurable)
    (hg_int.congr (ae_of_all _ fun v ↦ by
      have hm_ne : maxwellian3D v ≠ 0 := (maxwellian3D_pos v).ne'
      dsimp only [Pi.mul_apply, Pi.inv_apply]; field_simp)) hh_meas hh_int).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply, Pi.inv_apply]; ring)

private lemma weighted_pairing_decomp (Pr δ : ℝ) {i : Fin 3} {g h : R3 → ℝ}
    (hg_m : AEStronglyMeasurable g volume) (hg_i : Integrable (fun v ↦ g v ^ 2 / maxwellian3D v))
    (hh_m : AEStronglyMeasurable h volume) (hh_i : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v)) :
    ∫ v, g v * shakhovCollisionPr Pr δ i h v / maxwellian3D v =
      δ * (2 * axialFlowMoment i g * axialFlowMoment i h +
        (4 / 5) * (1 - Pr) * axialHeatMoment i g * axialHeatMoment i h -
        ∫ v, g v * h v / maxwellian3D v) := by
  obtain ⟨_, heval⟩ := integrable_and_integral_lin3 (δ * 2 * axialFlowMoment i h)
    (δ * (4 / 5) * (1 - Pr) * axialHeatMoment i h) (-δ) (fun v ↦ v i * g v)
    (fun v ↦ v i * burnettThermalFactor v * g v) (fun v ↦ g v * h v / maxwellian3D v)
    (integrable_coord_mul_of_sq_div hg_m hg_i) (integrable_coord_burnett_mul_of_sq_div hg_m hg_i)
    (integrable_mul_div_maxwellian3D hg_m hg_i hh_m hh_i)
  have heq : (fun v : R3 ↦ g v * shakhovCollisionPr Pr δ i h v / maxwellian3D v) = fun v ↦
      (δ * 2 * axialFlowMoment i h) * (v i * g v) +
      (δ * (4 / 5) * (1 - Pr) * axialHeatMoment i h) * (v i * burnettThermalFactor v * g v) +
      (-δ) * (g v * h v / maxwellian3D v) := by
    ext v; have hm_ne : maxwellian3D v ≠ 0 := (maxwellian3D_pos v).ne'
    rw [shakhovCollisionPr_def]; field_simp; ring
  rw [heq, heval, ← axialFlowMoment_def, ← axialHeatMoment_def]; ring

/-- Symmetry of `shakhovCollisionPr` in the weighted $L^2(f_{\mathrm{eq}}^{-1})$ inner product. -/
theorem integral_mul_shakhovCollisionPr_div_maxwellian3D_comm (Pr δ : ℝ) {i : Fin 3} {g h : R3 → ℝ}
    (hg_m : AEStronglyMeasurable g volume)
    (hg_i : Integrable (fun v ↦ g v ^ 2 / maxwellian3D v) volume)
    (hh_m : AEStronglyMeasurable h volume)
    (hh_i : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    ∫ v, g v * shakhovCollisionPr Pr δ i h v / maxwellian3D v =
      ∫ v, h v * shakhovCollisionPr Pr δ i g v / maxwellian3D v := by
  rw [weighted_pairing_decomp Pr δ hg_m hg_i hh_m hh_i,
    weighted_pairing_decomp Pr δ hh_m hh_i hg_m hg_i]
  have hcomm : ∫ v, g v * h v / maxwellian3D v = ∫ v, h v * g v / maxwellian3D v := by
    congr 1; ext v; ring
  rw [hcomm]; ring

/-- Symmetry of `shakhovCollision` in the weighted $L^2(f_{\mathrm{eq}}^{-1})$ inner product. -/
theorem integral_mul_shakhovCollision_div_maxwellian3D_comm (δ : ℝ) {i : Fin 3} {g h : R3 → ℝ}
    (hg_m : AEStronglyMeasurable g volume)
    (hg_i : Integrable (fun v ↦ g v ^ 2 / maxwellian3D v) volume)
    (hh_m : AEStronglyMeasurable h volume)
    (hh_i : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    ∫ v, g v * shakhovCollision δ i h v / maxwellian3D v =
      ∫ v, h v * shakhovCollision δ i g v / maxwellian3D v := by
  simp only [shakhovCollision_eq_shakhovCollisionPr]
  exact integral_mul_shakhovCollisionPr_div_maxwellian3D_comm (2 / 3) δ hg_m hg_i hh_m hh_i

/-- Burnett Bessel inequality in weighted $L^2(f_{\mathrm{eq}}^{-1})$. -/
theorem bessel_burnett_le_integral_sq_div_maxwellian3D {i : Fin 3} {h : R3 → ℝ}
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    2 * axialFlowMoment i h ^ 2 + (4 / 5) * axialHeatMoment i h ^ 2 ≤
      ∫ v, h v ^ 2 / maxwellian3D v := by
  let a : ℝ := 2 * axialFlowMoment i h
  let b : ℝ := (4 / 5) * axialHeatMoment i h
  let proj : R3 → ℝ := fun v ↦ (a * v i + b * (v i * burnettThermalFactor v)) * maxwellian3D v
  have hrem_nn : 0 ≤ ∫ v, (h v - proj v) ^ 2 / maxwellian3D v :=
    integral_nonneg fun v ↦ div_nonneg (sq_nonneg _) (maxwellian3D_nonneg v)
  obtain ⟨hi1, he1⟩ := integrable_and_integral_lin3 1 (-(2 * a)) (-(2 * b))
    (fun v ↦ h v ^ 2 / maxwellian3D v) (fun v ↦ v i * h v)
    (fun v ↦ v i * burnettThermalFactor v * h v) hh_int
    (integrable_coord_mul_of_sq_div hh_meas hh_int)
    (integrable_coord_burnett_mul_of_sq_div hh_meas hh_int)
  obtain ⟨hi2, he2⟩ := integrable_and_integral_lin3 (a ^ 2) (2 * a * b) (b ^ 2)
    (fun v ↦ v i ^ 2 * maxwellian3D v)
    (fun v ↦ v i ^ 2 * burnettThermalFactor v * maxwellian3D v)
    (fun v ↦ v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v)
    (integrable_coord_pow_mul_maxwellian3D i 2)
    (integrable_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D i)
    (integrable_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D i)
  have heq : (fun v : R3 ↦ (h v - proj v) ^ 2 / maxwellian3D v) = fun v ↦
      (1 * (h v ^ 2 / maxwellian3D v) + (-(2 * a)) * (v i * h v) +
        (-(2 * b)) * (v i * burnettThermalFactor v * h v)) +
      (a ^ 2 * (v i ^ 2 * maxwellian3D v) +
        (2 * a * b) * (v i ^ 2 * burnettThermalFactor v * maxwellian3D v) +
        b ^ 2 * (v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v)) := by
    ext v; have hm_ne : maxwellian3D v ≠ 0 := (maxwellian3D_pos v).ne'
    dsimp only [proj]; field_simp; ring
  rw [heq, integral_add hi1 hi2, he1, he2, ← axialFlowMoment_def, ← axialHeatMoment_def,
    integral_coord_sq_mul_maxwellian3D, integral_coord_sq_mul_burnettThermalFactor_mul_maxwellian3D,
    integral_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D] at hrem_nn
  dsimp only [a, b] at hrem_nn; linarith

/-- Linearized $H$-theorem / dissipativity upper bound for `shakhovCollisionPr` when `0 ≤ δ`. -/
theorem integral_mul_shakhovCollisionPr_div_maxwellian3D_le (Pr : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {i : Fin 3} {h : R3 → ℝ} (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    ∫ v, h v * shakhovCollisionPr Pr δ i h v / maxwellian3D v ≤
      -(4 / 5) * Pr * δ * axialHeatMoment i h ^ 2 := by
  have hbessel := bessel_burnett_le_integral_sq_div_maxwellian3D (i := i) hh_meas hh_int
  rw [weighted_pairing_decomp Pr δ hh_meas hh_int hh_meas hh_int]; simp_rw [← sq]; nlinarith

/-- Linearized $H$-theorem / dissipativity upper bound for `shakhovCollision` (`Pr = 2 / 3`). -/
theorem integral_mul_shakhovCollision_div_maxwellian3D_le {δ : ℝ} (hδ : 0 ≤ δ) {i : Fin 3}
    {h : R3 → ℝ} (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun v ↦ h v ^ 2 / maxwellian3D v) volume) :
    ∫ v, h v * shakhovCollision δ i h v / maxwellian3D v ≤
      -(8 / 15) * δ * axialHeatMoment i h ^ 2 := by
  simp only [shakhovCollision_eq_shakhovCollisionPr]
  linarith [integral_mul_shakhovCollisionPr_div_maxwellian3D_le (2 / 3) hδ (i := i) hh_meas hh_int]

end Shakhov

/-! ### 5. Cylindrical velocity coordinates and Lebesgue change of variables -/

section Cylindrical

/-- Cylindrical velocity parametrization `(vr, θ, vz) ↦ (vr cos θ, vr sin θ, vz)` on `ℝ³`. -/
def cylVelocity (vr θ vz : ℝ) : R3 := WithLp.toLp 2 ![vr * Real.cos θ, vr * Real.sin θ, vz]

/-- Unfolding lemma for `cylVelocity`. -/
theorem cylVelocity_def (vr θ vz : ℝ) :
    cylVelocity vr θ vz = WithLp.toLp 2 ![vr * Real.cos θ, vr * Real.sin θ, vz] := by
  rw [cylVelocity]

@[simp, grind =] theorem cylVelocity_apply_zero (vr θ vz : ℝ) :
    cylVelocity vr θ vz 0 = vr * Real.cos θ := by rw [cylVelocity_def]; rfl

@[simp, grind =] theorem cylVelocity_apply_one (vr θ vz : ℝ) :
    cylVelocity vr θ vz 1 = vr * Real.sin θ := by rw [cylVelocity_def]; rfl

@[simp, grind =] theorem cylVelocity_apply_two (vr θ vz : ℝ) : cylVelocity vr θ vz 2 = vz := by
  rw [cylVelocity_def]; rfl

/-- Squared Euclidean speed in cylindrical velocity coordinates: `vr ^ 2 + vz ^ 2`. -/
@[simp, grind =] theorem norm_sq_cylVelocity (vr θ vz : ℝ) :
    ‖cylVelocity vr θ vz‖ ^ 2 = vr ^ 2 + vz ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cylVelocity_apply_zero,
    cylVelocity_apply_one, cylVelocity_apply_two]
  linear_combination vr ^ 2 * Real.cos_sq_add_sin_sq θ

@[simp, grind =] theorem maxwellian3D_cylVelocity (vr θ vz : ℝ) :
    maxwellian3D (cylVelocity vr θ vz) =
      (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * Real.exp (-(vr ^ 2 + vz ^ 2)) := by
  rw [maxwellian3D_def, norm_sq_cylVelocity]

@[simp, grind =] theorem burnettThermalFactor_cylVelocity (vr θ vz : ℝ) :
    burnettThermalFactor (cylVelocity vr θ vz) = vr ^ 2 + vz ^ 2 - 5 / 2 := by
  rw [burnettThermalFactor_def, norm_sq_cylVelocity]

/-- `cylVelocity` is `2 * π`-periodic in the azimuthal angle `θ`. -/
theorem cylVelocity_add_two_pi (vr θ vz : ℝ) :
    cylVelocity vr (θ + 2 * Real.pi) vz = cylVelocity vr θ vz := by
  ext j; fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private def axialPlaneEquiv : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_axialPlaneEquiv :
    MeasurePreserving axialPlaneEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans <|
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans <|
      MeasurePreserving.prod (MeasurePreserving.id volume) (volume_preserving_finTwoArrow ℝ)

private lemma axialPlaneEquiv_symm_polarCoord_symm (vz : ℝ) (p : ℝ × ℝ) :
    axialPlaneEquiv.symm (vz, polarCoord.symm p) = cylVelocity p.1 p.2 vz := by
  rw [polarCoord_symm_apply, cylVelocity_def]
  apply axialPlaneEquiv.injective; rw [axialPlaneEquiv.apply_symm_apply]; rfl

private lemma continuous_cylVelocity_uncurry :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylVelocity p.1.1 p.1.2 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    fun_prop

private lemma lintegral_cylVelocity_eq (G : R3 → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ vz : ℝ, ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * G (cylVelocity p.1 p.2 vz) =
      ∫⁻ v : R3, G v := by
  have h1 : ∀ vz : ℝ, ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * G (cylVelocity p.1 p.2 vz) =
      ∫⁻ q : ℝ × ℝ, G (axialPlaneEquiv.symm (vz, q)) := fun vz ↦ by
    simp_rw [← axialPlaneEquiv_symm_polarCoord_symm, ← smul_eq_mul]
    exact lintegral_comp_polarCoord_symm fun q ↦ G (axialPlaneEquiv.symm (vz, q))
  simp_rw [h1]
  have hmeas_symm : Measurable fun z : ℝ × (ℝ × ℝ) ↦ G (axialPlaneEquiv.symm z) :=
    hG.comp axialPlaneEquiv.symm.measurable
  rw [← lintegral_prod _ hmeas_symm.aemeasurable, ← Measure.volume_eq_prod]
  exact measurePreserving_axialPlaneEquiv.symm.lintegral_comp_emb
    axialPlaneEquiv.symm.measurableEmbedding G

/-- Exact Lebesgue cylindrical velocity change-of-variables formula on `ℝ³`. -/
theorem integral_cylVelocity {F : R3 → ℝ} (hF : Integrable F volume) :
    ∫ v : R3, F v = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ vz : ℝ, ∫ vr in Set.Ioi (0 : ℝ),
      F (cylVelocity vr θ vz) * vr := by
  let F₀ : R3 → ℝ := hF.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hF_ae : F =ᵐ[volume] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_int : Integrable F₀ volume := hF.congr hF_ae
  let μr : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μθ : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  let H₀ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ F₀ (cylVelocity z.2.1 z.2.2 z.1) * z.2.1
  have hH₀_meas : StronglyMeasurable H₀ :=
    (hF₀_sm.comp_measurable (continuous_cylVelocity_uncurry.comp
      (continuous_snd.prodMk continuous_fst)).measurable).mul
      (continuous_fst.comp continuous_snd).stronglyMeasurable
  have hμ_target : volume.restrict polarCoord.target = μr.prod μθ := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hH₀_int : Integrable H₀ (volume.prod (volume.restrict polarCoord.target)) := by
    refine ⟨hH₀_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hH₀_meas.eNorm.aemeasurable]
    have hinner : ∀ vz : ℝ, ∫⁻ p in polarCoord.target, ‖H₀ (vz, p)‖ₑ =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ‖F₀ (cylVelocity p.1 p.2 vz)‖ₑ :=
      fun vz ↦ setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ by
        dsimp only [H₀]; rw [eNorm_mul, mul_comm, Real.eNorm_eq_ofReal hp.1.le]
    simp_rw [hinner]; rw [lintegral_cylVelocity_eq _ hF₀_sm.eNorm]; exact hF₀_int.hasFiniteIntegral
  have hF₀_prod : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ F₀ (axialPlaneEquiv.symm z))
      (volume.prod volume) := Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ) ▸
    (measurePreserving_axialPlaneEquiv.symm.integrable_comp_emb
      axialPlaneEquiv.symm.measurableEmbedding).mpr hF₀_int
  have hlhs : ∫ v, F v = ∫ z, H₀ z ∂(volume.prod (volume.restrict polarCoord.target)) := by
    rw [integral_congr_ae hF_ae, ← measurePreserving_axialPlaneEquiv.symm.integral_comp
      axialPlaneEquiv.symm.measurableEmbedding F₀, Measure.volume_eq_prod, integral_prod _ hF₀_prod,
      integral_prod _ hH₀_int]; congr 1; ext vz
    rw [← integral_comp_polarCoord_symm (fun q ↦ F₀ (axialPlaneEquiv.symm (vz, q)))]
    exact setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ by
      dsimp only [H₀]; rw [axialPlaneEquiv_symm_polarCoord_symm, smul_eq_mul, mul_comm]
  let K₀ : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ F₀ (cylVelocity w.2.2 w.1 w.2.1) * w.2.2
  let swapCyl : (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm).trans <|
      MeasurableEquiv.prodAssoc.symm.trans <|
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)).trans <|
          MeasurableEquiv.prodAssoc
  have hmp_swap : MeasurePreserving swapCyl (volume.prod (μr.prod μθ))
      (μθ.prod (volume.prod μr)) :=
    (MeasurePreserving.prod (MeasurePreserving.id volume) Measure.measurePreserving_swap).trans <|
      (MeasureTheory.measurePreserving_prodAssoc volume μθ μr).symm.trans <|
        (MeasurePreserving.prod Measure.measurePreserving_swap (MeasurePreserving.id μr)).trans <|
          MeasureTheory.measurePreserving_prodAssoc μθ volume μr
  have hK₀_comp : H₀ = fun z ↦ K₀ (swapCyl z) := by ext ⟨_, _, _⟩; rfl
  have hK₀_int : Integrable K₀ (μθ.prod (volume.prod μr)) := by
    rw [← hmp_swap.integrable_comp_emb swapCyl.measurableEmbedding]
    change Integrable H₀ (volume.prod (μr.prod μθ)); rwa [← hμ_target]
  have hswap_ae : ∫ z, H₀ z ∂(volume.prod (volume.restrict polarCoord.target)) =
      ∫ θ in Ioo (-Real.pi) Real.pi, ∫ vz : ℝ, ∫ vr in Ioi (0 : ℝ),
        F₀ (cylVelocity vr θ vz) * vr := by
    rw [hμ_target, hK₀_comp, hmp_swap.integral_comp swapCyl.measurableEmbedding K₀,
      integral_prod _ hK₀_int]
    exact integral_congr_ae (hK₀_int.prod_right_ae.mono fun _ hθ_int ↦ integral_prod _ hθ_int)
  let N : Set R3 := toMeasurable volume {v | F v ≠ F₀ v}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_sub : {v | F v ≠ F₀ v} ⊆ N := subset_toMeasurable _ _
  have hN_zero : volume N = 0 := (measure_toMeasurable _).trans hF_ae
  let indN : R3 → ℝ≥0∞ := N.indicator 1
  have hindN_meas : Measurable indN := measurable_const.indicator hN_meas
  let RN : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal w.2.2 * indN (cylVelocity w.2.2 w.1 w.2.1)
  have hRN_meas : Measurable RN := (ENNReal.measurable_ofReal.comp
    (measurable_snd.comp measurable_snd)).mul (hindN_meas.comp (continuous_cylVelocity_uncurry.comp
      (((continuous_snd.comp continuous_snd).prodMk continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).measurable)
  have hlin_zero : ∫⁻ θ, ∫⁻ p : ℝ × ℝ, RN (θ, p) ∂(volume.prod μr) ∂μθ = 0 := by
    have hQN : Measurable (fun z ↦ RN (swapCyl z)) := hRN_meas.comp swapCyl.measurable
    rw [← lintegral_prod _ hRN_meas.aemeasurable,
      ← hmp_swap.lintegral_comp_emb swapCyl.measurableEmbedding RN, ← hμ_target,
      lintegral_prod _ hQN.aemeasurable]
    change ∫⁻ vz : ℝ, ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * indN (cylVelocity p.1 p.2 vz) = 0
    rw [lintegral_cylVelocity_eq indN hindN_meas, lintegral_indicator_one hN_meas, hN_zero]
  have hF_eq_F₀_ae : ∀ᵐ θ ∂μθ,
      (∫ vz : ℝ, ∫ vr in Ioi (0 : ℝ), F₀ (cylVelocity vr θ vz) * vr) =
      (∫ vz : ℝ, ∫ vr in Ioi (0 : ℝ), F (cylVelocity vr θ vz) * vr) := by
    refine ((lintegral_eq_zero_iff hRN_meas.lintegral_prod_right').mp hlin_zero).mono fun θ hθ ↦ ?_
    have hMθ : Measurable (fun p : ℝ × ℝ ↦ RN (θ, p)) :=
      hRN_meas.comp (measurable_const.prodMk measurable_id)
    dsimp only [Pi.zero_apply] at hθ; rw [lintegral_prod _ hMθ.aemeasurable] at hθ
    refine integral_congr_ae (((lintegral_eq_zero_iff hMθ.lintegral_prod_right').mp hθ).mono
      fun vz hvz ↦ ?_)
    dsimp only [Pi.zero_apply] at hvz
    refine integral_congr_ae ?_
    filter_upwards [(lintegral_eq_zero_iff (hMθ.comp (measurable_const.prodMk measurable_id))).mp
      hvz, ae_restrict_mem measurableSet_Ioi] with vr hvr hvr_pos
    dsimp only [Pi.zero_apply] at hvr
    have hind0 : indN (cylVelocity vr θ vz) = 0 :=
      (mul_eq_zero.mp hvr).resolve_left (ENNReal.ofReal_pos.mpr hvr_pos).ne'
    have hEq : F (cylVelocity vr θ vz) = F₀ (cylVelocity vr θ vz) := by
      by_contra hne; simp [indN, hN_sub hne] at hind0
    rw [hEq]
  let g : ℝ → ℝ := fun θ ↦ ∫ vz : ℝ, ∫ vr in Ioi (0 : ℝ), F (cylVelocity vr θ vz) * vr
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, cylVelocity_add_two_pi]
  rw [hlhs, hswap_ae, integral_congr_ae hF_eq_F₀_ae]
  change ∫ θ in Ioo (-Real.pi) Real.pi, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hg_per.intervalIntegral_add_eq (-Real.pi) 0

end Cylindrical

/-! ### 6. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Nonzero momentum mode `v ↦ v i * maxwellian3D v` sits in `ker (shakhovCollision δ i)`. -/
theorem shakhovCollision_coord_mul_maxwellian3D (δ : ℝ) (i : Fin 3) :
    (∃ v : R3, v i * maxwellian3D v ≠ 0) ∧
      shakhovCollision δ i (fun v ↦ v i * maxwellian3D v) = 0 := by
  refine ⟨⟨EuclideanSpace.single i 1, by simp [(maxwellian3D_pos _).ne']⟩, ?_⟩
  ext v; rw [Pi.zero_apply, shakhovCollision_def, axialFlowMoment_coord_mul_maxwellian3D,
    axialHeatMoment_coord_mul_maxwellian3D]; ring

/-- Thermal Burnett eigenmode of `shakhovCollision` with eigenvalue `-(2 / 3) * δ`. -/
theorem shakhovCollision_burnett_mul_maxwellian3D (δ : ℝ) (i : Fin 3) (v : R3) :
    shakhovCollision δ i (fun w ↦ w i * burnettThermalFactor w * maxwellian3D w) v =
      -(2 / 3) * δ * (v i * burnettThermalFactor v * maxwellian3D v) := by
  rw [shakhovCollision_def, axialFlowMoment_burnett_mul_maxwellian3D,
    axialHeatMoment_burnett_mul_maxwellian3D]; ring

/-- Exact weighted dissipation rate `-(2 / 3) * δ * (5 / 4)` of the thermal Burnett mode. -/
theorem integral_burnett_mul_shakhovCollision_div_maxwellian3D (δ : ℝ) (i : Fin 3) :
    ∫ v : R3, (v i * burnettThermalFactor v * maxwellian3D v) *
        shakhovCollision δ i (fun w ↦ w i * burnettThermalFactor w * maxwellian3D w) v /
        maxwellian3D v = -(2 / 3) * δ * (5 / 4) := by
  have heq : (fun v : R3 ↦ (v i * burnettThermalFactor v * maxwellian3D v) *
        shakhovCollision δ i (fun w ↦ w i * burnettThermalFactor w * maxwellian3D w) v /
        maxwellian3D v) =
      fun v ↦ -(2 / 3) * δ * (v i ^ 2 * burnettThermalFactor v ^ 2 * maxwellian3D v) := by
    ext v; have hm_ne : maxwellian3D v ≠ 0 := (maxwellian3D_pos v).ne'
    rw [shakhovCollision_burnett_mul_maxwellian3D]; field_simp
  rw [heq, integral_const_mul, integral_coord_sq_mul_burnettThermalFactor_sq_mul_maxwellian3D]

/-- For `0 < δ`, the axial thermal mode strictly dissipates with rate `-(2/3) * δ * (5/4) < 0`. -/
theorem integral_burnett_mul_shakhovCollision_div_maxwellian3D_neg {δ : ℝ} (hδ : 0 < δ) :
    ∫ v : R3, (v 2 * burnettThermalFactor v * maxwellian3D v) *
        shakhovCollision δ 2 (fun w ↦ w 2 * burnettThermalFactor w * maxwellian3D w) v /
        maxwellian3D v < 0 := by
  rw [integral_burnett_mul_shakhovCollision_div_maxwellian3D]; linarith

/-- Sharpness of `0 ≤ δ`: for `δ < 0`, the axial thermal mode has positive quadratic form. -/
theorem integral_burnett_mul_shakhovCollision_div_maxwellian3D_pos_of_neg {δ : ℝ} (hδ : δ < 0) :
    0 < ∫ v : R3, (v 2 * burnettThermalFactor v * maxwellian3D v) *
        shakhovCollision δ 2 (fun w ↦ w 2 * burnettThermalFactor w * maxwellian3D w) v /
        maxwellian3D v := by
  rw [integral_burnett_mul_shakhovCollision_div_maxwellian3D]; linarith

end Witnesses

end KineticTransport
