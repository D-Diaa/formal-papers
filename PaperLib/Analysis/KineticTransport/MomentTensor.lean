/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.JapaneseBracketHolder
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Weighted Mass–Momentum Tensor, Determinant Lower Bound, and Kinetic Weight Calculus

Velocity moments, weighted mass–momentum tensors
$A_r[g] = \int_{\mathbb{R}^3} \langle v \rangle^r \binom{1}{v} \otimes \binom{1}{v} g(v)\,dv$
on $\mathbb{R}^3$, an explicit determinant lower bound
$\det(A_r[g]) \ge c_r F^{-2 - 4r/3} m^{6 + 4r/3}$ for $0 \le g \le F$ with
$m = \int_{\mathbb{R}^3} g\,dv$, exact Japanese-bracket gradient and Laplacian calculus for
Fokker–Planck velocity diffusion and polynomial weight conjugation, orthogonal invariance of the
velocity Laplacian including specular reflection across a hyperplane, and non-vacuity and
sharpness witnesses.

## Main declarations

- Velocity moments and weighted mass–momentum tensor: `velMoment`, `kineticLift`,
  `weightedMassMomentumTensor`, `weightedMassMomentumTensor_isHermitian`,
  `weightedMassMomentumTensor_posSemidef`, `weightedMassMomentumTensor_mono_of_le`,
  `weightedMassMomentumTensor_det_mono_of_le`, `weightedMassMomentumTensor_det_ge_unweighted`.
- Determinant lower bound: `unweightedDetConst`, `weightedDetConst`,
  `det_weightedMassMomentumTensor_zero_ge`, `det_weightedMassMomentumTensor_ge`.
- Japanese-bracket weight calculus & Fokker–Planck conjugation: `contDiff_japaneseBracket_rpow`,
  `hasGradientAt_japaneseBracket_rpow`, `gradient_japaneseBracket_rpow`,
  `norm_gradient_japaneseBracket_rpow_le`, `inner_self_gradient_japaneseBracket_rpow`,
  `inner_gradient_japaneseBracket_rpow_eq_zero`, `laplacian_japaneseBracket_rpow`,
  `laplacian_japaneseBracket_rpow_fin_three`, `abs_laplacian_japaneseBracket_rpow_le`,
  `laplacian_japaneseBracket_rpow_le_of_nonneg`, `laplacian_japaneseBracket_rpow_mul_coord`,
  `inv_mul_gradient_japaneseBracket_rpow`, `norm_inv_mul_gradient_japaneseBracket_rpow_le`,
  `mul_laplacian_inv_japaneseBracket_rpow`, `abs_mul_laplacian_inv_japaneseBracket_rpow_le`,
  `logWeightDrift`, `norm_logWeightDrift_le`, `inner_self_logWeightDrift`,
  `inner_logWeightDrift_eq_zero`, `laplacian_comp_orthogonal`, `specularReflectionEquiv`,
  `det_specularReflectionEquiv`, `japaneseBracket_specularReflectionEquiv`.
- Non-vacuity and sharpness witnesses: `unitBall_det_weightedMassMomentumTensor_pos`,
  `weightedMassMomentumTensor_zero_det`, `exists_signed_det_weightedMassMomentumTensor_neg`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology Matrix
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian MatrixOrder NNReal

namespace KineticTransport

local notation "jb" => TauCeti.PDE.japaneseBracket
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Velocity moments and weighted mass–momentum tensor on `ℝ³` -/

section MomentTensor

/-- The velocity moment `m_r[g] = ∫ v, ⟨v⟩ ^ r * g v` on `ℝ³`. -/
def velMoment (g : R3 → ℝ) (r : ℝ) : ℝ := ∫ v, jb v ^ r * g v

/-- Unfolding lemma for `velMoment`. -/
theorem velMoment_def (g : R3 → ℝ) (r : ℝ) : velMoment g r = ∫ v, jb v ^ r * g v := by
  rw [velMoment]

@[simp, grind =]
theorem velMoment_zero_fun (r : ℝ) : velMoment (fun _ ↦ (0 : ℝ)) r = 0 := by simp [velMoment_def]

@[simp, grind =]
theorem velMoment_zero_order (g : R3 → ℝ) : velMoment g 0 = ∫ v, g v := by simp [velMoment_def]

/-- The 4-vector lift `v ↦ (1, v₀, v₁, v₂)` from `ℝ³` to `Fin 4 → ℝ`. -/
def kineticLift (v : R3) : Fin 4 → ℝ := ![1, v 0, v 1, v 2]

/-- Unfolding lemma for `kineticLift`. -/
theorem kineticLift_def (v : R3) : kineticLift v = ![1, v 0, v 1, v 2] := by rw [kineticLift]

@[simp, grind =]
theorem kineticLift_zero (v : R3) : kineticLift v 0 = 1 := by rw [kineticLift_def]; rfl

@[simp, grind =]
theorem kineticLift_succ (v : R3) (i : Fin 3) : kineticLift v i.succ = v i := by
  fin_cases i <;> rw [kineticLift_def] <;> rfl

/-- Pointwise bound `|kineticLift v i| ≤ ⟨v⟩` for every `i : Fin 4` and `v ∈ ℝ³`. -/
theorem abs_kineticLift_le_japaneseBracket (v : R3) (i : Fin 4) : |kineticLift v i| ≤ jb v := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [kineticLift_zero, abs_one]; exact TauCeti.PDE.one_le_japaneseBracket v
  · rw [kineticLift_succ, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v k).trans (TauCeti.PDE.norm_le_japaneseBracket v)

private theorem continuous_kineticLift (i : Fin 4) : Continuous fun v : R3 ↦ kineticLift v i := by
  refine Fin.cases (by simp [continuous_const]) (fun k ↦ ?_) i
  simp only [kineticLift_succ]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

/-- The weighted mass–momentum tensor `A_r[g]` on `ℝ³`, with entries
`(A_r[g])_{ij} = ∫ v, ⟨v⟩ ^ r * (1, v)_i * (1, v)_j * g v`. -/
def weightedMassMomentumTensor (r : ℝ) (g : R3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ ∫ v, jb v ^ r * kineticLift v i * kineticLift v j * g v

/-- Unfolding lemma for `weightedMassMomentumTensor`. -/
theorem weightedMassMomentumTensor_def (r : ℝ) (g : R3 → ℝ) :
    weightedMassMomentumTensor r g =
      Matrix.of fun i j ↦ ∫ v, jb v ^ r * kineticLift v i * kineticLift v j * g v := by
  rw [weightedMassMomentumTensor]

@[simp, grind =]
theorem weightedMassMomentumTensor_apply (r : ℝ) (g : R3 → ℝ) (i j : Fin 4) :
    weightedMassMomentumTensor r g i j =
      ∫ v, jb v ^ r * kineticLift v i * kineticLift v j * g v := by
  rw [weightedMassMomentumTensor_def, Matrix.of_apply]

@[simp, grind =]
theorem weightedMassMomentumTensor_zero_fun (r : ℝ) :
    weightedMassMomentumTensor r (fun _ ↦ (0 : ℝ)) = 0 := by ext i j; simp

/-- The `(0, 0)` entry of `A_r[g]` is the velocity moment `m_r[g]`. -/
@[grind =]
theorem weightedMassMomentumTensor_zero_zero (r : ℝ) (g : R3 → ℝ) :
    weightedMassMomentumTensor r g 0 0 = velMoment g r := by simp [velMoment_def]

/-- Lower-order moment integrability follows from `⟨v⟩^(r+2) g ∈ L¹` for any `s ≤ r + 2`. -/
theorem integrable_japaneseBracket_rpow_mul_of_le {r s : ℝ} (hs : s ≤ r + 2)
    {g : R3 → ℝ} (hg : Integrable (fun v ↦ jb v ^ (r + 2) * g v)) :
    Integrable (fun v ↦ jb v ^ s * g v) := by
  have hmeas : AEStronglyMeasurable (fun v ↦ jb v ^ s * g v) volume := by
    refine (hg.aestronglyMeasurable.mul
      (TauCeti.PDE.continuous_japaneseBracket_rpow (s - (r + 2))).aestronglyMeasurable).congr
      (ae_of_all _ fun v ↦ ?_)
    have he : jb v ^ (r + 2) * jb v ^ (s - (r + 2)) = jb v ^ s := by
      rw [← Real.rpow_add (TauCeti.PDE.japaneseBracket_pos v), add_sub_cancel]
    dsimp only [Pi.mul_apply]; linear_combination g v * he
  refine hg.norm.mono' hmeas (ae_of_all _ fun v ↦ ?_)
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hpos.le s), abs_of_nonneg (Real.rpow_nonneg hpos.le (r + 2))]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket v) hs) (abs_nonneg _)

/-- Entrywise integrability of the weighted mass–momentum tensor from `⟨v⟩^(r+2) g ∈ L¹`. -/
theorem integrable_weightedMassMomentumTensor_entry {r : ℝ} {g : R3 → ℝ}
    (hg : Integrable (fun v ↦ jb v ^ (r + 2) * g v)) (i j : Fin 4) :
    Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v) := by
  have hg_meas : AEStronglyMeasurable (fun v ↦ jb v ^ r * g v) volume :=
    (integrable_japaneseBracket_rpow_mul_of_le (s := r) (by linarith) hg).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v)
      volume := by
    refine (((continuous_kineticLift i).aestronglyMeasurable.mul
      (continuous_kineticLift j).aestronglyMeasurable).mul hg_meas).congr
      (ae_of_all _ fun v ↦ by dsimp only [Pi.mul_apply]; ring)
  refine hg.norm.mono' hmeas (ae_of_all _ fun v ↦ ?_)
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hki := abs_kineticLift_le_japaneseBracket v i
  have hkj := abs_kineticLift_le_japaneseBracket v j
  have hsplit : jb v ^ (r + 2) = jb v ^ r * jb v * jb v := by
    rw [Real.rpow_add hpos, Real.rpow_two, sq, mul_assoc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hpos.le r),
    abs_of_nonneg (Real.rpow_nonneg hpos.le (r + 2)), hsplit]; gcongr

/-- The weighted mass–momentum tensor `A_r[g]` is symmetric (Hermitian). -/
theorem weightedMassMomentumTensor_isHermitian (r : ℝ) (g : R3 → ℝ) :
    (weightedMassMomentumTensor r g).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, weightedMassMomentumTensor_apply]
  congr 1; funext v; ring

private theorem posSemidef_outer_smul {ι : Type*} [Finite ι] {w : ℝ} (hw : 0 ≤ w) (z : ι → ℝ) :
    (Matrix.of fun i j ↦ w * z i * z j).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp only [conjTranspose_apply, star_trivial, Matrix.of_apply]; ring) fun c ↦ ?_
  have hsum : star c ⬝ᵥ ((Matrix.of fun i j ↦ w * z i * z j) *ᵥ c) = w * (∑ i, c i * z i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, sq]
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; exact mul_nonneg hw (sq_nonneg _)

private theorem posSemidef_integral_outer_sub {w₁ w₂ : R3 → ℝ} (hle : w₁ ≤ᵐ[volume] w₂)
    (hint₁ : ∀ i j, Integrable (fun v ↦ w₁ v * kineticLift v i * kineticLift v j))
    (hint₂ : ∀ i j, Integrable (fun v ↦ w₂ v * kineticLift v i * kineticLift v j)) :
    (Matrix.of fun i j ↦ ∫ v, w₁ v * kineticLift v i * kineticLift v j) ≤
      Matrix.of fun i j ↦ ∫ v, w₂ v * kineticLift v i * kineticLift v j := by
  rw [Matrix.le_iff]
  have hsub : (Matrix.of fun i j ↦ ∫ v, w₂ v * kineticLift v i * kineticLift v j) -
      (Matrix.of fun i j ↦ ∫ v, w₁ v * kineticLift v i * kineticLift v j) =
      Matrix.of fun i j ↦ ∫ v, (w₂ v - w₁ v) * kineticLift v i * kineticLift v j := by
    ext i j; rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
      ← integral_sub (hint₂ i j) (hint₁ i j)]; congr 1; funext v; ring
  rw [hsub]
  refine TauCeti.posSemidef_integral
    (M := fun v ↦ Matrix.of fun i j ↦ (w₂ v - w₁ v) * kineticLift v i * kineticLift v j)
    (hle.mono fun v hv ↦ posSemidef_outer_smul (sub_nonneg.mpr hv) (kineticLift v)) fun i j ↦ ?_
  simp only [Matrix.of_apply]
  have heq : (fun v ↦ (w₂ v - w₁ v) * kineticLift v i * kineticLift v j) =
      fun v ↦ w₂ v * kineticLift v i * kineticLift v j -
        w₁ v * kineticLift v i * kineticLift v j := funext fun v ↦ by ring
  rw [heq]; exact (hint₂ i j).sub (hint₁ i j)

private theorem weightedMassMomentumTensor_eq_outer (r : ℝ) (g : R3 → ℝ) :
    weightedMassMomentumTensor r g =
      Matrix.of fun i j ↦ ∫ v, (jb v ^ r * g v) * kineticLift v i * kineticLift v j := by
  ext i j; simp only [weightedMassMomentumTensor_apply, Matrix.of_apply]; congr 1; funext v; ring

private theorem integrable_outer_of_tensor {r : ℝ} {g : R3 → ℝ}
    (hint : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v))
    (i j : Fin 4) : Integrable (fun v ↦ (jb v ^ r * g v) * kineticLift v i * kineticLift v j) := by
  have heq : (fun v ↦ (jb v ^ r * g v) * kineticLift v i * kineticLift v j) =
      fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v := funext fun v ↦ by ring
  rw [heq]; exact hint i j

/-- For a nonnegative density `g` with integrable entries, `A_r[g]` is positive semidefinite. -/
theorem weightedMassMomentumTensor_posSemidef {r : ℝ} {g : R3 → ℝ} (hg0 : ∀ᵐ v, 0 ≤ g v)
    (hint : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v)) :
    (weightedMassMomentumTensor r g).PosSemidef := by
  rw [weightedMassMomentumTensor_eq_outer]
  exact TauCeti.posSemidef_integral
    (M := fun v ↦ Matrix.of fun i j ↦ (jb v ^ r * g v) * kineticLift v i * kineticLift v j)
    (hg0.mono fun v hv ↦ posSemidef_outer_smul
      (mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) r) hv) (kineticLift v))
    (integrable_outer_of_tensor hint)

/-- Loewner monotonicity of `A_r[g]` in `g`: `g₁ ≤ᵐ g₂ → A_r[g₁] ≤ A_r[g₂]`. -/
theorem weightedMassMomentumTensor_mono_of_le {r : ℝ} {g₁ g₂ : R3 → ℝ} (hle : g₁ ≤ᵐ[volume] g₂)
    (hint₁ : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g₁ v))
    (hint₂ : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g₂ v)) :
    weightedMassMomentumTensor r g₁ ≤ weightedMassMomentumTensor r g₂ := by
  rw [weightedMassMomentumTensor_eq_outer, weightedMassMomentumTensor_eq_outer]
  exact posSemidef_integral_outer_sub
    (hle.mono fun v hv ↦ mul_le_mul_of_nonneg_left hv
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) r))
    (integrable_outer_of_tensor hint₁) (integrable_outer_of_tensor hint₂)

/-- Determinant monotonicity of `A_r[g]` in `g`: `0 ≤ᵐ g₁ ≤ᵐ g₂ → det A_r[g₁] ≤ det A_r[g₂]`. -/
theorem weightedMassMomentumTensor_det_mono_of_le {r : ℝ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ∀ᵐ v, 0 ≤ g₁ v) (hle : g₁ ≤ᵐ[volume] g₂)
    (hint₁ : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g₁ v))
    (hint₂ : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g₂ v)) :
    (weightedMassMomentumTensor r g₁).det ≤ (weightedMassMomentumTensor r g₂).det :=
  (weightedMassMomentumTensor_posSemidef hg₁ hint₁).det_le_det
    (weightedMassMomentumTensor_mono_of_le hle hint₁ hint₂)

/-- For `r ≥ 0` and nonnegative `g`, `A_0[g] ≤ A_r[g]` in the Loewner order. -/
theorem weightedMassMomentumTensor_ge_unweighted {r : ℝ} (hr : 0 ≤ r)
    {g : R3 → ℝ} (hg0 : ∀ᵐ v, 0 ≤ g v)
    (hint₀ : ∀ i j, Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v))
    (hintr : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v)) :
    weightedMassMomentumTensor 0 g ≤ weightedMassMomentumTensor r g := by
  rw [weightedMassMomentumTensor_eq_outer, weightedMassMomentumTensor_eq_outer]
  exact posSemidef_integral_outer_sub (hg0.mono fun v hv ↦ by
      simp only [Real.rpow_zero, one_mul]
      exact le_mul_of_one_le_left hv (Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket v) hr))
    (integrable_outer_of_tensor hint₀) (integrable_outer_of_tensor hintr)

/-- For `r ≥ 0` and nonnegative `g`, `det A_0[g] ≤ det A_r[g]`. -/
theorem weightedMassMomentumTensor_det_ge_unweighted {r : ℝ} (hr : 0 ≤ r)
    {g : R3 → ℝ} (hg0 : ∀ᵐ v, 0 ≤ g v)
    (hint₀ : ∀ i j, Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v))
    (hintr : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v)) :
    (weightedMassMomentumTensor 0 g).det ≤ (weightedMassMomentumTensor r g).det :=
  (weightedMassMomentumTensor_posSemidef hg0 hint₀).det_le_det
    (weightedMassMomentumTensor_ge_unweighted hr hg0 hint₀ hintr)

end MomentTensor

/-! ### 2. Determinant lower bound -/

section DeterminantLowerBound

/-- Explicit positive constant in the unweighted determinant lower bound
`det A_0[g] ≥ unweightedDetConst * F⁻² * m⁶`. -/
def unweightedDetConst : ℝ := (3 / (8 * Real.pi * 6 * Real.sqrt 6)) ^ 2

/-- Unfolding lemma for `unweightedDetConst`. -/
theorem unweightedDetConst_def :
    unweightedDetConst = (3 / (8 * Real.pi * 6 * Real.sqrt 6)) ^ 2 := by rw [unweightedDetConst]

/-- `unweightedDetConst` is strictly positive. -/
theorem unweightedDetConst_pos : 0 < unweightedDetConst := by
  rw [unweightedDetConst_def]; positivity

/-- Explicit positive constant in the weighted determinant lower bound
`det A_r[g] ≥ weightedDetConst r * F^(-2 - 4r/3) * m^(6 + 4r/3)` for `r ≥ 0`. -/
def weightedDetConst (r : ℝ) : ℝ :=
  (3 / (8 * Real.pi)) ^ (4 * r / 3) * unweightedDetConst * (1 / 2 : ℝ) ^ 6

/-- Unfolding lemma for `weightedDetConst`. -/
theorem weightedDetConst_def (r : ℝ) :
    weightedDetConst r =
      (3 / (8 * Real.pi)) ^ (4 * r / 3) * unweightedDetConst * (1 / 2 : ℝ) ^ 6 := by
  rw [weightedDetConst]

/-- `weightedDetConst r` is strictly positive for every `r : ℝ`. -/
theorem weightedDetConst_pos (r : ℝ) : 0 < weightedDetConst r := by
  rw [weightedDetConst_def]
  have h1 : 0 < (3 / (8 * Real.pi)) ^ (4 * r / 3) := Real.rpow_pos_of_pos (by positivity) _
  have h2 := unweightedDetConst_pos; positivity

private def finOneSumFinThreeEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4 where
  toFun | Sum.inl _ => 0 | Sum.inr i => i.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv | Sum.inl i => by fin_cases i; rfl | Sum.inr _ => rfl
  right_inv i := by refine Fin.cases rfl (fun _ ↦ rfl) i

private theorem sq_sum_sub_mul_eq (c : Fin 3 → ℝ) (v u : R3) (gv : ℝ) :
    (∑ i : Fin 3, c i * (v i - u i)) ^ 2 * gv =
      ∑ i : Fin 3, ∑ j : Fin 3, (c i * c j) * ((v i - u i) * (v j - u j) * gv) := by
  rw [sq, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem volume_ball_fin_three_ofReal {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball (0 : R3) R) = ENNReal.ofReal (R ^ 3 * (Real.pi * 4 / 3)) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 3)]

private theorem integrable_cov_entry {g : R3 → ℝ}
    (hint : ∀ i j, Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v))
    (u : R3) (i j : Fin 3) : Integrable (fun v : R3 ↦ (v i - u i) * (v j - u j) * g v) := by
  have hg : Integrable g := by simpa [Real.rpow_zero] using hint 0 0
  have hv : ∀ k : Fin 3, Integrable (fun v : R3 ↦ v k * g v) :=
    fun k ↦ by simpa [Real.rpow_zero] using hint k.succ 0
  have hvv : Integrable (fun v : R3 ↦ v i * v j * g v) := by
    simpa [Real.rpow_zero] using hint i.succ j.succ
  have heq : (fun v : R3 ↦ (v i - u i) * (v j - u j) * g v) = fun v ↦
      ((v i * v j * g v - u i * (v j * g v)) - u j * (v i * g v)) + (u i * u j) * g v :=
    funext fun v ↦ by ring
  rw [heq]
  exact ((hvv.sub ((hv j).const_mul (u i))).sub ((hv i).const_mul (u j))).add
    (hg.const_mul (u i * u j))

private theorem det_weightedMassMomentumTensor_zero_eq_mul_cov {g : R3 → ℝ}
    (hint : ∀ i j, Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v))
    (hm_ne : (∫ v, g v) ≠ 0) :
    let m := ∫ v, g v
    let u : R3 := WithLp.toLp 2 fun i ↦ (∫ v, v i * g v) / m
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ∫ v, (v i - u i) * (v j - u j) * g v
    (weightedMassMomentumTensor 0 g).det = m * C.det := by
  intro m u C
  have hint_g : Integrable g := by simpa [Real.rpow_zero] using hint 0 0
  have hint_v : ∀ i : Fin 3, Integrable (fun v : R3 ↦ v i * g v) :=
    fun i ↦ by simpa [Real.rpow_zero] using hint i.succ 0
  have hint_vv : ∀ i j : Fin 3, Integrable (fun v : R3 ↦ v i * v j * g v) :=
    fun i j ↦ by simpa [Real.rpow_zero] using hint i.succ j.succ
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ m
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ ∫ v, v j * g v
  let Btr : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ∫ v, v i * g v
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ∫ v, v i * v j * g v
  have hreindex :
      (weightedMassMomentumTensor 0 g).submatrix finOneSumFinThreeEquiv finOneSumFinThreeEquiv =
        fromBlocks A B Btr D := by
    ext i j; cases i <;> cases j <;> simp [finOneSumFinThreeEquiv, A, B, Btr, D, m]
  let invA : Invertible A :=
    invertibleOfLeftInverse A (Matrix.of fun _ _ ↦ m⁻¹) (by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        A, Matrix.of_apply, Matrix.one_apply_eq]; exact inv_mul_cancel₀ hm_ne)
  have hinvA : ⅟A = Matrix.of fun _ _ ↦ m⁻¹ := by
    ext i j; fin_cases i; fin_cases j
    have h1 : (⅟A * A) 0 0 = 1 := by rw [invOf_mul_self A]; simp
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      A, Matrix.of_apply] at h1
    rw [Matrix.of_apply]; exact eq_inv_of_mul_eq_one_left h1
  have hschur : D - Btr * ⅟A * B = C := by
    ext i j; rw [Matrix.sub_apply]
    simp only [D, Btr, B, C, hinvA, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    have hexpand : (fun v : R3 ↦ (v i - u i) * (v j - u j) * g v) = fun v ↦
        ((v i * v j * g v - u i * (v j * g v)) - u j * (v i * g v)) + (u i * u j) * g v :=
      funext fun v ↦ by ring
    have h12 : Integrable (fun v : R3 ↦ v i * v j * g v - u i * (v j * g v)) :=
      (hint_vv i j).sub ((hint_v j).const_mul (u i))
    have h123 : Integrable (fun v : R3 ↦
        (v i * v j * g v - u i * (v j * g v)) - u j * (v i * g v)) :=
      h12.sub ((hint_v i).const_mul (u j))
    rw [hexpand, integral_add h123 (hint_g.const_mul (u i * u j)),
      integral_sub h12 ((hint_v i).const_mul (u j)),
      integral_sub (hint_vv i j) ((hint_v j).const_mul (u i)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    change (∫ v, v i * v j * g v) - (∫ v, v i * g v) * m⁻¹ * (∫ v, v j * g v) =
      (∫ v, v i * v j * g v) - (∫ v, v i * g v) / m * (∫ v, v j * g v) -
        (∫ v, v j * g v) / m * (∫ v, v i * g v) +
        (∫ v, v i * g v) / m * ((∫ v, v j * g v) / m) * m
    field_simp [hm_ne]; ring
  rw [← det_submatrix_equiv_self finOneSumFinThreeEquiv, hreindex, det_fromBlocks₁₁, hschur]
  simp [A]

private theorem covariance_posDef {g : R3 → ℝ} (hg0 : ∀ᵐ v, 0 ≤ g v)
    (hint : ∀ i j, Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v))
    (hm_pos : 0 < ∫ v, g v) (u : R3) :
    (Matrix.of fun i j : Fin 3 ↦ ∫ v, (v i - u i) * (v j - u j) * g v).PosDef := by
  have hint_cov := integrable_cov_entry hint u
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    ext i j
    simp only [conjTranspose_apply, star_trivial, Matrix.of_apply]
    congr 1; funext v; ring, fun c hc ↦ ?_⟩
  have hphi_int : Integrable (fun v : R3 ↦ (∑ i : Fin 3, c i * (v i - u i)) ^ 2 * g v) := by
    simp_rw [sq_sum_sub_mul_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_cov i j).const_mul (c i * c j)
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j : Fin 3 ↦
        ∫ v, (v i - u i) * (v j - u j) * g v) *ᵥ c) =
      ∫ v, (∑ i : Fin 3, c i * (v i - u i)) ^ 2 * g v := by
    simp_rw [sq_sum_sub_mul_eq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_cov i j).const_mul (c i * c j)]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_cov i j).const_mul (c i * c j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  rw [hquad]
  have hnonneg : 0 ≤ᵐ[volume] fun v : R3 ↦ (∑ i : Fin 3, c i * (v i - u i)) ^ 2 * g v :=
    hg0.mono fun v hv ↦ mul_nonneg (sq_nonneg _) hv
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) (Ne.symm fun hzero ↦ ?_)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hphi_int).mp hzero
  let L : R3 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ i : Fin 3, c i * w i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop; obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, c i₀ ≠ 0 := Function.ne_iff.mp hc
    have hmem : L (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
      simpa [LinearMap.mem_ker] using
        (htop.symm ▸ trivial : EuclideanSpace.single i₀ (1 : ℝ) ∈ LinearMap.ker L)
    exact hi₀ (by simpa [L, PiLp.single_apply] using hmem)
  have hhyper_zero : volume {v : R3 | v - u ∈ LinearMap.ker L} = 0 := by
    have hpre : {v : R3 | v - u ∈ LinearMap.ker L} =
        (fun v ↦ v + (-u)) ⁻¹' (LinearMap.ker L) := by ext v; simp [sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne_top
  have hg_zero : g =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_zero, compl_mem_ae_iff.mpr hhyper_zero] with v hv1 hv2
    exact (mul_eq_zero.mp hv1).resolve_left
      (pow_ne_zero 2 (by simpa [L, LinearMap.mem_ker] using hv2))
  have hm_zero : ∫ v, g v = 0 := by rw [integral_congr_ae hg_zero, integral_zero]
  linarith

private theorem volume_ellipsoid_fin_three (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    volume {w : R3 | ∑ i : Fin 3, (w i / a i) ^ 2 < 1} =
      ENNReal.ofReal ((∏ i : Fin 3, a i) * (Real.pi * 4 / 3)) := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun i ↦ (a i)⁻¹)
  let L : R3 →ₗ[ℝ] R3 := D.toEuclideanLin
  have hdet_L : LinearMap.det L = (∏ i : Fin 3, a i)⁻¹ := by
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] R3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hconj : L = e.toLinearMap.comp (D.toLin'.comp e.symm.toLinearMap) := by ext v i; rfl
    rw [hconj, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_diagonal,
      Finset.prod_inv_distrib]
  have hprod_pos : 0 < ∏ i : Fin 3, a i := Finset.prod_pos fun i _ ↦ ha i
  have hset : {w : R3 | ∑ i : Fin 3, (w i / a i) ^ 2 < 1} = L ⁻¹' Metric.ball (0 : R3) 1 := by
    ext w; simp only [mem_ofPred_eq, mem_preimage, mem_ball, dist_zero_right]
    have hnorm : ‖L w‖ ^ 2 = ∑ i : Fin 3, (w i / a i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hLw : (L w) i = w i / a i := by
        simp [L, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          div_eq_inv_mul]
      rw [hLw, Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith [norm_nonneg (L w)]
  rw [hset, Measure.addHaar_preimage_linearMap volume (by rw [hdet_L]; positivity),
    volume_ball_fin_three_ofReal zero_le_one, hdet_L, inv_inv, abs_of_pos hprod_pos,
    one_pow, one_mul, ← ENNReal.ofReal_mul hprod_pos.le]

/-- Unweighted determinant lower bound on `ℝ³`:
for `0 ≤ g ≤ F` a.e. with `⟨v⟩² g ∈ L¹(ℝ³)` and `m = ∫ g`,
`det A_0[g] ≥ unweightedDetConst * F⁻² * m⁶`. -/
theorem det_weightedMassMomentumTensor_zero_ge {F : ℝ} (hF : 0 < F) {g : R3 → ℝ}
    (hg0 : ∀ᵐ v, 0 ≤ g v) (hgF : ∀ᵐ v, g v ≤ F)
    (hg_int : Integrable (fun v ↦ jb v ^ (2 : ℝ) * g v)) :
    unweightedDetConst * F ^ (-(2 : ℝ)) * (∫ v, g v) ^ 6 ≤
      (weightedMassMomentumTensor 0 g).det := by
  have hint : ∀ i j,
      Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v) :=
    fun i j ↦ integrable_weightedMassMomentumTensor_entry (by simpa using hg_int) i j
  have hint_g : Integrable g := by simpa [Real.rpow_zero] using hint 0 0
  set m := ∫ v, g v
  have hm_nonneg : 0 ≤ m := integral_nonneg_of_ae hg0
  rcases hm_nonneg.eq_or_lt with hm_eq | hm_pos
  · rw [← hm_eq, zero_pow (by norm_num), mul_zero]
    exact (weightedMassMomentumTensor_posSemidef hg0 hint).det_nonneg
  set u : R3 := WithLp.toLp 2 fun i ↦ (∫ v, v i * g v) / m
  set C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ∫ v, (v i - u i) * (v j - u j) * g v
  have hdet_schur := det_weightedMassMomentumTensor_zero_eq_mul_cov hint hm_pos.ne'
  have hC_pd : C.PosDef := covariance_posDef hg0 hint hm_pos u
  have hC_herm : C.IsHermitian := hC_pd.isHermitian
  set lam : Fin 3 → ℝ := hC_herm.eigenvalues
  set b : OrthonormalBasis (Fin 3) ℝ R3 := hC_herm.eigenvectorBasis
  have hlam_pos : ∀ i : Fin 3, 0 < lam i := hC_pd.eigenvalues_pos
  have hC_det : C.det = ∏ i : Fin 3, lam i := by simpa using hC_herm.det_eq_prod_eigenvalues
  let Q : R3 ≃ₗᵢ[ℝ] R3 := b.repr.symm
  let h : R3 → ℝ := fun w ↦ g (Q w + u)
  have hT_mp : MeasurePreserving (fun w : R3 ↦ Q w + u) volume volume :=
    (measurePreserving_add_right volume u).comp Q.measurePreserving
  have hT_emb : MeasurableEmbedding (fun w : R3 ↦ Q w + u) :=
    (MeasurableEquiv.addRight u).measurableEmbedding.comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hh0 : ∀ᵐ w, 0 ≤ h w := hT_mp.quasiMeasurePreserving.ae hg0
  have hhF : ∀ᵐ w, h w ≤ F := hT_mp.quasiMeasurePreserving.ae hgF
  have hh_int : Integrable h := (hT_mp.integrable_comp_emb hT_emb).mpr hint_g
  have hh_mass : ∫ w, h w = m := hT_mp.integral_comp hT_emb g
  have hint_cov := integrable_cov_entry hint u
  have hcoord_sq : ∀ k : Fin 3,
      Integrable (fun w : R3 ↦ (w k) ^ 2 * h w) ∧ ∫ w, (w k) ^ 2 * h w = lam k := by
    intro k
    have hpull : ∀ w : R3, (w k) ^ 2 * h w = (fun v : R3 ↦ ⟪b k, v - u⟫_ℝ ^ 2 * g v) (Q w + u) :=
      fun w ↦ by
        have h1 : w k = ⟪b k, Q w⟫_ℝ := by rw [← b.repr_apply_apply]; simp [Q]
        simp only [h, add_sub_cancel_right, h1]
    have hexp : ∀ v : R3, ⟪b k, v - u⟫_ℝ ^ 2 * g v =
        ∑ i : Fin 3, ∑ j : Fin 3, ((b k) i * (b k) j) * ((v i - u i) * (v j - u j) * g v) := by
      intro v
      have hin : ⟪b k, v - u⟫_ℝ = ∑ i : Fin 3, (b k) i * (v i - u i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hin, sq_sum_sub_mul_eq]
    have hint_vform : Integrable (fun v : R3 ↦ ⟪b k, v - u⟫_ℝ ^ 2 * g v) := by
      simp_rw [hexp]; exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hint_cov i j).const_mul _
    refine ⟨by simp_rw [hpull]; exact (hT_mp.integrable_comp_emb hT_emb).mpr hint_vform, ?_⟩
    rw [funext hpull, hT_mp.integral_comp hT_emb (fun v : R3 ↦ ⟪b k, v - u⟫_ℝ ^ 2 * g v)]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_cov i j).const_mul _]
    have hquad : ∑ i : Fin 3, ∫ v, ∑ j : Fin 3,
          ((b k) i * (b k) j) * ((v i - u i) * (v j - u j) * g v) =
        ⟪b k, C.toEuclideanLin (b k)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hint_cov i j).const_mul _]; simp_rw [integral_const_mul]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        star_trivial, C, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hself : ⟪b k, b k⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
    rw [hquad, hC_herm.toEuclideanLin_eigenvectorBasis k, inner_smul_right, hself, mul_one]; rfl
  let a : Fin 3 → ℝ := fun k ↦ Real.sqrt (6 * lam k / m)
  have ha_pos : ∀ k : Fin 3, 0 < a k := fun k ↦
    Real.sqrt_pos.mpr (by have := hlam_pos k; positivity)
  let E : Set R3 := {w | ∑ k : Fin 3, (w k / a k) ^ 2 < 1}
  have hE_meas : MeasurableSet E := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hq_eq : (fun w : R3 ↦ (∑ k : Fin 3, (w k / a k) ^ 2) * h w) =
      fun w ↦ ∑ k : Fin 3, (a k ^ 2)⁻¹ * ((w k) ^ 2 * h w) := funext fun w ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, div_eq_inv_mul]; ring
  have hq_int : Integrable (fun w : R3 ↦ (∑ k : Fin 3, (w k / a k) ^ 2) * h w) := by
    rw [hq_eq]; exact integrable_finsetSum _ fun k _ ↦ (hcoord_sq k).1.const_mul _
  have hq_val : ∫ w, (∑ k : Fin 3, (w k / a k) ^ 2) * h w = m / 2 := by
    rw [hq_eq, integral_finsetSum _ fun k _ ↦ (hcoord_sq k).1.const_mul _]
    have hterm : ∀ k : Fin 3, ∫ w, (a k ^ 2)⁻¹ * ((w k) ^ 2 * h w) = m / 6 := fun k ↦ by
      rw [integral_const_mul, (hcoord_sq k).2, Real.sq_sqrt (by have := hlam_pos k; positivity)]
      have hlk := (hlam_pos k).ne'; field_simp [hlk, hm_pos.ne']
    simp_rw [hterm, Fin.sum_univ_three]; ring
  have hcompl_le : ∫ w in Eᶜ, h w ≤ m / 2 := by
    rw [← hq_val, ← integral_indicator hE_meas.compl]
    refine integral_mono_ae (hh_int.indicator hE_meas.compl) hq_int (hh0.mono fun w hw ↦ ?_)
    by_cases hwE : w ∈ Eᶜ
    · rw [Set.indicator_of_mem hwE]
      have hge : 1 ≤ ∑ k : Fin 3, (w k / a k) ^ 2 := by simpa [E, mem_compl_iff, not_lt] using hwE
      nlinarith
    · rw [Set.indicator_of_notMem hwE]
      exact mul_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) hw
  have hE_mass_ge : m / 2 ≤ ∫ w in E, h w := by
    have hadd := integral_add_compl hE_meas hh_int; linarith [hh_mass]
  have hE_vol := volume_ellipsoid_fin_three a ha_pos
  have hE_mass_le : ∫ w in E, h w ≤ F * ((∏ k : Fin 3, a k) * (Real.pi * 4 / 3)) := by
    have hE_fin : volume E < ⊤ := by rw [hE_vol]; exact ENNReal.ofReal_lt_top
    have hle := setIntegral_mono_ae_restrict hh_int.integrableOn (integrableOn_const hE_fin.ne)
      (ae_restrict_of_ae hhF)
    have hprod_pos : 0 < ∏ k : Fin 3, a k := Finset.prod_pos fun k _ ↦ ha_pos k
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, hE_vol,
      ENNReal.toReal_ofReal (by positivity)] at hle; exact hle
  have hprod_a_sq : (∏ k : Fin 3, a k) ^ 2 = (6 / m) ^ 3 * C.det := by
    rw [hC_det, ← Finset.prod_pow]
    have hsq : ∀ k : Fin 3, a k ^ 2 = (6 / m) * lam k := fun k ↦ by
      rw [Real.sq_sqrt (by have := hlam_pos k; positivity)]; ring
    simp_rw [hsq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hkey_sq : (m / 2) ^ 2 ≤ F ^ 2 * ((6 / m) ^ 3 * C.det) * (Real.pi * 4 / 3) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (hE_mass_ge.trans hE_mass_le) 2
    have h2 : (F * ((∏ k : Fin 3, a k) * (Real.pi * 4 / 3))) ^ 2 =
        F ^ 2 * ((6 / m) ^ 3 * C.det) * (Real.pi * 4 / 3) ^ 2 := by
      rw [mul_pow, mul_pow, hprod_a_sq]; ring
    linarith
  have hC_ge : unweightedDetConst * F ^ (-(2 : ℝ)) * m ^ 5 ≤ C.det := by
    rw [unweightedDetConst_def, Real.rpow_neg hF.le, Real.rpow_two]
    have hpi := Real.pi_pos; have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hcoeff : (3 / (8 * Real.pi * 6 * Real.sqrt 6)) ^ 2 * (F ^ 2)⁻¹ * m ^ 5 =
        (m / 2) ^ 2 / (F ^ 2 * (6 / m) ^ 3 * (Real.pi * 4 / 3) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, h6]; field_simp [hF.ne', hm_pos.ne', hpi.ne']; ring
    rw [hcoeff, div_le_iff₀ (by positivity)]; linarith
  rw [hdet_schur]
  calc unweightedDetConst * F ^ (-(2 : ℝ)) * m ^ 6
      = m * (unweightedDetConst * F ^ (-(2 : ℝ)) * m ^ 5) := by ring
    _ ≤ m * C.det := mul_le_mul_of_nonneg_left hC_ge hm_pos.le

/-- Weighted determinant lower bound on `ℝ³`:
for every `r ≥ 0`, `F > 0`, and density `0 ≤ g ≤ F` a.e. with `⟨v⟩^(r+2) g ∈ L¹(ℝ³)`, writing
`m = ∫ g`, `det A_r[g] ≥ weightedDetConst r * F^(-2 - 4r/3) * m^(6 + 4r/3)`. -/
theorem det_weightedMassMomentumTensor_ge {r F : ℝ} (hr : 0 ≤ r) (hF : 0 < F) {g : R3 → ℝ}
    (hg0 : ∀ᵐ v, 0 ≤ g v) (hgF : ∀ᵐ v, g v ≤ F)
    (hg_int : Integrable (fun v ↦ jb v ^ (r + 2) * g v)) :
    weightedDetConst r * F ^ (-(2 : ℝ) - 4 * r / 3) * (∫ v, g v) ^ (6 + 4 * r / 3) ≤
      (weightedMassMomentumTensor r g).det := by
  have hint_r : ∀ i j, Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * g v) :=
    fun i j ↦ integrable_weightedMassMomentumTensor_entry hg_int i j
  have hint_g : Integrable g := by
    simpa [Real.rpow_zero] using
      integrable_japaneseBracket_rpow_mul_of_le (s := 0) (by linarith) hg_int
  have hint_2 : Integrable (fun v ↦ jb v ^ (2 : ℝ) * g v) :=
    integrable_japaneseBracket_rpow_mul_of_le (s := 2) (by linarith) hg_int
  set m := ∫ v, g v
  have hm_nonneg : 0 ≤ m := integral_nonneg_of_ae hg0
  rcases hm_nonneg.eq_or_lt with hm_eq | hm_pos
  · rw [← hm_eq, Real.zero_rpow (by linarith : (6 : ℝ) + 4 * r / 3 ≠ 0), mul_zero]
    exact (weightedMassMomentumTensor_posSemidef hg0 hint_r).det_nonneg
  set R : ℝ := (3 * m / (8 * Real.pi * F)) ^ ((1 : ℝ) / 3)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR_cube : R ^ 3 = 3 * m / (8 * Real.pi * F) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set B : Set R3 := Metric.ball 0 R
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  set gOut : R3 → ℝ := Bᶜ.indicator g
  have hgOut0 : ∀ᵐ v, 0 ≤ gOut v := hg0.mono fun v hv ↦ Set.indicator_nonneg (fun _ _ ↦ hv) v
  have hgOutF : ∀ᵐ v, gOut v ≤ F := hgF.mono fun v hv ↦ by
    by_cases hvB : v ∈ Bᶜ <;> simp [gOut, hvB, hv, hF.le]
  have hgOut_le : gOut ≤ᵐ[volume] g := hg0.mono fun v hv ↦ by
    by_cases hvB : v ∈ Bᶜ <;> simp [gOut, hvB, hv]
  have hgOut_int : ∀ s : ℝ, Integrable (fun v ↦ jb v ^ s * g v) →
      Integrable (fun v ↦ jb v ^ s * gOut v) := fun s hs ↦ by
    have heq : (fun v ↦ jb v ^ s * gOut v) = Bᶜ.indicator (fun v ↦ jb v ^ s * g v) :=
      funext fun v ↦ by by_cases hv : v ∈ Bᶜ <;> simp [gOut, hv]
    rw [heq]; exact hs.indicator hB_meas.compl
  have hgOut_int_2 := hgOut_int 2 hint_2
  have hint_gOut_0 : ∀ i j,
      Integrable (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * gOut v) :=
    fun i j ↦ integrable_weightedMassMomentumTensor_entry (by simpa using hgOut_int_2) i j
  have hint_gOut_r : ∀ i j,
      Integrable (fun v ↦ jb v ^ r * kineticLift v i * kineticLift v j * gOut v) :=
    fun i j ↦ integrable_weightedMassMomentumTensor_entry (hgOut_int (r + 2) hg_int) i j
  have hB_mass_le : ∫ v in B, g v ≤ m / 2 := by
    have hB_vol := volume_ball_fin_three_ofReal hR_pos.le
    have hB_fin : volume B < ⊤ := by rw [hB_vol]; exact ENNReal.ofReal_lt_top
    have h1 := setIntegral_mono_ae_restrict hint_g.integrableOn (integrableOn_const hB_fin.ne)
      (ae_restrict_of_ae hgF)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, hB_vol,
      ENNReal.toReal_ofReal (by positivity), hR_cube] at h1
    have h4 : F * (3 * m / (8 * Real.pi * F) * (Real.pi * 4 / 3)) = m / 2 := by
      have hpi := Real.pi_pos.ne'; field_simp [hF.ne', hpi]; ring
    linarith
  have hmOut_ge : m / 2 ≤ ∫ v, gOut v := by
    rw [integral_indicator hB_meas.compl]; have hadd := integral_add_compl hB_meas hint_g; linarith
  have hRr_le : R ^ r • weightedMassMomentumTensor 0 gOut ≤ weightedMassMomentumTensor r gOut := by
    have hsmul : R ^ r • weightedMassMomentumTensor 0 gOut =
        Matrix.of fun i j ↦ ∫ v, (R ^ r * gOut v) * kineticLift v i * kineticLift v j := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, weightedMassMomentumTensor_apply,
        Matrix.of_apply, Real.rpow_zero, one_mul, ← integral_const_mul]; congr 1; funext v; ring
    rw [hsmul, weightedMassMomentumTensor_eq_outer]
    refine posSemidef_integral_outer_sub (hg0.mono fun v hv ↦ ?_) (fun i j ↦ ?_)
      (integrable_outer_of_tensor hint_gOut_r)
    · by_cases hvB : v ∈ Bᶜ
      · have hnorm : R ≤ ‖v‖ := by
          simpa [B, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hvB
        have hpow := Real.rpow_le_rpow hR_pos.le
          (hnorm.trans (TauCeti.PDE.norm_le_japaneseBracket v)) hr
        exact mul_le_mul_of_nonneg_right hpow (by simpa [gOut, Set.indicator_of_mem hvB] using hv)
      · simp [gOut, Set.indicator_of_notMem hvB]
    · have heq : (fun v ↦ (R ^ r * gOut v) * kineticLift v i * kineticLift v j) =
          fun v ↦ R ^ r * (jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * gOut v) :=
        funext fun v ↦ by simp only [Real.rpow_zero]; ring
      rw [heq]; exact (hint_gOut_0 i j).const_mul (R ^ r)
  have hdet_step1 : (R ^ r) ^ 4 * (weightedMassMomentumTensor 0 gOut).det ≤
      (weightedMassMomentumTensor r g).det := by
    have hpos_smul := (weightedMassMomentumTensor_posSemidef hgOut0 hint_gOut_0).smul
      (Real.rpow_nonneg hR_pos.le r)
    simpa [Matrix.det_smul, Fintype.card_fin] using hpos_smul.det_le_det
      (hRr_le.trans (weightedMassMomentumTensor_mono_of_le hgOut_le hint_gOut_r hint_r))
  have hdet0 := det_weightedMassMomentumTensor_zero_ge hF hgOut0 hgOutF hgOut_int_2
  have hmOut_pow : (m / 2) ^ 6 ≤ (∫ v, gOut v) ^ 6 := pow_le_pow_left₀ (by positivity) hmOut_ge 6
  have hRr4 : (R ^ r) ^ 4 = (3 / (8 * Real.pi)) ^ (4 * r / 3) *
      F ^ (-(4 * r / 3)) * m ^ (4 * r / 3) := by
    have h1 : (R ^ r) ^ 4 = (3 * m / (8 * Real.pi * F)) ^ (4 * r / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * m / (8 * Real.pi * F))]; congr 1; ring
    have hsplit : 3 * m / (8 * Real.pi * F) = (3 / (8 * Real.pi)) * F⁻¹ * m := by
      have hpi := Real.pi_pos.ne'; field_simp [hF.ne', hpi]
    rw [h1, hsplit, Real.mul_rpow (by positivity) hm_pos.le,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hF.le),
      Real.inv_rpow hF.le, ← Real.rpow_neg hF.le]
  calc weightedDetConst r * F ^ (-(2 : ℝ) - 4 * r / 3) * m ^ (6 + 4 * r / 3)
      = ((3 / (8 * Real.pi)) ^ (4 * r / 3) * F ^ (-(4 * r / 3)) * m ^ (4 * r / 3)) *
          (unweightedDetConst * F ^ (-(2 : ℝ)) * (m / 2) ^ 6) := by
        rw [weightedDetConst_def]
        have hF_exp : F ^ (-(2 : ℝ) - 4 * r / 3) = F ^ (-(4 * r / 3)) * F ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hF]; congr 1; ring
        have hm_exp : m ^ (6 + 4 * r / 3) = m ^ (4 * r / 3) * m ^ 6 := by
          rw [← Real.rpow_natCast m 6, ← Real.rpow_add hm_pos]; congr 1; ring
        rw [hF_exp, hm_exp]; ring
    _ = (R ^ r) ^ 4 * (unweightedDetConst * F ^ (-(2 : ℝ)) * (m / 2) ^ 6) := by rw [hRr4]
    _ ≤ (R ^ r) ^ 4 * (unweightedDetConst * F ^ (-(2 : ℝ)) * (∫ v, gOut v) ^ 6) := by
        have hc0 := unweightedDetConst_pos.le; have hF2 := Real.rpow_nonneg hF.le (-(2 : ℝ))
        have hR4 := pow_nonneg (Real.rpow_nonneg hR_pos.le r) 4; gcongr
    _ ≤ (R ^ r) ^ 4 * (weightedMassMomentumTensor 0 gOut).det :=
        mul_le_mul_of_nonneg_left hdet0 (pow_nonneg (Real.rpow_nonneg hR_pos.le _) _)
    _ ≤ (weightedMassMomentumTensor r g).det := hdet_step1

end DeterminantLowerBound

/-! ### 3. Japanese-bracket weight calculus, Fokker–Planck conjugation, and reflection -/

section WeightCalculus

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Smoothness of the real power `v ↦ ⟨v⟩ ^ r` on `ℝ^d` for every exponent `r : ℝ`. -/
theorem contDiff_japaneseBracket_rpow (r : ℝ) : ContDiff ℝ ∞ (fun v : Rd ↦ jb v ^ r) :=
  TauCeti.PDE.contDiff_japaneseBracket.rpow_const_of_ne fun v ↦
    (TauCeti.PDE.japaneseBracket_pos v).ne'

/-- Exact gradient of `v ↦ ⟨v⟩ ^ r` on `ℝ^d`: `∇ (⟨v⟩ ^ r) = r * ⟨v⟩ ^ (r - 2) • v`. -/
theorem hasGradientAt_japaneseBracket_rpow (r : ℝ) (v : Rd) :
    HasGradientAt (fun w : Rd ↦ jb w ^ r) ((r * jb v ^ (r - 2)) • v) v := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hgrad_jb : HasGradientAt (fun w : Rd ↦ jb w) ((jb v)⁻¹ • v) v := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact TauCeti.PDE.hasFDerivAt_japaneseBracket v
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * jb v ^ (r - 1)) (jb v) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := hrpow.comp_hasGradientAt hgrad_jb
  have hsmul : (r * jb v ^ (r - 1)) • ((jb v)⁻¹ • v) = (r * jb v ^ (r - 2)) • v := by
    rw [smul_smul]; congr 1
    have hsplit : jb v ^ (r - 2) = jb v ^ (r - 1) * (jb v)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
    rw [hsplit]; ring
  rw [hsmul] at hcomp; exact hcomp

/-- Closed-form gradient `∇ (⟨v⟩ ^ r) = r * ⟨v⟩ ^ (r - 2) • v` on `ℝ^d`. -/
theorem gradient_japaneseBracket_rpow (r : ℝ) (v : Rd) :
    ∇ (fun w : Rd ↦ jb w ^ r) v = (r * jb v ^ (r - 2)) • v :=
  (hasGradientAt_japaneseBracket_rpow r v).gradient

/-- Pointwise norm bound `‖∇ (⟨v⟩ ^ r)‖ ≤ |r| * ⟨v⟩ ^ (r - 1)` on `ℝ^d`. -/
theorem norm_gradient_japaneseBracket_rpow_le (r : ℝ) (v : Rd) :
    ‖∇ (fun w : Rd ↦ jb w ^ r) v‖ ≤ |r| * jb v ^ (r - 1) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  rw [gradient_japaneseBracket_rpow, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hpos.le (r - 2))]
  calc |r| * jb v ^ (r - 2) * ‖v‖
      ≤ |r| * jb v ^ (r - 2) * jb v := by gcongr; exact TauCeti.PDE.norm_le_japaneseBracket v
    _ = |r| * jb v ^ (r - 1) := by rw [mul_assoc, ← Real.rpow_add_one hpos.ne']; congr 2; ring

/-- Radial identity `⟪v, ∇ (⟨v⟩ ^ r)⟫ = r * ‖v‖² * ⟨v⟩ ^ (r - 2)` on `ℝ^d`. -/
theorem inner_self_gradient_japaneseBracket_rpow (r : ℝ) (v : Rd) :
    ⟪v, ∇ (fun w : Rd ↦ jb w ^ r) v⟫_ℝ = r * ‖v‖ ^ 2 * jb v ^ (r - 2) := by
  rw [gradient_japaneseBracket_rpow, inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Gyroscopic orthogonality: if `⟪v, G⟫ = 0`, then `⟪G, ∇ (⟨v⟩ ^ r)⟫ = 0`. -/
theorem inner_gradient_japaneseBracket_rpow_eq_zero {r : ℝ} {v G : Rd} (hG : ⟪v, G⟫_ℝ = 0) :
    ⟪G, ∇ (fun w : Rd ↦ jb w ^ r) v⟫_ℝ = 0 := by
  rw [gradient_japaneseBracket_rpow, inner_smul_right, real_inner_comm, hG, mul_zero]

/-- Exact Laplacian of `v ↦ ⟨v⟩ ^ r` on `ℝ^d`:
`Δ (⟨v⟩ ^ r) = r * ⟨v⟩ ^ (r - 2) * (d + (r - 2) * (‖v‖ ^ 2 / ⟨v⟩ ^ 2))`. -/
theorem laplacian_japaneseBracket_rpow (r : ℝ) (v : Rd) :
    Δ (fun w : Rd ↦ jb w ^ r) v =
      r * jb v ^ (r - 2) * ((d : ℝ) + (r - 2) * (‖v‖ ^ 2 / jb v ^ 2)) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have h1s : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  let F : ℝ → ℝ := fun t ↦ (1 + t) ^ (r / 2)
  let q : Rd → ℝ := fun w ↦ ‖w‖ ^ 2
  have hfun : (fun w : Rd ↦ jb w ^ r) = F ∘ q := funext fun w ↦ by
    simp only [Function.comp_apply, F, q, TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖w‖ ^ 2)]; congr 1; ring
  have hderiv1 : ∀ t : ℝ, -1 < t → HasDerivAt F ((r / 2) * (1 + t) ^ (r / 2 - 1)) t := fun t ht ↦ by
    simpa [F, Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (p := r / 2) (Or.inl (by linarith : 1 + t ≠ 0))).comp t
        ((hasDerivAt_id t).const_add 1)
  have hd2_val : deriv (deriv F) (q v) = (r / 2) * (r / 2 - 1) * (1 + ‖v‖ ^ 2) ^ (r / 2 - 2) := by
    have hev : deriv F =ᶠ[𝓝 (q v)] fun t ↦ (r / 2) * (1 + t) ^ (r / 2 - 1) := by
      filter_upwards [Ioi_mem_nhds (by linarith [sq_nonneg ‖v‖] : (-1 : ℝ) < q v)] with t ht
      exact (hderiv1 t ht).deriv
    rw [hev.deriv_eq]
    have hmul := ((Real.hasDerivAt_rpow_const (p := r / 2 - 1) (Or.inl h1s.ne')).comp
      (q v) ((hasDerivAt_id _).const_add 1)).const_mul (r / 2)
    have hsub : r / 2 - 1 - 1 = r / 2 - 2 := by ring
    simpa [q, Function.comp_def, mul_assoc, mul_one, hsub] using hmul.deriv
  have hgrad_q : ∇ q v = (2 : ℝ) • v := by simpa [q] using TauCeti.gradient_norm_sq_sub (0 : Rd) v
  have hF : ContDiffAt ℝ 2 F (q v) :=
    ((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_id).rpow_const_of_ne h1s.ne'
  rw [hfun, hF.laplacian_comp (contDiff_id.norm_sq ℝ).contDiffAt,
    (hderiv1 (‖v‖ ^ 2) (by linarith [sq_nonneg ‖v‖])).deriv,
    hd2_val, hgrad_q, TauCeti.laplacian_norm_sq v, finrank_euclideanSpace_fin, norm_smul,
    Real.norm_ofNat, mul_pow]
  have hpow : ∀ s : ℝ, (1 + ‖v‖ ^ 2) ^ s = jb v ^ (2 * s) := fun s ↦ by
    rw [← TauCeti.PDE.japaneseBracket_sq v, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; rfl
  have hpow1 : (1 + ‖v‖ ^ 2) ^ (r / 2 - 1) = jb v ^ (r - 2) := by rw [hpow]; congr 1; ring
  have hpow2 : (1 + ‖v‖ ^ 2) ^ (r / 2 - 2) = jb v ^ (r - 2) / jb v ^ 2 := by
    rw [hpow, ← Real.rpow_natCast (jb v) 2, ← Real.rpow_sub hpos]; congr 1; ring
  rw [hpow1, hpow2]; have hjb_ne : jb v ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  field_simp [hjb_ne]; ring

/-- Three-dimensional diffusion weight formula:
`Δ (⟨v⟩ ^ r) = r * (3 + (r + 1) * ‖v‖ ^ 2) * ⟨v⟩ ^ (r - 4)` on `ℝ³`. -/
theorem laplacian_japaneseBracket_rpow_fin_three (r : ℝ) (v : R3) :
    Δ (fun w : R3 ↦ jb w ^ r) v = r * (3 + (r + 1) * ‖v‖ ^ 2) * jb v ^ (r - 4) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hpow : jb v ^ (r - 2) = jb v ^ (r - 4) * jb v ^ 2 := by
    rw [← Real.rpow_natCast (jb v) 2, ← Real.rpow_add hpos]; congr 1; ring
  rw [laplacian_japaneseBracket_rpow, hpow]
  have hne : jb v ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  field_simp [hne]; rw [TauCeti.PDE.japaneseBracket_sq v]; ring

private theorem norm_sq_div_japaneseBracket_sq_le_one (v : Rd) : ‖v‖ ^ 2 / jb v ^ 2 ≤ 1 := by
  rw [div_le_one (pow_pos (TauCeti.PDE.japaneseBracket_pos v) 2), TauCeti.PDE.japaneseBracket_sq v]
  linarith

/-- Explicit pointwise bound `|Δ (⟨v⟩ ^ r)| ≤ |r| * (d + |r - 2|) * ⟨v⟩ ^ (r - 2)` on `ℝ^d`. -/
theorem abs_laplacian_japaneseBracket_rpow_le (r : ℝ) (v : Rd) :
    |Δ (fun w : Rd ↦ jb w ^ r) v| ≤ |r| * ((d : ℝ) + |r - 2|) * jb v ^ (r - 2) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hfrac_le := norm_sq_div_japaneseBracket_sq_le_one v
  have hfrac_abs : |‖v‖ ^ 2 / jb v ^ 2| = ‖v‖ ^ 2 / jb v ^ 2 :=
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [laplacian_japaneseBracket_rpow, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hpos.le (r - 2))]
  have hmid : |(d : ℝ) + (r - 2) * (‖v‖ ^ 2 / jb v ^ 2)| ≤ (d : ℝ) + |r - 2| := by
    calc |(d : ℝ) + (r - 2) * (‖v‖ ^ 2 / jb v ^ 2)|
        ≤ |(d : ℝ)| + |(r - 2) * (‖v‖ ^ 2 / jb v ^ 2)| := abs_add_le _ _
      _ = (d : ℝ) + |r - 2| * (‖v‖ ^ 2 / jb v ^ 2) := by
          rw [abs_of_nonneg (Nat.cast_nonneg d), abs_mul, hfrac_abs]
      _ ≤ (d : ℝ) + |r - 2| * 1 := by gcongr
      _ = (d : ℝ) + |r - 2| := by rw [mul_one]
  calc |r| * jb v ^ (r - 2) * |(d : ℝ) + (r - 2) * (‖v‖ ^ 2 / jb v ^ 2)|
      ≤ |r| * jb v ^ (r - 2) * ((d : ℝ) + |r - 2|) := by
        have hbr := Real.rpow_nonneg hpos.le (r - 2); gcongr
    _ = |r| * ((d : ℝ) + |r - 2|) * jb v ^ (r - 2) := by ring

/-- Upper bound for `r ≥ 0` on `ℝ^d`: `Δ (⟨v⟩ ^ r) ≤ r * (d + max (r - 2) 0) * ⟨v⟩ ^ (r - 2)`. -/
theorem laplacian_japaneseBracket_rpow_le_of_nonneg {r : ℝ} (hr : 0 ≤ r) (v : Rd) :
    Δ (fun w : Rd ↦ jb w ^ r) v ≤ r * (d + max (r - 2) 0) * jb v ^ (r - 2) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hfrac_le := norm_sq_div_japaneseBracket_sq_le_one v
  rw [laplacian_japaneseBracket_rpow]
  have hinner : (r - 2) * (‖v‖ ^ 2 / jb v ^ 2) ≤ max (r - 2) 0 := by
    calc (r - 2) * (‖v‖ ^ 2 / jb v ^ 2)
        ≤ max (r - 2) 0 * (‖v‖ ^ 2 / jb v ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max (r - 2) 0 * 1 := mul_le_mul_of_nonneg_left hfrac_le (le_max_right _ _)
      _ = max (r - 2) 0 := mul_one _
  calc r * jb v ^ (r - 2) * ((d : ℝ) + (r - 2) * (‖v‖ ^ 2 / jb v ^ 2))
      ≤ r * jb v ^ (r - 2) * ((d : ℝ) + max (r - 2) 0) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr (Real.rpow_nonneg hpos.le _))
    _ = r * ((d : ℝ) + max (r - 2) 0) * jb v ^ (r - 2) := by ring

/-- Momentum diffusion weight identity:
`Δ (⟨v⟩ ^ r * v_i) = v_i * Δ (⟨v⟩ ^ r) + 2 * r * v_i * ⟨v⟩ ^ (r - 2)` on `ℝ^d`. -/
theorem laplacian_japaneseBracket_rpow_mul_coord (r : ℝ) (i : Fin d) (v : Rd) :
    Δ (fun w : Rd ↦ jb w ^ r * w i) v =
      v i * Δ (fun w : Rd ↦ jb w ^ r) v + 2 * r * v i * jb v ^ (r - 2) := by
  have hf : ContDiffAt ℝ 2 (fun w : Rd ↦ jb w ^ r) v :=
    ((contDiff_japaneseBracket_rpow r).of_le (by simp)).contDiffAt
  let p : Rd →L[ℝ] ℝ := EuclideanSpace.proj i
  have hΔ_proj : Δ (fun w : Rd ↦ w i) v = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (fun w : Rd ↦ w i) = Function.const _ p from funext fun _ ↦ p.fderiv,
      fderiv_const]; simp
  have hgrad_proj : ∇ (fun w : Rd ↦ w i) v = EuclideanSpace.single i (1 : ℝ) := by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    have heq : InnerProductSpace.toDual ℝ Rd (EuclideanSpace.single i (1 : ℝ)) = p := by
      ext w; simp [p, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [heq]; exact p.hasFDerivAt
  have hp_cd : ContDiffAt ℝ 2 (fun w : Rd ↦ w i) v := p.contDiff.contDiffAt
  rw [hf.laplacian_fun_mul hp_cd, hΔ_proj, mul_zero, zero_add, gradient_japaneseBracket_rpow,
    hgrad_proj, inner_smul_left, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul]; ring

/-- Logarithmic weight drift `a_m(v) = w_m(v)⁻¹ • ∇ w_m(v)` for `w_m(v) = ⟨v⟩ ^ m`. -/
def logWeightDrift (m : ℝ) (v : Rd) : Rd := (jb v ^ m)⁻¹ • ∇ (fun w : Rd ↦ jb w ^ m) v

/-- Unfolding lemma for `logWeightDrift`. -/
theorem logWeightDrift_def (m : ℝ) (v : Rd) :
    logWeightDrift m v = (jb v ^ m)⁻¹ • ∇ (fun w : Rd ↦ jb w ^ m) v := by rw [logWeightDrift]

/-- Exact formula `w_m⁻¹ • ∇ w_m = m * ⟨v⟩ ^ (-2) • v` for polynomial weight conjugation. -/
theorem inv_mul_gradient_japaneseBracket_rpow (m : ℝ) (v : Rd) :
    (jb v ^ m)⁻¹ • ∇ (fun w : Rd ↦ jb w ^ m) v = (m * jb v ^ (-(2 : ℝ))) • v := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  rw [gradient_japaneseBracket_rpow, smul_smul]; congr 1
  have hcancel : (jb v ^ m)⁻¹ * jb v ^ (m - 2) = jb v ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]; congr 1; ring
  linear_combination m * hcancel

/-- Simplified evaluation `logWeightDrift m v = (m * ⟨v⟩ ^ (-2)) • v`. -/
@[simp, grind =]
theorem logWeightDrift_apply (m : ℝ) (v : Rd) :
    logWeightDrift m v = (m * jb v ^ (-(2 : ℝ))) • v := by
  rw [logWeightDrift_def, inv_mul_gradient_japaneseBracket_rpow]

/-- Uniform bound `‖w_m⁻¹ • ∇ w_m‖ ≤ |m| * ⟨v⟩ ^ (-1)` for the conjugation drift. -/
theorem norm_inv_mul_gradient_japaneseBracket_rpow_le (m : ℝ) (v : Rd) :
    ‖(jb v ^ m)⁻¹ • ∇ (fun w : Rd ↦ jb w ^ m) v‖ ≤ |m| * jb v ^ (-(1 : ℝ)) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  rw [inv_mul_gradient_japaneseBracket_rpow, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hpos.le (-(2 : ℝ)))]
  calc |m| * jb v ^ (-(2 : ℝ)) * ‖v‖
      ≤ |m| * jb v ^ (-(2 : ℝ)) * jb v := by gcongr; exact TauCeti.PDE.norm_le_japaneseBracket v
    _ = |m| * jb v ^ (-(1 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add_one hpos.ne']; congr 2; norm_num

/-- Uniform bound `‖logWeightDrift m v‖ ≤ |m| * ⟨v⟩ ^ (-1)`. -/
theorem norm_logWeightDrift_le (m : ℝ) (v : Rd) :
    ‖logWeightDrift m v‖ ≤ |m| * jb v ^ (-(1 : ℝ)) := by
  rw [logWeightDrift_def]; exact norm_inv_mul_gradient_japaneseBracket_rpow_le m v

/-- Radial friction sign identity `⟪v, logWeightDrift m v⟫ = m * ‖v‖² / ⟨v⟩²`. -/
theorem inner_self_logWeightDrift (m : ℝ) (v : Rd) :
    ⟪v, logWeightDrift m v⟫_ℝ = m * (‖v‖ ^ 2 / jb v ^ 2) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  rw [logWeightDrift_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    Real.rpow_neg hpos.le, Real.rpow_two]; ring

/-- Gyroscopic orthogonality `⟪G, logWeightDrift m v⟫ = 0` whenever `⟪v, G⟫ = 0`. -/
theorem inner_logWeightDrift_eq_zero {m : ℝ} {v G : Rd} (hG : ⟪v, G⟫_ℝ = 0) :
    ⟪G, logWeightDrift m v⟫_ℝ = 0 := by
  rw [logWeightDrift_apply, inner_smul_right, real_inner_comm, hG, mul_zero]

/-- Exact zero-order conjugation term `w_m * Δ (w_m⁻¹)` for `w_m(v) = ⟨v⟩ ^ m`
(`prop:kt-weight-calculus`). -/
theorem mul_laplacian_inv_japaneseBracket_rpow (m : ℝ) (v : Rd) :
    jb v ^ m * Δ (fun w : Rd ↦ (jb w ^ m)⁻¹) v =
      -m * jb v ^ (-(2 : ℝ)) * ((d : ℝ) - (m + 2) * (‖v‖ ^ 2 / jb v ^ 2)) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hinv : (fun w : Rd ↦ (jb w ^ m)⁻¹) = fun w ↦ jb w ^ (-m) :=
    funext fun w ↦ (Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg w) m).symm
  rw [hinv, laplacian_japaneseBracket_rpow (-m) v]
  have hcancel : jb v ^ m * jb v ^ (-m - 2) = jb v ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  linear_combination (-m * ((d : ℝ) - (m + 2) * (‖v‖ ^ 2 / jb v ^ 2))) * hcancel

/-- Uniform bound `|w_m * Δ (w_m⁻¹)| ≤ |m| * (d + |m + 2|) * ⟨v⟩ ^ (-2)`
(`prop:kt-weight-calculus`). -/
theorem abs_mul_laplacian_inv_japaneseBracket_rpow_le (m : ℝ) (v : Rd) :
    |jb v ^ m * Δ (fun w : Rd ↦ (jb w ^ m)⁻¹) v| ≤
      |m| * ((d : ℝ) + |m + 2|) * jb v ^ (-(2 : ℝ)) := by
  have hpos := TauCeti.PDE.japaneseBracket_pos v
  have hinv : (fun w : Rd ↦ (jb w ^ m)⁻¹) = fun w ↦ jb w ^ (-m) :=
    funext fun w ↦ (Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg w) m).symm
  have hcancel : jb v ^ m * jb v ^ (-m - 2) = jb v ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hsub : |-m - 2| = |m + 2| := by rw [← abs_neg]; congr 1; ring
  rw [hinv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le m)]
  calc jb v ^ m * |Δ (fun w : Rd ↦ jb w ^ (-m)) v|
      ≤ jb v ^ m * (|-m| * ((d : ℝ) + |-m - 2|) * jb v ^ (-m - 2)) :=
        mul_le_mul_of_nonneg_left (abs_laplacian_japaneseBracket_rpow_le (-m) v)
          (Real.rpow_nonneg hpos.le m)
    _ = |m| * ((d : ℝ) + |m + 2|) * jb v ^ (-(2 : ℝ)) := by
        rw [abs_neg, hsub]; linear_combination (|m| * ((d : ℝ) + |m + 2|)) * hcancel

/-- Orthogonal invariance of the velocity Laplacian (`prop:kt-weight-calculus`):
for any linear isometry equivalence `R` of `ℝ^d`, `Δ (φ ∘ R) v = (Δ φ) (R v)`. -/
theorem laplacian_comp_orthogonal (R : Rd ≃ₗᵢ[ℝ] Rd) (φ : Rd → ℝ) (v : Rd) :
    Δ (φ ∘ R) v = (Δ φ) (R v) :=
  congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right R φ) v

/-- Specular reflection across the hyperplane `nᗮ` as a linear isometry equivalence on `ℝ^d`. -/
def specularReflectionEquiv (n : Rd) : Rd ≃ₗᵢ[ℝ] Rd := (Submodule.span ℝ {n})ᗮ.reflection

/-- Unfolding lemma for `specularReflectionEquiv`. -/
theorem specularReflectionEquiv_def (n : Rd) :
    specularReflectionEquiv n = (Submodule.span ℝ {n})ᗮ.reflection := by
  rw [specularReflectionEquiv]

/-- Explicit formula `specularReflectionEquiv n v = v - (2 * ⟪v, n⟫) • n` for unit `n`. -/
@[simp, grind =]
theorem specularReflectionEquiv_apply {n : Rd} (hn : ‖n‖ = 1) (v : Rd) :
    specularReflectionEquiv n v = v - (2 * ⟪v, n⟫_ℝ) • n := by
  rw [specularReflectionEquiv_def, TauCeti.reflection_orthogonal_singleton_apply hn v,
    real_inner_comm]

/-- Specular reflection is an involution: `R_n (R_n v) = v`. -/
@[simp, grind =]
theorem specularReflectionEquiv_involutive (n v : Rd) :
    specularReflectionEquiv n (specularReflectionEquiv n v) = v := by
  rw [specularReflectionEquiv_def]; exact Submodule.reflection_reflection _ v

/-- Specular reflection across `nᗮ` for a unit vector `n` has determinant `-1`. -/
theorem det_specularReflectionEquiv {n : Rd} (hn : ‖n‖ = 1) :
    LinearMap.det (specularReflectionEquiv n).toLinearMap = -1 := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  rw [specularReflectionEquiv_def]
  simpa using TauCeti.linearEquiv_det_reflection_orthogonal_singleton hn0

/-- Specular reflection preserves the Japanese bracket `⟨R_n v⟩ = ⟨v⟩`. -/
@[grind =]
theorem japaneseBracket_specularReflectionEquiv (n v : Rd) :
    jb (specularReflectionEquiv n v) = jb v := by simp [TauCeti.PDE.japaneseBracket_apply]

/-- The velocity Laplacian commutes with specular reflection (`prop:kt-weight-calculus`):
`Δ (φ ∘ R_n) v = (Δ φ) (R_n v)`. -/
theorem laplacian_comp_specularReflectionEquiv (n : Rd) (φ : Rd → ℝ) (v : Rd) :
    Δ (φ ∘ specularReflectionEquiv n) v = (Δ φ) (specularReflectionEquiv n v) :=
  laplacian_comp_orthogonal (specularReflectionEquiv n) φ v

end WeightCalculus

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem integrable_jb_rpow_indicator_ball (s R : ℝ) :
    Integrable (fun v : R3 ↦
      jb v ^ s * (Metric.ball (0 : R3) R).indicator (fun _ ↦ (1 : ℝ)) v) := by
  have heq : (fun v : R3 ↦ jb v ^ s * (Metric.ball (0 : R3) R).indicator (fun _ ↦ (1 : ℝ)) v) =
      (Metric.ball (0 : R3) R).indicator (fun v ↦ jb v ^ s) :=
    funext fun v ↦ by by_cases hv : v ∈ Metric.ball (0 : R3) R <;> simp [hv]
  rw [heq, integrable_indicator_iff isOpen_ball.measurableSet]
  exact ((TauCeti.PDE.continuous_japaneseBracket_rpow s).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : R3) R)).mono_set Metric.ball_subset_closedBall

private theorem integral_indicator_ball_fin_three {R : ℝ} (hR : 0 ≤ R) :
    ∫ v : R3, (Metric.ball (0 : R3) R).indicator (fun _ ↦ (1 : ℝ)) v =
      R ^ 3 * (Real.pi * 4 / 3) := by
  rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, volume_ball_fin_three_ofReal hR, ENNReal.toReal_ofReal (by positivity)]

private theorem weightedMassMomentumTensor_zero_diagonal_of_radial {g : R3 → ℝ}
    (hrad : ∀ (k : Fin 3) (v : R3),
      g (specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ)) v) = g v) :
    weightedMassMomentumTensor 0 g =
      Matrix.diagonal (fun i ↦ weightedMassMomentumTensor 0 g i i) := by
  have hflip : ∀ (k j : Fin 3) (v : R3),
      (specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ)) v) j =
        if j = k then -(v j) else v j := fun k j v ↦ by
    have hunit : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    rw [specularReflectionEquiv_apply hunit, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, one_mul, PiLp.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  have hsymm_neg : ∀ (i j : Fin 4) (k : Fin 3),
      (∀ v : R3, kineticLift (specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ)) v) i *
          kineticLift (specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ)) v) j =
        -(kineticLift v i * kineticLift v j)) →
      weightedMassMomentumTensor 0 g i j = 0 := fun i j k hneg ↦ by
    let R := specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ))
    have hcomp := R.measurePreserving.integral_comp
      R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun v ↦ jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v)
    have hneg_int :
        ∫ v, jb (R v) ^ (0 : ℝ) * kineticLift (R v) i * kineticLift (R v) j * g (R v) =
        -(∫ v, jb v ^ (0 : ℝ) * kineticLift v i * kineticLift v j * g v) := by
      rw [← integral_neg]; congr 1; funext v; simp only [Real.rpow_zero, one_mul]
      rw [hneg v, hrad k v]; ring
    rw [weightedMassMomentumTensor_apply]; linarith
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Fin.cases (fun h0 ↦ ?_) (fun i' hi' ↦ ?_) i hij
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ hsymm_neg 0 j'.succ j' fun v ↦ ?_) j h0
      rw [kineticLift_zero, kineticLift_zero, kineticLift_succ, kineticLift_succ, hflip]; simp
    · refine Fin.cases (fun _ ↦ hsymm_neg i'.succ 0 i' fun v ↦ ?_) (fun j' hne ↦ ?_) j hi'
      · rw [kineticLift_zero, kineticLift_zero, kineticLift_succ, kineticLift_succ, hflip]; simp
      · have hij' : i' ≠ j' := fun h ↦ hne (congrArg Fin.succ h)
        refine hsymm_neg i'.succ j'.succ i' fun v ↦ ?_
        rw [kineticLift_succ, kineticLift_succ, kineticLift_succ, kineticLift_succ,
          hflip, hflip, ite_eq_left rfl, ite_eq_right hij'.symm]; ring

/-- Non-vacuity witness: the unit-ball indicator `g = 1_{B(0, 1)}` on `ℝ³` satisfies all
hypotheses of `det_weightedMassMomentumTensor_ge` with `F = 1`, has mass `4π / 3 > 0`, and
strictly positive determinant `0 < det A_r[1_{B(0, 1)}]` for every `r ≥ 0`. -/
theorem unitBall_det_weightedMassMomentumTensor_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < (weightedMassMomentumTensor r
      ((Metric.ball (0 : R3) 1).indicator (fun _ ↦ (1 : ℝ)))).det := by
  set g : R3 → ℝ := (Metric.ball (0 : R3) 1).indicator (fun _ ↦ (1 : ℝ))
  have hg0 : ∀ᵐ v, 0 ≤ g v := ae_of_all _ fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
  have hg1 : ∀ᵐ v, g v ≤ 1 := ae_of_all _ fun v ↦ by
    by_cases hv : v ∈ Metric.ball (0 : R3) 1 <;> simp [g, hv]
  have hm : ∫ v, g v = Real.pi * 4 / 3 := by
    simpa [g] using integral_indicator_ball_fin_three zero_le_one
  have hge := det_weightedMassMomentumTensor_ge hr zero_lt_one hg0 hg1
    (integrable_jb_rpow_indicator_ball (r + 2) 1)
  have hrhs_pos : 0 < weightedDetConst r * (1 : ℝ) ^ (-(2 : ℝ) - 4 * r / 3) *
      (∫ v, g v) ^ (6 + 4 * r / 3) := by
    rw [hm, Real.one_rpow, mul_one]
    exact mul_pos (weightedDetConst_pos r) (Real.rpow_pos_of_pos (by positivity) _)
  exact hrhs_pos.trans_le hge

/-- Boundary sharpness witness: at `g = 0`, the mass and determinant both vanish. -/
theorem weightedMassMomentumTensor_zero_det (r : ℝ) :
    (weightedMassMomentumTensor r (fun _ ↦ (0 : ℝ))).det = 0 := by simp

/-- Nonnegativity sharpness witness: dropping `0 ≤ g` allows a bounded compactly supported
signed density `g = 1_{B(0, 2)} - 9 * 1_{B(0, 1)}` with `g ≤ 1`, `⟨v⟩² g ∈ L¹(ℝ³)`, and
`det A_0[g] < 0`. -/
theorem exists_signed_det_weightedMassMomentumTensor_neg :
    ∃ g : R3 → ℝ, (∀ v, g v ≤ 1) ∧ Integrable (fun v ↦ jb v ^ (2 : ℝ) * g v) ∧
      (weightedMassMomentumTensor 0 g).det < 0 := by
  let χ : ℝ → R3 → ℝ := fun R ↦ (Metric.ball (0 : R3) R).indicator (fun _ ↦ (1 : ℝ))
  let g : R3 → ℝ := fun v ↦ χ 2 v - 9 * χ 1 v
  have hχ_rad : ∀ (R : ℝ) (k : Fin 3) (v : R3),
      χ R (specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ)) v) = χ R v := fun R k v ↦ by
    have hmem : specularReflectionEquiv (EuclideanSpace.single k (1 : ℝ)) v ∈
        Metric.ball (0 : R3) R ↔ v ∈ Metric.ball (0 : R3) R := by
      rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right,
        LinearIsometryEquiv.norm_map (specularReflectionEquiv _)]
    by_cases hv : v ∈ Metric.ball (0 : R3) R
    · rw [show χ R (specularReflectionEquiv _ v) = 1 from Set.indicator_of_mem (hmem.mpr hv) _,
        show χ R v = 1 from Set.indicator_of_mem hv _]
    · rw [show χ R (specularReflectionEquiv _ v) = 0 from Set.indicator_of_notMem (mt hmem.mp hv) _,
        show χ R v = 0 from Set.indicator_of_notMem hv _]
  have hle1 : ∀ v, g v ≤ 1 := fun v ↦ by
    by_cases h2 : v ∈ Metric.ball (0 : R3) 2 <;> by_cases h1 : v ∈ Metric.ball (0 : R3) 1 <;>
      simp [g, χ, h1, h2]
    norm_num
  have hg_int : Integrable (fun v ↦ jb v ^ (2 : ℝ) * g v) := by
    have heq : (fun v ↦ jb v ^ (2 : ℝ) * g v) =
        fun v ↦ jb v ^ (2 : ℝ) * χ 2 v - 9 * (jb v ^ (2 : ℝ) * χ 1 v) :=
      funext fun v ↦ by dsimp [g]; ring
    rw [heq]
    exact (integrable_jb_rpow_indicator_ball 2 2).sub
      ((integrable_jb_rpow_indicator_ball 2 1).const_mul 9)
  have hdiag := weightedMassMomentumTensor_zero_diagonal_of_radial (g := g)
    fun k v ↦ by dsimp only [g]; rw [hχ_rad 2 k v, hχ_rad 1 k v]
  have h00_neg : weightedMassMomentumTensor 0 g 0 0 < 0 := by
    have hi1 : Integrable (χ 1) := by simpa [χ] using integrable_jb_rpow_indicator_ball 0 1
    have hi2 : Integrable (χ 2) := by simpa [χ] using integrable_jb_rpow_indicator_ball 0 2
    rw [weightedMassMomentumTensor_apply]
    simp only [Real.rpow_zero, one_mul, kineticLift_zero, mul_one]
    change ∫ v, (χ 2 v - 9 * χ 1 v) < 0
    rw [integral_sub hi2 (hi1.const_mul 9), integral_const_mul,
      integral_indicator_ball_fin_three (by norm_num : (0 : ℝ) ≤ 2),
      integral_indicator_ball_fin_three zero_le_one]
    nlinarith [Real.pi_pos]
  have hB₁_pos : ∀ k : Fin 3, 0 < ∫ v : R3, v k * v k * χ 1 v := fun k ↦ by
    have hdiag1 := weightedMassMomentumTensor_zero_diagonal_of_radial (hχ_rad 1)
    have hdet1 : 0 < (weightedMassMomentumTensor 0 (χ 1)).det :=
      unitBall_det_weightedMassMomentumTensor_pos le_rfl
    rw [hdiag1, Matrix.det_diagonal] at hdet1
    have hne : weightedMassMomentumTensor 0 (χ 1) k.succ k.succ ≠ 0 := fun h0 ↦
      hdet1.ne' (Finset.prod_eq_zero (Finset.mem_univ k.succ) h0)
    have hnn : 0 ≤ ∫ v : R3, v k * v k * χ 1 v := integral_nonneg fun v ↦
      mul_nonneg (mul_self_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v)
    exact lt_of_le_of_ne hnn (Ne.symm (by simpa [weightedMassMomentumTensor_apply] using hne))
  have hkk_pos : ∀ k : Fin 3, 0 < weightedMassMomentumTensor 0 g k.succ k.succ := fun k ↦ by
    have hint_sq : ∀ R : ℝ, Integrable (fun v : R3 ↦ v k * v k * χ R v) := fun R ↦ by
      simpa [Real.rpow_zero, χ] using integrable_weightedMassMomentumTensor_entry (r := 0)
        (by simpa using integrable_jb_rpow_indicator_ball 2 R) k.succ k.succ
    have hscale : ∫ v : R3, v k * v k * χ 2 v = 32 * ∫ v : R3, v k * v k * χ 1 v := by
      have hchg := Measure.integral_comp_smul (μ := volume)
        (fun v : R3 ↦ v k * v k * χ 2 v) (2 : ℝ)
      rw [finrank_euclideanSpace_fin] at hchg
      have hmem : ∀ v : R3, (2 : ℝ) • v ∈ Metric.ball (0 : R3) 2 ↔ v ∈ Metric.ball (0 : R3) 1 :=
        fun v ↦ by
          simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_ofNat]
          constructor <;> intro h <;> linarith
      have hlhs : ∫ v : R3, ((2 : ℝ) • v) k * ((2 : ℝ) • v) k * χ 2 ((2 : ℝ) • v) =
          4 * ∫ v : R3, v k * v k * χ 1 v := by
        rw [← integral_const_mul]; congr 1; funext v
        by_cases hv : v ∈ Metric.ball (0 : R3) 1
        · rw [show χ 2 ((2 : ℝ) • v) = 1 from Set.indicator_of_mem ((hmem v).mpr hv) _,
            show χ 1 v = 1 from Set.indicator_of_mem hv _]
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
        · rw [show χ 2 ((2 : ℝ) • v) = 0 from Set.indicator_of_notMem (mt (hmem v).mp hv) _,
            show χ 1 v = 0 from Set.indicator_of_notMem hv _]; ring
      rw [hlhs] at hchg; norm_num [smul_eq_mul] at hchg; linarith
    rw [weightedMassMomentumTensor_apply]; simp only [Real.rpow_zero, one_mul, kineticLift_succ]
    have hsplit : (fun v : R3 ↦ v k * v k * g v) =
        fun v ↦ v k * v k * χ 2 v - 9 * (v k * v k * χ 1 v) := funext fun v ↦ by dsimp [g]; ring
    rw [hsplit, integral_sub (hint_sq 2) ((hint_sq 1).const_mul 9), integral_const_mul, hscale]
    linarith [hB₁_pos k]
  refine ⟨g, hle1, hg_int, ?_⟩
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  have hprod_pos : 0 < weightedMassMomentumTensor 0 g 1 1 *
      weightedMassMomentumTensor 0 g 2 2 * weightedMassMomentumTensor 0 g 3 3 :=
    mul_pos (mul_pos (hkk_pos 0) (hkk_pos 1)) (hkk_pos 2)
  nlinarith

end Witnesses

end KineticTransport
