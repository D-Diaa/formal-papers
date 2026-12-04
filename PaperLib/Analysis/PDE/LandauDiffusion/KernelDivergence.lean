/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.LandauDiffusion.SplittingBounds

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Kernel Regularity and Divergence Identities for the Landau–Coulomb Kernel

Pointwise smoothness, Fréchet derivatives, operator-norm bounds, local integrability, and exact
divergence identities away from the pole $z = 0$ for the $d$-dimensional Landau–Coulomb matrix
kernel `PDE.landauKernel` and the canonical Newtonian force kernel
`KineticTransport.newtonianForceKernel` on `EuclideanSpace ℝ (Fin d)` in Lean under standard Lean
axioms:

1. **Landau–Coulomb kernel regularity & divergence** (`\label{thm:ld-kernel-div}`):
   * `PDE.contDiffAt_landauKernel_apply`: `w ↦ landauKernel d w i j` is `C^∞` at `z ≠ 0`.
   * `PDE.hasFDerivAt_landauKernel_apply`: exact Fréchet derivative away from `0`.
   * `PDE.norm_fderiv_landauKernel_apply_le`:
     `‖fderiv ℝ (fun w ↦ landauKernel d w i j) z‖ ≤ 2 d c_d ‖z‖^{1 - d}` for `3 ≤ d` and `z ≠ 0`.
   * `PDE.sum_fderiv_landauKernel_eq_neg_newtonianForceKernel`:
     `∑ i : Fin d, ∂_{z_i} K_{d,ij}(z) = -K_{d,j}^{\mathrm{Newt}}(z)` for `3 ≤ d` and `z ≠ 0`.
   * `PDE.locallyIntegrable_landauKernel`: each entry `K_{d,ij}` is locally integrable
     on `ℝ^d` for `3 ≤ d`.
2. **Newtonian force kernel regularity & zero divergence away from the pole**:
   * `PDE.contDiffAt_newtonianForceKernel`,
     `PDE.sum_fderiv_newtonianForceKernel_eq_zero`, and
     `PDE.locallyIntegrable_newtonianForceKernel`.
3. **Pole and dimension sharpness witnesses**:
   * `PDE.not_differentiableAt_landauKernel_zero`: `K_{d,ij}` is not differentiable at
     `z = 0` when `3 ≤ d`.
   * `PDE.not_differentiableAt_landauKernel_two_zero`: even at `d = 2`, `K_{2,00}` is
     discontinuous and non-differentiable at `z = 0`.

## Main declarations

* `PDE.contDiffAt_landauKernel_apply`, `PDE.hasFDerivAt_landauKernel_apply`,
  `PDE.norm_fderiv_landauKernel_apply_le`,
  `PDE.sum_fderiv_landauKernel_eq_neg_newtonianForceKernel`,
  `PDE.locallyIntegrable_landauKernel`
* `PDE.contDiffAt_newtonianForceKernel`,
  `PDE.sum_fderiv_newtonianForceKernel_eq_zero`,
  `PDE.locallyIntegrable_newtonianForceKernel`
* `PDE.not_differentiableAt_landauKernel_zero`,
  `PDE.not_differentiableAt_landauKernel_two_zero`
-/

public section

noncomputable section

namespace PDE

open Filter KineticTransport MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff RealInnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Pointwise Landau Kernel Derivative and Divergence (`thm:ld-divergence-identities` (a)) -/

section LandauKernelDivergence

private lemma landauKernel_apply_eq (d : ℕ) (z : E d) (i j : Fin d) :
    landauKernel d z i j =
      landauConst d * ((if i = j then (1 : ℝ) else 0) * ‖z‖ ^ (2 - (d : ℝ)) -
        (z i * z j) * ‖z‖ ^ (-(d : ℝ))) := by
  rw [landauKernel_apply, tangentProjMatrix_apply, mul_sub]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpow : ‖z‖ ^ (2 - (d : ℝ)) / ‖z‖ ^ 2 = ‖z‖ ^ (-(d : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_neg hzn.le, ← Real.rpow_add hzn]
      congr 1; ring
    calc landauConst d * ‖z‖ ^ (2 - (d : ℝ)) * (if i = j then 1 else 0) -
          landauConst d * ‖z‖ ^ (2 - (d : ℝ)) * (z i * z j / ‖z‖ ^ 2)
        = landauConst d * ((if i = j then (1 : ℝ) else 0) * ‖z‖ ^ (2 - (d : ℝ)) -
            (z i * z j) * (‖z‖ ^ (2 - (d : ℝ)) / ‖z‖ ^ 2)) := by ring
      _ = landauConst d * ((if i = j then (1 : ℝ) else 0) * ‖z‖ ^ (2 - (d : ℝ)) -
            (z i * z j) * ‖z‖ ^ (-(d : ℝ))) := by rw [hpow]

/-- Away from the pole `z = 0`, every entry `w ↦ landauKernel d w i j` is `C^∞`. -/
theorem contDiffAt_landauKernel_apply (d : ℕ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ≠ 0) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun w ↦ landauKernel d w i j) z := by
  rw [show (fun w : E d ↦ landauKernel d w i j) = fun w ↦
      landauConst d * ((if i = j then (1 : ℝ) else 0) * ‖w‖ ^ (2 - (d : ℝ)) -
        (EuclideanSpace.proj i w * EuclideanSpace.proj j w) * ‖w‖ ^ (-(d : ℝ))) from
    funext fun w ↦ landauKernel_apply_eq d w i j]
  have hn := norm_ne_zero_iff.mpr hz
  exact contDiffAt_const.mul
    ((contDiffAt_const.mul ((contDiffAt_norm ℝ hz).rpow_const_of_ne hn)).sub
      (((EuclideanSpace.proj i).contDiff.contDiffAt.mul
        (EuclideanSpace.proj j).contDiff.contDiffAt).mul
        ((contDiffAt_norm ℝ hz).rpow_const_of_ne hn)))

/-- Exact Fréchet derivative of `w ↦ landauKernel d w i j` away from `z = 0`. -/
theorem hasFDerivAt_landauKernel_apply (d : ℕ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (i j : Fin d) :
    HasFDerivAt (fun w ↦ landauKernel d w i j)
      (landauConst d •
        ((((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
            (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z) -
          (‖z‖ ^ (-(d : ℝ)) * z i) • EuclideanSpace.proj j -
          (‖z‖ ^ (-(d : ℝ)) * z j) • EuclideanSpace.proj i)) z := by
  rw [show (fun w : E d ↦ landauKernel d w i j) = fun w ↦
      landauConst d * ((if i = j then (1 : ℝ) else 0) * ‖w‖ ^ (2 - (d : ℝ)) -
        (w i * w j) * ‖w‖ ^ (-(d : ℝ))) from funext fun w ↦ landauKernel_apply_eq d w i j]
  have hnorm1 : HasFDerivAt (fun w : E d ↦ ‖w‖ ^ (2 - (d : ℝ)))
      (((2 - (d : ℝ)) * ‖z‖ ^ (-(d : ℝ))) • innerSL ℝ z) z := by
    rw [show -(d : ℝ) = (2 - (d : ℝ)) - 2 by ring]
    exact TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - (d : ℝ)) hz
  have hnorm2 : HasFDerivAt (fun w : E d ↦ ‖w‖ ^ (-(d : ℝ)))
      ((-(d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z) z :=
    TauCeti.hasFDerivAt_norm_rpow_of_ne (-(d : ℝ)) hz
  refine (((hnorm1.const_mul (if i = j then (1 : ℝ) else 0)).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).mul hnorm2)).const_mul
    (landauConst d)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, add_apply, Pi.mul_apply, innerSL_apply_apply, PiLp.proj_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- Operator norm bound `‖D(K_{d,ij})(z)‖ ≤ 2 d c_d ‖z‖ ^ (1 - d)` for `3 ≤ d` and `z ≠ 0`. -/
theorem norm_fderiv_landauKernel_apply_le {d : ℕ} (hd : 3 ≤ d)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (i j : Fin d) :
    ‖fderiv ℝ (fun w ↦ landauKernel d w i j) z‖ ≤
      2 * (d : ℝ) * landauConst d * ‖z‖ ^ (1 - (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ landauConst d := landauConst_nonneg (by omega)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hpow1 : ‖z‖ ^ (-(d : ℝ)) * ‖z‖ = ‖z‖ ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add_one hzn.ne', neg_add_eq_sub]
  have hpow2 : ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ = ‖z‖ ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzn, ← Real.rpow_add_one hzn.ne']
    congr 1; ring
  have hproj (k l : Fin d) :
      ‖(‖z‖ ^ (-(d : ℝ)) * z k) • EuclideanSpace.proj (𝕜 := ℝ) l‖ ≤ ‖z‖ ^ (1 - (d : ℝ)) := by
    have hzk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
    have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) l‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v l
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    calc ‖z‖ ^ (-(d : ℝ)) * |z k| * ‖EuclideanSpace.proj (𝕜 := ℝ) l‖
        ≤ ‖z‖ ^ (-(d : ℝ)) * ‖z‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzk (Real.rpow_nonneg hzn.le _)) hp
            (norm_nonneg _) (by positivity)
      _ = ‖z‖ ^ (1 - (d : ℝ)) := by rw [mul_one, hpow1]
  have hcoef : |((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
      (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2))| * ‖z‖ ≤
      (2 * (d : ℝ) - 2) * ‖z‖ ^ (1 - (d : ℝ)) := by
    have h1 : |(if i = j then (2 : ℝ) - d else 0)| ≤ (d : ℝ) - 2 := by
      split_ifs <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_zero]] <;> linarith
    have h2 : |(d : ℝ) * z i * z j| ≤ (d : ℝ) * ‖z‖ ^ 2 := by
      calc |(d : ℝ) * z i * z j| = (d : ℝ) * (|z i| * |z j|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), mul_assoc]
        _ ≤ (d : ℝ) * (‖z‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hzi hzj (abs_nonneg _) (norm_nonneg _))
              (Nat.cast_nonneg d)
        _ = (d : ℝ) * ‖z‖ ^ 2 := by rw [sq]
    have hle : |((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
        (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2))| ≤
        ((d : ℝ) - 2) * ‖z‖ ^ (-(d : ℝ)) + (d : ℝ) * ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - 2) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]; gcongr
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]; gcongr
    calc |((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
            (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2))| * ‖z‖
        ≤ (((d : ℝ) - 2) * ‖z‖ ^ (-(d : ℝ)) +
            (d : ℝ) * ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - 2)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hle hzn.le
      _ = ((d : ℝ) - 2) * (‖z‖ ^ (-(d : ℝ)) * ‖z‖) +
            (d : ℝ) * (‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖) := by ring
      _ = (2 * (d : ℝ) - 2) * ‖z‖ ^ (1 - (d : ℝ)) := by rw [hpow1, hpow2]; ring
  rw [(hasFDerivAt_landauKernel_apply d hz i j).fderiv, norm_smul, Real.norm_of_nonneg hc0]
  have htri : ‖(((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
        (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z) -
      (‖z‖ ^ (-(d : ℝ)) * z i) • EuclideanSpace.proj j -
      (‖z‖ ^ (-(d : ℝ)) * z j) • EuclideanSpace.proj i‖ ≤ 2 * (d : ℝ) * ‖z‖ ^ (1 - (d : ℝ)) := by
    calc _ ≤ ‖(((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
              (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z) -
            (‖z‖ ^ (-(d : ℝ)) * z i) • EuclideanSpace.proj j‖ +
          ‖(‖z‖ ^ (-(d : ℝ)) * z j) • EuclideanSpace.proj i‖ := norm_sub_le _ _
      _ ≤ (‖(((if i = j then (2 : ℝ) - d else 0) * ‖z‖ ^ (-(d : ℝ)) +
              (d : ℝ) * z i * z j * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z)‖ +
            ‖(‖z‖ ^ (-(d : ℝ)) * z i) • EuclideanSpace.proj j‖) +
          ‖(‖z‖ ^ (-(d : ℝ)) * z j) • EuclideanSpace.proj i‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (2 * (d : ℝ) - 2) * ‖z‖ ^ (1 - (d : ℝ)) + ‖z‖ ^ (1 - (d : ℝ)) +
          ‖z‖ ^ (1 - (d : ℝ)) := by
          rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
          linarith [hcoef, hproj i j, hproj j i]
      _ = 2 * (d : ℝ) * ‖z‖ ^ (1 - (d : ℝ)) := by ring
  exact (mul_le_mul_of_nonneg_left htri hc0).trans_eq (by ring)

/-- **Pointwise kernel divergence** (`\label{thm:ld-divergence-identities}`(a)): for `d ≥ 3`,
`z ≠ 0`, and `j : Fin d`, `∑ i : Fin d, ∂_{z_i} K_{d,ij}(z) = -K_{d,j}^{\mathrm{Newt}}(z)`. -/
theorem sum_fderiv_landauKernel_eq_neg_newtonianForceKernel {d : ℕ} (hd : 3 ≤ d)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (j : Fin d) :
    ∑ i : Fin d, fderiv ℝ (fun w ↦ landauKernel d w i j) z (EuclideanSpace.single i 1) =
      -newtonianForceKernel d z j := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_sq : ∑ i : Fin d, z i * z i = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hpow : ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzn]; congr 1; ring
  have hterm (i : Fin d) :
      fderiv ℝ (fun w ↦ landauKernel d w i j) z (EuclideanSpace.single i 1) =
        landauConst d *
          ((if i = j then ((2 : ℝ) - d) * ‖z‖ ^ (-(d : ℝ)) * z j else 0) +
            (d : ℝ) * z j * ‖z‖ ^ (-(d : ℝ) - 2) * (z i * z i) -
            (if i = j then ‖z‖ ^ (-(d : ℝ)) * z j else 0) -
            ‖z‖ ^ (-(d : ℝ)) * z j) := by
    rw [(hasFDerivAt_landauKernel_apply d hz i j).fderiv]
    simp only [smul_apply, sub_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      conj_trivial, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hnorm_sq, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hinner :
      ((2 : ℝ) - d) * ‖z‖ ^ (-(d : ℝ)) * z j +
          (d : ℝ) * z j * ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ ^ 2 -
          ‖z‖ ^ (-(d : ℝ)) * z j - ‖z‖ ^ (-(d : ℝ)) * ((d : ℝ) * z j) =
        -((d : ℝ) - 1) * (‖z‖ ^ (-(d : ℝ)) * z j) := by
    calc _ = ((2 : ℝ) - d) * ‖z‖ ^ (-(d : ℝ)) * z j +
            (d : ℝ) * z j * (‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ ^ 2) -
            ‖z‖ ^ (-(d : ℝ)) * z j - (d : ℝ) * (‖z‖ ^ (-(d : ℝ)) * z j) := by ring
      _ = -((d : ℝ) - 1) * (‖z‖ ^ (-(d : ℝ)) * z j) := by rw [hpow]; ring
  rw [hinner, landauConst_def, newtonianForceKernel_def, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  field_simp [hd1]

/-- Local integrability of each entry `z ↦ landauKernel d z i j` on `ℝ^d` for `3 ≤ d`. -/
theorem locallyIntegrable_landauKernel {d : ℕ} (hd : 3 ≤ d) (i j : Fin d) :
    LocallyIntegrable (fun z : EuclideanSpace ℝ (Fin d) ↦ landauKernel d z i j) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hω := TauCeti.volume_real_unitBall_pos d
  let c : ℝ := landauConst d * ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))
  have hc0 : 0 ≤ c := mul_nonneg (landauConst_nonneg (by omega))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) hω.le)
  refine ((TauCeti.locallyIntegrable_newtonianKernel d).smul c).mono
    (((measurable_landauKernel d).eval_matrix).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  have hle : |landauKernel d z i j| ≤ c * TauCeti.newtonianKernel d z := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [landauKernel_zero hd, Matrix.zero_apply, abs_zero, TauCeti.newtonianKernel_zero, mul_zero]
    · have heq : c * TauCeti.newtonianKernel d z = landauConst d * ‖z‖ ^ (2 - (d : ℝ)) := by
        rw [TauCeti.newtonianKernel_def]; dsimp [c]; field_simp [hd0, hd2, hω.ne']
      rw [heq]; exact abs_landauKernel_apply_le (by omega) z i j
  change ‖landauKernel d z i j‖ ≤ ‖c * TauCeti.newtonianKernel d z‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hc0 _)]
  · exact hle
  · rw [TauCeti.newtonianKernel_def]
    have hinv : 0 ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) hω.le)
    exact mul_nonneg hinv (Real.rpow_nonneg (norm_nonneg _) _)

end LandauKernelDivergence

/-! ### 2. Newtonian Force Kernel Regularity and Zero Divergence -/

section NewtonianForceKernelDivergence

/-- Away from `z = 0`, the Newtonian force kernel `KineticTransport.newtonianForceKernel d`
is `C^∞`. -/
theorem contDiffAt_newtonianForceKernel (d : ℕ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (newtonianForceKernel d) z := by
  rw [show newtonianForceKernel d = fun w : E d ↦
      ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ • (‖w‖ ^ (-(d : ℝ)) • w) from
    funext (newtonianForceKernel_def d)]
  exact (((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)).smul
    contDiffAt_id).const_smul (((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹)

private lemma hasFDerivAt_newtonianForceKernel {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ≠ 0) :
    HasFDerivAt (newtonianForceKernel d)
      (((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
        (‖z‖ ^ (-(d : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((-(d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z).smulRight z)) z := by
  rw [funext (newtonianForceKernel_def d)]
  exact ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-(d : ℝ)) hz).smul (hasFDerivAt_id z)).const_smul
    (((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹)

/-- Away from `z = 0`, the Newtonian force kernel is divergence-free:
`∑ i : Fin d, ∂_{z_i} K_{d,i}^{\mathrm{Newt}}(z) = 0`. -/
theorem sum_fderiv_newtonianForceKernel_eq_zero {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ≠ 0) :
    ∑ i : Fin d, fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i = 0 := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_sq : ∑ i : Fin d, z i * z i = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hpow : ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzn]; congr 1; ring
  have hterm (i : Fin d) :
      fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i =
        ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ *
          (‖z‖ ^ (-(d : ℝ)) - (d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2) * (z i * z i)) := by
    rw [(hasFDerivAt_newtonianForceKernel hz).fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      conj_trivial, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hnorm_sq, mul_assoc (d : ℝ), hpow]
  ring

/-- Local integrability of `KineticTransport.newtonianForceKernel d` on `ℝ^d` for `d ≥ 3`
(in fact `d ≥ 2`). -/
theorem locallyIntegrable_newtonianForceKernel {d : ℕ} (hd : 3 ≤ d) :
    LocallyIntegrable (newtonianForceKernel d) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hω := TauCeti.volume_real_unitBall_pos d
  have hnorm_loc : LocallyIntegrable (fun z : E d ↦ ‖z‖ ^ (1 - (d : ℝ))) volume :=
    (TauCeti.locallyIntegrable_norm_sub_rpow (E := E d) (mu := volume) (s := 1 - (d : ℝ))
      (by rw [finrank_euclideanSpace_fin]; linarith) 0).congr (ae_of_all _ fun z ↦ by simp)
  have hsing : LocallyIntegrable (fun z : E d ↦
      ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ * ‖z‖ ^ (1 - (d : ℝ))) volume :=
    (hnorm_loc.smul (((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹)).congr
      (ae_of_all _ fun _ ↦ rfl)
  refine hsing.mono (measurable_newtonianForceKernel d).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) hω.le))
    (Real.rpow_nonneg (norm_nonneg _) _))]
  exact (norm_newtonianForceKernel (by omega) z).le

end NewtonianForceKernelDivergence

/-! ### 3. Pole-Singularity and Dimension Sharpness Witnesses -/

section Witnesses

private lemma tendsto_abs_rpow_atTop {s : ℝ} (hs : s < 0) :
    Tendsto (fun t : ℝ ↦ |t| ^ s) (𝓝[≠] (0 : ℝ)) atTop := by
  have habs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
        eventually_mem_nhdsWithin.mono fun _ ht ↦ abs_pos.mpr ht⟩
  exact (tendsto_rpow_neg_nhdsGT_zero hs).comp habs

/-- **Pole-singularity sharpness (`z ≠ 0`)**: in dimension `d ≥ 3`, every entry
`w ↦ landauKernel d w i j` fails to be differentiable at the origin `0`. -/
theorem not_differentiableAt_landauKernel_zero {d : ℕ} (hd : 3 ≤ d) (i j : Fin d) :
    ¬DifferentiableAt ℝ (fun w ↦ landauKernel d w i j) (0 : EuclideanSpace ℝ (Fin d)) := by
  intro hdiff
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_pos : 0 < landauConst d := landauConst_pos (by omega)
  have h0 : landauKernel d 0 i j = 0 := by rw [landauKernel_zero hd, Matrix.zero_apply]
  have hlim0 : Tendsto (fun w : E d ↦ landauKernel d w i j) (𝓝 0) (𝓝 0) :=
    h0 ▸ hdiff.continuousAt.tendsto
  by_cases hij : i = j
  · subst hij
    let k : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hki : k ≠ i := fun heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp [k] at hval
      rcases (by omega : i.1 + 1 < d ∨ i.1 + 1 = d) with hlt | heqd
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [heqd, Nat.mod_self] at hval; omega
    let ek : E d := EuclideanSpace.single k 1
    have hek_norm : ‖ek‖ = 1 := by simp [ek]
    have ht_lim : Tendsto (fun t : ℝ ↦ t • ek) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ t • ek).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hval : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        landauKernel d (t • ek) i i = landauConst d * |t| ^ (2 - (d : ℝ)) :=
      eventually_mem_nhdsWithin.mono fun t _ ↦ by
        have heki : ek i = 0 := by simp [ek, hki.symm]
        rw [landauKernel_apply, tangentProjMatrix_apply, PiLp.smul_apply, smul_eq_mul, heki,
          mul_zero, zero_mul, zero_div, sub_zero, norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
        simp only [↓reduceIte, mul_one]
    exact not_tendsto_nhds_of_tendsto_atTop
      ((tendsto_abs_rpow_atTop (s := 2 - (d : ℝ)) (by linarith)).const_mul_atTop hc_pos) 0
      ((hlim0.comp ht_lim).congr' hval)
  · let dir : E d := EuclideanSpace.single i 1 + EuclideanSpace.single j 1
    have hdir_norm : ‖dir‖ = Real.sqrt 2 := by
      have hsq : ‖dir‖ ^ 2 = 2 := by
        have hortho : inner ℝ (EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) = 0 := by
          simp [EuclideanSpace.inner_single_left, Ne.symm hij]
        have hortho' : inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)) = 0 := by rwa [real_inner_comm]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, PiLp.norm_single,
          PiLp.norm_single, hortho, hortho']
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg dir), hsq]
    have ht_lim : Tendsto (fun t : ℝ ↦ t • dir) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ t • dir).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hval : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        -landauKernel d (t • dir) i j =
          (landauConst d * (Real.sqrt 2) ^ (2 - (d : ℝ)) / 2) * |t| ^ (2 - (d : ℝ)) :=
      eventually_mem_nhdsWithin.mono fun t (ht0 : t ≠ 0) ↦ by
        have hdi : dir i = 1 := by simp [dir, hij]
        have hdj : dir j = 1 := by simp [dir, Ne.symm hij]
        have hnorm_t : ‖t • dir‖ = |t| * Real.sqrt 2 := by
          rw [norm_smul, Real.norm_eq_abs, hdir_norm]
        rw [landauKernel_apply, tangentProjMatrix_apply]
        simp only [hij, ↓reduceIte, zero_sub, hnorm_t,
          Real.mul_rpow (abs_nonneg t) (Real.sqrt_nonneg 2), PiLp.smul_apply, smul_eq_mul,
          hdi, hdj, mul_one, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [ht0]
    have hc2_pos : 0 < landauConst d * (Real.sqrt 2) ^ (2 - (d : ℝ)) / 2 :=
      div_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)) zero_lt_two
    have hneg0 : Tendsto (fun t : ℝ ↦ -landauKernel d (t • dir) i j) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (hlim0.comp ht_lim).neg
    exact not_tendsto_nhds_of_tendsto_atTop
      ((tendsto_abs_rpow_atTop (s := 2 - (d : ℝ)) (by linarith)).const_mul_atTop hc2_pos) 0
      (hneg0.congr' hval)

/-- **Dimension sharpness (`3 ≤ d` vs `d = 2`)**: even in dimension `d = 2` where `2 - d = 0`
eliminates radial blowup, `landauKernel 2 0 0 0 = landauConst 2 ≠ 0` while `landauKernel 2`
vanishes along the first coordinate axis, so `w ↦ landauKernel 2 w 0 0` is discontinuous and
non-differentiable at `0`. -/
theorem not_differentiableAt_landauKernel_two_zero :
    landauKernel 2 0 0 0 ≠ 0 ∧
      ¬DifferentiableAt ℝ (fun w ↦ landauKernel 2 w 0 0) (0 : EuclideanSpace ℝ (Fin 2)) := by
  have hc_pos : 0 < landauConst 2 := landauConst_pos (by omega)
  have h0 : landauKernel 2 0 0 0 = landauConst 2 := by simp [landauKernel_apply]
  refine ⟨by rw [h0]; exact hc_pos.ne', fun hdiff ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have ht_lim : Tendsto (fun t : ℝ ↦ t • e₀) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ t • e₀).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hf_lim : Tendsto (fun t : ℝ ↦ landauKernel 2 (t • e₀) 0 0) (𝓝[≠] (0 : ℝ))
      (𝓝 (landauConst 2)) := h0 ▸ (hdiff.continuousAt.tendsto.comp ht_lim)
  have hzero : ∀ᶠ t in 𝓝[≠] (0 : ℝ), landauKernel 2 (t • e₀) 0 0 = 0 :=
    eventually_mem_nhdsWithin.mono fun t (ht0 : t ≠ 0) ↦ by
      have he0 : e₀ 0 = 1 := by simp [e₀]
      rw [landauKernel_apply, tangentProjMatrix_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one,
        norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, ← sq, sq_abs, div_self (pow_ne_zero 2 ht0)]
      simp only [↓reduceIte, sub_self, mul_zero]
  have hlim0 : Tendsto (fun t : ℝ ↦ landauKernel 2 (t • e₀) 0 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  exact hc_pos.ne' (tendsto_nhds_unique hf_lim hlim0)

end Witnesses

end PDE
