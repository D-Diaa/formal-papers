/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.AnnularBogovskii.Piola
public import PaperLib.Analysis.StokesOseenExterior.BoundaryHierarchy

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial Diffeomorphisms and Piola Scaling Bounds on Thin Spherical Shells

This module constructs explicit smooth radial diffeomorphisms between a thin three-dimensional
spherical shell $A_{R, L} = \{y \in \mathbb{R}^3 : R < \|y\| < L R\}$ ($R > 0$, $L > 1$) and the
unit reference shell $U = \{x \in \mathbb{R}^3 : 1 < \|x\| < 2\}$, and establishes exact Fréchet
derivative, Jacobian determinant, and contravariant Piola matrix formulas with $R$-independent
and $(L - 1)$-explicit bounds for $1 < L \le L_{\max}$.

## Main declarations

* `AnnularBogovskii.annularRadialToUnit`, `AnnularBogovskii.annularRadialFromUnit`: radial
  diffeomorphisms $\Phi_{R, L} : A_{R, L} \to U$ and $\Psi_{R, L} : U \to A_{R, L}$ with `_def`
  and `@[simp]` `_apply` APIs.
* `AnnularBogovskii.norm_annularRadialToUnit`, `AnnularBogovskii.norm_annularRadialFromUnit`,
  `AnnularBogovskii.mapsTo_annularRadialToUnit`, `AnnularBogovskii.mapsTo_annularRadialFromUnit`,
  `AnnularBogovskii.leftInvOn_annularRadialFromUnit`,
  `AnnularBogovskii.leftInvOn_annularRadialToUnit`,
  `AnnularBogovskii.injOn_annularRadialToUnit`, `AnnularBogovskii.injOn_annularRadialFromUnit`:
  norm formulas and bijectivity between `sphericalShell 3 R (L * R)` and `sphericalShell 3 1 2`.
* `AnnularBogovskii.contDiffOn_annularRadialToUnit`,
  `AnnularBogovskii.contDiffOn_annularRadialFromUnit`,
  `AnnularBogovskii.fderiv_annularRadialToUnit`, `AnnularBogovskii.fderiv_annularRadialFromUnit`,
  `AnnularBogovskii.det_fderiv_annularRadialToUnit`,
  `AnnularBogovskii.det_fderiv_annularRadialFromUnit`,
  `AnnularBogovskii.det_fderiv_annularRadialToUnit_pos`,
  `AnnularBogovskii.det_fderiv_annularRadialFromUnit_pos`: $C^\infty$ regularity, exact Fréchet
  derivatives, and positive Jacobian determinants.
* `AnnularBogovskii.norm_fderiv_annularRadialToUnit_le`,
  `AnnularBogovskii.det_fderiv_annularRadialToUnit_ge`,
  `AnnularBogovskii.det_fderiv_annularRadialFromUnit_le`,
  `AnnularBogovskii.piolaMatrix_annularRadial_eq`,
  `AnnularBogovskii.piolaMatrix_annularRadial_bounds`,
  `AnnularBogovskii.piola_annularRadial_scaling_le`: explicit Piola matrix representation and
  uniform scaling bound $C_\Psi^{1/q} (B_0 L_\Phi + B_1) C_\Psi^{1 - 1/q} \le C(L_{\max}) / (L - 1)$
  for $R > 0$ and $1 < L \le L_{\max}$.

## Source correspondence

* Radial rescaling diffeomorphism and Piola pushforward estimates for the annular Bogovskii
  problem on thin spherical shells.
-/

public section

noncomputable section

namespace AnnularBogovskii

open Filter TauCeti.PDE _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Radial diffeomorphisms between $A_{R, L}$ and the unit shell $U$ -/

section RadialDiffeoDef

/-- Radial diffeomorphism $\Phi_{R, L}(y) = \phi_{R, L}(\|y\|)\,\|y\|^{-1} y$ mapping the
spherical shell $\{R < \|y\| < L R\}$ smoothly and bijectively onto $\{1 < \|x\| < 2\}$, where
$\phi_{R, L}(r) = 1 + \frac{r - R}{(L - 1) R}$. -/
@[expose]
def annularRadialToUnit (R L : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((1 + (‖y‖ - R) / ((L - 1) * R)) * ‖y‖⁻¹) • y

/-- Definitional expansion of `annularRadialToUnit`. -/
theorem annularRadialToUnit_def :
    annularRadialToUnit = fun R L y ↦ ((1 + (‖y‖ - R) / ((L - 1) * R)) * ‖y‖⁻¹) • y :=
  rfl

/-- Pointwise evaluation of `annularRadialToUnit`. -/
@[simp]
theorem annularRadialToUnit_apply (R L : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    annularRadialToUnit R L y = ((1 + (‖y‖ - R) / ((L - 1) * R)) * ‖y‖⁻¹) • y :=
  rfl

/-- Inverse radial diffeomorphism $\Psi_{R, L}(x) = \psi_{R, L}(\|x\|)\,\|x\|^{-1} x$ mapping the
unit shell $\{1 < \|x\| < 2\}$ smoothly and bijectively onto $\{R < \|y\| < L R\}$, where
$\psi_{R, L}(s) = R + (L - 1) R (s - 1)$. -/
@[expose]
def annularRadialFromUnit (R L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((R + (L - 1) * R * (‖x‖ - 1)) * ‖x‖⁻¹) • x

/-- Definitional expansion of `annularRadialFromUnit`. -/
theorem annularRadialFromUnit_def :
    annularRadialFromUnit = fun R L x ↦ ((R + (L - 1) * R * (‖x‖ - 1)) * ‖x‖⁻¹) • x :=
  rfl

/-- Pointwise evaluation of `annularRadialFromUnit`. -/
@[simp]
theorem annularRadialFromUnit_apply (R L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    annularRadialFromUnit R L x = ((R + (L - 1) * R * (‖x‖ - 1)) * ‖x‖⁻¹) • x :=
  rfl

private def radialPhi (R L r : ℝ) : ℝ :=
  1 + (r - R) / ((L - 1) * R)

private def radialPsi (R L s : ℝ) : ℝ :=
  R + (L - 1) * R * (s - 1)

private lemma radialPhi_mem_Ioo {R L r : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hr₁ : R < r) (hr₂ : r < L * R) :
    1 < radialPhi R L r ∧ radialPhi R L r < 2 := by
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  dsimp only [radialPhi]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (r - R) / ((L - 1) * R) := div_pos (sub_pos.mpr hr₁) hden
    linarith
  · have hlt : (r - R) / ((L - 1) * R) < 1 := by
      rw [div_lt_one hden]
      nlinarith
    linarith

private lemma radialPsi_mem_Ioo {R L s : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hs₁ : 1 < s) (hs₂ : s < 2) :
    R < radialPsi R L s ∧ radialPsi R L s < L * R := by
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  dsimp only [radialPsi]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (L - 1) * R * (s - 1) := mul_pos hden (sub_pos.mpr hs₁)
    linarith
  · nlinarith

private lemma radialPsi_radialPhi {R L r : ℝ} (hR : 0 < R) (hL : 1 < L) :
    radialPsi R L (radialPhi R L r) = r := by
  have hden : (L - 1) * R ≠ 0 := (mul_pos (sub_pos.mpr hL) hR).ne'
  dsimp only [radialPsi, radialPhi]
  field_simp [hden]
  ring

private lemma radialPhi_radialPsi {R L s : ℝ} (hR : 0 < R) (hL : 1 < L) :
    radialPhi R L (radialPsi R L s) = s := by
  have hden : (L - 1) * R ≠ 0 := (mul_pos (sub_pos.mpr hL) hR).ne'
  dsimp only [radialPsi, radialPhi]
  field_simp [hden]
  ring

/-- Euclidean norm of `annularRadialToUnit R L y` on the shell `sphericalShell 3 R (L * R)`. -/
theorem norm_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R)) :
    ‖annularRadialToUnit R L y‖ = 1 + (‖y‖ - R) / ((L - 1) * R) := by
  rw [mem_sphericalShell] at hy
  have hy_pos : 0 < ‖y‖ := hR.trans hy.1
  have hphi := radialPhi_mem_Ioo hR hL hy.1 hy.2
  rw [annularRadialToUnit_apply, norm_smul, Real.norm_eq_abs, abs_mul]
  change |radialPhi R L ‖y‖| * |‖y‖⁻¹| * ‖y‖ = radialPhi R L ‖y‖
  rw [abs_of_pos (zero_lt_one.trans hphi.1), abs_of_pos (inv_pos.mpr hy_pos),
    mul_assoc, inv_mul_cancel₀ hy_pos.ne', mul_one]

/-- Euclidean norm of `annularRadialFromUnit R L x` on the unit shell `sphericalShell 3 1 2`. -/
theorem norm_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphericalShell 3 1 2) :
    ‖annularRadialFromUnit R L x‖ = R + (L - 1) * R * (‖x‖ - 1) := by
  rw [mem_sphericalShell] at hx
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx.1
  have hpsi := radialPsi_mem_Ioo hR hL hx.1 hx.2
  rw [annularRadialFromUnit_apply, norm_smul, Real.norm_eq_abs, abs_mul]
  change |radialPsi R L ‖x‖| * |‖x‖⁻¹| * ‖x‖ = radialPsi R L ‖x‖
  rw [abs_of_pos (hR.trans hpsi.1), abs_of_pos (inv_pos.mpr hx_pos),
    mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]

/-- `annularRadialToUnit R L` maps `sphericalShell 3 R (L * R)` into `sphericalShell 3 1 2`. -/
theorem mapsTo_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    MapsTo (annularRadialToUnit R L) (sphericalShell 3 R (L * R)) (sphericalShell 3 1 2) := by
  intro y hy
  rw [mem_sphericalShell, norm_annularRadialToUnit hR hL hy]
  rw [mem_sphericalShell] at hy
  exact radialPhi_mem_Ioo hR hL hy.1 hy.2

/-- `annularRadialFromUnit R L` maps `sphericalShell 3 1 2` into `sphericalShell 3 R (L * R)`. -/
theorem mapsTo_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    MapsTo (annularRadialFromUnit R L) (sphericalShell 3 1 2) (sphericalShell 3 R (L * R)) := by
  intro x hx
  rw [mem_sphericalShell, norm_annularRadialFromUnit hR hL hx]
  rw [mem_sphericalShell] at hx
  exact radialPsi_mem_Ioo hR hL hx.1 hx.2

/-- `annularRadialFromUnit R L` is a left inverse to `annularRadialToUnit R L` on
`sphericalShell 3 R (L * R)`. -/
theorem leftInvOn_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    LeftInvOn (annularRadialFromUnit R L) (annularRadialToUnit R L)
      (sphericalShell 3 R (L * R)) := by
  intro y hy
  have hy_mem := hy
  rw [mem_sphericalShell] at hy_mem
  have hy_pos : 0 < ‖y‖ := hR.trans hy_mem.1
  have hnorm : ‖annularRadialToUnit R L y‖ = radialPhi R L ‖y‖ :=
    norm_annularRadialToUnit hR hL hy
  have hphi_pos : 0 < radialPhi R L ‖y‖ :=
    zero_lt_one.trans (radialPhi_mem_Ioo hR hL hy_mem.1 hy_mem.2).1
  rw [annularRadialFromUnit_apply, hnorm]
  change (radialPsi R L (radialPhi R L ‖y‖) * (radialPhi R L ‖y‖)⁻¹) •
    annularRadialToUnit R L y = y
  rw [radialPsi_radialPhi hR hL, annularRadialToUnit_apply, smul_smul]
  have hcoeff : (‖y‖ * (radialPhi R L ‖y‖)⁻¹) * (radialPhi R L ‖y‖ * ‖y‖⁻¹) = 1 := by
    field_simp [hy_pos.ne', hphi_pos.ne']
  change ((‖y‖ * (radialPhi R L ‖y‖)⁻¹) * (radialPhi R L ‖y‖ * ‖y‖⁻¹)) • y = y
  rw [hcoeff, one_smul]

/-- `annularRadialToUnit R L` is a left inverse to `annularRadialFromUnit R L` on
`sphericalShell 3 1 2`. -/
theorem leftInvOn_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    LeftInvOn (annularRadialToUnit R L) (annularRadialFromUnit R L) (sphericalShell 3 1 2) := by
  intro x hx
  have hx_mem := hx
  rw [mem_sphericalShell] at hx_mem
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx_mem.1
  have hnorm : ‖annularRadialFromUnit R L x‖ = radialPsi R L ‖x‖ :=
    norm_annularRadialFromUnit hR hL hx
  have hpsi_pos : 0 < radialPsi R L ‖x‖ :=
    hR.trans (radialPsi_mem_Ioo hR hL hx_mem.1 hx_mem.2).1
  rw [annularRadialToUnit_apply, hnorm]
  change (radialPhi R L (radialPsi R L ‖x‖) * (radialPsi R L ‖x‖)⁻¹) •
    annularRadialFromUnit R L x = x
  rw [radialPhi_radialPsi hR hL, annularRadialFromUnit_apply, smul_smul]
  have hcoeff : (‖x‖ * (radialPsi R L ‖x‖)⁻¹) * (radialPsi R L ‖x‖ * ‖x‖⁻¹) = 1 := by
    field_simp [hx_pos.ne', hpsi_pos.ne']
  change ((‖x‖ * (radialPsi R L ‖x‖)⁻¹) * (radialPsi R L ‖x‖ * ‖x‖⁻¹)) • x = x
  rw [hcoeff, one_smul]

/-- `annularRadialToUnit R L` is injective on `sphericalShell 3 R (L * R)`. -/
theorem injOn_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    InjOn (annularRadialToUnit R L) (sphericalShell 3 R (L * R)) :=
  (leftInvOn_annularRadialFromUnit hR hL).injOn

/-- `annularRadialFromUnit R L` is injective on `sphericalShell 3 1 2`. -/
theorem injOn_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    InjOn (annularRadialFromUnit R L) (sphericalShell 3 1 2) :=
  (leftInvOn_annularRadialToUnit hR hL).injOn

end RadialDiffeoDef

/-! ### Smoothness, Fréchet derivatives, determinants, and Piola matrix bounds -/

section RadialCalculus

private lemma hasFDerivAt_norm_euclid3 {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (fun w : E3 ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hdiff : DifferentiableAt ℝ (fun w : E3 ↦ ‖w‖) z :=
    differentiableAt_id.norm ℝ hz
  have hsq1 : HasFDerivAt (fun w : E3 ↦ ‖w‖ ^ 2)
      (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ E3)) z :=
    HasFDerivAt.norm_sq (hasFDerivAt_id z)
  have hsq2 : HasFDerivAt (fun w : E3 ↦ ‖w‖ * ‖w‖)
      (‖z‖ • fderiv ℝ (fun w : E3 ↦ ‖w‖) z + ‖z‖ • fderiv ℝ (fun w : E3 ↦ ‖w‖) z) z :=
    hdiff.hasFDerivAt.mul hdiff.hasFDerivAt
  have heq_fn : (fun w : E3 ↦ ‖w‖ ^ 2) = (fun w : E3 ↦ ‖w‖ * ‖w‖) := funext fun w ↦ sq ‖w‖
  rw [heq_fn] at hsq1
  have hclm := hsq1.unique hsq2
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hfderiv : fderiv ℝ (fun w : E3 ↦ ‖w‖) z = ‖z‖⁻¹ • innerSL ℝ z := by
    ext v
    have hv := DFunLike.congr_fun hclm v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul] at hv ⊢
    calc fderiv ℝ (fun w : E3 ↦ ‖w‖) z v
        = (2 * ‖z‖)⁻¹ * (‖z‖ * fderiv ℝ (fun w : E3 ↦ ‖w‖) z v +
            ‖z‖ * fderiv ℝ (fun w : E3 ↦ ‖w‖) z v) := by
          field_simp [hnorm_ne]; ring
      _ = (2 * ‖z‖)⁻¹ * (2 * ⟪z, v⟫_ℝ) := by rw [← hv]
      _ = ‖z‖⁻¹ * ⟪z, v⟫_ℝ := by field_simp [hnorm_ne]
  rw [← hfderiv]
  exact hdiff.hasFDerivAt

private def radialAffineMap (α β : ℝ) (z : E3) : E3 :=
  ((α + β * ‖z‖) * ‖z‖⁻¹) • z

private def radialAffineDeriv (α β : ℝ) (z : E3) : E3 →L[ℝ] E3 :=
  ((α + β * ‖z‖) / ‖z‖) • ContinuousLinearMap.id ℝ E3 +
    ((β - (α + β * ‖z‖) / ‖z‖) / ‖z‖ ^ 2) • ContinuousLinearMap.smulRight (innerSL ℝ z) z

private lemma contDiffAt_radialAffineMap (α β : ℝ) {z : E3} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (radialAffineMap α β) z := by
  have hnorm : ContDiffAt ℝ ∞ (fun w : E3 ↦ ‖w‖) z := contDiffAt_id.norm ℝ hz
  have hinv : ContDiffAt ℝ ∞ (fun w : E3 ↦ ‖w‖⁻¹) z := hnorm.inv (norm_ne_zero_iff.mpr hz)
  exact ((contDiffAt_const.add (contDiffAt_const.mul hnorm)).mul hinv).smul contDiffAt_id

private lemma hasFDerivAt_inv_pow_norm (k : ℕ) {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (fun w : E3 ↦ (‖w‖ ^ k)⁻¹)
      ((-((k : ℝ) * ‖z‖⁻¹ ^ (k + 2))) • innerSL ℝ z) z := by
  have hn := hasFDerivAt_norm_euclid3 hz
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hpow_ne : ‖z‖ ^ k ≠ 0 := pow_ne_zero k hnorm_ne
  have hdiff : DifferentiableAt ℝ (fun w : E3 ↦ (‖w‖ ^ k)⁻¹) z :=
    ((differentiableAt_id.norm ℝ hz).pow k).inv hpow_ne
  have hmul : HasFDerivAt (fun w : E3 ↦ (‖w‖ ^ k)⁻¹ * ‖w‖ ^ k)
      ((‖z‖ ^ k)⁻¹ • ((k • ‖z‖ ^ (k - 1)) • (‖z‖⁻¹ • innerSL ℝ z)) +
        ‖z‖ ^ k • fderiv ℝ (fun w : E3 ↦ (‖w‖ ^ k)⁻¹) z) z :=
    hdiff.hasFDerivAt.mul (hn.pow k)
  have hev : (fun w : E3 ↦ (‖w‖ ^ k)⁻¹ * ‖w‖ ^ k) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact inv_mul_cancel₀ (pow_ne_zero k (norm_ne_zero_iff.mpr hw))
  have hzero : HasFDerivAt (fun w : E3 ↦ (‖w‖ ^ k)⁻¹ * ‖w‖ ^ k) 0 z :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := E3) (1 : ℝ) z).congr_of_eventuallyEq hev
  have hclm := hmul.unique hzero
  have hfderiv : fderiv ℝ (fun w : E3 ↦ (‖w‖ ^ k)⁻¹) z =
      (-((k : ℝ) * ‖z‖⁻¹ ^ (k + 2))) • innerSL ℝ z := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := DFunLike.congr_fun hclm v
    simp only [add_apply, smul_apply, zero_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul] at hv ⊢
    have hk_id : (‖z‖ ^ k)⁻¹ * ((k : ℝ) * ‖z‖ ^ (k - 1) * (‖z‖⁻¹ * ⟪z, v⟫_ℝ)) =
        ‖z‖ ^ k * (((k : ℝ) * ‖z‖⁻¹ ^ (k + 2)) * ⟪z, v⟫_ℝ) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hnorm_ne]
        rw [mul_right_comm, ← mul_pow, mul_one_div_cancel hnorm_ne, one_pow, one_mul]
    calc fderiv ℝ (fun w : E3 ↦ (‖w‖ ^ k)⁻¹) z v
        = (‖z‖ ^ k)⁻¹ * (‖z‖ ^ k * fderiv ℝ (fun w : E3 ↦ (‖w‖ ^ k)⁻¹) z v) := by
          field_simp [hpow_ne]
      _ = (‖z‖ ^ k)⁻¹ * (-((‖z‖ ^ k)⁻¹ *
            ((k : ℝ) * ‖z‖ ^ (k - 1) * (‖z‖⁻¹ * ⟪z, v⟫_ℝ)))) := by
          congr 1; linarith
      _ = (‖z‖ ^ k)⁻¹ * (-(‖z‖ ^ k * (((k : ℝ) * ‖z‖⁻¹ ^ (k + 2)) * ⟪z, v⟫_ℝ))) := by
          rw [hk_id]
      _ = (-((k : ℝ) * ‖z‖⁻¹ ^ (k + 2))) * ⟪z, v⟫_ℝ := by
          field_simp [hpow_ne]
  rw [← hfderiv]
  exact hdiff.hasFDerivAt

private lemma hasFDerivAt_radialAffineMap (α β : ℝ) {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (radialAffineMap α β) (radialAffineDeriv α β z) z := by
  have hn := hasFDerivAt_norm_euclid3 hz
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hinv : HasFDerivAt (fun w : E3 ↦ ‖w‖⁻¹)
      ((-((1 : ℝ) * ‖z‖⁻¹ ^ 3)) • innerSL ℝ z) z := by
    simpa only [pow_one, Nat.cast_one] using hasFDerivAt_inv_pow_norm 1 hz
  have hnum : HasFDerivAt (fun w : E3 ↦ α + β * ‖w‖) (β • (‖z‖⁻¹ • innerSL ℝ z)) z := by
    simpa only [Pi.add_def, zero_add] using (hasFDerivAt_const α z).add (hn.const_mul β)
  have hprod : HasFDerivAt (fun w : E3 ↦ (α + β * ‖w‖) * ‖w‖⁻¹)
      ((α + β * ‖z‖) • ((-((1 : ℝ) * ‖z‖⁻¹ ^ 3)) • innerSL ℝ z) +
        ‖z‖⁻¹ • (β • (‖z‖⁻¹ • innerSL ℝ z))) z :=
    hnum.mul hinv
  have htot : HasFDerivAt (radialAffineMap α β)
      (((α + β * ‖z‖) * ‖z‖⁻¹) • ContinuousLinearMap.id ℝ E3 +
        (((α + β * ‖z‖) • ((-((1 : ℝ) * ‖z‖⁻¹ ^ 3)) • innerSL ℝ z) +
          ‖z‖⁻¹ • (β • (‖z‖⁻¹ • innerSL ℝ z)))).smulRight z) z :=
    hprod.smul (hasFDerivAt_id z)
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [radialAffineDeriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
  congr 1
  congr 1
  field_simp [hnorm_ne]
  ring

private lemma det_radialAffineDeriv (α β : ℝ) {z : E3} (hz : z ≠ 0) :
    (radialAffineDeriv α β z).det = β * ((α + β * ‖z‖) / ‖z‖) ^ 2 := by
  let a : ℝ := (α + β * ‖z‖) / ‖z‖
  let c : ℝ := (β - a) / ‖z‖ ^ 2
  have hentry : ∀ i j : Fin 3,
      radialAffineDeriv α β z (EuclideanSpace.single j (1 : ℝ)) i =
        (if i = j then a else 0) + c * z i * z j := fun i j ↦ by
    simp only [radialAffineDeriv, a, c, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum : (∑ k : Fin 3, (if k = j then (1 : ℝ) else 0) * z k) = z j := by
      fin_cases j <;> simp
    rw [hsum]
    by_cases hij : i = j <;> simp [hij] <;> ring
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : (radialAffineDeriv α β z).det =
      ((a + c * z 0 * z 0) * (a + c * z 1 * z 1) * (a + c * z 2 * z 2) +
       (c * z 0 * z 1) * (c * z 1 * z 2) * (c * z 2 * z 0) +
       (c * z 0 * z 2) * (c * z 1 * z 0) * (c * z 2 * z 1)) -
      ((c * z 0 * z 2) * (a + c * z 1 * z 1) * (c * z 2 * z 0) +
       (c * z 0 * z 1) * (c * z 1 * z 0) * (a + c * z 2 * z 2) +
       (a + c * z 0 * z 0) * (c * z 1 * z 2) * (c * z 2 * z 1)) := by
    change LinearMap.det (radialAffineDeriv α β z : E3 →ₗ[ℝ] E3) = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have hm : ∀ i j : Fin 3,
        LinearMap.toMatrix b b (radialAffineDeriv α β z : E3 →ₗ[ℝ] E3) i j =
          (if i = j then a else 0) + c * z i * z j := fun i j ↦ by
      rw [LinearMap.toMatrix_apply]
      have hb : b j = EuclideanSpace.single j (1 : ℝ) := EuclideanSpace.basisFun_apply _ _ j
      rw [hb]; exact hentry i j
    simp only [hm]; norm_num; ring
  have hnorm_sq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have halg : (radialAffineDeriv α β z).det = a ^ 2 * (a + c * ‖z‖ ^ 2) := by
    rw [hdet, hnorm_sq]; ring
  rw [halg]
  dsimp only [a, c]
  field_simp [hnorm_ne]
  ring

private lemma annularRadialToUnit_eq_radialAffine {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    annularRadialToUnit R L = radialAffineMap (1 - 1 / (L - 1)) (1 / ((L - 1) * R)) := by
  have hL1 : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
  ext y i
  simp only [annularRadialToUnit_apply, radialAffineMap, PiLp.smul_apply, smul_eq_mul]
  congr 2
  field_simp [hR.ne', hL1]
  ring

private lemma annularRadialFromUnit_eq_radialAffine (R L : ℝ) :
    annularRadialFromUnit R L = radialAffineMap ((2 - L) * R) ((L - 1) * R) := by
  ext x i
  simp only [annularRadialFromUnit_apply, radialAffineMap, PiLp.smul_apply, smul_eq_mul]
  congr 2; ring

/-- `annularRadialToUnit R L` is $C^\infty$ on `sphericalShell 3 R (L * R)`. -/
theorem contDiffOn_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    ContDiffOn ℝ ∞ (annularRadialToUnit R L) (sphericalShell 3 R (L * R)) := by
  rw [annularRadialToUnit_eq_radialAffine hR hL]
  intro y hy
  rw [mem_sphericalShell] at hy
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (hR.trans hy.1).ne'
  exact (contDiffAt_radialAffineMap _ _ hy_ne).contDiffWithinAt

/-- `annularRadialFromUnit R L` is $C^\infty$ on `sphericalShell 3 1 2`. -/
theorem contDiffOn_annularRadialFromUnit {R L : ℝ} :
    ContDiffOn ℝ ∞ (annularRadialFromUnit R L) (sphericalShell 3 1 2) := by
  rw [annularRadialFromUnit_eq_radialAffine]
  intro x hx
  rw [mem_sphericalShell] at hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx.1).ne'
  exact (contDiffAt_radialAffineMap _ _ hx_ne).contDiffWithinAt

/-- Explicit Fréchet derivative formula for `annularRadialToUnit R L` on
`sphericalShell 3 R (L * R)`. -/
theorem fderiv_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R))
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (annularRadialToUnit R L) y v =
      ((1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖) • v +
        ((1 / ((L - 1) * R) - (1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖) *
          (⟪y, v⟫_ℝ / ‖y‖ ^ 2)) • y := by
  rw [mem_sphericalShell] at hy
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (hR.trans hy.1).ne'
  have hL1 : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
  have haff : (1 - 1 / (L - 1)) + (1 / ((L - 1) * R)) * ‖y‖ =
      1 + (‖y‖ - R) / ((L - 1) * R) := by
    field_simp [hR.ne', hL1]; ring
  rw [annularRadialToUnit_eq_radialAffine hR hL,
    (hasFDerivAt_radialAffineMap _ _ hy_ne).fderiv]
  simp only [radialAffineDeriv, haff, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  congr 1
  rw [smul_smul]; congr 1; ring

/-- Explicit Fréchet derivative formula for `annularRadialFromUnit R L` on
`sphericalShell 3 1 2`. -/
theorem fderiv_annularRadialFromUnit {R L : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphericalShell 3 1 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (annularRadialFromUnit R L) x v =
      ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) • v +
        (((L - 1) * R - (R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) *
          (⟪x, v⟫_ℝ / ‖x‖ ^ 2)) • x := by
  rw [mem_sphericalShell] at hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx.1).ne'
  have haff : (2 - L) * R + ((L - 1) * R) * ‖x‖ = R + (L - 1) * R * (‖x‖ - 1) := by ring
  rw [annularRadialFromUnit_eq_radialAffine,
    (hasFDerivAt_radialAffineMap _ _ hx_ne).fderiv]
  simp only [radialAffineDeriv, haff, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  congr 1
  rw [smul_smul]; congr 1; ring

/-- Exact Jacobian determinant formula for `annularRadialToUnit R L` on
`sphericalShell 3 R (L * R)`. -/
theorem det_fderiv_annularRadialToUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R)) :
    (fderiv ℝ (annularRadialToUnit R L) y).det =
      (1 / ((L - 1) * R)) * ((1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖) ^ 2 := by
  rw [mem_sphericalShell] at hy
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (hR.trans hy.1).ne'
  have hL1 : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
  have haff : (1 - 1 / (L - 1)) + (1 / ((L - 1) * R)) * ‖y‖ =
      1 + (‖y‖ - R) / ((L - 1) * R) := by
    field_simp [hR.ne', hL1]; ring
  rw [annularRadialToUnit_eq_radialAffine hR hL,
    (hasFDerivAt_radialAffineMap _ _ hy_ne).fderiv,
    det_radialAffineDeriv _ _ hy_ne, haff]

/-- Exact Jacobian determinant formula for `annularRadialFromUnit R L` on
`sphericalShell 3 1 2`. -/
theorem det_fderiv_annularRadialFromUnit {R L : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphericalShell 3 1 2) :
    (fderiv ℝ (annularRadialFromUnit R L) x).det =
      ((L - 1) * R) * ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) ^ 2 := by
  rw [mem_sphericalShell] at hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx.1).ne'
  have haff : (2 - L) * R + ((L - 1) * R) * ‖x‖ = R + (L - 1) * R * (‖x‖ - 1) := by ring
  rw [annularRadialFromUnit_eq_radialAffine,
    (hasFDerivAt_radialAffineMap _ _ hx_ne).fderiv,
    det_radialAffineDeriv _ _ hx_ne, haff]

/-- Positivity of $\det D\Phi_{R, L}(y)$ on `sphericalShell 3 R (L * R)`. -/
theorem det_fderiv_annularRadialToUnit_pos {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R)) :
    0 < (fderiv ℝ (annularRadialToUnit R L) y).det := by
  rw [det_fderiv_annularRadialToUnit hR hL hy]
  rw [mem_sphericalShell] at hy
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  have hphi : 0 < 1 + (‖y‖ - R) / ((L - 1) * R) :=
    zero_lt_one.trans (radialPhi_mem_Ioo hR hL hy.1 hy.2).1
  have hy_pos : 0 < ‖y‖ := hR.trans hy.1
  positivity

/-- Positivity of $\det D\Psi_{R, L}(x)$ on `sphericalShell 3 1 2`. -/
theorem det_fderiv_annularRadialFromUnit_pos {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphericalShell 3 1 2) :
    0 < (fderiv ℝ (annularRadialFromUnit R L) x).det := by
  rw [det_fderiv_annularRadialFromUnit hx]
  rw [mem_sphericalShell] at hx
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  have hpsi : 0 < R + (L - 1) * R * (‖x‖ - 1) :=
    hR.trans (radialPsi_mem_Ioo hR hL hx.1 hx.2).1
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx.1
  positivity

end RadialCalculus

/-! ### Uniform derivative, Jacobian, and Piola matrix bounds -/

section RadialPiolaBounds

/-- Uniform operator-norm bound $\|D\Phi_{R, L}(y)\| \le \frac{4 L_{\max}}{(L - 1) R}$ on
`sphericalShell 3 R (L * R)` for $R > 0$ and $1 < L \le L_{\max}$. -/
theorem norm_fderiv_annularRadialToUnit_le {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hL_max : L ≤ L_max) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R)) :
    ‖fderiv ℝ (annularRadialToUnit R L) y‖ ≤ (4 * L_max) / ((L - 1) * R) := by
  have hy_mem := hy
  rw [mem_sphericalShell] at hy_mem
  have hy_pos : 0 < ‖y‖ := hR.trans hy_mem.1
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  have hphi := radialPhi_mem_Ioo hR hL hy_mem.1 hy_mem.2
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_annularRadialToUnit hR hL hy v]
  let a : ℝ := (1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖
  let b : ℝ := 1 / ((L - 1) * R) - a
  change ‖a • v + (b * (⟪y, v⟫_ℝ / ‖y‖ ^ 2)) • y‖ ≤ _
  have ha_pos : 0 < a := div_pos (zero_lt_one.trans hphi.1) hy_pos
  have ha_le : a ≤ 2 / R := by
    dsimp only [a]
    calc (1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖
        ≤ 2 / ‖y‖ := div_le_div_of_nonneg_right hphi.2.le hy_pos.le
      _ ≤ 2 / R := div_le_div_of_nonneg_left (by norm_num) hR hy_mem.1.le
  have hb_abs : |b| ≤ 1 / ((L - 1) * R) + 2 / R := by
    dsimp only [b]
    calc |1 / ((L - 1) * R) - a|
        ≤ |1 / ((L - 1) * R)| + |a| := abs_sub _ _
      _ = 1 / ((L - 1) * R) + a := by rw [abs_of_pos (by positivity), abs_of_pos ha_pos]
      _ ≤ 1 / ((L - 1) * R) + 2 / R := add_le_add le_rfl ha_le
  have hinner : |⟪y, v⟫_ℝ / ‖y‖ ^ 2| * ‖y‖ ≤ ‖v‖ := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hy_pos), div_mul_eq_mul_div, sq,
      mul_div_mul_right _ _ hy_pos.ne']
    have hcs : |⟪y, v⟫_ℝ| ≤ ‖y‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm y v
    exact (div_le_iff₀ hy_pos).mpr (by linarith)
  calc ‖a • v + (b * (⟪y, v⟫_ℝ / ‖y‖ ^ 2)) • y‖
      ≤ ‖a • v‖ + ‖(b * (⟪y, v⟫_ℝ / ‖y‖ ^ 2)) • y‖ := norm_add_le _ _
    _ = a * ‖v‖ + |b| * (|⟪y, v⟫_ℝ / ‖y‖ ^ 2| * ‖y‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ha_pos, abs_mul, mul_assoc]
    _ ≤ (2 / R) * ‖v‖ + (1 / ((L - 1) * R) + 2 / R) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right ha_le (norm_nonneg _))
          (mul_le_mul hb_abs hinner (by positivity) (by positivity))
    _ = (1 / ((L - 1) * R) + 4 / R) * ‖v‖ := by ring
    _ ≤ ((4 * L_max) / ((L - 1) * R)) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_add_div _ _ hden.ne' hR.ne', div_le_div_iff₀ (mul_pos hden hR) hden]
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
        nlinarith [mul_pos (sub_pos.mpr hL) hR2]

/-- Uniform positive Jacobian lower bound
$\det D\Phi_{R, L}(y) \ge \frac{1}{(L - 1) L_{\max}^2 R^3}$ on `sphericalShell 3 R (L * R)` for
$R > 0$ and $1 < L \le L_{\max}$. -/
theorem det_fderiv_annularRadialToUnit_ge {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hL_max : L ≤ L_max) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R)) :
    1 / ((L - 1) * L_max ^ 2 * R ^ 3) ≤ (fderiv ℝ (annularRadialToUnit R L) y).det := by
  rw [det_fderiv_annularRadialToUnit hR hL hy]
  rw [mem_sphericalShell] at hy
  have hy_pos : 0 < ‖y‖ := hR.trans hy.1
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hden : 0 < (L - 1) * R := mul_pos hL1 hR
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  have hy_le : ‖y‖ ≤ L_max * R := hy.2.le.trans (mul_le_mul_of_nonneg_right hL_max hR.le)
  have hphi_ge : 1 ≤ 1 + (‖y‖ - R) / ((L - 1) * R) :=
    (radialPhi_mem_Ioo hR hL hy.1 hy.2).1.le
  have hquot : 1 / (L_max * R) ≤ (1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖ := by
    calc 1 / (L_max * R)
        ≤ 1 / ‖y‖ := div_le_div_of_nonneg_left zero_le_one hy_pos hy_le
      _ ≤ (1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖ :=
          div_le_div_of_nonneg_right hphi_ge hy_pos.le
  have hsq : (1 / (L_max * R)) ^ 2 ≤ ((1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖) ^ 2 :=
    sq_le_sq₀ (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / (L_max * R)).trans hquot) |>.mpr hquot
  calc 1 / ((L - 1) * L_max ^ 2 * R ^ 3)
      = (1 / ((L - 1) * R)) * (1 / (L_max * R)) ^ 2 := by
        field_simp [hR.ne', hL1.ne', hL_max_pos.ne']
    _ ≤ (1 / ((L - 1) * R)) * ((1 + (‖y‖ - R) / ((L - 1) * R)) / ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Uniform Jacobian determinant upper bound
$\det D\Psi_{R, L}(x) \le (L - 1) L_{\max}^2 R^3$ on `sphericalShell 3 1 2` for $R > 0$ and
$1 < L \le L_{\max}$. -/
theorem det_fderiv_annularRadialFromUnit_le {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hL_max : L ≤ L_max) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphericalShell 3 1 2) :
    (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ (L - 1) * L_max ^ 2 * R ^ 3 := by
  rw [det_fderiv_annularRadialFromUnit hx]
  rw [mem_sphericalShell] at hx
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx.1
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  have hpsi := radialPsi_mem_Ioo hR hL hx.1 hx.2
  have hpsi_le : R + (L - 1) * R * (‖x‖ - 1) ≤ L_max * R :=
    hpsi.2.le.trans (mul_le_mul_of_nonneg_right hL_max hR.le)
  have hquot : (R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖ ≤ L_max * R := by
    calc (R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖
        ≤ (R + (L - 1) * R * (‖x‖ - 1)) / 1 :=
          div_le_div_of_nonneg_left (hR.trans hpsi.1).le zero_lt_one hx.1.le
      _ = R + (L - 1) * R * (‖x‖ - 1) := div_one _
      _ ≤ L_max * R := hpsi_le
  have hsq : ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) ^ 2 ≤ (L_max * R) ^ 2 :=
    sq_le_sq₀ (div_nonneg (hR.trans hpsi.1).le hx_pos.le) (by positivity) |>.mpr hquot
  calc ((L - 1) * R) * ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) ^ 2
      ≤ ((L - 1) * R) * (L_max * R) ^ 2 := mul_le_mul_of_nonneg_left hsq hden.le
    _ = (L - 1) * L_max ^ 2 * R ^ 3 := by ring

/-- Exact closed-form representation of the contravariant Piola matrix
$M_{ij}(y) = (\det D\Phi_{R, L}(y))\,(D\Psi_{R, L}(\Phi_{R, L}(y)) e_j)_i$ on
`sphericalShell 3 R (L * R)`. -/
theorem piolaMatrix_annularRadial_eq {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R)) (i j : Fin 3) :
    piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j =
      ((1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * R * ‖y‖)) * (if i = j then 1 else 0) +
        ((L - 2) * (1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * ‖y‖ ^ 4)) * (y i * y j) := by
  have hy_mem := hy
  rw [mem_sphericalShell] at hy_mem
  have hy_pos : 0 < ‖y‖ := hR.trans hy_mem.1
  have hL1 : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
  have hx_mem : annularRadialToUnit R L y ∈ sphericalShell 3 1 2 :=
    mapsTo_annularRadialToUnit hR hL hy
  have hx_norm : ‖annularRadialToUnit R L y‖ = radialPhi R L ‖y‖ :=
    norm_annularRadialToUnit hR hL hy
  have hphi_pos : 0 < radialPhi R L ‖y‖ :=
    zero_lt_one.trans (radialPhi_mem_Ioo hR hL hy_mem.1 hy_mem.2).1
  have hpsi_val : R + (L - 1) * R * (‖annularRadialToUnit R L y‖ - 1) = ‖y‖ := by
    rw [hx_norm]; exact radialPsi_radialPhi hR hL
  have hinner_x : ⟪annularRadialToUnit R L y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      (radialPhi R L ‖y‖ * ‖y‖⁻¹) * y j := by
    rw [annularRadialToUnit_apply, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [radialPhi]
  have hxi : (annularRadialToUnit R L y) i = (radialPhi R L ‖y‖ * ‖y‖⁻¹) * y i := by
    simp [annularRadialToUnit_apply, radialPhi]
  rw [piolaMatrix_apply, det_fderiv_annularRadialToUnit hR hL hy,
    fderiv_annularRadialFromUnit hx_mem, hpsi_val, hx_norm, hinner_x]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, hxi]
  change ((1 / ((L - 1) * R)) * (radialPhi R L ‖y‖ / ‖y‖) ^ 2) *
      ((‖y‖ / radialPhi R L ‖y‖) * (if i = j then 1 else 0) +
        ((L - 1) * R - ‖y‖ / radialPhi R L ‖y‖) *
          ((radialPhi R L ‖y‖ * ‖y‖⁻¹ * y j) / radialPhi R L ‖y‖ ^ 2) *
          (radialPhi R L ‖y‖ * ‖y‖⁻¹ * y i)) =
    (radialPhi R L ‖y‖ / ((L - 1) * R * ‖y‖)) * (if i = j then 1 else 0) +
      ((L - 2) * radialPhi R L ‖y‖ / ((L - 1) * ‖y‖ ^ 4)) * (y i * y j)
  have hphi_rel : (L - 1) * R * radialPhi R L ‖y‖ - ‖y‖ = (L - 2) * R := by
    dsimp only [radialPhi]; field_simp [hR.ne', hL1]; ring
  calc ((1 / ((L - 1) * R)) * (radialPhi R L ‖y‖ / ‖y‖) ^ 2) *
        ((‖y‖ / radialPhi R L ‖y‖) * (if i = j then 1 else 0) +
          ((L - 1) * R - ‖y‖ / radialPhi R L ‖y‖) *
            ((radialPhi R L ‖y‖ * ‖y‖⁻¹ * y j) / radialPhi R L ‖y‖ ^ 2) *
            (radialPhi R L ‖y‖ * ‖y‖⁻¹ * y i))
      = (radialPhi R L ‖y‖ / ((L - 1) * R * ‖y‖)) * (if i = j then 1 else 0) +
          (radialPhi R L ‖y‖ * ((L - 1) * R * radialPhi R L ‖y‖ - ‖y‖) /
            ((L - 1) * R * ‖y‖ ^ 4)) * (y i * y j) := by
        field_simp [hR.ne', hL1, hy_pos.ne', hphi_pos.ne']
    _ = (radialPhi R L ‖y‖ / ((L - 1) * R * ‖y‖)) * (if i = j then 1 else 0) +
          ((L - 2) * radialPhi R L ‖y‖ / ((L - 1) * ‖y‖ ^ 4)) * (y i * y j) := by
        rw [hphi_rel]; field_simp [hR.ne', hL1, hy_pos.ne']

private lemma abs_coord_le_norm (y : E3) (i : Fin 3) : |y i| ≤ ‖y‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i

private lemma norm_fderiv_inv_norm_pow_mul_coord_le (k : ℕ) (hk : 1 ≤ k) (i j : Fin 3)
    {y : E3} (hy : y ≠ 0) :
    ‖fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ k)⁻¹ * (z i * z j)) y‖ ≤
      ((k : ℝ) + 2) * (‖y‖⁻¹ ^ (k - 1)) := by
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hinv := hasFDerivAt_inv_pow_norm k hy
  let prI : E3 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  let prJ : E3 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j
  have hprod_coord : HasFDerivAt (fun z : E3 ↦ z i * z j) (y i • prJ + y j • prI) y :=
    prI.hasFDerivAt.mul prJ.hasFDerivAt
  have htot := hinv.mul hprod_coord
  change ‖fderiv ℝ ((fun w : E3 ↦ (‖w‖ ^ k)⁻¹) * fun z : E3 ↦ z i * z j) y‖ ≤ _
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, innerSL_apply_apply, prI, prJ,
    PiLp.proj_apply, smul_eq_mul]
  have hproj_le : ∀ m : Fin 3, |v m| ≤ ‖v‖ := fun m ↦ abs_coord_le_norm v m
  have hinner_le : |⟪y, v⟫_ℝ| ≤ ‖y‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm y v
  have h1 : |-((k : ℝ) * ‖y‖⁻¹ ^ (k + 2) * ⟪y, v⟫_ℝ) * (y i * y j)| ≤
      (k : ℝ) * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := by
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul]
    have hyij : |y i| * |y j| ≤ ‖y‖ * ‖y‖ :=
      mul_le_mul (abs_coord_le_norm y i) (abs_coord_le_norm y j) (abs_nonneg _) hnorm_pos.le
    calc |(k : ℝ)| * |‖y‖⁻¹ ^ (k + 2)| * |⟪y, v⟫_ℝ| * (|y i| * |y j|)
        ≤ (k : ℝ) * (‖y‖⁻¹ ^ (k + 2)) * (‖y‖ * ‖v‖) * (‖y‖ * ‖y‖) := by
          rw [abs_of_nonneg (Nat.cast_nonneg k),
            abs_of_pos (pow_pos (inv_pos.mpr hnorm_pos) (k + 2))]
          gcongr
      _ = (k : ℝ) * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := by
          cases k with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel, pow_succ]
            field_simp [hnorm_pos.ne']
  have h2 : |(‖y‖ ^ k)⁻¹ * (y i * v j + y j * v i)| ≤ 2 * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hnorm_pos k))]
    have hsum : |y i * v j + y j * v i| ≤ 2 * ‖y‖ * ‖v‖ := by
      calc |y i * v j + y j * v i|
          ≤ |y i * v j| + |y j * v i| := abs_add_le _ _
        _ = |y i| * |v j| + |y j| * |v i| := by rw [abs_mul, abs_mul]
        _ ≤ ‖y‖ * ‖v‖ + ‖y‖ * ‖v‖ :=
            add_le_add (mul_le_mul (abs_coord_le_norm y i) (hproj_le j) (abs_nonneg _) hnorm_pos.le)
              (mul_le_mul (abs_coord_le_norm y j) (hproj_le i) (abs_nonneg _) hnorm_pos.le)
        _ = 2 * ‖y‖ * ‖v‖ := by ring
    calc (‖y‖ ^ k)⁻¹ * |y i * v j + y j * v i|
        ≤ (‖y‖ ^ k)⁻¹ * (2 * ‖y‖ * ‖v‖) := by gcongr
      _ = 2 * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := by
          cases k with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel, pow_succ]
            field_simp [hnorm_pos.ne']
            rw [mul_right_comm, ← mul_pow, mul_one_div_cancel hnorm_pos.ne', one_pow, one_mul]
  rw [Real.norm_eq_abs]
  have h1' : |(y i * y j) * (-((k : ℝ) * ‖y‖⁻¹ ^ (k + 2)) * ⟪y, v⟫_ℝ)| ≤
      (k : ℝ) * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := by
    convert h1 using 2
    simp only [neg_mul, mul_neg]
    ring
  calc |(‖y‖ ^ k)⁻¹ * (y i * v j + y j * v i) +
          (y i * y j) * (-((k : ℝ) * ‖y‖⁻¹ ^ (k + 2)) * ⟪y, v⟫_ℝ)|
      ≤ |(‖y‖ ^ k)⁻¹ * (y i * v j + y j * v i)| +
          |(y i * y j) * (-((k : ℝ) * ‖y‖⁻¹ ^ (k + 2)) * ⟪y, v⟫_ℝ)| := abs_add_le _ _
    _ ≤ 2 * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ + (k : ℝ) * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := add_le_add h2 h1'
    _ = ((k : ℝ) + 2) * ‖y‖⁻¹ ^ (k - 1) * ‖v‖ := by ring

/-- Uniform $C^1$ bounds on the Piola matrix entries $M_{ij}(y)$ on `sphericalShell 3 R (L * R)`
for $R > 0$ and $1 < L \le L_{\max}$:
$$|M_{ij}(y)| \le \frac{2 (L_{\max} + 3)}{(L - 1) R^2}, \qquad
\|DM_{ij}(y)\| \le \frac{24 (L_{\max} + 2)^2}{(L - 1)^2 R^3}.$$ -/
theorem piolaMatrix_annularRadial_bounds {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hL_max : L ≤ L_max) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphericalShell 3 R (L * R))
    (i j : Fin 3) :
    |piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j| ≤
      (2 * (L_max + 3)) / ((L - 1) * R ^ 2) ∧
    ‖fderiv ℝ (fun z ↦ piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) z i j) y‖ ≤
      (24 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3) := by
  have hy_mem := hy
  rw [mem_sphericalShell] at hy_mem
  have hy_pos : 0 < ‖y‖ := hR.trans hy_mem.1
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp hy_pos.ne'
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  have hphi := radialPhi_mem_Ioo hR hL hy_mem.1 hy_mem.2
  have hphi_pos : 0 < 1 + (‖y‖ - R) / ((L - 1) * R) := zero_lt_one.trans hphi.1
  have hL2_abs : |L - 2| ≤ L_max + 2 := by
    rw [abs_le]; constructor <;> linarith
  have hinv_le : ‖y‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hy_mem.1.le
  refine ⟨?_, ?_⟩
  · -- Value bound $|M_{ij}(y)| \le \frac{2(L_{\max}+3)}{(L-1) R^2}$.
    rw [piolaMatrix_annularRadial_eq hR hL hy i j]
    have hd_abs : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have ht1 : |((1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * R * ‖y‖)) *
        (if i = j then 1 else 0)| ≤ 2 / ((L - 1) * R ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hphi_pos,
        abs_of_pos (mul_pos (mul_pos hL1 hR) hy_pos)]
      calc (1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * R * ‖y‖) *
            |if i = j then (1 : ℝ) else 0|
          ≤ (2 / ((L - 1) * R * R)) * 1 :=
            mul_le_mul (div_le_div₀ (by norm_num) hphi.2.le (mul_pos (mul_pos hL1 hR) hR)
              (mul_le_mul_of_nonneg_left hy_mem.1.le (mul_pos hL1 hR).le)) hd_abs
              (abs_nonneg _) (by positivity)
        _ = 2 / ((L - 1) * R ^ 2) := by ring
    have ht2 : |((L - 2) * (1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * ‖y‖ ^ 4)) *
        (y i * y j)| ≤ (2 * (L_max + 2)) / ((L - 1) * R ^ 2) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hphi_pos,
        abs_of_pos (mul_pos hL1 (pow_pos hy_pos 4)), abs_mul]
      have hyij : |y i| * |y j| ≤ ‖y‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul (abs_coord_le_norm y i) (abs_coord_le_norm y j) (abs_nonneg _) hy_pos.le
      calc |L - 2| * (1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * ‖y‖ ^ 4) * (|y i| * |y j|)
          ≤ ((L_max + 2) * 2 / ((L - 1) * ‖y‖ ^ 4)) * ‖y‖ ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul hL2_abs hphi.2.le hphi_pos.le (by positivity))
              (by positivity)) hyij (by positivity) (by positivity)
        _ = (2 * (L_max + 2)) / ((L - 1) * ‖y‖ ^ 2) := by field_simp [hy_pos.ne']
        _ ≤ (2 * (L_max + 2)) / ((L - 1) * R ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hL1 (sq_pos_of_pos hR))
              (mul_le_mul_of_nonneg_left (sq_le_sq₀ hR.le hy_pos.le |>.mpr hy_mem.1.le) hL1.le)
    calc |((1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * R * ‖y‖)) *
            (if i = j then 1 else 0) +
          ((L - 2) * (1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * ‖y‖ ^ 4)) * (y i * y j)|
        ≤ |((1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * R * ‖y‖)) *
            (if i = j then 1 else 0)| +
          |((L - 2) * (1 + (‖y‖ - R) / ((L - 1) * R)) / ((L - 1) * ‖y‖ ^ 4)) *
            (y i * y j)| := abs_add_le _ _
      _ ≤ 2 / ((L - 1) * R ^ 2) + (2 * (L_max + 2)) / ((L - 1) * R ^ 2) := add_le_add ht1 ht2
      _ = (2 * (L_max + 3)) / ((L - 1) * R ^ 2) := by ring
  · -- Derivative bound $\|DM_{ij}(y)\| \le \frac{24(L_{\max}+2)^2}{(L-1)^2 R^3}$.
    let c₀ : ℝ := (if i = j then (1 : ℝ) else 0) * ((L - 2) / ((L - 1) ^ 2 * R))
    let c₁ : ℝ := (if i = j then (1 : ℝ) else 0) * (1 / ((L - 1) ^ 2 * R ^ 2))
    let c₄ : ℝ := (L - 2) ^ 2 / (L - 1) ^ 2
    let c₃ : ℝ := (L - 2) / ((L - 1) ^ 2 * R)
    let g : E3 → ℝ := fun z ↦
      (c₀ * ‖z‖⁻¹ + c₁) + (c₄ * ((‖z‖ ^ 4)⁻¹ * (z i * z j)) + c₃ * ((‖z‖ ^ 3)⁻¹ * (z i * z j)))
    have hev :
        (fun z ↦ piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) z i j) =ᶠ[
          𝓝 y] g := by
      filter_upwards [(isOpen_sphericalShell 3 R (L * R)).mem_nhds hy] with z hz
      rw [piolaMatrix_annularRadial_eq hR hL hz i j]
      have hz_mem := hz
      rw [mem_sphericalShell] at hz_mem
      have hz_ne : ‖z‖ ≠ 0 := (hR.trans hz_mem.1).ne'
      dsimp only [g, c₀, c₁, c₄, c₃]
      field_simp [hR.ne', hL1.ne', hz_ne]
      ring
    rw [hev.fderiv_eq]
    have hinv1_fd : HasFDerivAt (fun z : E3 ↦ ‖z‖⁻¹)
        ((-((1 : ℝ) * ‖y‖⁻¹ ^ 3)) • innerSL ℝ y) y := by
      simpa only [pow_one, Nat.cast_one] using hasFDerivAt_inv_pow_norm 1 hy_ne
    let prI : E3 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
    let prJ : E3 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j
    have hterm4_diff : DifferentiableAt ℝ (fun z : E3 ↦ (‖z‖ ^ 4)⁻¹ * (z i * z j)) y :=
      ((hasFDerivAt_inv_pow_norm 4 hy_ne).differentiableAt).mul
        (prI.differentiableAt.mul prJ.differentiableAt)
    have hterm3_diff : DifferentiableAt ℝ (fun z : E3 ↦ (‖z‖ ^ 3)⁻¹ * (z i * z j)) y :=
      ((hasFDerivAt_inv_pow_norm 3 hy_ne).differentiableAt).mul
        (prI.differentiableAt.mul prJ.differentiableAt)
    have hfg : fderiv ℝ g y =
        c₀ • fderiv ℝ (fun z : E3 ↦ ‖z‖⁻¹) y +
          (c₄ • fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 4)⁻¹ * (z i * z j)) y +
            c₃ • fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 3)⁻¹ * (z i * z j)) y) := by
      have hf1 : HasFDerivAt (fun z : E3 ↦ c₀ * ‖z‖⁻¹ + c₁)
          (c₀ • fderiv ℝ (fun z : E3 ↦ ‖z‖⁻¹) y) y := by
        simpa only [Pi.add_def, add_zero] using
          (hinv1_fd.differentiableAt.hasFDerivAt.const_mul c₀).add (hasFDerivAt_const c₁ y)
      have hf2 : HasFDerivAt
          (fun z : E3 ↦ c₄ * ((‖z‖ ^ 4)⁻¹ * (z i * z j)) + c₃ * ((‖z‖ ^ 3)⁻¹ * (z i * z j)))
          (c₄ • fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 4)⁻¹ * (z i * z j)) y +
            c₃ • fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 3)⁻¹ * (z i * z j)) y) y :=
        (hterm4_diff.hasFDerivAt.const_mul c₄).add (hterm3_diff.hasFDerivAt.const_mul c₃)
      exact (hf1.add hf2).fderiv
    rw [hfg]
    have hd_abs : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have hinv1_norm : ‖fderiv ℝ (fun z : E3 ↦ ‖z‖⁻¹) y‖ ≤ R⁻¹ ^ 2 := by
      rw [hinv1_fd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
        abs_of_pos (pow_pos (inv_pos.mpr hy_pos) 3), abs_of_nonneg zero_le_one]
      have hinner_le : |⟪y, v⟫_ℝ| ≤ ‖y‖ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm y v
      calc 1 * ‖y‖⁻¹ ^ 3 * |⟪y, v⟫_ℝ|
          ≤ 1 * ‖y‖⁻¹ ^ 3 * (‖y‖ * ‖v‖) := by gcongr
        _ = ‖y‖⁻¹ ^ 2 * ‖v‖ := by field_simp [hy_pos.ne']
        _ ≤ R⁻¹ ^ 2 * ‖v‖ := by gcongr
    have hc0_le : |c₀| ≤ (L_max + 2) / ((L - 1) ^ 2 * R) := by
      dsimp only [c₀]
      rw [abs_mul, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hL1) hR)]
      calc |if i = j then (1 : ℝ) else 0| * (|L - 2| / ((L - 1) ^ 2 * R))
          ≤ 1 * ((L_max + 2) / ((L - 1) ^ 2 * R)) :=
            mul_le_mul hd_abs (div_le_div_of_nonneg_right hL2_abs (by positivity))
              (by positivity) zero_le_one
        _ = (L_max + 2) / ((L - 1) ^ 2 * R) := one_mul _
    have hc4_le : |c₄| ≤ (L_max + 2) ^ 2 / (L - 1) ^ 2 := by
      dsimp only [c₄]
      rw [abs_div, abs_pow, abs_of_pos (sq_pos_of_pos hL1)]
      exact div_le_div_of_nonneg_right
        (sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hL2_abs) (by positivity)
    have hc3_le : |c₃| ≤ (L_max + 2) / ((L - 1) ^ 2 * R) := by
      dsimp only [c₃]
      rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hL1) hR)]
      exact div_le_div_of_nonneg_right hL2_abs (by positivity)
    have hd4 := (norm_fderiv_inv_norm_pow_mul_coord_le 4 (by norm_num) i j
      (norm_ne_zero_iff.mp hy_pos.ne')).trans (by
        simp only [Nat.reduceSub]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hinv_le 3) (by norm_num))
    have hd3 := (norm_fderiv_inv_norm_pow_mul_coord_le 3 (by norm_num) i j
      (norm_ne_zero_iff.mp hy_pos.ne')).trans (by
        simp only [Nat.reduceSub]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hinv_le 2) (by norm_num))
    have hL2_ge1 : (1 : ℝ) ≤ L_max + 2 := by linarith
    calc ‖c₀ • fderiv ℝ (fun z : E3 ↦ ‖z‖⁻¹) y +
          (c₄ • fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 4)⁻¹ * (z i * z j)) y +
            c₃ • fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 3)⁻¹ * (z i * z j)) y)‖
        ≤ |c₀| * ‖fderiv ℝ (fun z : E3 ↦ ‖z‖⁻¹) y‖ +
          (|c₄| * ‖fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 4)⁻¹ * (z i * z j)) y‖ +
            |c₃| * ‖fderiv ℝ (fun z : E3 ↦ (‖z‖ ^ 3)⁻¹ * (z i * z j)) y‖) :=
          (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
            ((norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
              (by rw [norm_smul, Real.norm_eq_abs]))))
      _ ≤ ((L_max + 2) / ((L - 1) ^ 2 * R)) * R⁻¹ ^ 2 +
          (((L_max + 2) ^ 2 / (L - 1) ^ 2) * ((4 + 2 : ℝ) * R⁻¹ ^ 3) +
            ((L_max + 2) / ((L - 1) ^ 2 * R)) * ((3 + 2 : ℝ) * R⁻¹ ^ 2)) :=
          add_le_add (mul_le_mul hc0_le hinv1_norm (norm_nonneg _) (by positivity))
            (add_le_add (mul_le_mul hc4_le hd4 (norm_nonneg _) (by positivity))
              (mul_le_mul hc3_le hd3 (norm_nonneg _) (by positivity)))
      _ = (6 * (L_max + 2) + 6 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3) := by
          field_simp [hR.ne', hL1.ne']; ring
      _ ≤ (24 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3) := by
          gcongr; nlinarith

/-- Scaling combination of the radial Piola bounds:
$C_\Psi^{1/q} (B_0 L_\Phi + B_1) C_\Psi^{1 - 1/q} \le \frac{C(L_{\max})}{L - 1}$ independently
of $R > 0$ and $L \in (1, L_{\max}]$. -/
theorem piola_annularRadial_scaling_le {q R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hL_max : L ≤ L_max) :
    let LΦ := (4 * L_max) / ((L - 1) * R)
    let CΨ := (L - 1) * L_max ^ 2 * R ^ 3
    let B₀ := (2 * (L_max + 3)) / ((L - 1) * R ^ 2)
    let B₁ := (24 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3)
    CΨ ^ (1 / q) * (B₀ * LΦ + B₁) * CΨ ^ (1 - 1 / q) ≤
      (L_max ^ 2 * (8 * L_max * (L_max + 3) + 24 * (L_max + 2) ^ 2)) / (L - 1) := by
  intro LΦ CΨ B₀ B₁
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  have hCΨ_pos : 0 < CΨ := by dsimp only [CΨ]; positivity
  have hexp : CΨ ^ (1 / q) * CΨ ^ (1 - 1 / q) = CΨ := by
    rw [← Real.rpow_add hCΨ_pos, add_sub_cancel, Real.rpow_one]
  refine le_of_eq ?_
  calc CΨ ^ (1 / q) * (B₀ * LΦ + B₁) * CΨ ^ (1 - 1 / q)
      = (CΨ ^ (1 / q) * CΨ ^ (1 - 1 / q)) * (B₀ * LΦ + B₁) := by ring
    _ = CΨ * (B₀ * LΦ + B₁) := by rw [hexp]
    _ = (L_max ^ 2 * (8 * L_max * (L_max + 3) + 24 * (L_max + 2) ^ 2)) / (L - 1) := by
        dsimp only [CΨ, B₀, B₁, LΦ]
        field_simp [hR.ne', hL1.ne', hL_max_pos.ne']
        ring

end RadialPiolaBounds

end AnnularBogovskii
