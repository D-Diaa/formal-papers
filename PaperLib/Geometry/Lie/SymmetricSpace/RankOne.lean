/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.Geometry.Riemannian.VolumeGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import TauCeti.Analysis.CayleyDickson.Quaternion
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Homogeneous

/-!
# Canonical Rank-One Hyperbolic Types and Damek--Ricci Models

This module under standard Lean axioms defines the four canonical families of rank-one symmetric
spaces of non-compact type (`ℍ^q_ℝ`, `ℍ^q_ℂ`, `ℍ^q_ℍ`, `ℍ^2_𝕆`), their conformal boundary
dimension `Q = (q + 1) * dim_ℝ 𝔽 - 2`, and their global solvable Damek--Ricci upper-half-space
Riemannian manifolds `(V × Z) × ℝ` with left-invariant analytic Riemannian metrics, transitive
Riemannian isometries, completeness, and uniform ball-volume growth bounds.

## Main definitions

* `PaperLib.SymmetricSpace.RankOneHyperbolicType`: the four rank-one hyperbolic families `real`,
  `complex`, `quaternionic`, and `octonionic`, with `divisionAlgebraDim`, `projectiveDim`, `dim`,
  and `conformalDim`.
* `PaperLib.SymmetricSpace.RankOneHyperbolicType.HorizSpace`,
  `PaperLib.SymmetricSpace.RankOneHyperbolicType.CenterSpace`,
  `PaperLib.SymmetricSpace.RankOneHyperbolicType.bracket`: the 2-step nilpotent Iwasawa data
  `(V, Z, B)` attached to each rank-one type.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace`: the global solvable manifold `(V × Z) × ℝ` in
  logarithmic height coordinates, equipped with its solvable group operations, analytic
  left-invariant Riemannian metric, and transitive left-translation isometries.
* `PaperLib.SymmetricSpace.RankOneHyperbolicType.Space`: canonical Damek--Ricci model space
  realizing `T`.

## Main results

* `PaperLib.SymmetricSpace.RankOneHyperbolicType.conformalDim_eq_one_iff`,
  `PaperLib.SymmetricSpace.RankOneHyperbolicType.two_le_conformalDim_of_ne_real_two`: exact
  characterization `Q(T) = 1 ↔ T = ℍ²_ℝ`.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.isPretransitive_isom`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.completeSpace_ofRiemannianMetric`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.uniform_ball_riemannianVolume_bounds`: homogeneity,
  completeness, and uniform ball-volume bounds for every Damek--Ricci half-space.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, American Mathematical Society, 2001 (DOI: `10.1090/gsm/034`,
  ISBN: `978-0-8218-2848-9`).
* E. Damek and F. Ricci, "A class of nonsymmetric harmonic Riemannian spaces", *Bull. Amer. Math.
  Soc. (N.S.)* **27** (1992), 139--142 (DOI: `10.1090/s0273-0979-1992-00293-8`).
* E. Damek and F. Ricci, "Harmonic analysis on solvable extensions of H-type groups", *J. Geom.
  Anal.* **2** (1992), 213--248 (DOI: `10.1007/bf02921294`).
* J. Berndt, F. Tricerri, and L. Vanhecke, *Generalized Heisenberg Groups and Damek-Ricci Harmonic
  Spaces*, Lecture Notes in Mathematics 1598, Springer, 1995 (DOI: `10.1007/bfb0076902`,
  ISBN: `978-3-540-59001-9`).
* G. D. Mostow, *Strong Rigidity of Locally Symmetric Spaces*, Annals of Mathematics Studies 78,
  Princeton University Press, 1974 (DOI: `10.1515/9781400881833`, ISBN: `978-0-691-08136-6`).
-/

open Bundle Function Manifold MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology

noncomputable section

namespace PaperLib.SymmetricSpace

/-! ### Canonical Rank-One Hyperbolic Types and Damek--Ricci Models -/

section RankOne

public section

/-- Canonical rank-one symmetric spaces of non-compact type: real hyperbolic spaces `ℍ^q_ℝ`
(`q ≥ 2`), complex hyperbolic spaces `ℍ^q_ℂ` (`q ≥ 2`), quaternionic hyperbolic spaces `ℍ^q_ℍ`
(`q ≥ 2`), and the octonionic hyperbolic plane `ℍ^2_𝕆`. -/
inductive RankOneHyperbolicType : Type
  | real (q : ℕ) (hq : 2 ≤ q)
  | complex (q : ℕ) (hq : 2 ≤ q)
  | quaternionic (q : ℕ) (hq : 2 ≤ q)
  | octonionic
  deriving DecidableEq

namespace RankOneHyperbolicType

/-- The real dimension of the underlying division algebra (`1` for `ℝ`, `2` for `ℂ`, `4` for `ℍ`,
`8` for `𝕆`). -/
@[expose]
def divisionAlgebraDim : RankOneHyperbolicType → ℕ
  | .real _ _ => 1
  | .complex _ _ => 2
  | .quaternionic _ _ => 4
  | .octonionic => 8

/-- The rank-one projective dimension `q` (`q ≥ 2`, with `q = 2` for `ℍ^2_𝕆`). -/
@[expose]
def projectiveDim : RankOneHyperbolicType → ℕ
  | .real q _ => q
  | .complex q _ => q
  | .quaternionic q _ => q
  | .octonionic => 2

/-- The real manifold dimension `q * dim_ℝ 𝔽` of the rank-one symmetric space. -/
@[expose]
def dim (T : RankOneHyperbolicType) : ℕ :=
  T.projectiveDim * T.divisionAlgebraDim

/-- The conformal boundary dimension `Q = (q + 1) * dim_ℝ 𝔽 - 2` (the Carnot homogeneous
dimension of the horospheric nilpotent Iwasawa factor `N`). -/
@[expose]
def conformalDim (T : RankOneHyperbolicType) : ℕ :=
  (T.projectiveDim + 1) * T.divisionAlgebraDim - 2

@[simp]
theorem divisionAlgebraDim_real {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.real q hq).divisionAlgebraDim = 1 := rfl

@[simp]
theorem divisionAlgebraDim_complex {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.complex q hq).divisionAlgebraDim = 2 := rfl

@[simp]
theorem divisionAlgebraDim_quaternionic {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.quaternionic q hq).divisionAlgebraDim = 4 := rfl

@[simp]
theorem divisionAlgebraDim_octonionic :
    RankOneHyperbolicType.octonionic.divisionAlgebraDim = 8 := rfl

@[simp]
theorem dim_real {q : ℕ} (hq : 2 ≤ q) : (RankOneHyperbolicType.real q hq).dim = q := by
  simp [dim, projectiveDim]

@[simp]
theorem dim_complex {q : ℕ} (hq : 2 ≤ q) : (RankOneHyperbolicType.complex q hq).dim = 2 * q := by
  simp [dim, projectiveDim]; ring

@[simp]
theorem dim_quaternionic {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.quaternionic q hq).dim = 4 * q := by
  simp [dim, projectiveDim]; ring

@[simp]
theorem dim_octonionic : RankOneHyperbolicType.octonionic.dim = 16 := by
  simp [dim, projectiveDim]

@[simp]
theorem conformalDim_real {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.real q hq).conformalDim = q - 1 := by
  simp [conformalDim, projectiveDim]

@[simp]
theorem conformalDim_complex {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.complex q hq).conformalDim = 2 * q := by
  simp [conformalDim, projectiveDim]; omega

@[simp]
theorem conformalDim_quaternionic {q : ℕ} (hq : 2 ≤ q) :
    (RankOneHyperbolicType.quaternionic q hq).conformalDim = 4 * q + 2 := by
  simp [conformalDim, projectiveDim]; omega

@[simp]
theorem conformalDim_octonionic : RankOneHyperbolicType.octonionic.conformalDim = 22 := rfl

/-- The conformal boundary dimension equals `1` if and only if `T = ℍ²_ℝ`. -/
theorem conformalDim_eq_one_iff (T : RankOneHyperbolicType) :
    T.conformalDim = 1 ↔ T = RankOneHyperbolicType.real 2 le_rfl := by
  cases T with
  | real q hq => simp only [conformalDim_real, real.injEq]; omega
  | complex q hq => simp only [conformalDim_complex, reduceCtorEq, iff_false]; omega
  | quaternionic q hq => simp only [conformalDim_quaternionic, reduceCtorEq, iff_false]; omega
  | octonionic => simp

/-- Every rank-one hyperbolic type other than `ℍ²_ℝ` has conformal dimension at least `2`. -/
theorem two_le_conformalDim_of_ne_real_two {T : RankOneHyperbolicType}
    (hT : T ≠ RankOneHyperbolicType.real 2 le_rfl) : 2 ≤ T.conformalDim := by
  cases T with
  | real q hq =>
      simp only [conformalDim_real]
      have hq2 : q ≠ 2 := fun h ↦ hT (by subst h; rfl)
      omega
  | complex q hq => simp only [conformalDim_complex]; omega
  | quaternionic q hq => simp only [conformalDim_quaternionic]; omega
  | octonionic => simp

/-- Horizontal coordinate space `V = 𝔽^{q - 1}` for the Iwasawa nilpotent group `N` of `T`. -/
abbrev HorizSpace : RankOneHyperbolicType → Type
  | .real q _ => EuclideanSpace ℝ (Fin (q - 1))
  | .complex q _ => PiLp 2 (fun _ : Fin (q - 1) ↦ ℂ)
  | .quaternionic q _ => PiLp 2 (fun _ : Fin (q - 1) ↦ Quaternion ℝ)
  | .octonionic => DivisionOctonionReal

/-- Vertical (center) coordinate space `Z = Im(𝔽)` for the Iwasawa nilpotent group `N` of `T`. -/
abbrev CenterSpace : RankOneHyperbolicType → Type
  | .real _ _ => PUnit
  | .complex _ _ => ℝ
  | .quaternionic _ _ => EuclideanSpace ℝ (Fin 3)
  | .octonionic => EuclideanSpace ℝ (Fin 7)

instance instNormedAddCommGroupHorizSpace (T : RankOneHyperbolicType) :
    NormedAddCommGroup T.HorizSpace := by
  cases T <;> exact inferInstance

instance instInnerProductSpaceHorizSpace (T : RankOneHyperbolicType) :
    InnerProductSpace ℝ T.HorizSpace := by
  cases T <;> exact inferInstance

instance instNormedAddCommGroupCenterSpace (T : RankOneHyperbolicType) :
    NormedAddCommGroup T.CenterSpace := by
  cases T <;> exact inferInstance

instance instInnerProductSpaceCenterSpace (T : RankOneHyperbolicType) :
    InnerProductSpace ℝ T.CenterSpace := by
  cases T <;> exact inferInstance

end RankOneHyperbolicType

end

public section

namespace RankOneHyperbolicType

private lemma quatIm_norm_le (q : Quaternion ℝ) :
    ‖(!₂[q.imI, q.imJ, q.imK] : EuclideanSpace ℝ (Fin 3))‖ ≤ ‖q‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def']
  nlinarith [sq_nonneg q.re]

private lemma octIm_norm_le (x : DivisionOctonionReal) :
    ‖(!₂[x.fst.imI, x.fst.imJ, x.fst.imK, x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK] :
      EuclideanSpace ℝ (Fin 7))‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_seven, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [CayleyDickson.norm_sq_eq_normSq, CayleyDickson.normSq_def,
    Quaternion.normSq_def', Quaternion.normSq_def']
  nlinarith [sq_nonneg x.fst.re]

/-- Skew-symmetric `ℝ`-bilinear Lie bracket on the horizontal space of `ℍ^q_ℂ`. -/
@[expose]
def complexBracket (q : ℕ) (hq : 2 ≤ q) :
    PiLp 2 (fun _ : Fin (q - 1) ↦ ℂ) →L[ℝ] PiLp 2 (fun _ : Fin (q - 1) ↦ ℂ) →L[ℝ] ℝ :=
  let B : PiLp 2 (fun _ : Fin (q - 1) ↦ ℂ) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (q - 1) ↦ ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w ↦ ∑ j, (star (v j) * w j).im)
      (fun v₁ v₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun r v w ↦ by simp [Finset.mul_sum]; ring_nf)
      (fun v w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun r v w ↦ by
        simp only [PiLp.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofReal_mul, zero_mul, add_zero, Finset.mul_sum,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring)
  B.mkContinuous₂ (q - 1 : ℝ) fun v w ↦ by
    have hq1 : 1 ≤ q := le_trans (by decide) hq
    calc ‖B v w‖ = |∑ j : Fin (q - 1), (star (v j) * w j).im| := Real.norm_eq_abs _
      _ ≤ ∑ j : Fin (q - 1), |(star (v j) * w j).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (q - 1), ‖star (v j) * w j‖ :=
          Finset.sum_le_sum fun j _ ↦ Complex.abs_im_le_norm _
      _ ≤ ∑ _j : Fin (q - 1), ‖v‖ * ‖w‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_star]
          exact mul_le_mul (PiLp.norm_apply_le v j) (PiLp.norm_apply_le w j)
            (norm_nonneg _) (norm_nonneg _)
      _ = (q - 1 : ℝ) * ‖v‖ * ‖w‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, Nat.cast_sub hq1]

/-- Skew-symmetric `ℝ`-bilinear Lie bracket on the horizontal space of `ℍ^q_ℍ`. -/
@[expose]
def quatBracket (q : ℕ) (hq : 2 ≤ q) :
    PiLp 2 (fun _ : Fin (q - 1) ↦ Quaternion ℝ) →L[ℝ]
      PiLp 2 (fun _ : Fin (q - 1) ↦ Quaternion ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let quatImL : Quaternion ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q ↦ !₂[q.imI, q.imJ, q.imK]
      map_add' := fun q₁ q₂ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r q ↦ by ext k; fin_cases k <;> simp }
  let B : PiLp 2 (fun _ : Fin (q - 1) ↦ Quaternion ℝ) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (q - 1) ↦ Quaternion ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.mk₂ ℝ (fun v w ↦ ∑ j, quatImL (star (v j) * w j))
      (fun v₁ v₂ w ↦ by
        simp_rw [PiLp.add_apply, star_add, add_mul, map_add, Finset.sum_add_distrib])
      (fun r v w ↦ by
        simp_rw [PiLp.smul_apply, QuaternionAlgebra.star_smul, smul_mul_assoc, map_smul,
          Finset.smul_sum])
      (fun v w₁ w₂ ↦ by
        simp_rw [PiLp.add_apply, mul_add, map_add, Finset.sum_add_distrib])
      (fun r v w ↦ by
        simp_rw [PiLp.smul_apply, mul_smul_comm, map_smul, Finset.smul_sum])
  B.mkContinuous₂ (q - 1 : ℝ) fun v w ↦ by
    have hq1 : 1 ≤ q := le_trans (by decide) hq
    have hns : ‖∑ j : Fin (q - 1), quatImL (star (v j) * w j)‖ ≤
        ∑ j : Fin (q - 1), ‖quatImL (star (v j) * w j)‖ :=
      norm_sum_le Finset.univ (fun j ↦ quatImL (star (v j) * w j))
    calc ‖B v w‖ ≤ ∑ j : Fin (q - 1), ‖quatImL (star (v j) * w j)‖ := hns
      _ ≤ ∑ j : Fin (q - 1), ‖star (v j) * w j‖ :=
          Finset.sum_le_sum fun j _ ↦ quatIm_norm_le _
      _ ≤ ∑ _j : Fin (q - 1), ‖v‖ * ‖w‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Quaternion.norm_star]
          exact mul_le_mul (PiLp.norm_apply_le v j) (PiLp.norm_apply_le w j)
            (norm_nonneg _) (norm_nonneg _)
      _ = (q - 1 : ℝ) * ‖v‖ * ‖w‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, Nat.cast_sub hq1]

/-- Skew-symmetric `ℝ`-bilinear Lie bracket on the horizontal space of `ℍ^2_𝕆`. -/
@[expose]
def octBracket :
    DivisionOctonionReal →L[ℝ] DivisionOctonionReal →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  let octImL : DivisionOctonionReal →ₗ[ℝ] EuclideanSpace ℝ (Fin 7) :=
    { toFun := fun x ↦
        !₂[x.fst.imI, x.fst.imJ, x.fst.imK, x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp }
  let B : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ] EuclideanSpace ℝ (Fin 7) :=
    LinearMap.mk₂ ℝ (fun v w ↦ octImL (star v * w))
      (fun v₁ v₂ w ↦ by rw [star_add, add_mul, map_add])
      (fun r v w ↦ by rw [CayleyDickson.star_smul, smul_mul_assoc, map_smul])
      (fun v w₁ w₂ ↦ by rw [mul_add, map_add])
      (fun r v w ↦ by rw [mul_smul_comm, map_smul])
  B.mkContinuous₂ 1 fun v w ↦ by
    have hstar : ‖star v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CayleyDickson.norm_sq_eq,
        CayleyDickson.star_fst, CayleyDickson.star_snd, Quaternion.norm_star, norm_neg,
        ← CayleyDickson.norm_sq_eq]
    calc ‖B v w‖ ≤ ‖star v * w‖ := octIm_norm_le _
      _ = ‖star v‖ * ‖w‖ := norm_mul _ _
      _ = 1 * ‖v‖ * ‖w‖ := by rw [hstar, one_mul]

/-- Skew-symmetric `ℝ`-bilinear Lie bracket `B_T : HorizSpace T × HorizSpace T → CenterSpace T`
coming from the imaginary part of `∑_j star (v_j) * w_j`. -/
@[expose]
def bracket (T : RankOneHyperbolicType) :
    T.HorizSpace →L[ℝ] T.HorizSpace →L[ℝ] T.CenterSpace :=
  match T with
  | .real _ _ => 0
  | .complex q hq => complexBracket q hq
  | .quaternionic q hq => quatBracket q hq
  | .octonionic => octBracket

end RankOneHyperbolicType

end

public section

/-- The **Damek--Ricci half-space model** `S(V, Z, B) = (V × Z) × ℝ` in logarithmic height
coordinates `(v, z, u)` (corresponding to `t = e^u > 0`), carrying the left-invariant Riemannian
metric `e^{-u} ‖dv‖² + e^{-2u} ‖dz - (1/2) B(v, dv)‖² + du²` of the solvable Lie group
`(V × Z) ⋊ ℝ`. -/
@[expose]
def DamekRicciHalfSpace (V Z : Type*) (_ : V → V → Z) : Type _ :=
  (V × Z) × ℝ

namespace DamekRicciHalfSpace

section Carrier

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (B : V →L[ℝ] V →L[ℝ] Z)

/-- Coordinate equivalence between `DamekRicciHalfSpace V Z (fun x y ↦ B x y)` and `(V × Z) × ℝ`. -/
@[expose]
def toProd : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ≃ (V × Z) × ℝ := Equiv.refl _

instance : TopologicalSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (TopologicalSpace ((V × Z) × ℝ))

instance : T2Space (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (T2Space ((V × Z) × ℝ))

instance : T3Space (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (T3Space ((V × Z) × ℝ))

instance [SecondCountableTopology V] [SecondCountableTopology Z] :
    SecondCountableTopology (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (SecondCountableTopology ((V × Z) × ℝ))

instance : ContractibleSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (ContractibleSpace ((V × Z) × ℝ))

instance : ChartedSpace ((V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (ChartedSpace ((V × Z) × ℝ) ((V × Z) × ℝ))

instance : IsManifold 𝓘(ℝ, (V × Z) × ℝ) ω (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, (V × Z) × ℝ) ω ((V × Z) × ℝ))

/-- Constructor for a point `(v, z, u)` of `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`
(height `t = exp u`). -/
@[expose]
def mk (v : V) (z : Z) (u : ℝ) : DamekRicciHalfSpace V Z (fun x y ↦ B x y) :=
  (toProd B).symm ((v, z), u)

variable {B}

/-- The horizontal vector coordinate `v ∈ V`. -/
@[expose]
def v (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : V := (toProd B p).1.1

/-- The central vector coordinate `z ∈ Z`. -/
@[expose]
def z (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : Z := (toProd B p).1.2

/-- The logarithmic height coordinate `u = log t ∈ ℝ`. -/
@[expose]
def logHeight (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : ℝ := (toProd B p).2

@[simp] theorem v_mk (a : V) (b : Z) (u : ℝ) : (mk B a b u).v = a := rfl

@[simp] theorem z_mk (a : V) (b : Z) (u : ℝ) : (mk B a b u).z = b := rfl

@[simp] theorem logHeight_mk (a : V) (b : Z) (u : ℝ) : (mk B a b u).logHeight = u := rfl

/-- Second coordinate of `toProd` recovers `logHeight`. -/
theorem toProd_snd_eq_logHeight (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (toProd B p).2 = p.logHeight := rfl

@[simp] theorem toProd_mk (a : V) (b : Z) (u : ℝ) : toProd B (mk B a b u) = ((a, b), u) := rfl

@[ext]
theorem ext {p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)}
    (hv : p.v = q.v) (hz : p.z = q.z) (hu : p.logHeight = q.logHeight) : p = q :=
  (toProd B).injective (Prod.ext (Prod.ext hv hz) hu)

/-! #### Solvable Lie Group Operations `(V × Z) ⋊ ℝ` -/

instance : Mul (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  ⟨fun p q ↦ mk B (p.v + Real.exp (p.logHeight / 2) • q.v)
    (p.z + Real.exp p.logHeight • q.z +
      (1 / 2 : ℝ) • Real.exp (p.logHeight / 2) • B p.v q.v)
    (p.logHeight + q.logHeight)⟩

instance : One (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) := ⟨mk B 0 0 0⟩

instance : Inv (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  ⟨fun p ↦ mk B (-(Real.exp (-p.logHeight / 2) • p.v))
    (-(Real.exp (-p.logHeight) • p.z)) (-p.logHeight)⟩

@[simp] theorem v_mul (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (p * q).v = p.v + Real.exp (p.logHeight / 2) • q.v := rfl

@[simp] theorem z_mul (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (p * q).z = p.z + Real.exp p.logHeight • q.z +
      (1 / 2 : ℝ) • Real.exp (p.logHeight / 2) • B p.v q.v := rfl

@[simp] theorem logHeight_mul (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (p * q).logHeight = p.logHeight + q.logHeight := rfl

@[simp] theorem v_one : (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)).v = 0 := rfl

@[simp] theorem z_one : (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)).z = 0 := rfl

@[simp] theorem logHeight_one : (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)).logHeight = 0 := rfl

@[simp] theorem v_inv (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    p⁻¹.v = -(Real.exp (-p.logHeight / 2) • p.v) := rfl

@[simp] theorem z_inv (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    p⁻¹.z = -(Real.exp (-p.logHeight) • p.z) := rfl

@[simp] theorem logHeight_inv (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    p⁻¹.logHeight = -p.logHeight := rfl

/-- Associativity of the solvable multiplication on `DamekRicciHalfSpace`. -/
theorem mul_assoc_of_skew (p q r : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    p * q * r = p * (q * r) := by
  apply ext
  · simp only [v_mul, logHeight_mul, smul_add, smul_smul, ← Real.exp_add]
    ring_nf; abel
  · simp only [z_mul, v_mul, logHeight_mul, map_add, map_smul, add_apply, smul_apply,
      smul_add, smul_smul, ← Real.exp_add]
    have hBpr : (1 / 2 : ℝ) * Real.exp ((p.logHeight + q.logHeight) / 2) =
        (1 / 2 : ℝ) * Real.exp (p.logHeight / 2 + q.logHeight / 2) := by
      rw [show (p.logHeight + q.logHeight) / 2 = p.logHeight / 2 + q.logHeight / 2 from by ring]
    have hBqr : (1 / 2 : ℝ) * Real.exp ((p.logHeight + q.logHeight) / 2 + p.logHeight / 2) =
        Real.exp p.logHeight * ((1 / 2 : ℝ) * Real.exp (q.logHeight / 2)) := by
      rw [show (p.logHeight + q.logHeight) / 2 + p.logHeight / 2 =
          p.logHeight + q.logHeight / 2 from by ring, Real.exp_add]
      ring
    rw [hBpr, hBqr]
    abel
  · simp only [logHeight_mul]; ring

@[simp] theorem one_mul (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : 1 * p = p := by
  apply ext <;> simp

@[simp] theorem mul_one (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : p * 1 = p := by
  apply ext <;> simp

/-- Left inverse cancellation `p⁻¹ * p = 1` when `B` is alternating. -/
theorem inv_mul_cancel_of_skew (hB : ∀ a : V, B a a = 0)
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    p⁻¹ * p = 1 := by
  apply ext
  · simp
  · simp [map_neg, map_smul, hB]
  · simp

end Carrier

end DamekRicciHalfSpace

end

public section

namespace DamekRicciHalfSpace

section Carrier

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (B : V →L[ℝ] V →L[ℝ] Z)

/-! #### Smooth Left-Invariant Coercive Riemannian Metric -/

/-- The real inner product on `W` bundled as a continuous bilinear map. -/
noncomputable def realInnerCLM (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    W →L[ℝ] W →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun x y : W ↦ ⟪x, y⟫_ℝ)
    inner_add_left (fun r x y ↦ by simp [inner_smul_left])
    inner_add_right (fun r x y ↦ by simp [inner_smul_right])).mkContinuous₂ 1
    fun x y ↦ by simpa using abs_real_inner_le_norm x y

/-- Evaluation of `realInnerCLM` recovers the real inner product. -/
theorem realInnerCLM_apply (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (x y : W) : realInnerCLM W x y = ⟪x, y⟫_ℝ := by
  simp [realInnerCLM]

/-- Projection from `(V × Z) × ℝ` to the horizontal coordinate `V`. -/
noncomputable def vL : ((V × Z) × ℝ) →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V Z).comp (ContinuousLinearMap.fst ℝ (V × Z) ℝ)

/-- Projection from `(V × Z) × ℝ` to the central coordinate `Z`. -/
noncomputable def zL : ((V × Z) × ℝ) →L[ℝ] Z :=
  (ContinuousLinearMap.snd ℝ V Z).comp (ContinuousLinearMap.fst ℝ (V × Z) ℝ)

/-- Projection from `(V × Z) × ℝ` to the logarithmic height coordinate `ℝ`. -/
noncomputable def uL : ((V × Z) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (V × Z) ℝ

/-- The left-invariant Damek--Ricci Riemannian metric bilinear form at point `p : (V × Z) × ℝ`. -/
noncomputable def drForm (p : (V × Z) × ℝ) :
    ((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) →L[ℝ] ℝ :=
  let sV : ((V × Z) × ℝ) →L[ℝ] V := vL
  let sZ : ((V × Z) × ℝ) →L[ℝ] Z := zL - (1 / 2 : ℝ) • ((B p.1.1).comp vL)
  let sU : ((V × Z) × ℝ) →L[ℝ] ℝ := uL
  Real.exp (-p.2) • ((realInnerCLM V).bilinearComp sV sV) +
    Real.exp (-2 * p.2) • ((realInnerCLM Z).bilinearComp sZ sZ) +
    sU.smulRight sU

/-- Explicit coordinate formula for `drForm B p ξ η`. -/
theorem drForm_apply (p ξ η : (V × Z) × ℝ) :
    drForm B p ξ η =
      Real.exp (-p.2) * ⟪ξ.1.1, η.1.1⟫_ℝ +
      Real.exp (-2 * p.2) *
        ⟪ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1, η.1.2 - (1 / 2 : ℝ) • B p.1.1 η.1.1⟫_ℝ +
      ξ.2 * η.2 := by
  simp only [drForm, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, vL, zL, uL,
    add_apply, smul_apply, sub_apply, ContinuousLinearMap.bilinearComp_apply,
    realInnerCLM_apply, smul_eq_mul]

end Carrier

/-- Real-analyticity (`ContDiff ℝ ω`) of the Damek--Ricci metric tensor field `drForm B`. -/
theorem contDiff_drForm {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (B : V →L[ℝ] V →L[ℝ] Z) :
    ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦ drForm B p) := by
  let _ : NormedAddCommGroup (V × Z) := Prod.normedAddCommGroup
  let _ : NormedAddCommGroup ((V × Z) × ℝ) := Prod.normedAddCommGroup
  let vL' : ((V × Z) × ℝ) →L[ℝ] V := vL
  let zL' : ((V × Z) × ℝ) →L[ℝ] Z := zL
  let uL' : ((V × Z) × ℝ) →L[ℝ] ℝ := uL
  have hpv : ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦ p.1.1) := vL'.contDiff
  have hpu : ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦ p.2) := uL'.contDiff
  have hsZ : ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦
      zL' - (1 / 2 : ℝ) • ((B p.1.1).comp vL')) := by
    refine contDiff_const.sub (ContDiff.smul (contDiff_const (c := (1 / 2 : ℝ))) ?_)
    exact (ContinuousLinearMap.compL ℝ ((V × Z) × ℝ) V Z |>.flip vL').contDiff.comp
      (B.contDiff.comp hpv)
  let bV : ((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) →L[ℝ] ℝ :=
    (realInnerCLM V).bilinearComp vL' vL'
  have hB1 : ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦ Real.exp (-p.2) • bV) :=
    (hpu.neg.exp).smul contDiff_const
  have hB2 : ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦
      Real.exp (-2 * p.2) • ((realInnerCLM Z).bilinearComp
        (zL' - (1 / 2 : ℝ) • ((B p.1.1).comp vL'))
        (zL' - (1 / 2 : ℝ) • ((B p.1.1).comp vL')))) := by
    have hbil : ContDiff ℝ ω (fun p : (V × Z) × ℝ ↦
        (realInnerCLM Z).bilinearComp
          (zL' - (1 / 2 : ℝ) • ((B p.1.1).comp vL'))
          (zL' - (1 / 2 : ℝ) • ((B p.1.1).comp vL'))) := by
      let compL : (((V × Z) × ℝ) →L[ℝ] Z) →ₗ[ℝ]
          (((V × Z) × ℝ) →L[ℝ] Z) →ₗ[ℝ]
          (((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) →L[ℝ] ℝ) :=
        LinearMap.mk₂ ℝ
          (fun f g ↦ (realInnerCLM Z).bilinearComp f g)
          (fun f₁ f₂ g ↦ ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by
            simp only [ContinuousLinearMap.bilinearComp_apply, add_apply, realInnerCLM_apply,
              inner_add_left])
          (fun r f g ↦ ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by
            simp only [ContinuousLinearMap.bilinearComp_apply, smul_apply, realInnerCLM_apply,
              real_inner_smul_left, smul_eq_mul])
          (fun f g₁ g₂ ↦ ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by
            simp only [ContinuousLinearMap.bilinearComp_apply, add_apply, realInnerCLM_apply,
              inner_add_right])
          (fun r f g ↦ ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by
            simp only [ContinuousLinearMap.bilinearComp_apply, smul_apply, realInnerCLM_apply,
              real_inner_smul_right, smul_eq_mul])
      let compR := compL.mkContinuous₂ 1 fun f g ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
        simp only [compL, LinearMap.mk₂_apply, ContinuousLinearMap.bilinearComp_apply,
          realInnerCLM_apply]
        calc |⟪f a, g b⟫_ℝ| ≤ ‖f a‖ * ‖g b‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖f‖ * ‖a‖) * (‖g‖ * ‖b‖) :=
              mul_le_mul (f.le_opNorm a) (g.le_opNorm b) (norm_nonneg _) (by positivity)
          _ = 1 * ‖f‖ * ‖g‖ * ‖a‖ * ‖b‖ := by ring
      have hcompR : ∀ f g, compR f g = (realInnerCLM Z).bilinearComp f g := fun _ _ ↦ rfl
      simpa only [hcompR, Function.comp_def] using
        (compR.isBoundedBilinearMap.contDiff).comp (hsZ.prodMk hsZ)
    exact ((contDiff_const.mul hpu).exp).smul hbil
  let bU : ((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) →L[ℝ] ℝ := uL'.smulRight uL'
  exact (hB1.add hB2).add (contDiff_const (c := bU))

section Carrier

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (B : V →L[ℝ] V →L[ℝ] Z)

/-- Pointwise coercivity of the Damek--Ricci bilinear form `drForm B p`. -/
theorem isCoercive_drForm (p : (V × Z) × ℝ) : IsCoercive (drForm B p) := by
  let M : ℝ := ‖(1 / 2 : ℝ) • B p.1.1‖
  let α : ℝ := min (Real.exp (-p.2)) (min (Real.exp (-2 * p.2)) 1)
  have hα : 0 < α := lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) one_pos)
  let c : ℝ := α / (2 + 2 * M ^ 2)
  refine ⟨c, by positivity, fun ξ ↦ ?_⟩
  have hM : ‖(1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ ≤ M * ‖ξ.1.1‖ :=
    ((1 / 2 : ℝ) • B p.1.1).le_opNorm ξ.1.1
  have hz_bound : ‖ξ.1.2‖ ^ 2 ≤ 2 * ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ ^ 2 +
      2 * M ^ 2 * ‖ξ.1.1‖ ^ 2 := by
    have htri : ‖ξ.1.2‖ ≤ ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ + M * ‖ξ.1.1‖ := by
      calc ‖ξ.1.2‖ = ‖(ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1) + (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ := by
            simp
        _ ≤ ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ + ‖(1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ :=
            norm_add_le _ _
        _ ≤ ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ + M * ‖ξ.1.1‖ := by linarith
    have hsq := sq_le_sq' (by linarith [norm_nonneg ξ.1.2, norm_nonneg (ξ.1.2 - (1 / 2 : ℝ) •
      B p.1.1 ξ.1.1), norm_nonneg ((1 / 2 : ℝ) • B p.1.1), norm_nonneg ξ.1.1]) htri
    nlinarith [sq_nonneg (‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ - M * ‖ξ.1.1‖)]
  have hnorm_le : ‖ξ‖ ^ 2 ≤ (2 + 2 * M ^ 2) *
      (‖ξ.1.1‖ ^ 2 + ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ ^ 2 + ξ.2 ^ 2) := by
    have h1 : ‖ξ‖ ^ 2 ≤ ‖ξ.1.1‖ ^ 2 + ‖ξ.1.2‖ ^ 2 + ξ.2 ^ 2 := by
      have h12 : ‖ξ.1‖ ^ 2 ≤ ‖ξ.1.1‖ ^ 2 + ‖ξ.1.2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖ξ.1.1‖ ‖ξ.1.2‖ with h | h <;>
          simp only [max_eq_left, max_eq_right, h] <;>
          nlinarith [sq_nonneg ‖ξ.1.1‖, sq_nonneg ‖ξ.1.2‖]
      rw [Prod.norm_def, Real.norm_eq_abs]
      rcases le_total ‖ξ.1‖ |ξ.2| with h | h <;>
        simp only [max_eq_left, max_eq_right, h, sq_abs] <;>
        nlinarith [sq_nonneg ‖ξ.1.1‖, sq_nonneg ‖ξ.1.2‖, sq_nonneg ξ.2]
    nlinarith [sq_nonneg M, sq_nonneg ‖ξ.1.1‖, sq_nonneg ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖,
      sq_nonneg ξ.2]
  have hα1 : α ≤ Real.exp (-p.2) := min_le_left _ _
  have hα2 : α ≤ Real.exp (-2 * p.2) := (min_le_right _ _).trans (min_le_left _ _)
  have hα3 : α ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  rw [drForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
  calc c * ‖ξ‖ ^ 2
      ≤ c * ((2 + 2 * M ^ 2) *
          (‖ξ.1.1‖ ^ 2 + ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ ^ 2 + ξ.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = α * (‖ξ.1.1‖ ^ 2 + ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ ^ 2 + ξ.2 ^ 2) := by
        simp [c]; field_simp
    _ ≤ Real.exp (-p.2) * ‖ξ.1.1‖ ^ 2 +
          Real.exp (-2 * p.2) * ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖ ^ 2 + ξ.2 * ξ.2 := by
        nlinarith [sq_nonneg ‖ξ.1.1‖,
          sq_nonneg ‖ξ.1.2 - (1 / 2 : ℝ) • B p.1.1 ξ.1.1‖, sq_nonneg ξ.2]

/-- Symmetry of the Damek--Ricci metric bilinear form `drForm B p`. -/
theorem drForm_symm (p ξ η : (V × Z) × ℝ) : drForm B p ξ η = drForm B p η ξ := by
  simp only [drForm_apply, real_inner_comm]
  ring

/-- The analytic left-invariant Riemannian metric on `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) ω ((V × Z) × ℝ)
      (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ TangentSpace 𝓘(ℝ, (V × Z) × ℝ) p) :=
  coerciveRiemannianMetric (drForm B) (contDiff_drForm B) (drForm_symm B) (isCoercive_drForm B)

instance : RiemannianBundle
    (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ TangentSpace 𝓘(ℝ, (V × Z) × ℝ) p) :=
  ⟨(riemannianMetric B).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, (V × Z) × ℝ) ω ((V × Z) × ℝ)
    (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ TangentSpace 𝓘(ℝ, (V × Z) × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric B)

instance : IsContinuousRiemannianBundle ((V × Z) × ℝ)
    (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ TangentSpace 𝓘(ℝ, (V × Z) × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle (riemannianMetric B).toContinuousRiemannianMetric

/-- Pointwise formula for the Damek--Ricci Riemannian inner product in global coordinates. -/
theorem inner_def (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    (ξ η : TangentSpace 𝓘(ℝ, (V × Z) × ℝ) p) :
    inner ℝ ξ η =
      Real.exp (-p.logHeight) *
        ⟪(tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p ξ).1.1,
          (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p η).1.1⟫_ℝ +
      Real.exp (-2 * p.logHeight) *
        ⟪(tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p ξ).1.2 -
            (1 / 2 : ℝ) • B p.v (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p ξ).1.1,
          (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p η).1.2 -
            (1 / 2 : ℝ) • B p.v (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p η).1.1⟫_ℝ +
      (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p ξ).2 *
        (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) p η).2 :=
  (coerciveRiemannianMetric_inner (drForm B) (contDiff_drForm B) (drForm_symm B)
    (isCoercive_drForm B) (toProd B p) ξ η).trans (drForm_apply B _ _ _)

/-- Linear part of left translation by `p` in global `(V × Z) × ℝ` coordinates. -/
noncomputable def leftMulLinear (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    ((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) :=
  let dv : ((V × Z) × ℝ) →L[ℝ] V := Real.exp (p.logHeight / 2) • vL
  let dz : ((V × Z) × ℝ) →L[ℝ] Z :=
    Real.exp p.logHeight • zL + (1 / 2 : ℝ) • Real.exp (p.logHeight / 2) • ((B p.v).comp vL)
  (dv.prod dz).prod uL

/-- Left-multiplication map `q ↦ p * q` on `DamekRicciHalfSpace`. -/
noncomputable def leftMulFun (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    DamekRicciHalfSpace V Z (fun x y ↦ B x y) :=
  (toProd B).symm (leftMulLinear B p (toProd B q) + toProd B p)

/-- Inverse left-multiplication map `q ↦ p⁻¹ * q` on `DamekRicciHalfSpace`. -/
noncomputable def leftMulInvFun (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    DamekRicciHalfSpace V Z (fun x y ↦ B x y) :=
  mk B (Real.exp (-p.logHeight / 2) • (q.v - p.v))
    (Real.exp (-p.logHeight) • (q.z - p.z - (1 / 2 : ℝ) • B p.v (q.v - p.v)))
    (q.logHeight - p.logHeight)

/-- Agreement of the affine formula `leftMulFun B p q` with `p * q`. -/
theorem leftMulFun_apply (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    leftMulFun B p q = p * q := by
  apply ext
  · rw [v_mul]
    dsimp only [leftMulFun, v]
    rw [Equiv.apply_symm_apply]
    dsimp only [leftMulLinear, vL]
    simp [add_comm]
  · rw [z_mul]
    dsimp only [leftMulFun, z]
    rw [Equiv.apply_symm_apply]
    dsimp only [leftMulLinear, vL, zL, v]
    simp
    abel
  · rw [logHeight_mul]
    dsimp only [leftMulFun, logHeight]
    rw [Equiv.apply_symm_apply]
    dsimp only [leftMulLinear, uL]
    simp [add_comm]

/-- Left-inverse property of `leftMulInvFun` for `leftMulFun`. -/
theorem leftMulInvFun_leftMulFun (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    leftMulInvFun B p (leftMulFun B p q) = q := by
  rw [leftMulFun_apply]
  have hexp1 : Real.exp (-p.logHeight / 2) * Real.exp (p.logHeight / 2) = 1 := by
    rw [← Real.exp_add, show -p.logHeight / 2 + p.logHeight / 2 = 0 from by ring, Real.exp_zero]
  have hexp2 : Real.exp (-p.logHeight) * Real.exp p.logHeight = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply ext
  · simp only [leftMulInvFun, v_mk, v_mul, add_sub_cancel_left, smul_smul, hexp1, one_smul]
  · simp only [leftMulInvFun, z_mk, v_mul, z_mul, add_sub_cancel_left, map_smul,
      smul_add, smul_sub, smul_smul, hexp2, one_smul]
    abel
  · simp only [leftMulInvFun, logHeight_mk, logHeight_mul, add_sub_cancel_left]

/-- Right-inverse property of `leftMulInvFun` for `leftMulFun`. -/
theorem leftMulFun_leftMulInvFun (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    leftMulFun B p (leftMulInvFun B p q) = q := by
  rw [leftMulFun_apply]
  have hexp1 : Real.exp (p.logHeight / 2) * Real.exp (-p.logHeight / 2) = 1 := by
    rw [← Real.exp_add, show p.logHeight / 2 + -p.logHeight / 2 = 0 from by ring, Real.exp_zero]
  have hexp2 : Real.exp p.logHeight * Real.exp (-p.logHeight) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hhalf : (1 / 2 : ℝ) • Real.exp (p.logHeight / 2) • Real.exp (-p.logHeight / 2) •
      B p.v (q.v - p.v) = (1 / 2 : ℝ) • B p.v (q.v - p.v) := by
    rw [smul_smul, smul_smul, mul_assoc, hexp1]
    simp
  apply ext
  · simp only [v_mul, leftMulInvFun, v_mk, smul_smul, hexp1, one_smul, add_sub_cancel]
  · rw [z_mul, leftMulInvFun, v_mk, z_mk, ContinuousLinearMap.map_smul, hhalf, smul_smul, hexp2,
      one_smul]
    abel
  · simp only [logHeight_mul, leftMulInvFun, logHeight_mk, add_sub_cancel]

/-- Linear part of inverse left translation by `p` in global `(V × Z) × ℝ` coordinates. -/
noncomputable def leftMulInvLinear (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    ((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) :=
  let dv : ((V × Z) × ℝ) →L[ℝ] V := Real.exp (-p.logHeight / 2) • vL
  let dz : ((V × Z) × ℝ) →L[ℝ] Z :=
    Real.exp (-p.logHeight) • (zL - (1 / 2 : ℝ) • ((B p.v).comp vL))
  (dv.prod dz).prod uL

/-- Coordinate representation of `leftMulInvFun B p` as an affine map via `leftMulInvLinear`. -/
theorem leftMulInvFun_eq (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    leftMulInvFun B p = (toProd B).symm ∘
      (fun r ↦ leftMulInvLinear B p (r - toProd B p)) ∘ toProd B := by
  funext q
  apply ext <;> simp [leftMulInvFun, leftMulInvLinear, vL, zL, uL, v, z, logHeight]

/-- Left translation `(v, z, u) ↦ (v₀ + e^{u₀/2} v, z₀ + e^{u₀} z + (1/2)e^{u₀/2} B(v₀, v), u₀ + u)`
is a smooth Riemannian isometry of `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`. -/
def leftTranslationIsom (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    Isom 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) where
  toFun := leftMulFun B p
  invFun := leftMulInvFun B p
  left_inv := leftMulInvFun_leftMulFun B p
  right_inv := leftMulFun_leftMulInvFun B p
  contMDiff_toFun := ((leftMulLinear B p).contDiff.add contDiff_const).contMDiff
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, (V × Z) × ℝ) 𝓘(ℝ, (V × Z) × ℝ) ∞ (leftMulInvFun B p)
    rw [leftMulInvFun_eq]
    exact ((leftMulInvLinear B p).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  inner_mfderiv' q ξ η := by
    have hfd : HasMFDerivAt 𝓘(ℝ, (V × Z) × ℝ) 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p) q
        (leftMulLinear B p) :=
      ((leftMulLinear B p).hasFDerivAt.add_const (toProd B p)).hasMFDerivAt
    have hcast : ∀ w : TangentSpace 𝓘(ℝ, (V × Z) × ℝ) q,
        tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p q)
          (mfderiv 𝓘(ℝ, (V × Z) × ℝ) 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p) q w) =
        leftMulLinear B p (tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) q w) := fun w ↦
      congrArg (fun L : TangentSpace 𝓘(ℝ, (V × Z) × ℝ) q →L[ℝ]
          TangentSpace 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p q) ↦
        tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p q) (L w)) hfd.mfderiv
    change inner ℝ (mfderiv 𝓘(ℝ, (V × Z) × ℝ) 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p) q ξ)
        (mfderiv 𝓘(ℝ, (V × Z) × ℝ) 𝓘(ℝ, (V × Z) × ℝ) (leftMulFun B p) q η) = inner ℝ ξ η
    rw [inner_def, inner_def, hcast ξ, hcast η, leftMulFun_apply]
    simp only [leftMulLinear, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, vL, zL, uL,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', v_mul, logHeight_mul]
    set ξ₀ := tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) q ξ
    set η₀ := tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) q η
    have hZ : ∀ w₀ : (V × Z) × ℝ,
        Real.exp p.logHeight • w₀.1.2 +
          (1 / 2 : ℝ) • Real.exp (p.logHeight / 2) • B p.v w₀.1.1 -
          (1 / 2 : ℝ) • B (p.v + Real.exp (p.logHeight / 2) • q.v)
            (Real.exp (p.logHeight / 2) • w₀.1.1) =
        Real.exp p.logHeight • (w₀.1.2 - (1 / 2 : ℝ) • B q.v w₀.1.1) := fun w₀ ↦ by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_sub, smul_smul]
      rw [show Real.exp (p.logHeight / 2) * Real.exp (p.logHeight / 2) =
          Real.exp p.logHeight from by rw [← Real.exp_add]; ring_nf]
      rw [mul_comm (Real.exp p.logHeight) (1 / 2 : ℝ)]
      abel
    rw [hZ ξ₀, hZ η₀, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hV_exp : Real.exp (-(p.logHeight + q.logHeight)) *
        (Real.exp (p.logHeight / 2) * Real.exp (p.logHeight / 2)) =
        Real.exp (-q.logHeight) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hZ_exp : Real.exp (-2 * (p.logHeight + q.logHeight)) *
        (Real.exp p.logHeight * Real.exp p.logHeight) =
        Real.exp (-2 * q.logHeight) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination
      ⟪ξ₀.1.1, η₀.1.1⟫_ℝ * hV_exp +
        ⟪ξ₀.1.2 - (1 / 2 : ℝ) • B q.v ξ₀.1.1,
          η₀.1.2 - (1 / 2 : ℝ) • B q.v η₀.1.1⟫_ℝ * hZ_exp

@[simp]
theorem leftTranslationIsom_apply (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    leftTranslationIsom B p q = p * q := by
  change leftMulFun B p q = p * q
  exact leftMulFun_apply B p q

/-- The Riemannian isometry group acts transitively on every Damek--Ricci half-space: it is a
homogeneous Riemannian manifold. -/
instance isPretransitive_isom :
    MulAction.IsPretransitive (Isom 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y)))
      (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) where
  exists_smul_eq x y := by
    let g := leftTranslationIsom B y * (leftTranslationIsom B x)⁻¹
    refine ⟨g, ?_⟩
    dsimp only [g]
    have hinv : (leftTranslationIsom B x)⁻¹ x = 1 :=
      (leftTranslationIsom B x).injective (by
        change (leftTranslationIsom B x) ((leftTranslationIsom B x).symm x) =
          (leftTranslationIsom B x) 1
        rw [RiemannianIsometry.apply_symm_apply, leftTranslationIsom_apply]
        apply ext <;> simp)
    rw [RiemannianIsometry.smul_def, RiemannianIsometry.mul_apply, hinv, leftTranslationIsom_apply]
    apply ext <;> simp

/-- Every finite-dimensional Damek--Ricci half-space is complete with respect to its induced
Riemannian distance `MetricSpace.ofRiemannianMetric`. -/
theorem completeSpace_ofRiemannianMetric
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] :
    @CompleteSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
      (MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ)
        (DamekRicciHalfSpace V Z (fun x y ↦ B x y))).toPseudoMetricSpace.toUniformSpace :=
  @completeSpace_ofRiemannianMetric_of_isPretransitive_isom ((V × Z) × ℝ) _ _ _
    ((V × Z) × ℝ) _ 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) _ _ _ _ _ _
    (isPretransitive_isom B)

/-- Every finite-dimensional Damek--Ricci half-space satisfies uniform positive lower and finite
upper bounds on the Riemannian volume of every open ball of fixed radius `r > 0`. -/
theorem uniform_ball_riemannianVolume_bounds
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [MeasurableSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y))]
    [BorelSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y))]
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : DamekRicciHalfSpace V Z (fun x y ↦ B x y),
        c ≤ riemannianVolume 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
          (@Metric.ball _ (MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ)
            (DamekRicciHalfSpace V Z (fun x y ↦ B x y))).toPseudoMetricSpace x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : DamekRicciHalfSpace V Z (fun x y ↦ B x y),
        riemannianVolume 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
          (@Metric.ball _ (MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ)
            (DamekRicciHalfSpace V Z (fun x y ↦ B x y))).toPseudoMetricSpace x r) ≤ C) := by
  let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
  have _ : CompleteSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    completeSpace_ofRiemannianMetric B
  exact PaperLib.Riemannian.uniform_ball_riemannianVolume_bounds_of_homogeneous
    (I := 𝓘(ℝ, (V × Z) × ℝ)) (M := DamekRicciHalfSpace V Z (fun x y ↦ B x y)) hr

end Carrier

end DamekRicciHalfSpace

end

public section

namespace RankOneHyperbolicType

/-- Canonical Damek--Ricci upper-half-space Riemannian manifold realizing a rank-one hyperbolic
type `T` (`ℍ^q_ℝ`, `ℍ^q_ℂ`, `ℍ^q_ℍ`, or `ℍ^2_𝕆`). -/
abbrev Space (T : RankOneHyperbolicType) : Type :=
  DamekRicciHalfSpace T.HorizSpace T.CenterSpace (fun x y ↦ T.bracket x y)

instance instSecondCountableHorizSpace (T : RankOneHyperbolicType) :
    SecondCountableTopology T.HorizSpace := by
  cases T with
  | real q _ => infer_instance
  | complex q _ => infer_instance
  | quaternionic q _ => infer_instance
  | octonionic =>
      exact (DivisionOctonionReal.linearIsometryEquivTuple).toHomeomorph.secondCountableTopology

instance instSecondCountableCenterSpace (T : RankOneHyperbolicType) :
    SecondCountableTopology T.CenterSpace := by
  cases T with
  | real _ _ => infer_instance
  | complex _ _ => infer_instance
  | quaternionic _ _ => infer_instance
  | octonionic => infer_instance

instance instFiniteDimensionalHorizSpace (T : RankOneHyperbolicType) :
    FiniteDimensional ℝ T.HorizSpace := by
  cases T with
  | real q _ => infer_instance
  | complex q _ => infer_instance
  | quaternionic q _ => infer_instance
  | octonionic =>
      exact (DivisionOctonionReal.linearIsometryEquivTuple.symm).toLinearEquiv.finiteDimensional

instance instFiniteDimensionalCenterSpace (T : RankOneHyperbolicType) :
    FiniteDimensional ℝ T.CenterSpace := by
  cases T with
  | real _ _ => infer_instance
  | complex _ _ => infer_instance
  | quaternionic _ _ => infer_instance
  | octonionic => infer_instance

/-- Every canonical rank-one space `T.Space` is a complete smooth Riemannian manifold with uniform
positive lower and finite upper bounds on the Riemannian volume of open `r`-balls. -/
theorem uniform_ball_riemannianVolume_bounds_space (T : RankOneHyperbolicType)
    [MeasurableSpace T.Space] [BorelSpace T.Space] {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : T.Space,
        c ≤ riemannianVolume 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space
          (@Metric.ball _ (MetricSpace.ofRiemannianMetric
            𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space).toPseudoMetricSpace x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : T.Space,
        riemannianVolume 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space
          (@Metric.ball _ (MetricSpace.ofRiemannianMetric
            𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space).toPseudoMetricSpace x r) ≤ C) :=
  DamekRicciHalfSpace.uniform_ball_riemannianVolume_bounds T.bracket hr

end RankOneHyperbolicType

end

end RankOne

end PaperLib.SymmetricSpace
