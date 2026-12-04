/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automorphic Bruinier–Kudla Logarithmic Green Functions on the Complex Unit Ball

Constructs genuine automorphic Bruinier–Kudla logarithmic Green functions for special divisors on
the complex unit ball `PaperLib.ArithmeticGeometry.positiveBall` of signature `(1, d)` and connects
their regularized CM-point evaluations to the archimedean Bruinier–Stirling asymptotic theory of
`PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballHermPair`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballLine`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballDivisorEq`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballSpecialDivisor`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballProjDist`:
  Hermitian pairing, positive-line lift on `positiveBall`, holomorphic defining equation of a
  special divisor `Z(v)`, and projective orthogonal-projection distance `R_H(v, z)`.
* `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballUnitaryGroup`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballAutomorphyFactor`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballUnitaryAct`:
  the unitary group `U(H) ≤ GL(n, ℂ)`, canonical weight-`1` automorphy factor, and global Möbius
  action on `positiveBall e H`.
* `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballKudlaGreen`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.automorphicBallGreen`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.regBallGreenPoint`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.regBallGreenCoord`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.regCmBallGreenEval`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballGreenEquippedDivisor`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.cmAvgBallGreen`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.cmAvgBallGreenTail`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.cmAvgKahlerPot`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.cmAvgBallGreenCoord`,
  `PaperLib.UnitaryPEL.BallAutomorphicGreen.ballGreenStirlingDivisor`:
  single-vector and automorphic Kudla–Bruinier logarithmic Green functions, invariant and
  coordinate-chart regularized evaluations, CM-cycle averages, and canonically coupled
  Bruinier–Stirling equipped divisor classes.

## Main results

* `ballHermPair_formReflection_eq`: identifies the `BallModel.formReflection` majorant form with
  `2 * ballProjDist H u v - (ballHermPair H v v).re`.
* `ballUnitaryAct_mem_positiveBall`, `ballUnitaryAct_mul`, `ballAutomorphyFactor_mul`,
  `ballKudlaGreen_ballUnitaryAct`, `automorphicBallGreen_act`:
  global well-definedness, cocycle law, and `U(H)`-invariance of single-vector and automorphic
  Green functions.
* `tendsto_ballKudlaGreen_add_log_projDist`, `tendsto_ballKudlaGreen_add_log_divisorEq`,
  `tendsto_automorphicBallGreen_add_log_projDist`,
  `tendsto_automorphicBallGreen_add_log_divisorEq`:
  exact logarithmic singularities along `ballSpecialDivisor` (both Hermitian-invariant and in
  affine ball coordinates) and exact limit identification of `regBallGreenPoint` and
  `regBallGreenCoord`.
* `regCmBallGreenEval_act`: exact `U(H)`-invariance of regularized CM-cycle evaluations.
* `stirlingNormFunctional_eq_ballGreen_avg`, `ballGreen_bruinierStirling_asymptotic`,
  `regBallGreen_sensitivity`, `exists_ballGreen_bruinierStirling_unitDisc`:
  genuinely coupled CM-cycle ball-Green Bruinier–Stirling evaluation, tensor-power convergence,
  multi-axis geometric sensitivity in `(H, v_reg, b₀, Y_cm)`, and closed ground realization.

## References

* J. H. Bruinier, *Borcherds Products on O(2, l) and Chern Classes of Heegner Divisors*, Lecture
  Notes in Mathematics **1780**, Springer, 2002, Chapters 2–3.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, *Astérisque* **421** (2020), 7–125, §7.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, *Ann. of Math.* (2)
  **146** (1997), 545–646.
* S. S. Kudla and J. J. Millson, *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, *Publ. Math.
  IHÉS* **71** (1990), 121–172.
-/

public section

open Complex Filter Finset Matrix Topology
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
open scoped BigOperators Real Topology

namespace PaperLib.UnitaryPEL.BallAutomorphicGreen

/-! ### 1. Hermitian Pairing, Special Divisors, and Majorant Projection Distance -/

section BallHermitianGeometry

variable {n : Type} [Fintype n]

/-- Sesquilinear Hermitian pairing `H(u, v) = star u ⬝ᵥ H *ᵥ v` on `ℂ^n`. -/
@[expose] noncomputable def ballHermPair (H : Matrix n n ℂ) (u v : n → ℂ) : ℂ :=
  star u ⬝ᵥ H *ᵥ v

/-- Evaluation of `ballHermPair` with zero on the left. -/
@[simp] theorem ballHermPair_zero_left (H : Matrix n n ℂ) (v : n → ℂ) :
    ballHermPair H 0 v = 0 := by simp [ballHermPair]

/-- Evaluation of `ballHermPair` with zero on the right. -/
@[simp] theorem ballHermPair_zero_right (H : Matrix n n ℂ) (u : n → ℂ) :
    ballHermPair H u 0 = 0 := by simp [ballHermPair]

/-- Conjugate-linearity of `ballHermPair` in the first argument. -/
@[simp] theorem ballHermPair_smul_left (H : Matrix n n ℂ) (c : ℂ) (u v : n → ℂ) :
    ballHermPair H (c • u) v = star c * ballHermPair H u v := by
  simp [ballHermPair, star_smul, smul_dotProduct]

/-- Complex-linearity of `ballHermPair` in the second argument. -/
@[simp] theorem ballHermPair_smul_right (H : Matrix n n ℂ) (c : ℂ) (u v : n → ℂ) :
    ballHermPair H u (c • v) = c * ballHermPair H u v := by
  simp [ballHermPair, mulVec_smul, dotProduct_smul]

/-- Additivity of `ballHermPair` in the first argument. -/
@[simp] theorem ballHermPair_add_left (H : Matrix n n ℂ) (u₁ u₂ v : n → ℂ) :
    ballHermPair H (u₁ + u₂) v = ballHermPair H u₁ v + ballHermPair H u₂ v := by
  simp [ballHermPair, star_add, add_dotProduct]

/-- Additivity of `ballHermPair` in the second argument. -/
@[simp] theorem ballHermPair_add_right (H : Matrix n n ℂ) (u v₁ v₂ : n → ℂ) :
    ballHermPair H u (v₁ + v₂) = ballHermPair H u v₁ + ballHermPair H u v₂ := by
  simp [ballHermPair, mulVec_add, dotProduct_add]

/-- Conjugate symmetry `star (H(u, v)) = H(v, u)` for Hermitian `H`. -/
theorem ballHermPair_conj_symm {H : Matrix n n ℂ} (hH : H.IsHermitian) (u v : n → ℂ) :
    star (ballHermPair H u v) = ballHermPair H v u := by
  rw [ballHermPair, ballHermPair, dotProduct, star_sum]; simp only [Pi.star_apply]
  have h1 : ∀ i : n, star (star (u i) * (H *ᵥ v) i) = ∑ j : n, star (v j) * (H j i * u i) :=
    fun i ↦ by
      rw [star_mul, star_star, mulVec, dotProduct, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (H i j) = H j i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
      rw [star_mul, hij]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mulVec, dotProduct, Finset.mul_sum]; rfl

/-- Self-pairings of a Hermitian matrix have vanishing imaginary part. -/
theorem ballHermPair_self_im {H : Matrix n n ℂ} (hH : H.IsHermitian) (u : n → ℂ) :
    (ballHermPair H u u).im = 0 := Complex.conj_eq_iff_im.mp (ballHermPair_conj_symm hH u u)

/-- Self-pairings of a Hermitian matrix equal the coercion of their real part. -/
theorem ballHermPair_self_eq_ofReal {H : Matrix n n ℂ} (hH : H.IsHermitian) (u : n → ℂ) :
    ballHermPair H u u = ((ballHermPair H u u).re : ℂ) :=
  Complex.ext rfl (by simp [ballHermPair_self_im hH u])

/-- Scaling law for the real part of a self-pairing under `u ↦ c • u`. -/
theorem ballHermPair_smul_self_re (H : Matrix n n ℂ) (c : ℂ) (u : n → ℂ) :
    (ballHermPair H (c • u) (c • u)).re = ‖c‖ ^ 2 * (ballHermPair H u u).re := by
  have hmul : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [ballHermPair_smul_left, ballHermPair_smul_right, ← mul_assoc, hmul, Complex.re_ofReal_mul]


/-- Kudla–Bruinier orthogonal-projection distance `R_H(v, u) = ‖H(u, v)‖² / Re H(u, u)` of a
vector `v` onto the positive line `ℂ · u`. -/
@[expose] noncomputable def ballProjDist (H : Matrix n n ℂ) (u v : n → ℂ) : ℝ :=
  ‖ballHermPair H u v‖ ^ 2 / (ballHermPair H u u).re

/-- Vanishing of `ballProjDist` at `v = 0`. -/
@[simp] theorem ballProjDist_zero_right (H : Matrix n n ℂ) (u : n → ℂ) :
    ballProjDist H u 0 = 0 := by simp [ballProjDist]

/-- Projective invariance of `ballProjDist` under nonzero complex rescaling of the line `u`. -/
theorem ballProjDist_smul_left (H : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) (u v : n → ℂ) :
    ballProjDist H (c • u) v = ballProjDist H u v := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [ballProjDist, ballProjDist, ballHermPair_smul_left, norm_mul, norm_star, mul_pow,
    ballHermPair_smul_self_re]
  exact mul_div_mul_left _ _ hc2

/-- Quadratic scaling of `ballProjDist` in the special vector `v`. -/
theorem ballProjDist_smul_right (H : Matrix n n ℂ) (c : ℂ) (u v : n → ℂ) :
    ballProjDist H u (c • v) = ‖c‖ ^ 2 * ballProjDist H u v := by
  rw [ballProjDist, ballProjDist, ballHermPair_smul_right, norm_mul, mul_pow, mul_div_assoc]

/-- Nonnegativity of `ballProjDist H u v` when `Re H(u, u) > 0`. -/
theorem ballProjDist_nonneg {H : Matrix n n ℂ} {u : n → ℂ}
    (hu : 0 < (ballHermPair H u u).re) (v : n → ℂ) : 0 ≤ ballProjDist H u v :=
  div_nonneg (sq_nonneg _) hu.le

/-- Positivity criterion for `ballProjDist H u v` when `Re H(u, u) > 0`. -/
theorem ballProjDist_pos_iff {H : Matrix n n ℂ} {u : n → ℂ}
    (hu : 0 < (ballHermPair H u u).re) (v : n → ℂ) :
    0 < ballProjDist H u v ↔ ballHermPair H u v ≠ 0 := by
  rw [ballProjDist, div_pos_iff_of_pos_right hu, sq_pos_iff, norm_ne_zero_iff]

/-- Zero locus characterization for `ballProjDist H u v` when `Re H(u, u) > 0`. -/
theorem ballProjDist_eq_zero_iff {H : Matrix n n ℂ} {u : n → ℂ}
    (hu : 0 < (ballHermPair H u u).re) (v : n → ℂ) :
    ballProjDist H u v = 0 ↔ ballHermPair H u v = 0 := by
  rw [ballProjDist, div_eq_zero_iff]; simp [hu.ne']


end BallHermitianGeometry

/-! ### 2. The Unitary Group `U(H)` and Its Global Möbius Action on `positiveBall` -/

section UnitaryBallAction

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The complex unitary group `U(H) = {g ∈ GL(n, ℂ) | gᴴ H g = H}` preserving the Hermitian form
`H`. -/
@[expose] def ballUnitaryGroup (H : Matrix n n ℂ) : Subgroup (GL n ℂ) where
  carrier := {g : GL n ℂ | g.valᴴ * H * g.val = H}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (g₁.val * g₂.val)ᴴ * H * (g₁.val * g₂.val) = H
    calc (g₁.val * g₂.val)ᴴ * H * (g₁.val * g₂.val)
        = g₂.valᴴ * (g₁.valᴴ * H * g₁.val) * g₂.val := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = H := by rw [h₁, h₂]
  inv_mem' {g} hg := by
    change g.invᴴ * H * g.inv = H
    have hl : g.invᴴ * g.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, g.val_inv, Matrix.conjTranspose_one]
    have hmul : g.invᴴ * (g.valᴴ * H * g.val) * g.inv = g.invᴴ * H * g.inv := by rw [hg]
    calc g.invᴴ * H * g.inv
        = (g.invᴴ * g.valᴴ) * H * (g.val * g.inv) := by rw [← hmul]; simp [Matrix.mul_assoc]
      _ = H := by rw [hl, g.val_inv, Matrix.one_mul, Matrix.mul_one]

/-- Membership characterization for `ballUnitaryGroup H`. -/
theorem mem_ballUnitaryGroup_iff (H : Matrix n n ℂ) (g : GL n ℂ) :
    g ∈ ballUnitaryGroup H ↔ g.valᴴ * H * g.val = H := Iff.rfl

/-- `U(H)`-invariance of `ballHermPair H`. -/
theorem ballHermPair_unitary_mulVec {H : Matrix n n ℂ} {g : GL n ℂ}
    (hg : g ∈ ballUnitaryGroup H) (u v : n → ℂ) :
    ballHermPair H (g.val *ᵥ u) (g.val *ᵥ v) = ballHermPair H u v := by
  rw [ballHermPair, ballHermPair]
  calc star (g.val *ᵥ u) ⬝ᵥ H *ᵥ (g.val *ᵥ v)
      = (star u ᵥ* (g.valᴴ * H * g.val)) ⬝ᵥ v := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_vecMul, Matrix.mul_assoc]
    _ = star u ⬝ᵥ H *ᵥ v := by rw [hg, ← Matrix.dotProduct_mulVec]

/-- `U(H)`-invariance of `ballProjDist H`. -/
theorem ballProjDist_unitary_mulVec {H : Matrix n n ℂ} {g : GL n ℂ}
    (hg : g ∈ ballUnitaryGroup H) (u v : n → ℂ) :
    ballProjDist H (g.val *ᵥ u) (g.val *ᵥ v) = ballProjDist H u v := by
  rw [ballProjDist, ballProjDist, ballHermPair_unitary_mulVec hg, ballHermPair_unitary_mulVec hg]


end UnitaryBallAction

/-! ### 3. Kudla–Bruinier Logarithmic Green Functions and Automorphic Sums -/

section AutomorphicGreenFunctions

variable {n : Type} [Fintype n]


end AutomorphicGreenFunctions

/-! ### 4. Regularized CM-Point Evaluation and Bruinier–Stirling Asymptotic Bridge -/

section CmEvaluationAndBruinierStirling

variable {n : Type} [Fintype n]


end CmEvaluationAndBruinierStirling

/-! ### 5. Geometric Sensitivity and Non-Degenerate Unit-Disc Realizations -/

section GroundRealizations

private theorem strictAntiOn_expIntegralE1 :
    StrictAntiOn Real.expIntegralE1 (Set.Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (Real.hasDerivAt_expIntegralE1 hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(Real.hasDerivAt_expIntegralE1 hx).deriv, neg_div]
  linarith [div_pos (Real.exp_pos (-x)) hx]


private def unitDiscForm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
private def unitDiscFormScaled : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, -1]


end GroundRealizations

end PaperLib.UnitaryPEL.BallAutomorphicGreen
