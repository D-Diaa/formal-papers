/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereScale

import Mathlib.Analysis.Normed.Operator.Banach
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallDirichletCalculus
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallHarmonicLift
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallPoisson
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallTrace
import PaperLib.Analysis.Sobolev.ComplexSphereScale.CollarMultiplier
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Higher-Order Unit-Ball Dirichlet--Poisson Regularity and Shift Estimate

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ ($d \ge 1$) bounded by the unit
sphere $S^d = \partial B_d$, this module proves — purely under standard Lean axioms — the
higher-order Lions--Magenes Dirichlet--Poisson shift theorem on $B_d$:

1. **Inductive homogeneous Dirichlet bootstrap** (`exists_ball_dirichlet_zero_higher`):
   induction on $s \in \mathbb{N}$ starting from the $C^{1,1}$ ball Poisson base case
   (`exists_real_dirichlet_zero_base`) via $\mathfrak{so}(d+1)$ rotation lifts, interior cutoff
   derivative lifts, radial collar Euler--Casimir lifts, and weak-derivative reassembly
   (`exists_wkp_reassemble_bound`).
2. **Quantitative homogeneous solver via Banach's bounded inverse theorem**
   (`ball_dirichlet_zero_higher_solve`): bounded inverse on the closed zero-trace subspace
   $\ker(\gamma_{L^2} \circ \iota) \subseteq W^{s+2,2}(B_d; \mathbb{C})$.
3. **Full inhomogeneous Lions--Magenes shift theorem**
   (`lions_magenes_ball_dirichlet_shift_thm`): combining the homogeneous solver with the harmonic
   right-inverse extension `ballHarmonicLiftHigherL`.

* `\label{thm:css-ball-dirichlet-zero-higher}`:
  `PaperLib.SphereSobolev.exists_ball_dirichlet_zero_higher`,
  `PaperLib.SphereSobolev.ball_dirichlet_zero_higher_solve`.
* `\label{thm:css-ball-dirichlet-shift}`:
  `PaperLib.SphereSobolev.lions_magenes_ball_dirichlet_shift_thm`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972, Ch. 2, Theorem 5.1.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Theorem 8.13.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011, Theorem 2.5.1.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Four-Step Inductive Regularity Bootstrap -/

section InductiveStep

private lemma exists_rot_lift {d s : ℕ} (hd : 1 ≤ d)
    (ih : ∀ H : RealBallWkp d s, ∃ z : RealBallWkp d (s + 2),
      realBallLaplacianL d s z = H ∧
      Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) z) ∈
        w1p0Submodule volume (unitBallOpens d) 2)
    (F : RealBallWkp d (s + 1)) (v : RealBallWkp d (s + 2))
    (hvΔ : realBallLaplacianL d s v = realWkpCastLEL d (Nat.le_succ s) F)
    (hv0 : Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) v) ∈
      w1p0Submodule volume (unitBallOpens d) 2)
    (i j : Fin (d + 1)) :
    ∃ z : RealBallWkp d (s + 2),
      Wkp.value (s + 2) z = Wkp.value (s + 1) (realBallRotL d (s + 1) i j v) := by
  obtain ⟨z, hzΔ, hz0⟩ := ih (realBallRotL d s i j F)
  refine ⟨z, ?_⟩
  let z₂ : RealBallWkp d 2 := realWkpCastLEL d (by omega : 2 ≤ s + 2) z
  let v₂ : RealBallWkp d 2 := realWkpCastLEL d (by omega : 2 ≤ s + 2) v
  let w : RealBallW12 d := Wkp.firstOrder 0 (realBallRotL d 1 i j v₂)
  have hweak : ∀ φ : RealBallTest d,
      ∫ x : BallE d, testLap d φ x * W1p.value w x =
        ∫ x : BallE d, φ x * Wkp.value 0 (realBallLaplacianL d 0 z₂) x := fun φ ↦ by
    have hΔz₂ : realBallLaplacianL d 0 z₂ =
        realBallRotL d 0 i j (realWkpCastLEL d (by omega : 1 ≤ s + 1) F) := by
      rw [← realWkpCastLEL_realBallLaplacianL (Nat.zero_le s) z, hzΔ,
        realWkpCastLEL_realBallRotL (Nat.zero_le s) i j F]
    have hΔv₂ : Wkp.value 1 (realWkpCastLEL d (by omega : 1 ≤ s + 1) F) =
        Wkp.value 0 (realBallLaplacianL d 0 v₂) := by
      rw [← realWkpCastLEL_realBallLaplacianL (Nat.zero_le s) v, hvΔ,
        value_realWkpCastLEL, value_realWkpCastLEL, value_realWkpCastLEL]
    rw [Wkp.value_firstOrder 0 _, integral_realBallRotL_mul_test, hΔz₂,
      integral_realBallRotL_mul_test, hΔv₂, integral_realBallLaplacianL_mul_test,
      testLap_testRot i j φ]
  have heq := real_w1p0_eq_of_weak_laplacian z₂ hz0 w (realBallRotL_mem_w1p0 hd i j v₂ hv0) hweak
  have h1 : Wkp.value (s + 2) z = Wkp.value 2 z₂ := (value_realWkpCastLEL d (by omega) z).symm
  have h2 : Wkp.value (s + 1) (realBallRotL d (s + 1) i j v) = W1p.value w := by
    rw [Wkp.value_firstOrder]
    have hcast := congrArg (Wkp.value 1) (realWkpCastLEL_realBallRotL (by omega : 1 ≤ s + 1) i j v)
    rwa [value_realWkpCastLEL] at hcast
  rw [h1, h2, heq]

private lemma exists_interior_deriv_lift {d s : ℕ}
    (ih : ∀ H : RealBallWkp d s, ∃ z : RealBallWkp d (s + 2),
      realBallLaplacianL d s z = H ∧
      Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) z) ∈
        w1p0Submodule volume (unitBallOpens d) 2)
    (F : RealBallWkp d (s + 1)) (v : RealBallWkp d (s + 2))
    (hvΔ : realBallLaplacianL d s v = realWkpCastLEL d (Nat.le_succ s) F)
    (a : Fin (d + 1)) :
    ∃ u : RealBallWkp d (s + 2),
      Wkp.value (s + 2) u =
        Wkp.value (s + 1) (realBallSMulL d (s + 1) (contDiff_innerCutoff d)
          (realBallPDerivL d (s + 1) a v)) := by
  let χ := innerCutoff d
  have hχ : ContDiff ℝ ∞ χ := contDiff_innerCutoff d
  let dχ : Fin (d + 1) → BallE d → ℝ := fun j x ↦ fderiv ℝ χ x (ballEVec d j)
  have hdχ : ∀ j, ContDiff ℝ ∞ (dχ j) := fun j ↦ contDiff_fderiv_ballEVec hχ j
  let Δχ : BallE d → ℝ := fun x ↦ ∑ j : Fin (d + 1), fderiv ℝ (dχ j) x (ballEVec d j)
  have hΔχ : ContDiff ℝ ∞ Δχ := ContDiff.sum fun j _ ↦ contDiff_fderiv_ballEVec (hdχ j) j
  let G : RealBallWkp d s :=
    realBallSMulL d s hχ (realBallPDerivL d s a F) +
    (2 : ℝ) • ∑ j : Fin (d + 1),
      realBallSMulL d s (hdχ j) (realBallPDerivL d s j (realBallPDerivL d (s + 1) a v)) +
    realBallSMulL d s hΔχ (realWkpCastLEL d (Nat.le_succ s) (realBallPDerivL d (s + 1) a v))
  obtain ⟨u, huΔ, hu0⟩ := ih G
  refine ⟨u, ?_⟩
  let u₂ : RealBallWkp d 2 := realWkpCastLEL d (by omega : 2 ≤ s + 2) u
  let v₂ : RealBallWkp d 2 := realWkpCastLEL d (by omega : 2 ≤ s + 2) v
  let w : RealBallW12 d := Wkp.firstOrder 0 (realBallSMulL d 1 hχ (realBallPDerivL d 1 a v₂))
  have hweak : ∀ φ : RealBallTest d,
      ∫ x : BallE d, testLap d φ x * W1p.value w x =
        ∫ x : BallE d, φ x * Wkp.value 0 (realBallLaplacianL d 0 u₂) x := fun φ ↦ by
    have hLHS : ∫ x : BallE d, testLap d φ x * W1p.value w x =
        -∫ x : BallE d, testDeriv d a (testMul hχ (testLap d φ)) x * Wkp.value 2 v₂ x := by
      rw [Wkp.value_firstOrder 0 _, integral_realBallSMulL_mul_test,
        integral_realBallPDerivL_mul_test]
    have hΔu₂ : realBallLaplacianL d 0 u₂ =
        realBallSMulL d 0 hχ (realBallPDerivL d 0 a (realWkpCastLEL d (by omega : 1 ≤ s + 1) F)) +
        (2 : ℝ) • ∑ j : Fin (d + 1),
          realBallSMulL d 0 (hdχ j) (realBallPDerivL d 0 j (realBallPDerivL d 1 a v₂)) +
        realBallSMulL d 0 hΔχ (realWkpCastLEL d (by omega : 0 ≤ 1) (realBallPDerivL d 1 a v₂)) := by
      rw [← realWkpCastLEL_realBallLaplacianL (Nat.zero_le s) u, huΔ]
      simp only [G, map_add, map_smul, map_sum]
      rw [realWkpCastLEL_realBallSMulL, realWkpCastLEL_realBallSMulL,
        realWkpCastLEL_realBallPDerivL (Nat.zero_le s) a F]
      congr 1
      · congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [realWkpCastLEL_realBallSMulL, realWkpCastLEL_realBallPDerivL (Nat.zero_le s) j,
          realWkpCastLEL_realBallPDerivL (by omega : 1 ≤ s + 1) a v]
      · congr 1; apply Wkp.ext 0
        rw [value_realWkpCastLEL, value_realWkpCastLEL, value_realWkpCastLEL]
        have hv1 := congrArg (Wkp.value 1)
          (realWkpCastLEL_realBallPDerivL (by omega : 1 ≤ s + 1) a v)
        rwa [value_realWkpCastLEL] at hv1
    rw [hLHS, hΔu₂, integral_test_wkp_add, integral_test_wkp_add, integral_test_wkp_smul,
      integral_test_wkp_sum]
    have hI1 : ∫ x : BallE d, φ x * Wkp.value 0 (realBallSMulL d 0 hχ
          (realBallPDerivL d 0 a (realWkpCastLEL d (by omega : 1 ≤ s + 1) F))) x =
        -∫ x : BallE d, testLap d (testDeriv d a (testMul hχ φ)) x * Wkp.value 2 v₂ x := by
      rw [integral_realBallSMulL_mul_test, integral_realBallPDerivL_mul_test]
      have hΔv₂ : Wkp.value 1 (realWkpCastLEL d (by omega : 1 ≤ s + 1) F) =
          Wkp.value 0 (realBallLaplacianL d 0 v₂) := by
        rw [← realWkpCastLEL_realBallLaplacianL (Nat.zero_le s) v, hvΔ,
          value_realWkpCastLEL, value_realWkpCastLEL, value_realWkpCastLEL]
      rw [hΔv₂, integral_realBallLaplacianL_mul_test]
    have hI2 : ∀ j : Fin (d + 1), ∫ x : BallE d, φ x * Wkp.value 0 (realBallSMulL d 0 (hdχ j)
          (realBallPDerivL d 0 j (realBallPDerivL d 1 a v₂))) x =
        ∫ x : BallE d, testDeriv d a (testDeriv d j (testMul (hdχ j) φ)) x *
          Wkp.value 2 v₂ x := fun j ↦ by
      rw [integral_realBallSMulL_mul_test, integral_realBallPDerivL_mul_test,
        integral_realBallPDerivL_mul_test, neg_neg]
    have hI3 : ∫ x : BallE d, φ x * Wkp.value 0 (realBallSMulL d 0 hΔχ
          (realWkpCastLEL d (by omega : 0 ≤ 1) (realBallPDerivL d 1 a v₂))) x =
        -∫ x : BallE d, testDeriv d a (testMul hΔχ φ) x * Wkp.value 2 v₂ x := by
      rw [integral_realBallSMulL_mul_test, value_realWkpCastLEL, integral_realBallPDerivL_mul_test]
    rw [hI1, hI3]; simp_rw [hI2]
    let A := testLap d (testDeriv d a (testMul hχ φ))
    let B := (2 : ℝ) • ∑ j : Fin (d + 1), testDeriv d a (testDeriv d j (testMul (hdχ j) φ))
    let C := testDeriv d a (testMul hΔχ φ)
    have hB : (2 : ℝ) * ∑ j : Fin (d + 1),
          ∫ x : BallE d, testDeriv d a (testDeriv d j (testMul (hdχ j) φ)) x * Wkp.value 2 v₂ x =
        ∫ x : BallE d, B x * Wkp.value 2 v₂ x := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_wkp v₂ _,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; simp only [B, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        test_finset_sum_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hB]
    have hcomb : (-∫ x : BallE d, A x * Wkp.value 2 v₂ x) +
        (∫ x : BallE d, B x * Wkp.value 2 v₂ x) + (-∫ x : BallE d, C x * Wkp.value 2 v₂ x) =
        -∫ x : BallE d, (A - B + C) x * Wkp.value 2 v₂ x := by
      have h1 := integral_sub (integrable_test_mul_wkp v₂ A) (integrable_test_mul_wkp v₂ B)
      have h2 := integral_add (integrable_test_mul_wkp v₂ (A - B)) (integrable_test_mul_wkp v₂ C)
      have hfn1 : (fun x ↦ (A - B + C) x * Wkp.value 2 v₂ x) =
          fun x ↦ (A - B) x * Wkp.value 2 v₂ x + C x * Wkp.value 2 v₂ x := by
        funext x; simp [add_mul]
      have hfn2 : (fun x ↦ (A - B) x * Wkp.value 2 v₂ x) =
          fun x ↦ A x * Wkp.value 2 v₂ x - B x * Wkp.value 2 v₂ x := by
        funext x; simp [sub_mul]
      rw [hfn1, h2, hfn2, h1]; ring
    rw [hcomb]; congr 1
    have hprod := congrArg (testDeriv d a) (testLap_testMul_product_rule hχ φ)
    rw [testDeriv_testLap a (testMul hχ φ), map_sub, map_add, map_smul, map_sum] at hprod
    have htest_eq : testDeriv d a (testMul hχ (testLap d φ)) = A - B + C := by
      have h1 : A = testDeriv d a (testMul hχ (testLap d φ)) + B - C := hprod
      rw [h1]; abel
    rw [htest_eq]
  have heq := real_w1p0_eq_of_weak_laplacian u₂ hu0 w (innerCutoff_smul_mem_w1p0 _) hweak
  have h1 : Wkp.value (s + 2) u = Wkp.value 2 u₂ := (value_realWkpCastLEL d (by omega) u).symm
  have h2 : Wkp.value (s + 1) (realBallSMulL d (s + 1) hχ (realBallPDerivL d (s + 1) a v)) =
      W1p.value w := by
    rw [Wkp.value_firstOrder]
    have hcast : realWkpCastLEL d (by omega : 1 ≤ s + 1)
        (realBallSMulL d (s + 1) hχ (realBallPDerivL d (s + 1) a v)) =
        realBallSMulL d 1 hχ (realBallPDerivL d 1 a v₂) := by
      rw [realWkpCastLEL_realBallSMulL, realWkpCastLEL_realBallPDerivL]
    have hval := congrArg (Wkp.value 1) hcast
    rwa [value_realWkpCastLEL] at hval
  rw [h1, h2, heq]

private lemma exists_radial_collar_lift {d s : ℕ}
    (F : RealBallWkp d (s + 1)) (v : RealBallWkp d (s + 2))
    (hvΔ : realBallLaplacianL d s v = realWkpCastLEL d (Nat.le_succ s) F)
    (z : Fin (d + 1) → Fin (d + 1) → RealBallWkp d (s + 2))
    (hz : ∀ i j, Wkp.value (s + 2) (z i j) = Wkp.value (s + 1) (realBallRotL d (s + 1) i j v)) :
    ∃ r_ext : RealBallWkp d (s + 2),
      Wkp.value (s + 2) r_ext =
        Wkp.value (s + 1) (realBallSMulL d (s + 1) (contDiff_collarCutoff d)
          (realBallRadL d (s + 1) v)) := by
  let η₁ := collarCutoff d
  have hη₁ : ContDiff ℝ ∞ η₁ := contDiff_collarCutoff d
  let ψ₁ := collarInvNormSq d
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := contDiff_collarInvNormSq d
  let Rv : RealBallWkp d (s + 1) := realBallRadL d (s + 1) v
  let R2 : RealBallWkp d (s + 1) :=
    realBallSMulL d (s + 1) (contDiff_normSqReal d) F -
    (1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), realBallRotL d (s + 1) i j (z i j) -
    ((d : ℝ) - 1) • Rv
  let g : Fin (d + 1) → RealBallWkp d (s + 1) := fun b ↦
    realBallSMulL d (s + 1) (contDiff_fderiv_ballEVec hη₁ b) Rv +
    realBallSMulL d (s + 1) (hψ₁.mul (contDiff_coordReal d b)) R2 +
    ∑ j : Fin (d + 1), realBallSMulL d (s + 1) (hψ₁.mul (contDiff_coordReal d j))
      (realBallRadL d (s + 1) (z j b))
  let u0 : Lp ℝ 2 (volume.restrict (unitBallOpens d : Set (BallE d))) :=
    Wkp.value (s + 1) (realBallSMulL d (s + 1) hη₁ Rv)
  have hweak : ∀ b : Fin (d + 1),
      HasWeakLineDerivOn volume (unitBallOpens d) (u0 : BallE d → ℝ)
        (Wkp.value (s + 1) (g b) : BallE d → ℝ)
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ b) := fun b ↦ by
    rw [basisFun_eq_ballEVec, hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      Lp.locallyIntegrableOn u0 one_le_two,
      Lp.locallyIntegrableOn (Wkp.value (s + 1) (g b)) one_le_two,
      fun φ ↦ ?_⟩
    simp only [smul_eq_mul]
    have hzero_sum :
        (∫ x : BallE d, lineDeriv ℝ (φ : BallE d → ℝ) x (ballEVec d b) * u0 x) +
        (∫ x : BallE d, φ x * Wkp.value (s + 1) (g b) x) = 0 := by
      let v₂ : RealBallWkp d 2 := realWkpCastLEL d (by omega : 2 ≤ s + 2) v
      let ψ : RealBallTest d := testMul hψ₁ φ
      let ψ_b : RealBallTest d := testMul (contDiff_coordReal d b) ψ
      let ψ_j : Fin (d + 1) → RealBallTest d := fun j ↦ testMul (contDiff_coordReal d j) ψ
      have hRv_eq : Wkp.value (s + 1) Rv = Wkp.value 1 (realBallRadL d 1 v₂) := by
        have hv := congrArg (Wkp.value 1) (realWkpCastLEL_realBallRadL (by omega : 1 ≤ s + 1) v)
        rwa [value_realWkpCastLEL] at hv
      have hRot_eq : ∀ i j, Wkp.value (s + 1) (realBallRotL d (s + 1) i j v) =
          Wkp.value 1 (realBallRotL d 1 i j v₂) := fun i j ↦ by
        have hv := congrArg (Wkp.value 1) (realWkpCastLEL_realBallRotL (by omega : 1 ≤ s + 1) i j v)
        rwa [value_realWkpCastLEL] at hv
      have hI0 : ∫ x : BallE d, lineDeriv ℝ (φ : BallE d → ℝ) x (ballEVec d b) * u0 x =
          ∫ x : BallE d, testRadAdj d (testMul hη₁ (testDeriv d b φ)) x * Wkp.value 2 v₂ x := by
        have hl : (fun x : BallE d ↦ lineDeriv ℝ (φ : BallE d → ℝ) x (ballEVec d b) * u0 x) =
            fun x ↦ testDeriv d b φ x * Wkp.value (s + 1) (realBallSMulL d (s + 1) hη₁ Rv) x :=
          funext fun x ↦ by rw [testDeriv_apply]
        rw [hl, integral_realBallSMulL_mul_test, hRv_eq, integral_realBallRadL_mul_test]
      have hmul_ψb : testMul (hψ₁.mul (contDiff_coordReal d b)) φ = ψ_b := by
        ext x; simp [ψ_b, ψ, testMul_apply]; ring
      have hmul_ψj : ∀ j, testMul (hψ₁.mul (contDiff_coordReal d j)) φ = ψ_j j := fun j ↦ by
        ext x; simp [ψ_j, ψ, testMul_apply]; ring
      have hI_g1 : ∫ x : BallE d, φ x *
          Wkp.value (s + 1) (realBallSMulL d (s + 1) (contDiff_fderiv_ballEVec hη₁ b) Rv) x =
          ∫ x : BallE d, testRadAdj d (testMul (contDiff_fderiv_ballEVec hη₁ b) φ) x *
            Wkp.value 2 v₂ x := by
        rw [integral_realBallSMulL_mul_test, hRv_eq, integral_realBallRadL_mul_test]
      have hI_g2 : ∫ x : BallE d, φ x *
          Wkp.value (s + 1) (realBallSMulL d (s + 1) (hψ₁.mul (contDiff_coordReal d b)) R2) x =
          (∫ x : BallE d, testLap d (testMul (contDiff_normSqReal d) ψ_b) x * Wkp.value 2 v₂ x) -
          (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (∫ x : BallE d, testRot d i j (testRot d i j ψ_b) x * Wkp.value 2 v₂ x) -
          ((d : ℝ) - 1) * (∫ x : BallE d, testRadAdj d ψ_b x * Wkp.value 2 v₂ x) := by
        rw [integral_realBallSMulL_mul_test, hmul_ψb]
        simp only [R2, integral_test_wkp_sub, integral_test_wkp_smul, integral_test_wkp_sum]
        have hF_term : ∫ x : BallE d, ψ_b x *
            Wkp.value (s + 1) (realBallSMulL d (s + 1) (contDiff_normSqReal d) F) x =
            ∫ x : BallE d, testLap d (testMul (contDiff_normSqReal d) ψ_b) x *
              Wkp.value 2 v₂ x := by
          rw [integral_realBallSMulL_mul_test]
          have hF_eq : Wkp.value (s + 1) F = Wkp.value 0 (realBallLaplacianL d 0 v₂) := by
            rw [← realWkpCastLEL_realBallLaplacianL (Nat.zero_le s) v, hvΔ,
              value_realWkpCastLEL, value_realWkpCastLEL]
          rw [hF_eq, integral_realBallLaplacianL_mul_test]
        have hRot_term : ∀ i j : Fin (d + 1),
            ∫ x : BallE d, ψ_b x * Wkp.value (s + 1) (realBallRotL d (s + 1) i j (z i j)) x =
              ∫ x : BallE d, testRot d i j (testRot d i j ψ_b) x * Wkp.value 2 v₂ x := fun i j ↦ by
          rw [integral_realBallRotL_mul_test, hz i j, hRot_eq i j,
            integral_realBallRotL_mul_test, neg_neg]
        rw [hF_term, hRv_eq, integral_realBallRadL_mul_test]
        simp_rw [hRot_term]
      have hI_g3 : ∫ x : BallE d, φ x * Wkp.value (s + 1)
            (∑ j : Fin (d + 1), realBallSMulL d (s + 1) (hψ₁.mul (contDiff_coordReal d j))
              (realBallRadL d (s + 1) (z j b))) x =
          -∑ j : Fin (d + 1),
            ∫ x : BallE d, testRot d j b (testRadAdj d (ψ_j j)) x * Wkp.value 2 v₂ x := by
        rw [integral_test_wkp_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_realBallSMulL_mul_test, hmul_ψj j, integral_realBallRadL_mul_test,
          hz j b, hRot_eq j b, integral_realBallRotL_mul_test]
      rw [hI0, integral_test_wkp_add, integral_test_wkp_add, hI_g1, hI_g2, hI_g3]
      let T0 := testRadAdj d (testDeriv d b (testMul (contDiff_normSqReal d) ψ))
      let T1 := testLap d (testMul (contDiff_normSqReal d) ψ_b)
      let T2 := (1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        testRot d i j (testRot d i j ψ_b)
      let T3 := ((d : ℝ) - 1) • testRadAdj d ψ_b
      let T4 := ∑ j : Fin (d + 1), testRot d j b (testRadAdj d (ψ_j j))
      have hcomb_L :
          (∫ x : BallE d, testRadAdj d (testMul hη₁ (testDeriv d b φ)) x * Wkp.value 2 v₂ x) +
          (∫ x : BallE d, testRadAdj d (testMul (contDiff_fderiv_ballEVec hη₁ b) φ) x *
            Wkp.value 2 v₂ x) =
          ∫ x : BallE d, T0 x * Wkp.value 2 v₂ x := by
        rw [← integral_add (integrable_test_mul_wkp v₂ _) (integrable_test_mul_wkp v₂ _)]
        have hderiv : testDeriv d b (testMul (contDiff_normSqReal d) ψ) =
            testMul hη₁ (testDeriv d b φ) + testMul (contDiff_fderiv_ballEVec hη₁ b) φ := by
          ext y
          have hmul : testMul (contDiff_normSqReal d) ψ = testMul hη₁ φ := by
            ext z; simp only [ψ, testMul_apply]
            have : ‖z‖ ^ 2 * ψ₁ z = η₁ z := by rw [mul_comm]; exact collarInvNormSq_mul_normSq d z
            rw [← mul_assoc, this]
          rw [hmul, testDeriv_testMul_apply hη₁ b φ y]; simp [testMul_apply]; ring
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; simp only [T0, hderiv, map_add, FunLike.coe_add, Pi.add_apply, add_mul]
      have hT2 : (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            ∫ x : BallE d, testRot d i j (testRot d i j ψ_b) x * Wkp.value 2 v₂ x =
          ∫ x : BallE d, T2 x * Wkp.value 2 v₂ x := by
        have hinner : ∀ i : Fin (d + 1),
            ∑ j : Fin (d + 1),
              ∫ x : BallE d, testRot d i j (testRot d i j ψ_b) x * Wkp.value 2 v₂ x =
            ∫ x : BallE d, ∑ j : Fin (d + 1),
              testRot d i j (testRot d i j ψ_b) x * Wkp.value 2 v₂ x := fun i ↦
          (integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_wkp v₂ _).symm
        simp_rw [hinner]
        rw [← integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_wkp v₂ _,
          ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        simp only [T2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, test_finset_sum_apply,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hT3 : ((d : ℝ) - 1) * ∫ x : BallE d, testRadAdj d ψ_b x * Wkp.value 2 v₂ x =
          ∫ x : BallE d, T3 x * Wkp.value 2 v₂ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; simp [T3, mul_assoc]
      have hT4 : ∑ j : Fin (d + 1),
            ∫ x : BallE d, testRot d j b (testRadAdj d (ψ_j j)) x * Wkp.value 2 v₂ x =
          ∫ x : BallE d, T4 x * Wkp.value 2 v₂ x := by
        rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_wkp v₂ _]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [test_finset_sum_apply, Finset.sum_mul]
      have htot :
          (∫ x : BallE d, T0 x * Wkp.value 2 v₂ x) +
          ((∫ x : BallE d, T1 x * Wkp.value 2 v₂ x) - (∫ x : BallE d, T2 x * Wkp.value 2 v₂ x) -
            (∫ x : BallE d, T3 x * Wkp.value 2 v₂ x) - (∫ x : BallE d, T4 x * Wkp.value 2 v₂ x)) =
          0 := by
        let g0 : BallE d → ℝ := fun x ↦ T0 x * Wkp.value 2 v₂ x
        let g1 : BallE d → ℝ := fun x ↦ T1 x * Wkp.value 2 v₂ x
        let g2 : BallE d → ℝ := fun x ↦ T2 x * Wkp.value 2 v₂ x
        let g3 : BallE d → ℝ := fun x ↦ T3 x * Wkp.value 2 v₂ x
        let g4 : BallE d → ℝ := fun x ↦ T4 x * Wkp.value 2 v₂ x
        have hg0 : Integrable g0 volume := integrable_test_mul_wkp v₂ T0
        have hg1 : Integrable g1 volume := integrable_test_mul_wkp v₂ T1
        have hg2 : Integrable g2 volume := integrable_test_mul_wkp v₂ T2
        have hg3 : Integrable g3 volume := integrable_test_mul_wkp v₂ T3
        have hg4 : Integrable g4 volume := integrable_test_mul_wkp v₂ T4
        have h1 : (∫ x, g1 x) - (∫ x, g2 x) = ∫ x, (g1 - g2) x := (integral_sub hg1 hg2).symm
        have h2 : (∫ x, (g1 - g2) x) - (∫ x, g3 x) = ∫ x, ((g1 - g2) - g3) x :=
          (integral_sub (hg1.sub hg2) hg3).symm
        have h3 : (∫ x, ((g1 - g2) - g3) x) - (∫ x, g4 x) = ∫ x, (((g1 - g2) - g3) - g4) x :=
          (integral_sub ((hg1.sub hg2).sub hg3) hg4).symm
        have h4 : (∫ x, g0 x) + (∫ x, (((g1 - g2) - g3) - g4) x) =
            ∫ x, (g0 + (((g1 - g2) - g3) - g4)) x :=
          (integral_add hg0 (((hg1.sub hg2).sub hg3).sub hg4)).symm
        change (∫ x, g0 x) + (((∫ x, g1 x) - (∫ x, g2 x) - (∫ x, g3 x)) - (∫ x, g4 x)) = 0
        rw [h1, h2, h3, h4]
        have hall : T0 + (T1 - T2 - T3 - T4) = 0 := test_euler_casimir_adjoint b ψ
        have hzero : (g0 + (((g1 - g2) - g3) - g4)) = fun _ ↦ 0 := by
          funext x
          have hpt : T0 x + (T1 x - T2 x - T3 x - T4 x) = 0 := by
            have h0 := congrArg (fun f : RealBallTest d ↦ f x) hall
            simpa only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
              FunLike.coe_zero, Pi.zero_apply] using h0
          change g0 x + (((g1 x - g2 x) - g3 x) - g4 x) = 0
          dsimp only [g0, g1, g2, g3, g4]
          linarith [congrArg (· * Wkp.value 2 v₂ x) hpt]
        rw [hzero, integral_zero]
      linarith [hcomb_L, hT2, hT3, hT4, htot]
    linarith
  obtain ⟨_, _, hreass⟩ := exists_wkp_reassemble_bound (Ω := unitBallOpens d)
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (s + 1)
  obtain ⟨r_ext, hr_val, _⟩ := hreass u0 g hweak
  exact ⟨r_ext, hr_val⟩

private lemma reassemble_deriv_value_eq {d s : ℕ}
    (v : RealBallWkp d (s + 2))
    (z : Fin (d + 1) → Fin (d + 1) → RealBallWkp d (s + 2))
    (hz : ∀ i j, Wkp.value (s + 2) (z i j) = Wkp.value (s + 1) (realBallRotL d (s + 1) i j v))
    (u : Fin (d + 1) → RealBallWkp d (s + 2))
    (hu : ∀ a, Wkp.value (s + 2) (u a) = Wkp.value (s + 1)
      (realBallSMulL d (s + 1) (contDiff_innerCutoff d) (realBallPDerivL d (s + 1) a v)))
    (r_ext : RealBallWkp d (s + 2))
    (hr_ext : Wkp.value (s + 2) r_ext = Wkp.value (s + 1)
      (realBallSMulL d (s + 1) (contDiff_collarCutoff d) (realBallRadL d (s + 1) v)))
    (a : Fin (d + 1)) :
    let ψ := outerInvNormSq d
    have hψ : ContDiff ℝ ∞ ψ := contDiff_outerInvNormSq d
    Wkp.value (s + 2) (u a +
      realBallSMulL d (s + 2) (hψ.mul (contDiff_coordReal d a)) r_ext +
      ∑ j : Fin (d + 1), realBallSMulL d (s + 2) (hψ.mul (contDiff_coordReal d j)) (z j a)) =
      Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) := by
  intro ψ hψ
  apply Lp.ext
  let μ := (volume : Measure (BallE d)).restrict (unitBallOpens d)
  let r_term := realBallSMulL d (s + 2) (hψ.mul (contDiff_coordReal d a)) r_ext
  let z_term : Fin (d + 1) → RealBallWkp d (s + 2) := fun j ↦
    realBallSMulL d (s + 2) (hψ.mul (contDiff_coordReal d j)) (z j a)
  have hae_add1 : (Wkp.value (s + 2) (u a + r_term + ∑ j : Fin (d + 1), z_term j) : BallE d → ℝ)
      =ᵐ[μ] fun x ↦ Wkp.value (s + 2) (u a + r_term) x +
        Wkp.value (s + 2) (∑ j : Fin (d + 1), z_term j) x :=
    Wkp.value_add (s + 2) (u a + r_term) (∑ j : Fin (d + 1), z_term j) ▸
      Lp.coeFn_add (Wkp.value (s + 2) (u a + r_term))
        (Wkp.value (s + 2) (∑ j : Fin (d + 1), z_term j))
  have hae_add2 : (Wkp.value (s + 2) (u a + r_term) : BallE d → ℝ) =ᵐ[μ]
      fun x ↦ Wkp.value (s + 2) (u a) x + Wkp.value (s + 2) r_term x :=
    Wkp.value_add (s + 2) (u a) r_term ▸
      Lp.coeFn_add (Wkp.value (s + 2) (u a)) (Wkp.value (s + 2) r_term)
  have hae_sum : (Wkp.value (s + 2) (∑ j : Fin (d + 1), z_term j) : BallE d → ℝ) =ᵐ[μ]
      fun x ↦ ∑ j : Fin (d + 1), (ψ x * x j) *
        (x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x -
          x a * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x) := by
    have h1 : Wkp.value (s + 2) (∑ j : Fin (d + 1), z_term j) =
        ∑ j : Fin (d + 1), Wkp.value (s + 2) (z_term j) := by
      simp only [← Wkp.valueL_apply, map_sum]
    rw [h1]
    have hterm : ∀ j : Fin (d + 1), (Wkp.value (s + 2) (z_term j) : BallE d → ℝ) =ᵐ[μ]
        fun x ↦ (ψ x * x j) *
          (x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x -
            x a * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x) := fun j ↦ by
      have hrot_ae : (Wkp.value (s + 2) (z j a) : BallE d → ℝ) =ᵐ[μ]
          fun x ↦ x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x -
            x a * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x := by
        rw [hz j a]
        let A := realBallSMulL d (s + 1) (contDiff_coordReal d j) (realBallPDerivL d (s + 1) a v)
        let B := realBallSMulL d (s + 1) (contDiff_coordReal d a) (realBallPDerivL d (s + 1) j v)
        have hsub : Wkp.value (s + 1) (realBallRotL d (s + 1) j a v) =
            Wkp.value (s + 1) A - Wkp.value (s + 1) B := by
          rw [realBallRotL_apply, ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
        rw [hsub]
        filter_upwards [Lp.coeFn_sub (Wkp.value (s + 1) A) (Wkp.value (s + 1) B),
          value_realBallSMulL_ae (contDiff_coordReal d j) (realBallPDerivL d (s + 1) a v),
          value_realBallSMulL_ae (contDiff_coordReal d a) (realBallPDerivL d (s + 1) j v)]
          with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      filter_upwards [value_realBallSMulL_ae (hψ.mul (contDiff_coordReal d j)) (z j a), hrot_ae]
        with x h1 h2
      rw [h1, h2]
    filter_upwards [lp_coeFn_finset_sum Finset.univ (fun j ↦ Wkp.value (s + 2) (z_term j)),
      ae_all_iff.mpr hterm] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hae_rad : (Wkp.value (s + 2) r_term : BallE d → ℝ) =ᵐ[μ]
      fun x ↦ (ψ x * x a) * ∑ j : Fin (d + 1),
        x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x := by
    have hrad_sum : (Wkp.value (s + 1) (realBallRadL d (s + 1) v) : BallE d → ℝ) =ᵐ[μ]
        fun x ↦ ∑ j : Fin (d + 1), x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x := by
      have h1 : Wkp.value (s + 1) (realBallRadL d (s + 1) v) =
          ∑ j : Fin (d + 1), Wkp.value (s + 1) (realBallSMulL d (s + 1) (contDiff_coordReal d j)
            (realBallPDerivL d (s + 1) j v)) := by
        rw [realBallRadL_apply, ← Wkp.valueL_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Wkp.valueL_apply (s + 1) _
      rw [h1]
      filter_upwards [lp_coeFn_finset_sum Finset.univ
          (fun j : Fin (d + 1) ↦ Wkp.value (s + 1) (realBallSMulL d (s + 1) (contDiff_coordReal d j)
            (realBallPDerivL d (s + 1) j v))),
        ae_all_iff.mpr fun j ↦ value_realBallSMulL_ae (contDiff_coordReal d j)
          (realBallPDerivL d (s + 1) j v)] with x h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
    filter_upwards [value_realBallSMulL_ae (hψ.mul (contDiff_coordReal d a)) r_ext,
      hr_ext ▸ value_realBallSMulL_ae (contDiff_collarCutoff d) (realBallRadL d (s + 1) v),
      hrad_sum] with x h1 h2 h3
    rw [h1, h2, h3]
    have hc : ψ x * collarCutoff d x = ψ x := outerInvNormSq_mul_collarCutoff d x
    calc (ψ x * x a) * (collarCutoff d x *
            ∑ j : Fin (d + 1), x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x)
        = (ψ x * collarCutoff d x * x a) *
            ∑ j : Fin (d + 1), x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x := by
          ring
      _ = (ψ x * x a) *
            ∑ j : Fin (d + 1), x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x := by
          rw [hc]
  filter_upwards [hae_add1, hae_add2,
    hu a ▸ value_realBallSMulL_ae (contDiff_innerCutoff d) (realBallPDerivL d (s + 1) a v),
    hae_rad, hae_sum] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  have hsum_alg :
      ∑ j : Fin (d + 1), (ψ x * x j) *
        (x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x -
          x a * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x) =
      outerCutoff d x * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x -
      (ψ x * x a) * ∑ j : Fin (d + 1),
        x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x := by
    have hterm : ∀ j : Fin (d + 1),
        (ψ x * x j) * (x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x -
          x a * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x) =
        (x j) ^ 2 * (ψ x * Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) x) -
        (ψ x * x a) * (x j * Wkp.value (s + 1) (realBallPDerivL d (s + 1) j v) x) :=
      fun j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hnorm : ∑ j : Fin (d + 1), (x j) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← mul_assoc, mul_comm (‖x‖ ^ 2) (ψ x), outerInvNormSq_mul_normSq]
  rw [hsum_alg, outerCutoff_apply]; ring

private lemma exists_real_dirichlet_zero_step {d s : ℕ} (hd : 1 ≤ d)
    (ih : ∀ H : RealBallWkp d s, ∃ z : RealBallWkp d (s + 2),
      realBallLaplacianL d s z = H ∧
      Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) z) ∈
        w1p0Submodule volume (unitBallOpens d) 2)
    (F : RealBallWkp d (s + 1)) :
    ∃ v_new : RealBallWkp d (s + 3),
      realBallLaplacianL d (s + 1) v_new = F ∧
      Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 3) v_new) ∈
        w1p0Submodule volume (unitBallOpens d) 2 := by
  obtain ⟨v, hvΔ, hv0⟩ := ih (realWkpCastLEL d (Nat.le_succ s) F)
  choose z hz using fun i j ↦ exists_rot_lift hd ih F v hvΔ hv0 i j
  choose u hu using fun a ↦ exists_interior_deriv_lift ih F v hvΔ a
  obtain ⟨r_ext, hr_ext⟩ := exists_radial_collar_lift F v hvΔ z hz
  let ψ := outerInvNormSq d
  have hψ : ContDiff ℝ ∞ ψ := contDiff_outerInvNormSq d
  let d_vec : Fin (d + 1) → RealBallWkp d (s + 2) := fun a ↦
    u a +
    realBallSMulL d (s + 2) (hψ.mul (contDiff_coordReal d a)) r_ext +
    ∑ j : Fin (d + 1), realBallSMulL d (s + 2) (hψ.mul (contDiff_coordReal d j)) (z j a)
  have hd_val : ∀ a : Fin (d + 1),
      Wkp.value (s + 2) (d_vec a) = Wkp.value (s + 1) (realBallPDerivL d (s + 1) a v) :=
    fun a ↦ reassemble_deriv_value_eq v z hz u hu r_ext hr_ext a
  obtain ⟨_, _, hreass⟩ := exists_wkp_reassemble_bound (Ω := unitBallOpens d)
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (s + 2)
  have hwd : ∀ a : Fin (d + 1),
      HasWeakLineDerivOn volume (unitBallOpens d) (Wkp.value (s + 2) v : BallE d → ℝ)
        (Wkp.value (s + 2) (d_vec a) : BallE d → ℝ)
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ a) := fun a ↦ by
    rw [basisFun_eq_ballEVec, hd_val a, realBallPDerivL_def]
    exact Wkp.hasWeakLineDerivOn_lineDerivL (ballEVec d a) (s + 1) v
  obtain ⟨v_new, hv_new_val, _⟩ := hreass (Wkp.value (s + 2) v) d_vec hwd
  have hv_cast : realWkpCastLEL d (Nat.le_succ (s + 2)) v_new = v := by
    apply Wkp.ext (s + 2); rw [value_realWkpCastLEL, hv_new_val]
  refine ⟨v_new, ?_, ?_⟩
  · apply Wkp.ext (s + 1)
    have h1 := realWkpCastLEL_realBallLaplacianL (Nat.le_succ s) v_new
    rw [hv_cast, hvΔ] at h1
    have h2 := congrArg (Wkp.value s) h1
    rwa [value_realWkpCastLEL, value_realWkpCastLEL] at h2
  · have hcast2 : realWkpCastLEL d (by omega : 2 ≤ s + 3) v_new =
        realWkpCastLEL d (by omega : 2 ≤ s + 2) v := by
      apply Wkp.ext 2; rw [value_realWkpCastLEL, value_realWkpCastLEL, hv_new_val]
    rw [hcast2]; exact hv0

private lemma exists_real_dirichlet_zero_higher (d : ℕ) (hd : 1 ≤ d) :
    ∀ (s : ℕ) (F : RealBallWkp d s),
      ∃ v : RealBallWkp d (s + 2),
        realBallLaplacianL d s v = F ∧
        Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) v) ∈
          w1p0Submodule volume (unitBallOpens d) 2
  | 0, F => by
    obtain ⟨v, hvΔ, hv0⟩ := exists_real_dirichlet_zero_base d F
    refine ⟨v, hvΔ, ?_⟩
    have hcast : realWkpCastLEL d (le_refl 2) v = v := by
      apply Wkp.ext 2; rw [value_realWkpCastLEL]
    rwa [hcast]
  | s + 1, F =>
    exists_real_dirichlet_zero_step hd (exists_real_dirichlet_zero_higher d hd s) F

end InductiveStep

/-! ### Section 2: Complex Homogeneous Solver and Lions--Magenes Shift Theorem -/

section MainTheorems

private lemma firstOrder_eq_firstOrder_castLE {d s : ℕ} (w : RealBallWkp d (s + 2)) :
    Wkp.firstOrder (s + 1) w =
      Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) w) := by
  apply W1p.ext_value
  rw [Wkp.value_firstOrder, Wkp.value_firstOrder, value_realWkpCastLEL]

/-- Higher-order complex homogeneous Dirichlet--Poisson existence on `B_d`: for every `d ≥ 1`,
`s : ℕ`, and `F ∈ W^{s,2}(B_d; ℂ)`, there exists `v ∈ W^{s+2,2}(B_d; ℂ)` with `Δv = F` and
vanishing boundary trace. -/
theorem exists_ball_dirichlet_zero_higher (d s : ℕ) (hd : 1 ≤ d) (F : ComplexBallWkp d s) :
    ∃ v : ComplexBallWkp d (s + 2),
      complexBallLaplacianL d s v = F ∧
      complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) v) = 0 := by
  obtain ⟨vr, hvrΔ, hvr0⟩ := exists_real_dirichlet_zero_higher d hd s F.re
  obtain ⟨vi, hviΔ, hvi0⟩ := exists_real_dirichlet_zero_higher d hd s F.im
  let v : ComplexBallWkp d (s + 2) := ComplexBallWkp.ofPair vr vi
  refine ⟨v, ?_, ?_⟩
  · apply ComplexBallWkp.ext_re_im
    · rw [complexBallLaplacianL_re]; exact hvrΔ
    · rw [complexBallLaplacianL_im]; exact hviΔ
  · let u := complexBallFirstOrderL d (s + 1) v
    have hre : u.re = Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) vr) :=
      (complexBallFirstOrderL_re v).trans (firstOrder_eq_firstOrder_castLE vr)
    have him : u.im = Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) vi) :=
      (complexBallFirstOrderL_im v).trans (firstOrder_eq_firstOrder_castLE vi)
    let w : ComplexBallW120 d :=
      ComplexBallW120.ofPair ⟨u.re, hre.symm ▸ hvr0⟩ ⟨u.im, him.symm ▸ hvi0⟩
    have hmem : u ∈ LinearMap.range (complexBallW120InclL d).toLinearMap :=
      ⟨w, ComplexBallW12.ext_re_im (complexBallW120InclL_re w) (complexBallW120InclL_im w)⟩
    rwa [← ker_complexBallTraceL2 d hd, LinearMap.mem_ker] at hmem

private lemma complex_dirichlet_zero_unique {d s : ℕ} (hd : 1 ≤ d)
    (v : ComplexBallWkp d (s + 2)) (hΔ : complexBallLaplacianL d s v = 0)
    (htr : complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) v) = 0) :
    v = 0 := by
  have hmem : complexBallFirstOrderL d (s + 1) v ∈
      LinearMap.range (complexBallW120InclL d).toLinearMap := by
    rwa [← ker_complexBallTraceL2 d hd, LinearMap.mem_ker]
  obtain ⟨w0, hw0⟩ := hmem
  have hre0 : Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) v.re) ∈
      w1p0Submodule volume (unitBallOpens d) 2 := by
    have h := congrArg (fun z : ComplexBallW12 d ↦ z.re) hw0
    change (complexBallW120InclL d w0).re = _ at h
    rw [complexBallW120InclL_re, complexBallFirstOrderL_re] at h
    rw [← firstOrder_eq_firstOrder_castLE v.re, ← h]; exact w0.re.2
  have him0 : Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) v.im) ∈
      w1p0Submodule volume (unitBallOpens d) 2 := by
    have h := congrArg (fun z : ComplexBallW12 d ↦ z.im) hw0
    change (complexBallW120InclL d w0).im = _ at h
    rw [complexBallW120InclL_im, complexBallFirstOrderL_im] at h
    rw [← firstOrder_eq_firstOrder_castLE v.im, ← h]; exact w0.im.2
  have hΔre : realBallLaplacianL d s v.re = 0 := by
    have h := congrArg (fun z : ComplexBallWkp d s ↦ z.re) hΔ
    rwa [complexBallLaplacianL_re] at h
  have hΔim : realBallLaplacianL d s v.im = 0 := by
    have h := congrArg (fun z : ComplexBallWkp d s ↦ z.im) hΔ
    rwa [complexBallLaplacianL_im] at h
  apply ComplexBallWkp.ext_re_im
  · exact real_dirichlet_zero_unique v.re hΔre hre0
  · exact real_dirichlet_zero_unique v.im hΔim him0

/-- Quantitative higher-order homogeneous Dirichlet--Poisson solver on `B_d` obtained via Banach's
bounded inverse theorem. -/
theorem ball_dirichlet_zero_higher_solve (d s : ℕ) (hd : 1 ≤ d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ F : ComplexBallWkp d s,
        ∃! v : ComplexBallWkp d (s + 2),
          complexBallLaplacianL d s v = F ∧
          complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) v) = 0 ∧
          ‖v‖ ≤ C₀ * ‖F‖ := by
  let T : ComplexBallWkp d (s + 2) →L[ℝ] SphereHs d 0 :=
    ((complexBallTraceL2 d hd).comp (complexBallFirstOrderL d (s + 1))).restrictScalars ℝ
  let K : Submodule ℝ (ComplexBallWkp d (s + 2)) := LinearMap.ker T.toLinearMap
  have hK_closed : IsClosed (K : Set (ComplexBallWkp d (s + 2))) :=
    isClosed_eq T.continuous continuous_const
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let L : K →L[ℝ] ComplexBallWkp d s :=
    ((complexBallLaplacianL d s).restrictScalars ℝ).comp K.subtypeL
  have hL_ker : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact Subtype.ext (complex_dirichlet_zero_unique hd v.1 hv v.2)
  have hL_range : LinearMap.range L.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro F
    obtain ⟨v, hvΔ, hv0⟩ := exists_ball_dirichlet_zero_higher d s hd F
    exact ⟨⟨v, hv0⟩, hvΔ⟩
  let e : K ≃L[ℝ] ComplexBallWkp d s := ContinuousLinearEquiv.ofBijective L hL_ker hL_range
  let C₀ : ℝ := ‖(e.symm : ComplexBallWkp d s →L[ℝ] K)‖ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun F ↦ ?_⟩
  let v : ComplexBallWkp d (s + 2) := (e.symm F).1
  have hv_tr : complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) v) = 0 := (e.symm F).2
  have hv_Δ : complexBallLaplacianL d s v = F := e.apply_symm_apply F
  have hv_norm : ‖v‖ ≤ C₀ * ‖F‖ := by
    have h1 : ‖e.symm F‖ ≤ ‖(e.symm : ComplexBallWkp d s →L[ℝ] K)‖ * ‖F‖ :=
      (e.symm : ComplexBallWkp d s →L[ℝ] K).le_opNorm F
    have h2 : ‖(e.symm : ComplexBallWkp d s →L[ℝ] K)‖ ≤ C₀ := by simp [C₀]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg F))
  refine ⟨v, ⟨hv_Δ, hv_tr, hv_norm⟩, fun w ⟨hwΔ, hwtr, _⟩ ↦ ?_⟩
  have hdiff : w - v = 0 := complex_dirichlet_zero_unique hd (w - v)
    (by rw [map_sub, hwΔ, hv_Δ, sub_self])
    (by rw [map_sub, map_sub, hwtr, hv_tr, sub_self])
  exact sub_eq_zero.mp hdiff

private lemma sphereHs_inclCLM_injective {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (SphereHs.inclCLM d hs) := by
  intro x y hxy
  apply SphereHs.ext
  funext idx
  have h := congrArg (fun z : SphereHs d 0 ↦ z.coeff idx) hxy
  simpa [SphereHs.coeff_inclCLM_apply] using h

/-- **Lions--Magenes Higher-Order Unit-Ball Dirichlet Shift Theorem** (proved under standard Lean
axioms): for `d ≥ 1`, `s : ℕ`, and any compatible higher-order trace operator `tr` on
`ComplexBallWkp d (s + 2)`, there exists `K₀ > 0` such that every `F ∈ W^{s,2}(B_d; ℂ)` and
`ξ ∈ H^{s+3/2}(S^d; ℂ)` admits a unique solution `w ∈ W^{s+2,2}(B_d; ℂ)` of `Δw = F`, `tr w = ξ`
satisfying `‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖)`. -/
theorem lions_magenes_ball_dirichlet_shift_thm (d s : ℕ) (hd : 1 ≤ d)
    (tr : ComplexBallWkp d (s + 2) →L[ℂ] SphereHs d ((s + 1 : ℕ) + 1 / 2))
    (htr : ∀ u : ComplexBallWkp d (s + 2),
      SphereHs.inclCLM d
          (add_nonneg (Nat.cast_nonneg (s + 1)) one_half_pos.le) (tr u) =
        complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) u))
    (_hlift : ∃ lift : SphereHs d ((s + 1 : ℕ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 2),
      ∀ ξ, tr (lift ξ) = ξ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (F : ComplexBallWkp d s) (ξ : SphereHs d ((s + 1 : ℕ) + 1 / 2)),
        ∃! w : ComplexBallWkp d (s + 2),
          complexBallLaplacianL d s w = F ∧
          tr w = ξ ∧
          ‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖) := by
  have hs : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) + 1 / 2 :=
    add_nonneg (Nat.cast_nonneg (s + 1)) one_half_pos.le
  have htr_eq : ∀ u : ComplexBallWkp d (s + 2), tr u = ballTraceHigherL d (s + 1) hd u := by
    intro u
    refine sphereHs_inclCLM_injective hs ?_
    rw [htr u, inclCLM_ballTraceHigherL d (s + 1) hd u]
  obtain ⟨C₀, hC₀_pos, hsolve⟩ := ball_dirichlet_zero_higher_solve d s hd
  let C_lift : ℝ := ‖(ballHarmonicLiftHigherL d (s + 1) hd).restrictScalars ℝ‖ + 1
  have hC_lift_pos : 0 < C_lift := by positivity
  let K₀ : ℝ := max C₀ C_lift
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨K₀, hK₀_pos, fun F ξ ↦ ?_⟩
  obtain ⟨v, ⟨hvΔ, hvtr, hvnorm⟩, _⟩ := hsolve F
  let u₀ : ComplexBallWkp d (s + 2) := ballHarmonicLiftHigherL d (s + 1) hd ξ
  have hu₀Δ : complexBallLaplacianL d s u₀ = 0 :=
    complexBallLaplacianL_ballHarmonicLiftHigherL d s hd ξ
  have hu₀tr : tr u₀ = ξ := by
    rw [htr_eq u₀]
    exact ballTraceHigherL_ballHarmonicLiftHigherL d (s + 1) hd ξ
  have hvtr_hi : tr v = 0 := by
    refine sphereHs_inclCLM_injective hs ?_
    rw [htr v, hvtr, map_zero]
  have hu₀norm : ‖u₀‖ ≤ C_lift * ‖ξ‖ := by
    have h1 := ((ballHarmonicLiftHigherL d (s + 1) hd).restrictScalars ℝ).le_opNorm ξ
    have h2 : ‖(ballHarmonicLiftHigherL d (s + 1) hd).restrictScalars ℝ‖ ≤ C_lift := by
      simp [C_lift]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg ξ))
  let w : ComplexBallWkp d (s + 2) := v + u₀
  have hwΔ : complexBallLaplacianL d s w = F := by
    rw [map_add, hvΔ, hu₀Δ, add_zero]
  have hwtr : tr w = ξ := by
    rw [map_add, hvtr_hi, hu₀tr, zero_add]
  have hwnorm : ‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖) := by
    calc ‖w‖ ≤ ‖v‖ + ‖u₀‖ := norm_add_le v u₀
      _ ≤ C₀ * ‖F‖ + C_lift * ‖ξ‖ := add_le_add hvnorm hu₀norm
      _ ≤ K₀ * ‖F‖ + K₀ * ‖ξ‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg F))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg ξ))
      _ = K₀ * (‖F‖ + ‖ξ‖) := by ring
  refine ⟨w, ⟨hwΔ, hwtr, hwnorm⟩, fun w' ⟨hw'Δ, hw'tr, _⟩ ↦ ?_⟩
  have hdiff : w' - w = 0 := complex_dirichlet_zero_unique hd (w' - w)
    (by rw [map_sub, hw'Δ, hwΔ, sub_self])
    (by rw [← htr (w' - w), map_sub, hw'tr, hwtr, sub_self, map_zero])
  exact sub_eq_zero.mp hdiff

end MainTheorems

end PaperLib.SphereSobolev

end

end
