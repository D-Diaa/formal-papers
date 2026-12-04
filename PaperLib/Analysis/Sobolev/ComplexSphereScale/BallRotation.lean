/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereRotation

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.Analysis.Sobolev.Wkp.StarConvex

/-!
# Ball Sobolev Rotation Operators, Commutators, and Boundary Trace Commutation

On the unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$, this module lifts the
$\mathfrak{so}(d+1)$ rotation generators $L_{ij} = x_i \partial_j - x_j \partial_i$ to continuous
$\mathbb{C}$-linear operators on `ComplexBallWkp d k` and establishes the differential-operator
algebra needed for higher-order trace regularity and Dirichlet elliptic shift:

1. **Differential operator algebra on `ComplexBallWkp`**:
   * `complexBallCastLEL_complexBallPartialDerivL`, `complexBallCastLEL_complexBallSmoothSMulL`,
     `complexBallCastLEL_complexBallLaplacianL`: compatibility with Sobolev inclusions.
   * `complexBallPartialDerivL_comm`: symmetry of weak mixed partials
     $\partial_a \partial_b u = \partial_b \partial_a u$.
   * `complexBallPartialDerivL_complexBallSmoothSMulL`: product rule
     $\partial_a (\psi u) = (\partial_a \psi) u + \psi (\partial_a u)$ for smooth $\psi$.
2. **Ball rotation operators (`PaperLib.SphereSobolev.complexBallRotL`)**:
   * `complexBallCastLEL_complexBallRotL`: compatibility with `complexBallCastLEL`.
   * `complexBallLaplacianL_complexBallRotL`: commutation $\Delta (L_{ij} u) = L_{ij} (\Delta u)$.
   * `complexBallTraceL2_complexBallRotL`: boundary trace commutation
     $\gamma(L_{ij} u) = L_{ij}^{\mathrm{sph}}(\gamma u)$ on $W^{2,2}(B_d; \mathbb{C})$.

* `\label{prop:css-ball-rot-trace}`: `PaperLib.SphereSobolev.complexBallRotL`,
  `PaperLib.SphereSobolev.complexBallCastLEL_complexBallRotL`,
  `PaperLib.SphereSobolev.complexBallLaplacianL_complexBallRotL`,
  `PaperLib.SphereSobolev.complexBallTraceL2_complexBallRotL`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* M. E. Taylor, *Partial Differential Equations II*, Springer, 2011.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Auxiliary Density and Value-Equality Helpers -/

section Helpers

private lemma coeFn_complexLpEquivComplexification_symm_local {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (z : WithLp 2 (Complexification (Lp ℝ 2 μ))) :
    ((complexLpEquivComplexification μ).symm z : α → ℂ) =ᵐ[μ]
      fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) := by
  change ((Complex.ofRealCLM.compLp z.ofLp.re +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im : Lp ℂ 2 μ) :
        _ → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
    Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp z.ofLp.im] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp [Complex.real_smul, mul_comm Complex.I]

private lemma complexBallValueL_castLEL {d a b : ℕ} (hab : a ≤ b) (v : ComplexBallWkp d b) :
    complexBallValueL d a (complexBallCastLEL d hab v) = complexBallValueL d b v := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · change (complexBallValueL d a (complexBallCastLEL d hab v)).ofLp.re =
      (complexBallValueL d b v).ofLp.re
    rw [complexBallValueL_re, complexBallValueL_re, complexBallCastLEL_re, value_realWkpCastLEL]
  · change (complexBallValueL d a (complexBallCastLEL d hab v)).ofLp.im =
      (complexBallValueL d b v).ofLp.im
    rw [complexBallValueL_im, complexBallValueL_im, complexBallCastLEL_im, value_realWkpCastLEL]

/-- Real-valued test function lifted to `ComplexBallWkp d k` (with zero imaginary part). -/
def realTestToComplexWkp (d k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) : ComplexBallWkp d k :=
  ComplexBallWkp.ofPair
    (Wkp.restrictL (le_top : unitBallOpens d ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ)) 0

theorem realTestToComplexWkp_re_value_ae (d k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (Wkp.value k (realTestToComplexWkp d k φ).re : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
  change (Wkp.value k (Wkp.restrictL (le_top : unitBallOpens d ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ)) : _ → ℝ) =ᵐ[_] _
  have htop := Wkp.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) k φ
  exact (Wkp.value_restrictL_ae (le_top : unitBallOpens d ≤ ⊤) k _).trans
    (ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) htop)

theorem realTestToComplexWkp_im (d k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (realTestToComplexWkp d k φ).im = 0 := by
  rw [realTestToComplexWkp]; exact ComplexBallWkp.im_ofPair _ _

theorem realTestToComplexWkp_value_ae (d k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    ((ballL2ComplexEquivLp d).symm (complexBallValueL d k (realTestToComplexWkp d k φ)) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ ((φ x : ℝ) : ℂ) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
  have h1 := coeFn_complexLpEquivComplexification_symm_local μ
    (complexBallValueL d k (realTestToComplexWkp d k φ))
  filter_upwards [h1, realTestToComplexWkp_re_value_ae d k φ,
    Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2 hx0
  change ((complexLpEquivComplexification μ).symm
    (complexBallValueL d k (realTestToComplexWkp d k φ))) x = _
  rw [hx1, complexBallValueL_re, complexBallValueL_im, realTestToComplexWkp_im,
    show Wkp.value k (0 : Wkp volume (unitBallOpens d) 2 k) = 0 from by
      rw [← Wkp.valueL_apply]; exact map_zero _,
    hx2, hx0]
  simp

theorem realTestToComplexWkp_partialDeriv_re_ae (d k : ℕ) (r : Fin (d + 1))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (Wkp.value k (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ)).re :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
        (EuclideanSpace.single r (1 : ℝ)) := by
  rw [complexBallPartialDerivL_re]
  have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
    (p := 2) (EuclideanSpace.single r (1 : ℝ)) k (realTestToComplexWkp d (k + 1) φ).re
  have h2 : HasWeakLineDerivOn (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (unitBallOpens d) (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
        (EuclideanSpace.single r (1 : ℝ)))
      (EuclideanSpace.single r (1 : ℝ)) :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      (φ.continuous.locallyIntegrable.locallyIntegrableOn _)
      (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ ((φ.contDiff.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _)
  exact (h1.congr_ae (realTestToComplexWkp_re_value_ae d (k + 1) φ)).ae_eq h2

private lemma realTestToComplexWkp_partialDeriv_im (d k : ℕ) (r : Fin (d + 1))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ)).im = 0 := by
  rw [complexBallPartialDerivL_im, realTestToComplexWkp_im, map_zero]

private lemma realTestToComplexWkp_partialDeriv_value_ae (d k : ℕ) (r : Fin (d + 1))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    ((ballL2ComplexEquivLp d).symm
      (complexBallValueL d k (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ))) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
        (EuclideanSpace.single r (1 : ℝ)) : ℝ) : ℂ) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
  have h1 := coeFn_complexLpEquivComplexification_symm_local μ
    (complexBallValueL d k (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ)))
  filter_upwards [h1, realTestToComplexWkp_partialDeriv_re_ae d k r φ,
    Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2 hx0
  change ((complexLpEquivComplexification μ).symm
    (complexBallValueL d k (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ))))
    x = _
  rw [hx1, complexBallValueL_re, complexBallValueL_im, realTestToComplexWkp_partialDeriv_im,
    show Wkp.value k (0 : Wkp volume (unitBallOpens d) 2 k) = 0 from by
      rw [← Wkp.valueL_apply]; exact map_zero _,
    hx2, hx0]
  simp

/-- Density equality principle for `ℂ`-linear CLMs out of `ComplexBallWkp d k`: if two CLMs agree
on all real-valued smooth test functions `realTestToComplexWkp d k φ`, then they are equal. -/
theorem clm_eq_of_eq_on_realTest {d k : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommGroup E] [Module ℂ E] (L₁ L₂ : ComplexBallWkp d k →L[ℂ] E)
    (h : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ),
      L₁ (realTestToComplexWkp d k φ) = L₂ (realTestToComplexWkp d k φ)) :
    L₁ = L₂ := by
  have hreal : ∀ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k,
      L₁ (ComplexBallWkp.ofPair w 0) = L₂ (ComplexBallWkp.ofPair w 0) := by
    let incl : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k →L[ℝ]
        ComplexBallWkp d k :=
      LinearMap.mkContinuous
        { toFun := fun w ↦ ComplexBallWkp.ofPair w 0
          map_add' := fun w₁ w₂ ↦ ComplexBallWkp.ext_re_im rfl (by simp)
          map_smul' := fun c w ↦ ComplexBallWkp.ext_re_im (by simp) (by simp) }
        1 fun w ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ComplexBallWkp.norm_sq_eq]
          simp
    have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_convex
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (Omega := unitBallOpens d)
      (p := 2) (by simp) k (convex_ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    intro w
    exact congrFun (hdense.equalizer (L₁.continuous.comp incl.continuous)
      (L₂.continuous.comp incl.continuous) (funext fun φ ↦ h φ)) w
  ext u
  have hdecomp : u = ComplexBallWkp.ofPair u.re 0 + Complex.I • ComplexBallWkp.ofPair u.im 0 := by
    apply ComplexBallWkp.ext_re_im <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, hreal u.re, hreal u.im]

end Helpers

/-! ### Section 2: Differential Operator Algebra on `ComplexBallWkp` -/

section DiffAlgebra

theorem complexBallCastLEL_complexBallPartialDerivL (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (r : Fin (d + 1)) (u : ComplexBallWkp d (m + 1)) :
    complexBallCastLEL d hkm (complexBallPartialDerivL d m r u) =
      complexBallPartialDerivL d k r (complexBallCastLEL d (Nat.succ_le_succ hkm) u) := by
  apply complexBallValueL_injective d k
  rw [complexBallValueL_castLEL hkm]
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · change (complexBallValueL d m (complexBallPartialDerivL d m r u)).ofLp.re =
      (complexBallValueL d k
        (complexBallPartialDerivL d k r (complexBallCastLEL d (Nat.succ_le_succ hkm) u))).ofLp.re
    rw [complexBallValueL_re, complexBallValueL_re, complexBallPartialDerivL_re,
      complexBallPartialDerivL_re, complexBallCastLEL_re]
    have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
      (p := 2) (EuclideanSpace.single r (1 : ℝ)) k (realWkpCastLEL d (Nat.succ_le_succ hkm) u.re)
    have h2 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
      (p := 2) (EuclideanSpace.single r (1 : ℝ)) m u.re
    rw [value_realWkpCastLEL] at h1
    exact Lp.ext (h2.ae_eq h1)
  · change (complexBallValueL d m (complexBallPartialDerivL d m r u)).ofLp.im =
      (complexBallValueL d k
        (complexBallPartialDerivL d k r (complexBallCastLEL d (Nat.succ_le_succ hkm) u))).ofLp.im
    rw [complexBallValueL_im, complexBallValueL_im, complexBallPartialDerivL_im,
      complexBallPartialDerivL_im, complexBallCastLEL_im]
    have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
      (p := 2) (EuclideanSpace.single r (1 : ℝ)) k (realWkpCastLEL d (Nat.succ_le_succ hkm) u.im)
    have h2 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
      (p := 2) (EuclideanSpace.single r (1 : ℝ)) m u.im
    rw [value_realWkpCastLEL] at h1
    exact Lp.ext (h2.ae_eq h1)

theorem complexBallCastLEL_complexBallSmoothSMulL (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (u : ComplexBallWkp d m) :
    complexBallCastLEL d hkm (complexBallSmoothSMulL d m hψ u) =
      complexBallSmoothSMulL d k hψ (complexBallCastLEL d hkm u) := by
  apply complexBallValueL_injective d k
  apply (ballL2ComplexEquivLp d).symm.injective
  apply Lp.ext
  rw [complexBallValueL_castLEL hkm]
  filter_upwards [complexBallSmoothSMulL_value_ae d m hψ u,
    complexBallSmoothSMulL_value_ae d k hψ (complexBallCastLEL d hkm u)] with x h1 h2
  rw [h1, h2, complexBallValueL_castLEL hkm]

theorem complexBallCastLEL_complexBallLaplacianL (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (u : ComplexBallWkp d (m + 2)) :
    complexBallCastLEL d hkm (complexBallLaplacianL d m u) =
      complexBallLaplacianL d k (complexBallCastLEL d (Nat.add_le_add_right hkm 2) u) := by
  rw [complexBallLaplacianL_def, complexBallLaplacianL_def, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [complexBallCastLEL_complexBallPartialDerivL d hkm j,
    complexBallCastLEL_complexBallPartialDerivL d (Nat.succ_le_succ hkm) j]

/-- **Symmetry of weak mixed partial derivatives** on `ComplexBallWkp d (k + 2)`. -/
theorem complexBallPartialDerivL_comm (d k : ℕ) (a b : Fin (d + 1))
    (u : ComplexBallWkp d (k + 2)) :
    complexBallPartialDerivL d k a (complexBallPartialDerivL d (k + 1) b u) =
      complexBallPartialDerivL d k b (complexBallPartialDerivL d (k + 1) a u) := by
  let L₁ : ComplexBallWkp d (k + 2) →L[ℂ] ComplexBallWkp d k :=
    (complexBallPartialDerivL d k a).comp (complexBallPartialDerivL d (k + 1) b)
  let L₂ : ComplexBallWkp d (k + 2) →L[ℂ] ComplexBallWkp d k :=
    (complexBallPartialDerivL d k b).comp (complexBallPartialDerivL d (k + 1) a)
  exact congrArg (· u) (clm_eq_of_eq_on_realTest L₁ L₂ fun φ ↦ by
    apply complexBallValueL_injective d k
    apply WithLp.ofLp_injective 2
    apply Complexification.ext
    · change (complexBallValueL d k (L₁ (realTestToComplexWkp d (k + 2) φ))).ofLp.re =
        (complexBallValueL d k (L₂ (realTestToComplexWkp d (k + 2) φ))).ofLp.re
      rw [complexBallValueL_re, complexBallValueL_re]
      apply Lp.ext
      have hsecond : ∀ (p q : Fin (d + 1)),
          (Wkp.value k (complexBallPartialDerivL d k p
            (complexBallPartialDerivL d (k + 1) q (realTestToComplexWkp d (k + 2) φ))).re :
            EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
            =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
            fun x ↦ fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) x
              (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ)) := fun p q ↦ by
        rw [complexBallPartialDerivL_re]
        have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
          (p := 2) (EuclideanSpace.single p (1 : ℝ)) k
          (complexBallPartialDerivL d (k + 1) q (realTestToComplexWkp d (k + 2) φ)).re
        have hderiv : ∀ x, HasFDerivAt
            (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) y
              (EuclideanSpace.single q (1 : ℝ)))
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) x)) x := fun x ↦ by
          have hf' : ContDiff ℝ ∞ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) :=
            φ.contDiff.fderiv_right (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).hasFDerivAt.comp
            x (hf'.differentiable (by simp) x).hasFDerivAt
        have h2 : HasWeakLineDerivOn (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
            (unitBallOpens d)
            (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) y
              (EuclideanSpace.single q (1 : ℝ)))
            (fun x ↦ fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) x
              (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ)))
            (EuclideanSpace.single p (1 : ℝ)) :=
          hasWeakLineDerivOn_of_hasLineDerivAt
            (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
              continuous_const).locallyIntegrable.locallyIntegrableOn _)
            (((((φ.contDiff.fderiv_right (m := ∞) (by simp)).continuous_fderiv
              (by simp)).clm_apply continuous_const).clm_apply
              continuous_const).locallyIntegrable.locallyIntegrableOn _)
            (fun x _ ↦ (hderiv x).hasLineDerivAt (EuclideanSpace.single p (1 : ℝ)))
        exact (h1.congr_ae (realTestToComplexWkp_partialDeriv_re_ae d (k + 1) q φ)).ae_eq h2
      filter_upwards [hsecond a b, hsecond b a] with x hab hba
      change (Wkp.value k (complexBallPartialDerivL d k a
        (complexBallPartialDerivL d (k + 1) b (realTestToComplexWkp d (k + 2) φ))).re) x =
        (Wkp.value k (complexBallPartialDerivL d k b
        (complexBallPartialDerivL d (k + 1) a (realTestToComplexWkp d (k + 2) φ))).re) x
      rw [hab, hba]
      have hf' : ContDiff ℝ ∞ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) :=
        φ.contDiff.fderiv_right (by simp)
      exact second_derivative_symmetric
        (fun y ↦ (φ.contDiff.differentiable (by simp) y).hasFDerivAt)
        (hf'.differentiable (by simp) x).hasFDerivAt
        (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
    · change (complexBallValueL d k (L₁ (realTestToComplexWkp d (k + 2) φ))).ofLp.im =
        (complexBallValueL d k (L₂ (realTestToComplexWkp d (k + 2) φ))).ofLp.im
      rw [complexBallValueL_im, complexBallValueL_im]
      change Wkp.value k (complexBallPartialDerivL d k a
        (complexBallPartialDerivL d (k + 1) b (realTestToComplexWkp d (k + 2) φ))).im =
        Wkp.value k (complexBallPartialDerivL d k b
        (complexBallPartialDerivL d (k + 1) a (realTestToComplexWkp d (k + 2) φ))).im
      rw [complexBallPartialDerivL_im, complexBallPartialDerivL_im,
        complexBallPartialDerivL_im, complexBallPartialDerivL_im,
        realTestToComplexWkp_im, map_zero, map_zero, map_zero, map_zero])

/-- **Product rule for weak partial derivatives** against smooth functions on `ComplexBallWkp`:
`∂_r (ψ • u) = (∂_r ψ) • u + ψ • (∂_r u)`. -/
theorem complexBallPartialDerivL_complexBallSmoothSMulL (d k : ℕ) (r : Fin (d + 1))
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (u : ComplexBallWkp d (k + 1)) :
    complexBallPartialDerivL d k r (complexBallSmoothSMulL d (k + 1) hψ u) =
      complexBallSmoothSMulL d k
        ((hψ.fderiv_right (by simp)).clm_apply
          (contDiff_const (c := EuclideanSpace.single r (1 : ℝ))))
        (complexBallCastLEL d (Nat.le_succ k) u) +
      complexBallSmoothSMulL d k hψ (complexBallPartialDerivL d k r u) := by
  let dψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single r (1 : ℝ))
  have hdψ : ContDiff ℝ ∞ dψ :=
    (hψ.fderiv_right (by simp)).clm_apply (contDiff_const (c := EuclideanSpace.single r (1 : ℝ)))
  let L₁ : ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallWkp d k :=
    (complexBallPartialDerivL d k r).comp (complexBallSmoothSMulL d (k + 1) hψ)
  let L₂ : ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallWkp d k :=
    (complexBallSmoothSMulL d k hdψ).comp (complexBallCastLEL d (Nat.le_succ k)) +
    (complexBallSmoothSMulL d k hψ).comp (complexBallPartialDerivL d k r)
  exact congrArg (· u) (clm_eq_of_eq_on_realTest L₁ L₂ fun φ ↦ by
    apply complexBallValueL_injective d k
    apply (ballL2ComplexEquivLp d).symm.injective
    apply Lp.ext
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
    let w := complexBallSmoothSMulL d (k + 1) hψ (realTestToComplexWkp d (k + 1) φ)
    have hw_ae : ((ballL2ComplexEquivLp d).symm (complexBallValueL d (k + 1) w) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[μ] fun x ↦ ψ x * (φ x : ℂ) := by
      filter_upwards [complexBallSmoothSMulL_value_ae d (k + 1) hψ
          (realTestToComplexWkp d (k + 1) φ),
        realTestToComplexWkp_value_ae d (k + 1) φ] with x h1 h2
      rw [h1, h2]
    have hw_re : (Wkp.value (k + 1) w.re : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[μ]
        fun x ↦ (ψ x).re * φ x := by
      filter_upwards [coeFn_complexLpEquivComplexification_symm_local μ
          (complexBallValueL d (k + 1) w), hw_ae] with x h1 h2
      have hre := congrArg Complex.re (h1.symm.trans h2)
      simpa [complexBallValueL_re, complexBallValueL_im] using hre
    have hw_im : (Wkp.value (k + 1) w.im : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[μ]
        fun x ↦ (ψ x).im * φ x := by
      filter_upwards [coeFn_complexLpEquivComplexification_symm_local μ
          (complexBallValueL d (k + 1) w), hw_ae] with x h1 h2
      have him := congrArg Complex.im (h1.symm.trans h2)
      simpa [complexBallValueL_re, complexBallValueL_im] using him
    have hre_deriv : (Wkp.value k (complexBallPartialDerivL d k r w).re :
        EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[μ]
        fun x ↦ (dψ x).re * φ x + (ψ x).re *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
            (EuclideanSpace.single r (1 : ℝ)) := by
      rw [complexBallPartialDerivL_re]
      have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
        (p := 2) (EuclideanSpace.single r (1 : ℝ)) k w.re
      have hψre : ContDiff ℝ ∞ (fun x ↦ (ψ x).re) := Complex.reCLM.contDiff.comp hψ
      have h2 : HasWeakLineDerivOn (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (unitBallOpens d) (fun x ↦ (ψ x).re * φ x)
          (fun x ↦ (dψ x).re * φ x + (ψ x).re *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
              (EuclideanSpace.single r (1 : ℝ)))
          (EuclideanSpace.single r (1 : ℝ)) := by
        refine hasWeakLineDerivOn_of_hasLineDerivAt
          ((hψre.continuous.mul φ.continuous).locallyIntegrable.locallyIntegrableOn _)
          ((((Complex.reCLM.continuous.comp hdψ.continuous).mul φ.continuous).add
            (hψre.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
              continuous_const))).locallyIntegrable.locallyIntegrableOn _)
          (fun x _ ↦ ?_)
        have hψ_at : HasFDerivAt (fun y ↦ (ψ y).re)
            (Complex.reCLM.comp (fderiv ℝ ψ x)) x :=
          Complex.reCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
        have hφ_at : HasFDerivAt (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x) x :=
          (φ.contDiff.differentiable (by simp) x).hasFDerivAt
        have hmul := (hψ_at.mul hφ_at).hasLineDerivAt (EuclideanSpace.single r (1 : ℝ))
        convert hmul using 1
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
          smul_eq_mul, dψ]
        ring
      exact (h1.congr_ae hw_re).ae_eq h2
    have him_deriv : (Wkp.value k (complexBallPartialDerivL d k r w).im :
        EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[μ]
        fun x ↦ (dψ x).im * φ x + (ψ x).im *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
            (EuclideanSpace.single r (1 : ℝ)) := by
      rw [complexBallPartialDerivL_im]
      have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
        (p := 2) (EuclideanSpace.single r (1 : ℝ)) k w.im
      have hψim : ContDiff ℝ ∞ (fun x ↦ (ψ x).im) := Complex.imCLM.contDiff.comp hψ
      have h2 : HasWeakLineDerivOn (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (unitBallOpens d) (fun x ↦ (ψ x).im * φ x)
          (fun x ↦ (dψ x).im * φ x + (ψ x).im *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
              (EuclideanSpace.single r (1 : ℝ)))
          (EuclideanSpace.single r (1 : ℝ)) := by
        refine hasWeakLineDerivOn_of_hasLineDerivAt
          ((hψim.continuous.mul φ.continuous).locallyIntegrable.locallyIntegrableOn _)
          ((((Complex.imCLM.continuous.comp hdψ.continuous).mul φ.continuous).add
            (hψim.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
              continuous_const))).locallyIntegrable.locallyIntegrableOn _)
          (fun x _ ↦ ?_)
        have hψ_at : HasFDerivAt (fun y ↦ (ψ y).im)
            (Complex.imCLM.comp (fderiv ℝ ψ x)) x :=
          Complex.imCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
        have hφ_at : HasFDerivAt (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x) x :=
          (φ.contDiff.differentiable (by simp) x).hasFDerivAt
        have hmul := (hψ_at.mul hφ_at).hasLineDerivAt (EuclideanSpace.single r (1 : ℝ))
        convert hmul using 1
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
          smul_eq_mul, dψ]
        ring
      exact (h1.congr_ae hw_im).ae_eq h2
    have hL1_ae : ((ballL2ComplexEquivLp d).symm
        (complexBallValueL d k (L₁ (realTestToComplexWkp d (k + 1) φ))) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[μ]
        fun x ↦ dψ x * (φ x : ℂ) +
          ψ x * ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
            (EuclideanSpace.single r (1 : ℝ)) : ℝ) : ℂ) := by
      filter_upwards [coeFn_complexLpEquivComplexification_symm_local μ
          (complexBallValueL d k (complexBallPartialDerivL d k r w)),
        hre_deriv, him_deriv] with x h1 hre him
      change ((complexLpEquivComplexification μ).symm
        (complexBallValueL d k (complexBallPartialDerivL d k r w))) x = _
      rw [h1, complexBallValueL_re, complexBallValueL_im, hre, him]
      apply Complex.ext <;> simp
    have hL2_ae : ((ballL2ComplexEquivLp d).symm
        (complexBallValueL d k (L₂ (realTestToComplexWkp d (k + 1) φ))) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[μ]
        fun x ↦ dψ x * (φ x : ℂ) +
          ψ x * ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
            (EuclideanSpace.single r (1 : ℝ)) : ℝ) : ℂ) := by
      let A := complexBallSmoothSMulL d k hdψ
        (complexBallCastLEL d (Nat.le_succ k) (realTestToComplexWkp d (k + 1) φ))
      let B := complexBallSmoothSMulL d k hψ
        (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ))
      have hadd : L₂ (realTestToComplexWkp d (k + 1) φ) = A + B := rfl
      rw [hadd, map_add, map_add]
      filter_upwards [Lp.coeFn_add ((ballL2ComplexEquivLp d).symm (complexBallValueL d k A))
          ((ballL2ComplexEquivLp d).symm (complexBallValueL d k B)),
        complexBallSmoothSMulL_value_ae d k hdψ
          (complexBallCastLEL d (Nat.le_succ k) (realTestToComplexWkp d (k + 1) φ)),
        complexBallSmoothSMulL_value_ae d k hψ
          (complexBallPartialDerivL d k r (realTestToComplexWkp d (k + 1) φ)),
        realTestToComplexWkp_value_ae d (k + 1) φ,
        realTestToComplexWkp_partialDeriv_value_ae d k r φ] with x h1 hA hB hval hpd
      rw [h1, Pi.add_apply, hA, hB, complexBallValueL_castLEL (Nat.le_succ k), hval, hpd]
    exact hL1_ae.trans hL2_ae.symm)

end DiffAlgebra

/-! ### Section 3: Ball Rotation Operators, Laplacian Commutation, and Trace Commutation -/

section BallRot

theorem contDiff_coordComplex (d : ℕ) (i : Fin (d + 1)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (x i : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff

/-- Continuous `ℂ`-linear ball rotation operator
`L_{ij} = x_i ∂_j - x_j ∂_i : ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallWkp d k`. -/
def complexBallRotL (d k : ℕ) (i j : Fin (d + 1)) :
    ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallWkp d k :=
  (complexBallSmoothSMulL d k (contDiff_coordComplex d i)).comp (complexBallPartialDerivL d k j) -
  (complexBallSmoothSMulL d k (contDiff_coordComplex d j)).comp (complexBallPartialDerivL d k i)

theorem complexBallRotL_def (d k : ℕ) (i j : Fin (d + 1)) :
    complexBallRotL d k i j =
      (complexBallSmoothSMulL d k (contDiff_coordComplex d i)).comp
        (complexBallPartialDerivL d k j) -
      (complexBallSmoothSMulL d k (contDiff_coordComplex d j)).comp
        (complexBallPartialDerivL d k i) := by
  rfl

private lemma complexBallValueL_complexBallRotL_ae {d k : ℕ} (i j : Fin (d + 1))
    (u : ComplexBallWkp d (k + 1)) :
    (ballL2ComplexEquivLp d).symm (complexBallValueL d k (complexBallRotL d k i j u))
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦
        (x i : ℂ) * (ballL2ComplexEquivLp d).symm
            (complexBallValueL d k (complexBallPartialDerivL d k j u)) x -
        (x j : ℂ) * (ballL2ComplexEquivLp d).symm
            (complexBallValueL d k (complexBallPartialDerivL d k i u)) x := by
  let A := complexBallSmoothSMulL d k (contDiff_coordComplex d i)
    (complexBallPartialDerivL d k j u)
  let B := complexBallSmoothSMulL d k (contDiff_coordComplex d j)
    (complexBallPartialDerivL d k i u)
  have hsub : complexBallRotL d k i j u = A - B := rfl
  rw [hsub, map_sub, map_sub]
  filter_upwards [Lp.coeFn_sub ((ballL2ComplexEquivLp d).symm (complexBallValueL d k A))
      ((ballL2ComplexEquivLp d).symm (complexBallValueL d k B)),
    complexBallSmoothSMulL_value_ae d k (contDiff_coordComplex d i)
      (complexBallPartialDerivL d k j u),
    complexBallSmoothSMulL_value_ae d k (contDiff_coordComplex d j)
      (complexBallPartialDerivL d k i u)] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

theorem complexBallCastLEL_complexBallRotL (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (i j : Fin (d + 1)) (u : ComplexBallWkp d (m + 1)) :
    complexBallCastLEL d hkm (complexBallRotL d m i j u) =
      complexBallRotL d k i j (complexBallCastLEL d (Nat.succ_le_succ hkm) u) := by
  rw [complexBallRotL_def, complexBallRotL_def]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [complexBallCastLEL_complexBallSmoothSMulL d hkm,
    complexBallCastLEL_complexBallSmoothSMulL d hkm,
    complexBallCastLEL_complexBallPartialDerivL d hkm j,
    complexBallCastLEL_complexBallPartialDerivL d hkm i]

private lemma complexBallSmoothSMulL_const_one (d k : ℕ) (u : ComplexBallWkp d k) :
    complexBallSmoothSMulL d k (contDiff_const (c := (1 : ℂ))) u = u := by
  apply complexBallValueL_injective d k
  apply (ballL2ComplexEquivLp d).symm.injective
  apply Lp.ext
  filter_upwards [complexBallSmoothSMulL_value_ae d k (contDiff_const (c := (1 : ℂ))) u] with x hx
  simpa using hx

private lemma complexBallSmoothSMulL_const_zero (d k : ℕ) (u : ComplexBallWkp d k) :
    complexBallSmoothSMulL d k (contDiff_const (c := (0 : ℂ))) u = 0 := by
  apply complexBallValueL_injective d k
  apply (ballL2ComplexEquivLp d).symm.injective
  apply Lp.ext
  filter_upwards [complexBallSmoothSMulL_value_ae d k (contDiff_const (c := (0 : ℂ))) u,
    Lp.coeFn_zero ℂ 2
      (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] with x hx h0
  rw [map_zero, map_zero, h0]
  simpa using hx

private lemma complexBallPartialDerivL_coordComplex_mul (d k : ℕ) (r i : Fin (d + 1))
    (u : ComplexBallWkp d (k + 1)) :
    complexBallPartialDerivL d k r
      (complexBallSmoothSMulL d (k + 1) (contDiff_coordComplex d i) u) =
      (if r = i then complexBallCastLEL d (Nat.le_succ k) u else 0) +
      complexBallSmoothSMulL d k (contDiff_coordComplex d i)
        (complexBallPartialDerivL d k r u) := by
  rw [complexBallPartialDerivL_complexBallSmoothSMulL d k r (contDiff_coordComplex d i) u]
  congr 1
  have hfderiv : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (y i : ℂ)) x
        (EuclideanSpace.single r (1 : ℝ))) =
      fun _ ↦ if r = i then (1 : ℂ) else 0 := by
    ext x
    have hclm : (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (y i : ℂ)) =
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) := rfl
    rw [hclm, ContinuousLinearMap.fderiv]
    change (((EuclideanSpace.single r (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ) =
      if r = i then (1 : ℂ) else 0
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri, Ne.symm hri]
  apply complexBallValueL_injective d k
  apply (ballL2ComplexEquivLp d).symm.injective
  apply Lp.ext
  by_cases hri : r = i
  · subst hri
    filter_upwards [complexBallSmoothSMulL_value_ae d k
      (((contDiff_coordComplex d r).fderiv_right (by simp)).clm_apply
        (contDiff_const (c := EuclideanSpace.single r (1 : ℝ))))
      (complexBallCastLEL d (Nat.le_succ k) u)] with x hx
    have h1 := congrFun hfderiv x
    simp only [↓reduceIte] at h1
    simp only [↓reduceIte, hx, h1, one_mul]
  · filter_upwards [complexBallSmoothSMulL_value_ae d k
      (((contDiff_coordComplex d i).fderiv_right (by simp)).clm_apply
        (contDiff_const (c := EuclideanSpace.single r (1 : ℝ))))
      (complexBallCastLEL d (Nat.le_succ k) u),
      Lp.coeFn_zero ℂ 2
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] with x hx h0
    have h1 := congrFun hfderiv x
    simp only [hri, ↓reduceIte] at h1
    simp only [hri, ↓reduceIte, map_zero, h0, hx, h1, zero_mul, Pi.zero_apply]

/-- **Laplacian commutation with rotation generators**:
`Δ (L_{ij} u) = L_{ij} (Δ u)` for all `u ∈ W^{k+3,2}(B_d; ℂ)`. -/
theorem complexBallLaplacianL_complexBallRotL (d k : ℕ) (i j : Fin (d + 1))
    (u : ComplexBallWkp d (k + 3)) :
    complexBallLaplacianL d k (complexBallRotL d (k + 2) i j u) =
      complexBallRotL d k i j (complexBallLaplacianL d (k + 1) u) := by
  have hlap_coord : ∀ (a : Fin (d + 1)) (v : ComplexBallWkp d (k + 2)),
      complexBallLaplacianL d k (complexBallSmoothSMulL d (k + 2) (contDiff_coordComplex d a) v) =
        (2 : ℂ) • complexBallCastLEL d (Nat.le_succ k) (complexBallPartialDerivL d (k + 1) a v) +
        complexBallSmoothSMulL d k (contDiff_coordComplex d a) (complexBallLaplacianL d k v) := by
    intro a v
    rw [complexBallLaplacianL_def, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    have hterm : ∀ r : Fin (d + 1),
        complexBallPartialDerivL d k r (complexBallPartialDerivL d (k + 1) r
          (complexBallSmoothSMulL d (k + 2) (contDiff_coordComplex d a) v)) =
        (if r = a then (2 : ℂ) • complexBallCastLEL d (Nat.le_succ k)
            (complexBallPartialDerivL d (k + 1) a v) else 0) +
        complexBallSmoothSMulL d k (contDiff_coordComplex d a)
          (complexBallPartialDerivL d k r (complexBallPartialDerivL d (k + 1) r v)) := fun r ↦ by
      rw [complexBallPartialDerivL_coordComplex_mul d (k + 1) r a v, map_add,
        complexBallPartialDerivL_coordComplex_mul d k r a (complexBallPartialDerivL d (k + 1) r v)]
      by_cases hra : r = a
      · subst hra
        simp only [↓reduceIte, ← complexBallCastLEL_complexBallPartialDerivL d (Nat.le_succ k) r v]
        rw [two_smul]
        exact (add_assoc _ _ _).symm
      · simp [hra]
    simp_rw [ContinuousLinearMap.comp_apply, hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlap_pd : ∀ (b : Fin (d + 1)),
      complexBallLaplacianL d k (complexBallPartialDerivL d (k + 2) b u) =
        complexBallPartialDerivL d k b (complexBallLaplacianL d (k + 1) u) := fun b ↦ by
    rw [complexBallLaplacianL_def, complexBallLaplacianL_def, FunLike.coe_sum, FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [complexBallPartialDerivL_comm d (k + 1) r b u,
      complexBallPartialDerivL_comm d k r b (complexBallPartialDerivL d (k + 2) r u)]
  rw [complexBallRotL_def, complexBallRotL_def]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [hlap_coord i, hlap_coord j, hlap_pd j, hlap_pd i,
    complexBallPartialDerivL_comm d (k + 1) i j u]
  abel

private lemma realTestToComplexWkp_rot_re_ae (d k : ℕ) (i j : Fin (d + 1))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (Wkp.value k (complexBallRotL d k i j (realTestToComplexWkp d (k + 1) φ)).re :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦
        x i * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
          (EuclideanSpace.single j (1 : ℝ)) -
        x j * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
  let u := realTestToComplexWkp d (k + 1) φ
  filter_upwards [coeFn_complexLpEquivComplexification_symm_local μ
      (complexBallValueL d k (complexBallRotL d k i j u)),
    complexBallValueL_complexBallRotL_ae i j u,
    realTestToComplexWkp_partialDeriv_value_ae d k j φ,
    realTestToComplexWkp_partialDeriv_value_ae d k i φ] with x h1 h2 hj hi
  have hre := congrArg Complex.re (h1.symm.trans h2)
  rw [complexBallValueL_re, complexBallValueL_im, hj, hi] at hre
  simpa using hre

private lemma realTestToComplexWkp_rot_im (d k : ℕ) (i j : Fin (d + 1))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (complexBallRotL d k i j (realTestToComplexWkp d (k + 1) φ)).im = 0 := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
  let u := realTestToComplexWkp d (k + 1) φ
  apply Wkp.ext k
  apply Lp.ext
  filter_upwards [coeFn_complexLpEquivComplexification_symm_local μ
      (complexBallValueL d k (complexBallRotL d k i j u)),
    complexBallValueL_complexBallRotL_ae i j u,
    realTestToComplexWkp_partialDeriv_value_ae d k j φ,
    realTestToComplexWkp_partialDeriv_value_ae d k i φ,
    Lp.coeFn_zero ℝ 2 μ] with x h1 h2 hj hi h0
  have him := congrArg Complex.im (h1.symm.trans h2)
  rw [complexBallValueL_re, complexBallValueL_im, hj, hi] at him
  rw [show Wkp.value k (0 : Wkp volume (unitBallOpens d) 2 k) = 0 from by
    rw [← Wkp.valueL_apply]; exact map_zero _, h0]
  simpa using him

/-- **Spherical-harmonic trace coefficients of a real-valued `W^{1,2}` function agreeing a.e.
with a continuous function on the closed unit ball**. -/
theorem coeff_complexBallTraceL2_of_continuousOn {d : ℕ} (hd : 1 ≤ d)
    (u : ComplexBallW12 d) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ContinuousOn f (closedBall 0 1))
    (huRe : W1p.value u.re =ᵐ[volume.restrict (ball 0 1)] f)
    (huIm : u.im = 0) (idx : SphereHarmonicIdx d) :
    (complexBallTraceL2 d hd u).coeff idx =
      ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f θ.1 * sphereHarmonicBasis d idx θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere : ℝ) : ℂ) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  have htr := complexBallTraceL2_ae_eq_of_continuousOn hd u hf
    (continuousOn_const (c := (0 : ℝ))) huRe (by
      rw [huIm, ← W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _)
  rw [← SphereHs.repr_toL2Equiv_apply, HilbertBasis.repr_apply_apply]
  have hinner : ⟪sphericalHarmonicComplexHilbertBasis d idx,
      SphereHs.toL2Equiv d (complexBallTraceL2 d hd u)⟫_ℂ =
      ⟪sphereL2ComplexEquivLp d (sphericalHarmonicComplexHilbertBasis d idx),
        sphereL2ComplexEquivLp d (SphereHs.toL2Equiv d (complexBallTraceL2 d hd u))⟫_ℂ :=
    ((sphereL2ComplexEquivLp d).inner_map_map _ _).symm
  rw [hinner, L2.inner_def]
  have hbasis_ae : (sphereL2ComplexEquivLp d (sphericalHarmonicComplexHilbertBasis d idx) :
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ) =ᵐ[μ]
      fun θ ↦ (sphereHarmonicBasis d idx θ : ℂ) := by
    rw [sphericalHarmonicComplexHilbertBasis_apply, sphereL2ComplexEquivLp_def,
      complexLpEquivComplexification_symm_toLp_ofReal, ← toLp_sphereHarmonicBasis]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
        (ContinuousMap.toLp 2 μ ℝ (sphereHarmonicBasis d idx)),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (sphereHarmonicBasis d idx)]
      with θ h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2]
  have hint : ∫ θ, ⟪(sphereL2ComplexEquivLp d (sphericalHarmonicComplexHilbertBasis d idx)) θ,
        (sphereL2ComplexEquivLp d (SphereHs.toL2Equiv d (complexBallTraceL2 d hd u))) θ⟫_ℂ ∂μ =
      ∫ θ, ((f θ.1 * sphereHarmonicBasis d idx θ : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hbasis_ae, htr] with θ hb ht
    rw [hb, ht, RCLike.inner_apply, Complex.conj_ofReal]
    simp
  rw [hint]
  have hint_r : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      f θ.1 * sphereHarmonicBasis d idx θ) μ :=
    ((hf.comp_continuous continuous_subtype_val fun θ ↦ sphere_subset_closedBall θ.2).mul
      (sphereHarmonicBasis d idx).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact Complex.ofRealCLM.integral_comp_comm hint_r

/-- **Boundary trace commutation with rotation generators**:
for every `d ≥ 1` and `u ∈ W^{2,2}(B_d; ℂ)`,
`γ(L_{ij} u).coeff idx = sphereRotCoeff d i j (γ u).coeff idx`. -/
theorem complexBallTraceL2_complexBallRotL {d : ℕ} (hd : 1 ≤ d) (i j : Fin (d + 1))
    (u : ComplexBallWkp d 2) (idx : SphereHarmonicIdx d) :
    (complexBallTraceL2 d hd (complexBallFirstOrderL d 0 (complexBallRotL d 1 i j u))).coeff idx =
      sphereRotCoeff d i j
        (complexBallTraceL2 d hd (complexBallFirstOrderL d 1 u)).coeff idx := by
  let coeffL (k : SphereHarmonicIdx d) : SphereHs d 0 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 k).comp
      (SphereHs.toLpEquiv d 0).toContinuousLinearEquiv.toContinuousLinearMap
  have hcoeffL : ∀ (k : SphereHarmonicIdx d) (g : SphereHs d 0), coeffL k g = g.coeff k := by
    intro k g
    change (((sphereWeight d k) ^ ((0 : ℝ) / 2) : ℝ) : ℂ) * g.coeff k = g.coeff k
    simp
  let LHS : ComplexBallWkp d 2 →L[ℂ] ℂ :=
    (coeffL idx).comp ((complexBallTraceL2 d hd).comp
      ((complexBallFirstOrderL d 0).comp (complexBallRotL d 1 i j)))
  let RHS : ComplexBallWkp d 2 →L[ℂ] ℂ :=
    -∑ n, (rotMatrix d idx.1 i j idx.2 n : ℂ) •
      ((coeffL ⟨idx.1, n⟩).comp ((complexBallTraceL2 d hd).comp (complexBallFirstOrderL d 1)))
  have hEq : LHS = RHS := clm_eq_of_eq_on_realTest LHS RHS fun φ ↦ by
    let Lφ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦
      x i * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) -
      x j * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x (EuclideanSpace.single i (1 : ℝ))
    have hLφ_cont : Continuous Lφ :=
      (((EuclideanSpace.proj i).continuous.mul
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).sub
        ((EuclideanSpace.proj j).continuous.mul
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)))
    have hLHS_eq : LHS (realTestToComplexWkp d 2 φ) =
        ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          Lφ θ.1 * sphereHarmonicBasis d idx θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere : ℝ) : ℂ) := by
      change coeffL idx (complexBallTraceL2 d hd
        (complexBallFirstOrderL d 0 (complexBallRotL d 1 i j (realTestToComplexWkp d 2 φ)))) = _
      rw [hcoeffL]
      refine coeff_complexBallTraceL2_of_continuousOn hd _ hLφ_cont.continuousOn ?_ ?_ idx
      · rw [complexBallFirstOrderL_re, Wkp.value_firstOrder]
        exact realTestToComplexWkp_rot_re_ae d 1 i j φ
      · rw [complexBallFirstOrderL_im, realTestToComplexWkp_rot_im, ← Wkp.firstOrderL_apply,
          map_zero]
    have hRHS_term : ∀ n,
        (complexBallTraceL2 d hd (complexBallFirstOrderL d 1 (realTestToComplexWkp d 2 φ))).coeff
          ⟨idx.1, n⟩ =
        ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 * sphereHarmonicBasis d ⟨idx.1, n⟩ θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere : ℝ) : ℂ) := fun n ↦ by
      refine coeff_complexBallTraceL2_of_continuousOn hd _ φ.continuous.continuousOn ?_ ?_ _
      · rw [complexBallFirstOrderL_re, Wkp.value_firstOrder]
        exact realTestToComplexWkp_re_value_ae d 2 φ
      · rw [complexBallFirstOrderL_im, realTestToComplexWkp_im, ← Wkp.firstOrderL_apply, map_zero]
    have hRHS_eq : RHS (realTestToComplexWkp d 2 φ) =
        ((-∑ n, rotMatrix d idx.1 i j idx.2 n *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 * sphereHarmonicBasis d ⟨idx.1, n⟩ θ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere : ℝ) : ℂ) := by
      simp only [RHS, neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, hcoeffL, smul_eq_mul, hRHS_term]
      push_cast; rfl
    rw [hLHS_eq, hRHS_eq]
    congr 1
    let P := ballHarmonicPoly d idx
    have hP_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval x P) :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap P).contDiff (n := (1 : ℕ))
    have hibp := integral_sphere_rot_mul_eq_neg i j
      (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) hP_cd
    have hL_match : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        Lφ θ.1 * sphereHarmonicBasis d idx θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          Lφ θ.1 * MvPolynomial.eval θ.1 P
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      have hbasis : sphereHarmonicBasis d idx θ = MvPolynomial.eval θ.1 P := by
        have h1 := congrArg (fun f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) ↦ f θ)
          (sphereEval_ballHarmonicPoly d idx)
        exact h1.symm.trans (MvPolynomial.sphereEval_apply P θ)
      exact congrArg (Lφ θ.1 * ·) hbasis
    rw [hL_match, hibp]
    congr 1
    have hR_match : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 *
          (θ.1 i * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) θ.1
              (EuclideanSpace.single j (1 : ℝ)) -
            θ.1 j * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) θ.1
              (EuclideanSpace.single i (1 : ℝ))) =
        ∑ n, rotMatrix d idx.1 i j idx.2 n *
          ((φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 *
            sphereHarmonicBasis d ⟨idx.1, n⟩ θ) := fun θ ↦ by
      have hrot_eval :
          MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ) (rotMvPoly d i j P) =
            ∑ n, rotMatrix d idx.1 i j idx.2 n * sphereHarmonicBasis d ⟨idx.1, n⟩ θ := by
        have h1 := congrArg (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ))
          (rotMvPoly_ballHarmonicPoly_eq_sum d idx.1 i j idx.2)
        refine h1.trans ((map_sum (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)) _ _).trans ?_)
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hbasis : MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)
            (ballHarmonicPoly d ⟨idx.1, n⟩) = sphereHarmonicBasis d ⟨idx.1, n⟩ θ := by
          have h2 := congrArg (fun f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) ↦ f θ)
            (sphereEval_ballHarmonicPoly d ⟨idx.1, n⟩)
          exact (MvPolynomial.sphereEval_apply (ballHarmonicPoly d ⟨idx.1, n⟩) θ).symm.trans h2
        exact (congrArg (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ))
          (MvPolynomial.smul_eq_C_mul _ _)).trans
          ((map_mul (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)) _ _).trans
            ((congrArg (· * _) (MvPolynomial.eval_C _)).trans (congrArg (_ * ·) hbasis)))
      have hmul := (congrArg ((φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 * ·)
        ((eval_rotMvPoly d i j P θ.1).symm.trans hrot_eval)).trans (Finset.mul_sum _ _ _)
      refine hmul.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
      exact mul_left_comm _ _ _
    have hcongr : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 *
          (θ.1 i * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) θ.1
              (EuclideanSpace.single j (1 : ℝ)) -
            θ.1 j * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) θ.1
              (EuclideanSpace.single i (1 : ℝ)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ∑ n, rotMatrix d idx.1 i j idx.2 n *
            ((φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 *
              sphereHarmonicBasis d ⟨idx.1, n⟩ θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
      integral_congr_ae (ae_of_all _ hR_match)
    refine hcongr.trans ?_
    refine (integral_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) idx.1))))
      (f := fun n (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ↦
        rotMatrix d idx.1 i j idx.2 n *
          ((φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 * sphereHarmonicBasis d ⟨idx.1, n⟩ θ))
      fun n _ ↦ by
        have hc : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            rotMatrix d idx.1 i j idx.2 n *
              ((φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) θ.1 *
                sphereHarmonicBasis d ⟨idx.1, n⟩ θ)) :=
          continuous_const.mul ((φ.continuous.comp continuous_subtype_val).mul
            (sphereHarmonicBasis d ⟨idx.1, n⟩).continuous)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).trans ?_
    exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
  have hu := congrArg (· u) hEq
  rw [sphereRotCoeff_apply]
  simpa only [LHS, RHS, neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, hcoeffL, smul_eq_mul] using hu

end BallRot

end PaperLib.SphereSobolev

end

end
