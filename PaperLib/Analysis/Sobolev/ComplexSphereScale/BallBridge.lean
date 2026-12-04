/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereScale
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complex Unit-Ball Sobolev Spaces, Differential Operators, and Boundary Trace

On the open unit ball $B(0, 1) \subset \mathbb{R}^{d+1}$ bounded by the unit sphere
$S^d = \partial B(0, 1)$, this module develops the complexified ball Sobolev spaces and
continuous $\mathbb{C}$-linear differential, smooth-multiplication, and boundary-trace operators:

1. **Unit ball and complexified Sobolev spaces**:
   `PaperLib.SphereSobolev.unitBallOpens`, `PaperLib.SphereSobolev.BallL2Complex`,
   `PaperLib.SphereSobolev.ballL2ComplexEquivLp`, `PaperLib.SphereSobolev.ComplexBallWkp`,
   `PaperLib.SphereSobolev.ComplexBallW12`, `PaperLib.SphereSobolev.ComplexBallW120`, and
   `PaperLib.SphereSobolev.ComplexBallHMinusOne`.
2. **Complexified operators and $L^2(S^d)$ boundary trace**:
   `PaperLib.SphereSobolev.complexifyCLM`, `PaperLib.SphereSobolev.complexBallValueL`,
   `PaperLib.SphereSobolev.complexBallCastLEL`, `PaperLib.SphereSobolev.complexBallFirstOrderL`,
   `PaperLib.SphereSobolev.complexBallPartialDerivL`,
   `PaperLib.SphereSobolev.realBallWeakLaplacianL`,
   `PaperLib.SphereSobolev.complexBallLaplacianL`,
   `PaperLib.SphereSobolev.complexBallSmoothSMulL`, `PaperLib.SphereSobolev.complexBallW120InclL`,
   and `PaperLib.SphereSobolev.complexBallTraceL2` (for $d \ge 1$).

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011.
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff ENNReal InnerProductSpace Laplacian

namespace PaperLib.SphereSobolev

/-! ### Section 1: Unit Ball and Complexified Sobolev Spaces -/

/-- Open unit ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin (d + 1))` as an `Opens`. -/
@[expose]
def unitBallOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball 0 1, isOpen_ball⟩

theorem unitBallOpens_def (d : ℕ) :
    unitBallOpens d = ⟨ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, isOpen_ball⟩ := rfl
theorem coe_unitBallOpens (d : ℕ) :
    (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := rfl
@[simp] theorem mem_unitBallOpens_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    x ∈ unitBallOpens d ↔ x ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := Iff.rfl

/-- Complexified $L^2(B(0, 1))$ Hilbert space on the open unit ball in $\mathbb{R}^{d+1}$. -/
abbrev BallL2Complex (d : ℕ) : Type :=
  WithLp 2 (Complexification
    (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d))))

/-- Canonical `ℂ`-linear isometric equivalence between
`Lp ℂ 2 (volume.restrict (unitBallOpens d))` and `BallL2Complex d`. -/
@[expose]
def ballL2ComplexEquivLp (d : ℕ) :
    Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)) ≃ₗᵢ[ℂ]
      BallL2Complex d := complexLpEquivComplexification _
theorem ballL2ComplexEquivLp_def (d : ℕ) :
    ballL2ComplexEquivLp d = complexLpEquivComplexification _ := rfl

/-- Complexified Sobolev space $W^{k, 2}(B(0, 1); \mathbb{C})$ on the open unit ball in
$\mathbb{R}^{d+1}$. -/
@[ext]
structure ComplexBallWkp (d k : ℕ) : Type where
  /-- Underlying `L²`-complexified `Wkp` element. -/
  toComplex : WithLp 2 (Complexification
    (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k))

namespace ComplexBallWkp

/-- Injectivity of `ComplexBallWkp.toComplex`. -/
theorem toComplex_injective (d k : ℕ) :
    Function.Injective (toComplex : ComplexBallWkp d k → _) := fun _ _ ↦ ComplexBallWkp.ext

instance instZero (d k : ℕ) : Zero (ComplexBallWkp d k) := ⟨⟨0⟩⟩
instance instAdd (d k : ℕ) : Add (ComplexBallWkp d k) := ⟨fun u v ↦ ⟨u.toComplex + v.toComplex⟩⟩
instance instNeg (d k : ℕ) : Neg (ComplexBallWkp d k) := ⟨fun u ↦ ⟨-u.toComplex⟩⟩
instance instSub (d k : ℕ) : Sub (ComplexBallWkp d k) := ⟨fun u v ↦ ⟨u.toComplex - v.toComplex⟩⟩
instance instSMul (d k : ℕ) : SMul ℂ (ComplexBallWkp d k) := ⟨fun c u ↦ ⟨c • u.toComplex⟩⟩
instance instSMulNat (d k : ℕ) : SMul ℕ (ComplexBallWkp d k) := ⟨fun n u ↦ ⟨n • u.toComplex⟩⟩
instance instSMulInt (d k : ℕ) : SMul ℤ (ComplexBallWkp d k) := ⟨fun z u ↦ ⟨z • u.toComplex⟩⟩
instance instAddCommGroup (d k : ℕ) : AddCommGroup (ComplexBallWkp d k) :=
  (toComplex_injective d k).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex (d k : ℕ) : Module ℂ (ComplexBallWkp d k) :=
  (toComplex_injective d k).module ℂ ⟨⟨toComplex, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Canonical `ℂ`-linear equivalence `ComplexBallWkp d k ≃ₗ[ℂ] WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexLinearEquiv (d k : ℕ) : ComplexBallWkp d k ≃ₗ[ℂ] WithLp 2 (Complexification
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k)) where
  toFun := toComplex; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := mk; left_inv _ := rfl; right_inv _ := rfl

instance instNormedAddCommGroup (d k : ℕ) : NormedAddCommGroup (ComplexBallWkp d k) :=
  NormedAddCommGroup.induced (ComplexBallWkp d k) _
    (toComplexLinearEquiv d k : ComplexBallWkp d k ≃ₗ[ℂ] _) (toComplexLinearEquiv d k).injective

/-- Canonical isometric equivalence `ComplexBallWkp d k ≃ᵢ WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexIsometryEquiv (d k : ℕ) : ComplexBallWkp d k ≃ᵢ WithLp 2 (Complexification
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k)) where
  toEquiv := (toComplexLinearEquiv d k).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

instance instCompleteSpace (d k : ℕ) : CompleteSpace (ComplexBallWkp d k) :=
  (toComplexIsometryEquiv d k).completeSpace

instance instNormedSpaceReal (d k : ℕ) : NormedSpace ℝ (ComplexBallWkp d k) where
  norm_smul_le r u := by
    change ‖((r : ℂ) • u.toComplex)‖ ≤ ‖r‖ * ‖u.toComplex‖
    rw [WithLp.complexification_norm_eq, WithLp.complexification_norm_eq]
    have h : WithLp.toLp 2 (((r : ℂ) • u.toComplex).ofLp.re,
        ((r : ℂ) • u.toComplex).ofLp.im) =
        r • WithLp.toLp 2 (u.toComplex.ofLp.re, u.toComplex.ofLp.im) :=
      WithLp.ofLp_injective 2 (by ext <;> simp)
    rw [h, norm_smul]

instance instContinuousSMulComplex (d k : ℕ) : ContinuousSMul ℂ (ComplexBallWkp d k) := by
  let X := Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k
  let e : ComplexBallWkp d k ≃ₜ X × X := (toComplexIsometryEquiv d k).toHomeomorph.trans
    ((WithLp.complexificationEquivProd X).toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toHomeomorph)
  have he1 : ∀ z : ComplexBallWkp d k, (e z).1 = z.toComplex.ofLp.re := fun z ↦ by
    change (WithLp.prodContinuousLinearEquiv 2 ℝ X X
      (WithLp.complexificationEquivProd X z.toComplex)).1 = _
    rw [WithLp.complexificationEquivProd_apply]; rfl
  have he2 : ∀ z : ComplexBallWkp d k, (e z).2 = z.toComplex.ofLp.im := fun z ↦ by
    change (WithLp.prodContinuousLinearEquiv 2 ℝ X X
      (WithLp.complexificationEquivProd X z.toComplex)).2 = _
    rw [WithLp.complexificationEquivProd_apply]; rfl
  have hre := (continuous_fst.comp e.continuous).congr he1
  have him := (continuous_snd.comp e.continuous).congr he2
  refine ⟨e.isInducing.continuous_iff.mpr <|
    ((((Complex.continuous_re.comp continuous_fst).smul (hre.comp continuous_snd)).sub
      ((Complex.continuous_im.comp continuous_fst).smul (him.comp continuous_snd))).prodMk
    (((Complex.continuous_im.comp continuous_fst).smul (hre.comp continuous_snd)).add
      ((Complex.continuous_re.comp continuous_fst).smul (him.comp continuous_snd)))).congr
    fun p ↦ by
      dsimp only [Function.comp_apply]
      exact Prod.ext (by rw [he1]; rfl) (by rw [he2]; rfl)⟩

/-- Continuous `ℂ`-linear isomorphism `ComplexBallWkp d k →L[ℂ] WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexL (d k : ℕ) : ComplexBallWkp d k →L[ℂ] WithLp 2 (Complexification
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k)) where
  toLinearMap := (toComplexLinearEquiv d k).toLinearMap
  cont := (toComplexIsometryEquiv d k).continuous

/-- Continuous `ℂ`-linear isomorphism `WithLp 2 (Complexification ...) →L[ℂ] ComplexBallWkp d k`. -/
@[expose] def ofComplexL (d k : ℕ) : WithLp 2 (Complexification
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k)) →L[ℂ]
    ComplexBallWkp d k where
  toLinearMap := (toComplexLinearEquiv d k).symm.toLinearMap
  cont := (toComplexIsometryEquiv d k).symm.continuous

@[simp] theorem toComplexL_apply {d k : ℕ} (u : ComplexBallWkp d k) :
    toComplexL d k u = u.toComplex := rfl
@[simp] theorem toComplex_ofComplexL {d k : ℕ} (z : WithLp 2 (Complexification
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k))) :
    (ofComplexL d k z).toComplex = z := rfl
theorem ofComplexL_toComplexL {d k : ℕ} (u : ComplexBallWkp d k) :
    ofComplexL d k (toComplexL d k u) = u := rfl
theorem toComplexL_ofComplexL {d k : ℕ} (z : WithLp 2 (Complexification
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k))) :
    toComplexL d k (ofComplexL d k z) = z := rfl
theorem norm_toComplex {d k : ℕ} (u : ComplexBallWkp d k) : ‖u.toComplex‖ = ‖u‖ := rfl

/-- Construct `uRe + i uIm` in `ComplexBallWkp d k` from its real and imaginary parts. -/
@[expose] def ofPair {d k : ℕ}
    (uRe uIm : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k) :
    ComplexBallWkp d k := ⟨WithLp.toLp 2 ⟨uRe, uIm⟩⟩

/-- Real part projection on `ComplexBallWkp d k`. -/
@[expose] def re {d k : ℕ} (u : ComplexBallWkp d k) : Wkp (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k := u.toComplex.ofLp.re

/-- Imaginary part projection on `ComplexBallWkp d k`. -/
@[expose] def im {d k : ℕ} (u : ComplexBallWkp d k) : Wkp (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k := u.toComplex.ofLp.im

theorem ext_re_im {d k : ℕ} {u v : ComplexBallWkp d k} (hre : u.re = v.re) (him : u.im = v.im) :
    u = v := ComplexBallWkp.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

@[simp] theorem re_ofPair {d k : ℕ} (uRe uIm : Wkp (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k) : (ofPair uRe uIm).re = uRe := rfl
@[simp] theorem im_ofPair {d k : ℕ} (uRe uIm : Wkp (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k) : (ofPair uRe uIm).im = uIm := rfl
@[simp] theorem ofPair_re_im {d k : ℕ} (u : ComplexBallWkp d k) : ofPair u.re u.im = u := rfl
@[simp] theorem re_zero (d k : ℕ) : (0 : ComplexBallWkp d k).re = 0 := rfl
@[simp] theorem im_zero (d k : ℕ) : (0 : ComplexBallWkp d k).im = 0 := rfl
@[simp] theorem re_add {d k : ℕ} (u v : ComplexBallWkp d k) : (u + v).re = u.re + v.re := rfl
@[simp] theorem im_add {d k : ℕ} (u v : ComplexBallWkp d k) : (u + v).im = u.im + v.im := rfl
@[simp] theorem re_neg {d k : ℕ} (u : ComplexBallWkp d k) : (-u).re = -u.re := rfl
@[simp] theorem im_neg {d k : ℕ} (u : ComplexBallWkp d k) : (-u).im = -u.im := rfl
@[simp] theorem re_sub {d k : ℕ} (u v : ComplexBallWkp d k) : (u - v).re = u.re - v.re := rfl
@[simp] theorem im_sub {d k : ℕ} (u v : ComplexBallWkp d k) : (u - v).im = u.im - v.im := rfl
@[simp] theorem re_smul {d k : ℕ} (c : ℂ) (u : ComplexBallWkp d k) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] theorem im_smul {d k : ℕ} (c : ℂ) (u : ComplexBallWkp d k) :
    (c • u).im = c.im • u.re + c.re • u.im := rfl
@[simp] theorem re_real_smul {d k : ℕ} (r : ℝ) (u : ComplexBallWkp d k) :
    (r • u).re = r • u.re := by
  change (((r : ℂ) • u.toComplex).ofLp.re) = _; exact Complexification.real_smul_re _ _
@[simp] theorem im_real_smul {d k : ℕ} (r : ℝ) (u : ComplexBallWkp d k) :
    (r • u).im = r • u.im := by
  change (((r : ℂ) • u.toComplex).ofLp.im) = _; exact Complexification.real_smul_im _ _
theorem norm_sq_eq {d k : ℕ} (u : ComplexBallWkp d k) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := WithLp.complexification_norm_sq_eq u.toComplex
theorem norm_re_le {d k : ℕ} (u : ComplexBallWkp d k) : ‖u.re‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq]; linarith [sq_nonneg ‖u.im‖]
theorem norm_im_le {d k : ℕ} (u : ComplexBallWkp d k) : ‖u.im‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq]; linarith [sq_nonneg ‖u.re‖]
theorem norm_ofPair_le {d k : ℕ}
    (uRe uIm : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k) :
    ‖ofPair uRe uIm‖ ≤ ‖uRe‖ + ‖uIm‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq, re_ofPair, im_ofPair]
  nlinarith [norm_nonneg uRe, norm_nonneg uIm]
end ComplexBallWkp

/-- Complexified first-order Hilbert--Sobolev space $W^{1, 2}(B(0, 1); \mathbb{C})$,
built on `TauCeti.W1p` and isometrically equivalent to `ComplexBallWkp d 1`. -/
@[ext]
structure ComplexBallW12 (d : ℕ) : Type where
  /-- Underlying `L²`-complexified `W1p` element. -/
  toComplex : WithLp 2 (Complexification
    (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2))

namespace ComplexBallW12

/-- Injectivity of `ComplexBallW12.toComplex`. -/
theorem toComplex_injective (d : ℕ) :
    Function.Injective (toComplex : ComplexBallW12 d → _) := fun _ _ ↦ ComplexBallW12.ext

instance instZero (d : ℕ) : Zero (ComplexBallW12 d) := ⟨⟨0⟩⟩
instance instAdd (d : ℕ) : Add (ComplexBallW12 d) := ⟨fun u v ↦ ⟨u.toComplex + v.toComplex⟩⟩
instance instNeg (d : ℕ) : Neg (ComplexBallW12 d) := ⟨fun u ↦ ⟨-u.toComplex⟩⟩
instance instSub (d : ℕ) : Sub (ComplexBallW12 d) := ⟨fun u v ↦ ⟨u.toComplex - v.toComplex⟩⟩
instance instSMul (d : ℕ) : SMul ℂ (ComplexBallW12 d) := ⟨fun c u ↦ ⟨c • u.toComplex⟩⟩
instance instSMulNat (d : ℕ) : SMul ℕ (ComplexBallW12 d) := ⟨fun n u ↦ ⟨n • u.toComplex⟩⟩
instance instSMulInt (d : ℕ) : SMul ℤ (ComplexBallW12 d) := ⟨fun z u ↦ ⟨z • u.toComplex⟩⟩
instance instAddCommGroup (d : ℕ) : AddCommGroup (ComplexBallW12 d) :=
  (toComplex_injective d).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex (d : ℕ) : Module ℂ (ComplexBallW12 d) :=
  (toComplex_injective d).module ℂ ⟨⟨toComplex, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Canonical `ℂ`-linear equivalence `ComplexBallW12 d ≃ₗ[ℂ] WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexLinearEquiv (d : ℕ) : ComplexBallW12 d ≃ₗ[ℂ] WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) where
  toFun := toComplex; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := mk; left_inv _ := rfl; right_inv _ := rfl

instance instNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (ComplexBallW12 d) :=
  NormedAddCommGroup.induced (ComplexBallW12 d) _
    (toComplexLinearEquiv d : ComplexBallW12 d ≃ₗ[ℂ] _) (toComplexLinearEquiv d).injective
instance instNormedSpaceComplex (d : ℕ) : NormedSpace ℂ (ComplexBallW12 d) :=
  NormedSpace.induced ℂ _ _ (toComplexLinearEquiv d : ComplexBallW12 d ≃ₗ[ℂ] _)
instance instInnerProductSpace (d : ℕ) : InnerProductSpace ℂ (ComplexBallW12 d) :=
  InnerProductSpace.induced (toComplexLinearEquiv d : ComplexBallW12 d ≃ₗ[ℂ] _)

/-- Canonical `ℂ`-linear isometric equivalence `ComplexBallW12 d ≃ₗᵢ[ℂ] RawW12 d`. -/
@[expose] def toComplexₗᵢ (d : ℕ) : ComplexBallW12 d ≃ₗᵢ[ℂ] WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) :=
  { toComplexLinearEquiv d with norm_map' := fun _ ↦ rfl }

instance instCompleteSpace (d : ℕ) : CompleteSpace (ComplexBallW12 d) :=
  (toComplexₗᵢ d).toIsometryEquiv.completeSpace

/-- Continuous `ℂ`-linear isomorphism `ComplexBallW12 d →L[ℂ] WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexL (d : ℕ) : ComplexBallW12 d →L[ℂ] WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) :=
  (toComplexₗᵢ d).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous `ℂ`-linear isomorphism `WithLp 2 (Complexification ...) →L[ℂ] ComplexBallW12 d`. -/
@[expose] def ofComplexL (d : ℕ) : WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) →L[ℂ]
    ComplexBallW12 d :=
  (toComplexₗᵢ d).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem toComplexL_apply {d : ℕ} (u : ComplexBallW12 d) :
    toComplexL d u = u.toComplex := rfl
@[simp] theorem toComplex_ofComplexL {d : ℕ} (z : WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2))) :
    (ofComplexL d z).toComplex = z := rfl
theorem ofComplexL_toComplexL {d : ℕ} (u : ComplexBallW12 d) :
    ofComplexL d (toComplexL d u) = u := rfl
theorem toComplexL_ofComplexL {d : ℕ} (z : WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2))) :
    toComplexL d (ofComplexL d z) = z := rfl

/-- Construct `uRe + i uIm` in `ComplexBallW12 d` from its real and imaginary parts. -/
@[expose] def ofPair {d : ℕ}
    (uRe uIm : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    ComplexBallW12 d := ⟨WithLp.toLp 2 ⟨uRe, uIm⟩⟩

/-- Real part projection on `ComplexBallW12 d`. -/
@[expose] def re {d : ℕ} (u : ComplexBallW12 d) : W1p (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 := u.toComplex.ofLp.re

/-- Imaginary part projection on `ComplexBallW12 d`. -/
@[expose] def im {d : ℕ} (u : ComplexBallW12 d) : W1p (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 := u.toComplex.ofLp.im

theorem ext_re_im {d : ℕ} {u v : ComplexBallW12 d} (hre : u.re = v.re) (him : u.im = v.im) :
    u = v := ComplexBallW12.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

@[simp] theorem re_ofPair {d : ℕ} (uRe uIm : W1p (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) : (ofPair uRe uIm).re = uRe := rfl
@[simp] theorem im_ofPair {d : ℕ} (uRe uIm : W1p (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) : (ofPair uRe uIm).im = uIm := rfl
@[simp] theorem ofPair_re_im {d : ℕ} (u : ComplexBallW12 d) : ofPair u.re u.im = u := rfl
@[simp] theorem re_zero (d : ℕ) : (0 : ComplexBallW12 d).re = 0 := rfl
@[simp] theorem im_zero (d : ℕ) : (0 : ComplexBallW12 d).im = 0 := rfl
@[simp] theorem re_add {d : ℕ} (u v : ComplexBallW12 d) : (u + v).re = u.re + v.re := rfl
@[simp] theorem im_add {d : ℕ} (u v : ComplexBallW12 d) : (u + v).im = u.im + v.im := rfl
@[simp] theorem re_neg {d : ℕ} (u : ComplexBallW12 d) : (-u).re = -u.re := rfl
@[simp] theorem im_neg {d : ℕ} (u : ComplexBallW12 d) : (-u).im = -u.im := rfl
@[simp] theorem re_sub {d : ℕ} (u v : ComplexBallW12 d) : (u - v).re = u.re - v.re := rfl
@[simp] theorem im_sub {d : ℕ} (u v : ComplexBallW12 d) : (u - v).im = u.im - v.im := rfl
@[simp] theorem re_smul {d : ℕ} (c : ℂ) (u : ComplexBallW12 d) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] theorem im_smul {d : ℕ} (c : ℂ) (u : ComplexBallW12 d) :
    (c • u).im = c.im • u.re + c.re • u.im := rfl
@[simp] theorem re_real_smul {d : ℕ} (r : ℝ) (u : ComplexBallW12 d) :
    (r • u).re = r • u.re := Complexification.real_smul_re r u.toComplex.ofLp
@[simp] theorem im_real_smul {d : ℕ} (r : ℝ) (u : ComplexBallW12 d) :
    (r • u).im = r • u.im := Complexification.real_smul_im r u.toComplex.ofLp

/-- Squared norm decomposition on `ComplexBallW12 d`. -/
theorem norm_sq_eq {d : ℕ} (u : ComplexBallW12 d) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := WithLp.complexification_norm_sq_eq u.toComplex
theorem inner_re {d : ℕ} (u v : ComplexBallW12 d) :
    (⟪u, v⟫_ℂ).re = ⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ :=
  WithLp.complexification_re_inner u.toComplex v.toComplex
theorem inner_im {d : ℕ} (u v : ComplexBallW12 d) :
    (⟪u, v⟫_ℂ).im = ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ :=
  WithLp.complexification_im_inner u.toComplex v.toComplex

end ComplexBallW12

section ComplexBallW120Sec

attribute [local instance] W1p0.instInnerProductSpace

/-- Complexified zero-trace first-order Hilbert--Sobolev space
$W^{1, 2}_0(B(0, 1); \mathbb{C})$. -/
@[ext]
structure ComplexBallW120 (d : ℕ) : Type where
  /-- Underlying `L²`-complexified `W1p0` element. -/
  toComplex : WithLp 2 (Complexification
    (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2))

namespace ComplexBallW120

/-- Injectivity of `ComplexBallW120.toComplex`. -/
theorem toComplex_injective (d : ℕ) :
    Function.Injective (toComplex : ComplexBallW120 d → _) := fun _ _ ↦ ComplexBallW120.ext

instance instZero (d : ℕ) : Zero (ComplexBallW120 d) := ⟨⟨0⟩⟩
instance instAdd (d : ℕ) : Add (ComplexBallW120 d) := ⟨fun u v ↦ ⟨u.toComplex + v.toComplex⟩⟩
instance instNeg (d : ℕ) : Neg (ComplexBallW120 d) := ⟨fun u ↦ ⟨-u.toComplex⟩⟩
instance instSub (d : ℕ) : Sub (ComplexBallW120 d) := ⟨fun u v ↦ ⟨u.toComplex - v.toComplex⟩⟩
instance instSMul (d : ℕ) : SMul ℂ (ComplexBallW120 d) := ⟨fun c u ↦ ⟨c • u.toComplex⟩⟩
instance instSMulNat (d : ℕ) : SMul ℕ (ComplexBallW120 d) := ⟨fun n u ↦ ⟨n • u.toComplex⟩⟩
instance instSMulInt (d : ℕ) : SMul ℤ (ComplexBallW120 d) := ⟨fun z u ↦ ⟨z • u.toComplex⟩⟩
instance instAddCommGroup (d : ℕ) : AddCommGroup (ComplexBallW120 d) :=
  (toComplex_injective d).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex (d : ℕ) : Module ℂ (ComplexBallW120 d) :=
  (toComplex_injective d).module ℂ ⟨⟨toComplex, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Canonical `ℂ`-linear equivalence `ComplexBallW120 d ≃ₗ[ℂ] WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexLinearEquiv (d : ℕ) : ComplexBallW120 d ≃ₗ[ℂ] WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) where
  toFun := toComplex; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := mk; left_inv _ := rfl; right_inv _ := rfl

instance instNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (ComplexBallW120 d) :=
  NormedAddCommGroup.induced (ComplexBallW120 d) _
    (toComplexLinearEquiv d : ComplexBallW120 d ≃ₗ[ℂ] _) (toComplexLinearEquiv d).injective
instance instNormedSpaceComplex (d : ℕ) : NormedSpace ℂ (ComplexBallW120 d) :=
  NormedSpace.induced ℂ _ _ (toComplexLinearEquiv d : ComplexBallW120 d ≃ₗ[ℂ] _)
instance instInnerProductSpace (d : ℕ) : InnerProductSpace ℂ (ComplexBallW120 d) :=
  InnerProductSpace.induced (toComplexLinearEquiv d : ComplexBallW120 d ≃ₗ[ℂ] _)

/-- Canonical `ℂ`-linear isometric equivalence `ComplexBallW120 d ≃ₗᵢ[ℂ] RawW120 d`. -/
@[expose] def toComplexₗᵢ (d : ℕ) : ComplexBallW120 d ≃ₗᵢ[ℂ] WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) :=
  { toComplexLinearEquiv d with norm_map' := fun _ ↦ rfl }

instance instCompleteSpace (d : ℕ) : CompleteSpace (ComplexBallW120 d) :=
  (toComplexₗᵢ d).toIsometryEquiv.completeSpace

/-- Continuous `ℂ`-linear isomorphism `ComplexBallW120 d →L[ℂ] WithLp 2 (Complexification ...)`. -/
@[expose] def toComplexL (d : ℕ) : ComplexBallW120 d →L[ℂ] WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) :=
  (toComplexₗᵢ d).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous `ℂ`-linear isomorphism `WithLp 2 (Complexification ...) →L[ℂ] ComplexBallW120 d`. -/
@[expose] def ofComplexL (d : ℕ) : WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) →L[ℂ]
    ComplexBallW120 d :=
  (toComplexₗᵢ d).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem toComplexL_apply {d : ℕ} (v : ComplexBallW120 d) :
    toComplexL d v = v.toComplex := rfl
@[simp] theorem toComplex_ofComplexL {d : ℕ} (z : WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2))) :
    (ofComplexL d z).toComplex = z := rfl
theorem ofComplexL_toComplexL {d : ℕ} (v : ComplexBallW120 d) :
    ofComplexL d (toComplexL d v) = v := rfl
theorem toComplexL_ofComplexL {d : ℕ} (z : WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2))) :
    toComplexL d (ofComplexL d z) = z := rfl

/-- Construct `vRe + i vIm` in `ComplexBallW120 d` from its real and imaginary parts. -/
@[expose] def ofPair {d : ℕ}
    (vRe vIm : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    ComplexBallW120 d := ⟨WithLp.toLp 2 ⟨vRe, vIm⟩⟩

/-- Real part projection on `ComplexBallW120 d`. -/
@[expose] def re {d : ℕ} (v : ComplexBallW120 d) : W1p0 (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 := v.toComplex.ofLp.re

/-- Imaginary part projection on `ComplexBallW120 d`. -/
@[expose] def im {d : ℕ} (v : ComplexBallW120 d) : W1p0 (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 := v.toComplex.ofLp.im

theorem ext_re_im {d : ℕ} {u v : ComplexBallW120 d} (hre : u.re = v.re) (him : u.im = v.im) :
    u = v := ComplexBallW120.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

@[simp] theorem re_ofPair {d : ℕ} (vRe vIm : W1p0 (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) : (ofPair vRe vIm).re = vRe := rfl
@[simp] theorem im_ofPair {d : ℕ} (vRe vIm : W1p0 (volume : Measure
    (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) : (ofPair vRe vIm).im = vIm := rfl
@[simp] theorem ofPair_re_im {d : ℕ} (v : ComplexBallW120 d) : ofPair v.re v.im = v := rfl
@[simp] theorem re_zero (d : ℕ) : (0 : ComplexBallW120 d).re = 0 := rfl
@[simp] theorem im_zero (d : ℕ) : (0 : ComplexBallW120 d).im = 0 := rfl
@[simp] theorem re_add {d : ℕ} (u v : ComplexBallW120 d) : (u + v).re = u.re + v.re := rfl
@[simp] theorem im_add {d : ℕ} (u v : ComplexBallW120 d) : (u + v).im = u.im + v.im := rfl
@[simp] theorem re_neg {d : ℕ} (v : ComplexBallW120 d) : (-v).re = -v.re := rfl
@[simp] theorem im_neg {d : ℕ} (v : ComplexBallW120 d) : (-v).im = -v.im := rfl
@[simp] theorem re_sub {d : ℕ} (u v : ComplexBallW120 d) : (u - v).re = u.re - v.re := rfl
@[simp] theorem im_sub {d : ℕ} (u v : ComplexBallW120 d) : (u - v).im = u.im - v.im := rfl
@[simp] theorem re_smul {d : ℕ} (c : ℂ) (v : ComplexBallW120 d) :
    (c • v).re = c.re • v.re - c.im • v.im := rfl
@[simp] theorem im_smul {d : ℕ} (c : ℂ) (v : ComplexBallW120 d) :
    (c • v).im = c.im • v.re + c.re • v.im := rfl
@[simp] theorem re_real_smul {d : ℕ} (r : ℝ) (v : ComplexBallW120 d) : (r • v).re = r • v.re :=
  by change (((r : ℂ) • v.toComplex).ofLp.re) = _; exact Complexification.real_smul_re _ _
@[simp] theorem im_real_smul {d : ℕ} (r : ℝ) (v : ComplexBallW120 d) : (r • v).im = r • v.im :=
  by change (((r : ℂ) • v.toComplex).ofLp.im) = _; exact Complexification.real_smul_im _ _

theorem norm_sq_eq {d : ℕ} (v : ComplexBallW120 d) :
    ‖v‖ ^ 2 = ‖v.re‖ ^ 2 + ‖v.im‖ ^ 2 := WithLp.complexification_norm_sq_eq v.toComplex

end ComplexBallW120

end ComplexBallW120Sec

/-- Dual Sobolev space $H^{-1}(B(0, 1); \mathbb{C}) := (W^{1, 2}_0(B(0, 1); \mathbb{C}))^*$. -/
abbrev ComplexBallHMinusOne (d : ℕ) : Type := StrongDual ℂ (ComplexBallW120 d)

/-! ### Section 2: Complexified Continuous Linear Operators and Boundary Trace -/

section Operators

/-- Complexification of a bounded real linear operator `T : E →L[ℝ] F` on `L²` complexifications
`WithLp 2 (Complexification E) →L[ℂ] WithLp 2 (Complexification F)`, sending
`x + i y ↦ T x + i T y` with norm bound `‖complexifyCLM T z‖ ≤ ‖T‖ * ‖z‖`. -/
@[expose]
def complexifyCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    WithLp 2 (Complexification E) →L[ℂ] WithLp 2 (Complexification F) := T.complexifyL2

theorem complexifyCLM_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    complexifyCLM T = T.complexifyL2 := rfl

@[simp] theorem complexifyCLM_apply_re {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (complexifyCLM T z).ofLp.re = T z.ofLp.re := by
  rw [complexifyCLM_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

@[simp] theorem complexifyCLM_apply_im {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (complexifyCLM T z).ofLp.im = T z.ofLp.im := by
  rw [complexifyCLM_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

@[simp] theorem complexifyCLM_toLp_ofReal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x : E) :
    complexifyCLM T (WithLp.toLp 2 (Complexification.ofReal x)) =
      WithLp.toLp 2 (Complexification.ofReal (T x)) := T.complexifyL2_toLp_ofReal x

@[simp] theorem complexifyCLM_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    complexifyCLM (0 : E →L[ℝ] F) = 0 := ContinuousLinearMap.complexifyL2_zero
@[simp] theorem complexifyCLM_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S T : E →L[ℝ] F) :
    complexifyCLM (S + T) = complexifyCLM S + complexifyCLM T :=
      ContinuousLinearMap.complexifyL2_add S T
@[simp] theorem complexifyCLM_id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    complexifyCLM (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.complexifyL2_id
@[simp] theorem complexifyCLM_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (S : E →L[ℝ] F) :
    complexifyCLM (T.comp S) = (complexifyCLM T).comp (complexifyCLM S) :=
  ContinuousLinearMap.complexifyL2_comp T S

theorem norm_complexifyCLM_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (z : WithLp 2 (Complexification E)) :
    ‖complexifyCLM T z‖ ≤ ‖T‖ * ‖z‖ := by
  have h (x : E) : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq,
    complexifyCLM_apply_re, complexifyCLM_apply_im, mul_add]
  exact add_le_add (h z.ofLp.re) (h z.ofLp.im)

theorem opNorm_complexifyCLM_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) :
    ‖complexifyCLM T‖ = ‖T‖ := T.norm_complexifyL2

/-- Continuous `ℂ`-linear $L^2$ value projection `ComplexBallWkp d k →L[ℂ] BallL2Complex d`. -/
def complexBallValueL (d k : ℕ) : ComplexBallWkp d k →L[ℂ] BallL2Complex d :=
  (complexifyCLM (Wkp.valueL k)).comp (ComplexBallWkp.toComplexL d k)

theorem complexBallValueL_def (d k : ℕ) :
    complexBallValueL d k =
      (complexifyCLM (Wkp.valueL k)).comp (ComplexBallWkp.toComplexL d k) := by
  rw [complexBallValueL]

@[simp] theorem complexBallValueL_re {d k : ℕ} (u : ComplexBallWkp d k) :
    (complexBallValueL d k u).ofLp.re = Wkp.value k u.re := by
  change (complexifyCLM (Wkp.valueL k) u.toComplex).ofLp.re = _
  rw [complexifyCLM_apply_re, Wkp.valueL_apply]; rfl

@[simp] theorem complexBallValueL_im {d k : ℕ} (u : ComplexBallWkp d k) :
    (complexBallValueL d k u).ofLp.im = Wkp.value k u.im := by
  change (complexifyCLM (Wkp.valueL k) u.toComplex).ofLp.im = _
  rw [complexifyCLM_apply_im, Wkp.valueL_apply]; rfl

theorem norm_complexBallValueL_le (d k : ℕ) (u : ComplexBallWkp d k) :
    ‖complexBallValueL d k u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    ComplexBallWkp.norm_sq_eq, complexBallValueL_re, complexBallValueL_im]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (Wkp.norm_value_le k u.re) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (Wkp.norm_value_le k u.im) 2)

theorem complexBallValueL_injective (d k : ℕ) :
    Function.Injective (complexBallValueL d k) := fun u v huv ↦ by
  apply ComplexBallWkp.ext_re_im
  · have hre : (complexBallValueL d k u).ofLp.re = (complexBallValueL d k v).ofLp.re :=
      congrArg (fun z : BallL2Complex d ↦ z.ofLp.re) huv
    rw [complexBallValueL_re, complexBallValueL_re] at hre
    exact Wkp.ext k hre
  · have him : (complexBallValueL d k u).ofLp.im = (complexBallValueL d k v).ofLp.im :=
      congrArg (fun z : BallL2Complex d ↦ z.ofLp.im) huv
    rw [complexBallValueL_im, complexBallValueL_im] at him
    exact Wkp.ext k him

private def iterLowerOrderL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} :
    ∀ (k d₀ : ℕ), Wkp (volume : Measure E) Ω 2 (k + d₀) →L[ℝ] Wkp (volume : Measure E) Ω 2 k
  | _, 0 => ContinuousLinearMap.id ℝ _
  | k, d₀ + 1 => (iterLowerOrderL k d₀).comp (Wkp.lowerOrderL (k + d₀))

private lemma value_iterLowerOrderL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} :
    ∀ (k d₀ : ℕ) (u : Wkp (volume : Measure E) Ω 2 (k + d₀)),
      Wkp.value k (iterLowerOrderL k d₀ u) = Wkp.value (k + d₀) u
  | _, 0, _ => rfl
  | k, d₀ + 1, u => by
    change Wkp.value k (iterLowerOrderL k d₀ (Wkp.lowerOrderL (k + d₀) u)) =
      Wkp.value (k + d₀ + 1) u
    rw [value_iterLowerOrderL k d₀ _, Wkp.lowerOrderL_apply, ← Wkp.value_succ]

private lemma norm_iterLowerOrderL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} :
    ∀ (k d₀ : ℕ) (u : Wkp (volume : Measure E) Ω 2 (k + d₀)),
      ‖iterLowerOrderL (Ω := Ω) k d₀ u‖ ≤ ‖u‖
  | _, 0, _ => le_rfl
  | k, d₀ + 1, u =>
    (norm_iterLowerOrderL_le k d₀ _).trans <| by
      change ‖Wkp.lowerOrderL (k + d₀) u‖ ≤ ‖u‖
      rw [Wkp.lowerOrderL_apply]; exact Wkp.norm_lowerOrder_le (k + d₀) u

private def wkpCastCLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k₁ k₂ : ℕ}
    (h : k₁ = k₂) : Wkp (volume : Measure E) Ω 2 k₁ ≃L[ℝ] Wkp (volume : Measure E) Ω 2 k₂ := by
  subst h; exact ContinuousLinearEquiv.refl ℝ _

private lemma value_wkpCastCLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (u : Wkp (volume : Measure E) Ω 2 k₁) :
    Wkp.value k₂ (wkpCastCLE h u) = Wkp.value k₁ u := by subst h; rfl

private lemma norm_wkpCastCLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (u : Wkp (volume : Measure E) Ω 2 k₁) : ‖wkpCastCLE h u‖ = ‖u‖ := by subst h; rfl

/-- Real Sobolev order-lowering inclusion `Wkp volume (unitBallOpens d) 2 m →L[ℝ] Wkp ... k`
for `k ≤ m`. -/
def realWkpCastLEL (d : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 m →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k :=
  (iterLowerOrderL k (m - k)).comp (wkpCastCLE (Nat.add_sub_of_le hkm).symm).toContinuousLinearMap

theorem value_realWkpCastLEL (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 m) :
    Wkp.value k (realWkpCastLEL d hkm u) = Wkp.value m u := by
  rw [realWkpCastLEL]; dsimp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, value_iterLowerOrderL, value_wkpCastCLE]

theorem norm_realWkpCastLEL_le (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 m) :
    ‖realWkpCastLEL d hkm u‖ ≤ ‖u‖ := by
  rw [realWkpCastLEL]; dsimp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe]
  exact (norm_iterLowerOrderL_le k (m - k) _).trans_eq (norm_wkpCastCLE _ u)

theorem realWkpCastLEL_refl (d k : ℕ) :
    realWkpCastLEL d (le_refl k) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun u ↦ Wkp.ext k (value_realWkpCastLEL d (le_refl k) u)

theorem realWkpCastLEL_comp (d : ℕ) {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (realWkpCastLEL d hkl).comp (realWkpCastLEL d hlm) = realWkpCastLEL d (hkl.trans hlm) := by
  ext1 u; apply Wkp.ext k
  rw [ContinuousLinearMap.comp_apply, value_realWkpCastLEL, value_realWkpCastLEL,
    value_realWkpCastLEL]

/-- Continuous `ℂ`-linear Sobolev order-lowering inclusion
`ComplexBallWkp d m →L[ℂ] ComplexBallWkp d k` for `k ≤ m`. -/
def complexBallCastLEL (d : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    ComplexBallWkp d m →L[ℂ] ComplexBallWkp d k :=
  (ComplexBallWkp.ofComplexL d k).comp
    ((complexifyCLM (realWkpCastLEL d hkm)).comp (ComplexBallWkp.toComplexL d m))

theorem complexBallCastLEL_def (d : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    complexBallCastLEL d hkm = (ComplexBallWkp.ofComplexL d k).comp
      ((complexifyCLM (realWkpCastLEL d hkm)).comp (ComplexBallWkp.toComplexL d m)) := by
  rw [complexBallCastLEL]

@[simp] theorem complexBallCastLEL_re {d k m : ℕ} (hkm : k ≤ m) (u : ComplexBallWkp d m) :
    (complexBallCastLEL d hkm u).re = realWkpCastLEL d hkm u.re := by
  change (complexifyCLM (realWkpCastLEL d hkm) u.toComplex).ofLp.re = _
  rw [complexifyCLM_apply_re]; rfl

@[simp] theorem complexBallCastLEL_im {d k m : ℕ} (hkm : k ≤ m) (u : ComplexBallWkp d m) :
    (complexBallCastLEL d hkm u).im = realWkpCastLEL d hkm u.im := by
  change (complexifyCLM (realWkpCastLEL d hkm) u.toComplex).ofLp.im = _
  rw [complexifyCLM_apply_im]; rfl

@[simp] theorem complexBallCastLEL_refl (d k : ℕ) :
    complexBallCastLEL d (le_refl k) = ContinuousLinearMap.id ℂ (ComplexBallWkp d k) := by
  ext1 u; apply ComplexBallWkp.ext_re_im <;> simp [realWkpCastLEL_refl]

theorem complexBallCastLEL_comp (d : ℕ) {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (complexBallCastLEL d hkl).comp (complexBallCastLEL d hlm) =
      complexBallCastLEL d (hkl.trans hlm) := by
  ext1 u; apply ComplexBallWkp.ext_re_im
  · rw [ContinuousLinearMap.comp_apply, complexBallCastLEL_re, complexBallCastLEL_re,
      complexBallCastLEL_re, ← ContinuousLinearMap.comp_apply, realWkpCastLEL_comp]
  · rw [ContinuousLinearMap.comp_apply, complexBallCastLEL_im, complexBallCastLEL_im,
      complexBallCastLEL_im, ← ContinuousLinearMap.comp_apply, realWkpCastLEL_comp]

theorem norm_complexBallCastLEL_le (d : ℕ) {k m : ℕ} (hkm : k ≤ m) (u : ComplexBallWkp d m) :
    ‖complexBallCastLEL d hkm u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ComplexBallWkp.norm_sq_eq,
    ComplexBallWkp.norm_sq_eq, complexBallCastLEL_re, complexBallCastLEL_im]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_realWkpCastLEL_le d hkm u.re) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_realWkpCastLEL_le d hkm u.im) 2)

/-- Continuous `ℂ`-linear first-order projection
`ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallW12 d`. -/
def complexBallFirstOrderL (d k : ℕ) : ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallW12 d :=
  (ComplexBallW12.ofComplexL d).comp
    ((complexifyCLM (Wkp.firstOrderL k)).comp (ComplexBallWkp.toComplexL d (k + 1)))

theorem complexBallFirstOrderL_def (d k : ℕ) :
    complexBallFirstOrderL d k = (ComplexBallW12.ofComplexL d).comp
      ((complexifyCLM (Wkp.firstOrderL k)).comp (ComplexBallWkp.toComplexL d (k + 1))) := by
  rw [complexBallFirstOrderL]

@[simp] theorem complexBallFirstOrderL_re {d k : ℕ} (u : ComplexBallWkp d (k + 1)) :
    (complexBallFirstOrderL d k u).re = Wkp.firstOrder k u.re := by
  change (complexifyCLM (Wkp.firstOrderL k) u.toComplex).ofLp.re = _
  rw [complexifyCLM_apply_re, Wkp.firstOrderL_apply]; rfl

@[simp] theorem complexBallFirstOrderL_im {d k : ℕ} (u : ComplexBallWkp d (k + 1)) :
    (complexBallFirstOrderL d k u).im = Wkp.firstOrder k u.im := by
  change (complexifyCLM (Wkp.firstOrderL k) u.toComplex).ofLp.im = _
  rw [complexifyCLM_apply_im, Wkp.firstOrderL_apply]; rfl

private lemma wkpLineDerivL_lowerOrder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (k : ℕ) (v : E) (u : Wkp (volume : Measure E) Ω 2 (k + 2)) :
    Wkp.lowerOrder k (Wkp.lineDerivL v (k + 1) u) =
      Wkp.lineDerivL v k (Wkp.lowerOrder (k + 1) u) := by
  symm; refine Wkp.lineDerivL_eq_of_hasWeakLineDerivOn ?_
  simpa only [← Wkp.value_succ] using Wkp.hasWeakLineDerivOn_lineDerivL v (k + 1) u

private lemma wkpLineDerivL_zero_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (v : E) (u : Wkp (volume : Measure E) Ω 2 1) :
    (Wkp.lineDerivL v 0 u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ := by
  have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := Ω) (p := 2) v 0 u
  have h2 : HasWeakLineDerivOn volume Ω (W1p.value u) (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v
  rw [Wkp.value_zero, Wkp.value_one u] at h1; exact h1.ae_eq h2

private def contractIterGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.mkContinuous
      { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      ‖v‖ fun A ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact ((ContinuousLinearMap.adjoint A).le_opNorm v).trans_eq
          (by rw [ContinuousLinearMap.adjoint.norm_map, mul_comm])
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractIterGrad v j)

private lemma contractIterGrad_zero_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (A : E →L[ℝ] E) :
    contractIterGrad v 0 A = ContinuousLinearMap.adjoint A v := by
  rw [contractIterGrad, LinearMap.mkContinuous_apply]; rfl

private lemma contractIterGrad_succ_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (j : ℕ)
    (A : IteratedGradient E (j + 2)) (h : E) :
    contractIterGrad v (j + 1) A h = contractIterGrad v j (A h) := by
  rw [contractIterGrad, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]

private theorem opNorm_contractIterGrad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    ∀ j : ℕ, ‖contractIterGrad v j‖ ≤ ‖v‖
  | 0 => LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
  | j + 1 => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun A ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg v) (norm_nonneg A)) fun h ↦ by
        rw [contractIterGrad_succ_apply]
        calc ‖contractIterGrad v j (A h)‖
            ≤ ‖contractIterGrad v j‖ * ‖A h‖ := (contractIterGrad v j).le_opNorm (A h)
          _ ≤ ‖v‖ * (‖A‖ * ‖h‖) :=
              mul_le_mul (opNorm_contractIterGrad_le v j) (A.le_opNorm h) (norm_nonneg _)
                (norm_nonneg v)
          _ = (‖v‖ * ‖A‖) * ‖h‖ := (mul_assoc _ _ _).symm

private theorem iteratedGradient_wkpLineDerivL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (v : E) : ∀ (k : ℕ) (u : Wkp (volume : Measure E) Ω 2 (k + 2)),
      Wkp.iteratedGradient k (Wkp.lineDerivL v (k + 1) u) =
        (contractIterGrad v k).compLp (Wkp.iteratedGradient (k + 1) u)
  | 0, u => Lp.ext <| by
      have hval_ae : (Wkp.value 1 (Wkp.lineDerivL v 1 u) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
          ((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) : E → ℝ) := by
        have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := Ω) (p := 2) v 1 u
        have h2 : HasWeakLineDerivOn (volume : Measure E) Ω (Wkp.value 1 (Wkp.lowerOrder 1 u))
            (((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) :
              Lp ℝ 2 _) : E → ℝ) v := by
          refine ((Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn
            v).congr_ae_deriv ?_
          filter_upwards [(innerSL ℝ v).coeFn_compLp
            (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))] with x hx
          rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
        rw [Wkp.value_succ 1 u] at h1; exact h1.ae_eq h2
      have hd2 : HasWeakFDerivOn (volume : Measure E) Ω (Wkp.value 1 (Wkp.lineDerivL v 1 u))
          (fun x ↦ innerSL ℝ
            (((contractIterGrad v 0).compLp (Wkp.iteratedGradient 1 u) : Lp E 2 _) x)) := by
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp
          (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [(innerSL ℝ v).coeFn_compLp
            (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)), hval_ae] with x hx1 hx2; rw [hx2, hx1]
        · filter_upwards [(contractIterGrad v 0).coeFn_compLp (Wkp.iteratedGradient 1 u)]
            with x hx
          ext h; rw [hx, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            contractIterGrad_zero_apply]
          exact (ContinuousLinearMap.adjoint_inner_left (Wkp.iteratedGradient 1 u x) h v).symm
      filter_upwards [(Wkp.hasWeakFDerivOn_value (Wkp.lineDerivL v 1 u)).ae_eq hd2] with x hx
      exact innerSL_inj.mp hx
  | k + 1, u => Lp.ext <| by
      have hlow : Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (Wkp.lineDerivL v (k + 2) u)) =
          (contractIterGrad v k).compLp
            (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u)) := by
        rw [wkpLineDerivL_lowerOrder]
        exact iteratedGradient_wkpLineDerivL v k (Wkp.lowerOrder (k + 2) u)
      have hd2 : HasWeakFDerivOn (volume : Measure E) Ω
          (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (Wkp.lineDerivL v (k + 2) u)))
          ((contractIterGrad v (k + 1)).compLp (Wkp.iteratedGradient (k + 2) u)) := by
        rw [hlow]
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
          (contractIterGrad v k)).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [(contractIterGrad v k).coeFn_compLp
            (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u))] with x hx; exact hx.symm
        · filter_upwards [(contractIterGrad v (k + 1)).coeFn_compLp
            (Wkp.iteratedGradient (k + 2) u)] with x hx
          ext h; rw [hx, ContinuousLinearMap.comp_apply, contractIterGrad_succ_apply]
      exact (Wkp.hasWeakFDerivOn_iteratedGradient k (Wkp.lineDerivL v (k + 2) u)).ae_eq hd2

private theorem norm_wkpLineDerivL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} (v : E) :
    ∀ (k : ℕ) (u : Wkp (volume : Measure E) Ω 2 (k + 1)), ‖Wkp.lineDerivL v k u‖ ≤ ‖v‖ * ‖u‖
  | 0, u => by
      have heq : Wkp.lineDerivL v 0 u = (innerSL ℝ v).compLp (W1p.gradient u) := Lp.ext <| by
        filter_upwards [wkpLineDerivL_zero_ae v u,
          (innerSL ℝ v).coeFn_compLp (W1p.gradient u)] with x hx1 hx2
        rw [hx1, hx2, innerSL_apply_apply, real_inner_comm]
      rw [heq]
      refine (ContinuousLinearMap.norm_compLp_le (innerSL ℝ v) (W1p.gradient u)).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (norm_nonneg v)
  | k + 1, u => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1),
        mul_add, wkpLineDerivL_lowerOrder, iteratedGradient_wkpLineDerivL]
      have hlow : ‖Wkp.lineDerivL v k (Wkp.lowerOrder (k + 1) u)‖ ^ 2 ≤
          ‖v‖ ^ 2 * ‖Wkp.lowerOrder (k + 1) u‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_wkpLineDerivL_le v k (Wkp.lowerOrder (k + 1) u)) 2
      have hgrad : ‖(contractIterGrad v k).compLp (Wkp.iteratedGradient (k + 1) u)‖ ≤
          ‖v‖ * ‖Wkp.iteratedGradient (k + 1) u‖ :=
        (ContinuousLinearMap.norm_compLp_le _ _).trans
          (mul_le_mul_of_nonneg_right (opNorm_contractIterGrad_le v k) (norm_nonneg _))
      exact add_le_add hlow (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hgrad 2)

/-- Continuous `ℂ`-linear `j`-th coordinate weak partial derivative
`∂_{x_j} : ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallWkp d k`. -/
def complexBallPartialDerivL (d k : ℕ) (j : Fin (d + 1)) :
    ComplexBallWkp d (k + 1) →L[ℂ] ComplexBallWkp d k :=
  (ComplexBallWkp.ofComplexL d k).comp
    ((complexifyCLM (Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) k)).comp
      (ComplexBallWkp.toComplexL d (k + 1)))

theorem complexBallPartialDerivL_def (d k : ℕ) (j : Fin (d + 1)) :
    complexBallPartialDerivL d k j =
      (ComplexBallWkp.ofComplexL d k).comp
        ((complexifyCLM (Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) k)).comp
          (ComplexBallWkp.toComplexL d (k + 1))) := by
  rw [complexBallPartialDerivL]

theorem complexBallPartialDerivL_re {d k : ℕ} (j : Fin (d + 1)) (u : ComplexBallWkp d (k + 1)) :
    (complexBallPartialDerivL d k j u).re =
      Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) k u.re := by
  change (complexifyCLM _ u.toComplex).ofLp.re = _; rw [complexifyCLM_apply_re]; rfl

theorem complexBallPartialDerivL_im {d k : ℕ} (j : Fin (d + 1)) (u : ComplexBallWkp d (k + 1)) :
    (complexBallPartialDerivL d k j u).im =
      Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) k u.im := by
  change (complexifyCLM _ u.toComplex).ofLp.im = _; rw [complexifyCLM_apply_im]; rfl

theorem norm_complexBallPartialDerivL_le (d k : ℕ) (j : Fin (d + 1))
    (u : ComplexBallWkp d (k + 1)) :
    ‖complexBallPartialDerivL d k j u‖ ≤ ‖u‖ := by
  have hv : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  have hT : ‖Wkp.lineDerivL (mu := volume) (Omega := unitBallOpens d) (p := 2)
      (EuclideanSpace.single j (1 : ℝ)) k‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa only [hv, one_mul] using
        norm_wkpLineDerivL_le (Ω := unitBallOpens d) (EuclideanSpace.single j (1 : ℝ)) k w
  calc ‖complexBallPartialDerivL d k j u‖
      = ‖complexifyCLM (Wkp.lineDerivL (mu := volume) (Omega := unitBallOpens d) (p := 2)
          (EuclideanSpace.single j (1 : ℝ)) k) u.toComplex‖ := rfl
    _ ≤ _ := norm_complexifyCLM_apply_le _ u.toComplex
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Continuous real weak Laplacian `W^{2,2}(B_d; ℝ) →L[ℝ] L²(B_d; ℝ)`, defined as the
pointwise trace of the second-order iterated weak gradient. -/
def realBallWeakLaplacianL (d : ℕ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin (d + 1)))).compLpL 2
    (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))))).comp
    (Wkp.iteratedGradientL 1)

theorem realBallWeakLaplacianL_def (d : ℕ) :
    realBallWeakLaplacianL d =
      ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin (d + 1)))).compLpL 2
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))))).comp
        (Wkp.iteratedGradientL 1) := by
  rw [realBallWeakLaplacianL]

theorem realBallWeakLaplacianL_apply_ae (d : ℕ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 2) :
    (realBallWeakLaplacianL d u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (d + 1)))
        (Wkp.iteratedGradient 1 u x) := by
  rw [realBallWeakLaplacianL_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [(TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin (d + 1)))).coeFn_compLpL
    (Wkp.iteratedGradient 1 u)] with x hx
  simpa only [TauCeti.traceCLM_apply] using hx

theorem realBallWeakLaplacianL_ae_eq_of_contDiffOn (d : ℕ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 2)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hf : ContDiffOn ℝ 2 f (unitBallOpens d))
    (hu : (Wkp.value 2 u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))] f) :
    (realBallWeakLaplacianL d u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      Laplacian.laplacian f := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [realBallWeakLaplacianL_apply_ae d u,
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hf hu,
    ae_restrict_mem (unitBallOpens d).isOpen.measurableSet] with x h1 h2 hx
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt ((unitBallOpens d).isOpen.mem_nhds hx)).fderiv_right (m := (1 : ℕ))
      (by norm_num)).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (_root_.gradient f) x := by
    rw [show _root_.gradient f = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) from
      rfl]
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt).comp x hdf
  rw [h1, h2, iteratedGradientChain_succ, iteratedGradientChain_zero,
    LinearMap.trace_eq_sum_inner _ b, laplacian_eq_sum_fderiv_fderiv_apply b hdf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : (⇑(innerSL ℝ (b i)) ∘ _root_.gradient f) = fun y ↦ fderiv ℝ f y (b i) := by
    ext y
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm, inner_gradient_left]
  have hder := (innerSL ℝ (b i)).hasFDerivAt.comp x hgd.hasFDerivAt
  rw [hfn] at hder
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i)) hder.fderiv).symm

/-- Continuous `ℂ`-linear weak Laplacian
`Δ = ∑_{j} ∂_{x_j}² : ComplexBallWkp d (k + 2) →L[ℂ] ComplexBallWkp d k`. -/
def complexBallLaplacianL (d k : ℕ) : ComplexBallWkp d (k + 2) →L[ℂ] ComplexBallWkp d k :=
  ∑ j : Fin (d + 1), (complexBallPartialDerivL d k j).comp (complexBallPartialDerivL d (k + 1) j)

theorem complexBallLaplacianL_def (d k : ℕ) :
    complexBallLaplacianL d k = ∑ j : Fin (d + 1),
      (complexBallPartialDerivL d k j).comp (complexBallPartialDerivL d (k + 1) j) := by
  rw [complexBallLaplacianL]

theorem norm_complexBallLaplacianL_le (d k : ℕ) (u : ComplexBallWkp d (k + 2)) :
    ‖complexBallLaplacianL d k u‖ ≤ (d + 1 : ℝ) * ‖u‖ := by
  rw [complexBallLaplacianL_def, FunLike.coe_sum, Finset.sum_apply]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦
    (norm_complexBallPartialDerivL_le d k j _).trans
      (norm_complexBallPartialDerivL_le d _ j u)).trans_eq (by simp)

private theorem realSumSecondPartials_eq_realBallWeakLaplacianL (d : ℕ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 2) :
    (∑ j : Fin (d + 1), Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) 0
      (Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) 1 u)) = realBallWeakLaplacianL d u := by
  let Ω := unitBallOpens d
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hb : ∀ j : Fin (d + 1), b j = EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
    ext i; simp [b, EuclideanSpace.basisFun_apply]
  have hterm : ∀ j : Fin (d + 1),
      (Wkp.lineDerivL (mu := volume) (Omega := Ω) (p := 2) (EuclideanSpace.single j (1 : ℝ)) 0
        (Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) 1 u) :
          EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ ⟪b j, Wkp.iteratedGradient 1 u x (b j)⟫_ℝ := fun j ↦ by
    set e := EuclideanSpace.single j (1 : ℝ)
    filter_upwards [wkpLineDerivL_zero_ae (Ω := Ω) e (Wkp.lineDerivL e 1 u),
      (contractIterGrad e 0).coeFn_compLp (Wkp.iteratedGradient 1 u)] with x hx1 hx2
    rw [hx1, ← Wkp.iteratedGradient_zero, iteratedGradient_wkpLineDerivL e 0 u, hx2,
      contractIterGrad_zero_apply, hb j]
    exact ContinuousLinearMap.adjoint_inner_left (Wkp.iteratedGradient 1 u x) e e
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin (d + 1) ↦
      Wkp.lineDerivL (mu := volume) (Omega := Ω) (p := 2) (EuclideanSpace.single j (1 : ℝ)) 0
        (Wkp.lineDerivL (EuclideanSpace.single j (1 : ℝ)) 1 u)),
    ae_all_iff.mpr hterm, realBallWeakLaplacianL_apply_ae d u] with x hsum hj htr
  rw [hsum, htr, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun j _ ↦ hj j

/-- At order `k = 0`, `complexBallLaplacianL d 0` agrees with the complexified trace-Hessian weak
Laplacian `realBallWeakLaplacianL d`. -/
theorem complexBallLaplacianL_zero_eq_weakLaplacian (d : ℕ) (u : ComplexBallWkp d 2) :
    complexBallLaplacianL d 0 u = ComplexBallWkp.ofComplexL d 0
      (complexifyCLM (realBallWeakLaplacianL d) (ComplexBallWkp.toComplexL d 2 u)) := by
  let reAdd : ComplexBallWkp d 0 →+
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 0 :=
    ⟨⟨ComplexBallWkp.re, rfl⟩, fun _ _ ↦ rfl⟩
  let imAdd : ComplexBallWkp d 0 →+
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 0 :=
    ⟨⟨ComplexBallWkp.im, rfl⟩, fun _ _ ↦ rfl⟩
  apply ComplexBallWkp.ext_re_im
  · change reAdd (complexBallLaplacianL d 0 u) =
      (complexifyCLM (realBallWeakLaplacianL d) u.toComplex).ofLp.re
    rw [complexifyCLM_apply_re, complexBallLaplacianL_def, FunLike.coe_sum, Finset.sum_apply,
      map_sum]; simp_rw [ContinuousLinearMap.comp_apply]
    change ∑ j, (complexBallPartialDerivL d 0 j (complexBallPartialDerivL d 1 j u)).re = _
    simp_rw [complexBallPartialDerivL_re]
    exact realSumSecondPartials_eq_realBallWeakLaplacianL d u.re
  · change imAdd (complexBallLaplacianL d 0 u) =
      (complexifyCLM (realBallWeakLaplacianL d) u.toComplex).ofLp.im
    rw [complexifyCLM_apply_im, complexBallLaplacianL_def, FunLike.coe_sum, Finset.sum_apply,
      map_sum]; simp_rw [ContinuousLinearMap.comp_apply]
    change ∑ j, (complexBallPartialDerivL d 0 j (complexBallPartialDerivL d 1 j u)).im = _
    simp_rw [complexBallPartialDerivL_im]
    exact realSumSecondPartials_eq_realBallWeakLaplacianL d u.im

/-- Multiplication by the imaginary unit `I` as a continuous `ℂ`-linear operator on
`WithLp 2 (Complexification E)`. -/
@[expose] def complexifyMulIL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (Complexification E) →L[ℂ] WithLp 2 (Complexification E) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ Complex.I • z, map_add' := fun z w ↦ smul_add Complex.I z w
      map_smul' := fun c z ↦ smul_comm Complex.I c z }
    1 fun z ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]; simp [add_comm]

@[simp] theorem complexifyMulIL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : WithLp 2 (Complexification E)) : complexifyMulIL E z = Complex.I • z := rfl

private theorem complexBallSmoothSMulL_re_im_aux (d k : ℕ)
    (Mre Mim : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k)
    (u : ComplexBallWkp d k) :
    ((complexifyCLM Mre + (complexifyMulIL _).comp (complexifyCLM Mim)) u.toComplex).ofLp.re =
      Mre u.re - Mim u.im ∧
    ((complexifyCLM Mre + (complexifyMulIL _).comp (complexifyCLM Mim)) u.toComplex).ofLp.im =
      Mim u.re + Mre u.im := by
  have h1 := complexifyCLM_apply_re Mre u.toComplex
  have h2 := complexifyCLM_apply_im Mre u.toComplex
  have h3 := complexifyCLM_apply_re Mim u.toComplex
  have h4 := complexifyCLM_apply_im Mim u.toComplex
  refine ⟨Wkp.ext k ?_, Wkp.ext k ?_⟩
  · change Wkp.value k ((complexifyCLM Mre u.toComplex).ofLp.re +
      (Complex.I.re • (complexifyCLM Mim u.toComplex).ofLp.re -
        Complex.I.im • (complexifyCLM Mim u.toComplex).ofLp.im)) = Wkp.value k (Mre u.re - Mim u.im)
    simp_rw [← Wkp.valueL_apply]; simp only [map_add, map_sub, map_neg, h1, h3, h4,
      Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub]; rw [sub_eq_add_neg]; rfl
  · change Wkp.value k ((complexifyCLM Mre u.toComplex).ofLp.im +
      (Complex.I.im • (complexifyCLM Mim u.toComplex).ofLp.re +
        Complex.I.re • (complexifyCLM Mim u.toComplex).ofLp.im)) = Wkp.value k (Mim u.re + Mre u.im)
    simp_rw [← Wkp.valueL_apply]; simp only [map_add, h2, h3, h4, Complex.I_re, Complex.I_im,
      zero_smul, one_smul, add_zero]; exact add_comm _ _

private def realBallSmoothSMulL (d k : ℕ) {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k :=
  Wkp.contDiffOnSMulL (mu := volume) (Omega := unitBallOpens d) (p := 2) uniqueDiffOn_univ
    isBounded_ball.isCompact_closure (subset_univ _) k hφ.contDiffOn

private lemma realBallSmoothSMulL_value_ae (d k : ℕ) {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k) :
    (Wkp.value k (realBallSmoothSMulL d k hφ u) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ φ x * Wkp.value k u x :=
  Wkp.value_contDiffOnSMulL_ae (mu := volume) (Omega := unitBallOpens d) (p := 2)
    uniqueDiffOn_univ isBounded_ball.isCompact_closure (subset_univ _) k hφ.contDiffOn u

/-- Multiplication by a globally smooth complex-valued multiplier `ψ : ℝ^{d+1} → ℂ` on
`ComplexBallWkp d k` as a continuous `ℂ`-linear endomorphism. -/
def complexBallSmoothSMulL (d k : ℕ) {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) : ComplexBallWkp d k →L[ℂ] ComplexBallWkp d k :=
  (ComplexBallWkp.ofComplexL d k).comp <|
    (complexifyCLM (realBallSmoothSMulL d k (Complex.reCLM.contDiff.comp hψ)) +
    (complexifyMulIL _).comp
      (complexifyCLM (realBallSmoothSMulL d k (Complex.imCLM.contDiff.comp hψ)))).comp
    (ComplexBallWkp.toComplexL d k)

private lemma coeFn_complexLpEquivComplexification_symm {α : Type*} [MeasurableSpace α]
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
  rw [h1, Pi.add_apply, h2, h3]; simp [Complex.real_smul, mul_comm Complex.I]

private lemma complex_mul_pair_eq (z : ℂ) (a b : ℝ) :
    ((z.re * a - z.im * b : ℝ) : ℂ) + I * ((z.im * a + z.re * b : ℝ) : ℂ) =
      z * ((a : ℂ) + I * (b : ℂ)) := by
  have hcd : (a : ℂ) + I * (b : ℂ) = ⟨a, b⟩ := Complex.ext (by simp) (by simp)
  rw [hcd]; exact Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im]; ring)

theorem complexBallSmoothSMulL_value_ae (d k : ℕ) {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (u : ComplexBallWkp d k) :
    (ballL2ComplexEquivLp d).symm (complexBallValueL d k (complexBallSmoothSMulL d k hψ u))
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ ψ x * (ballL2ComplexEquivLp d).symm (complexBallValueL d k u) x := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
  let Mre := realBallSmoothSMulL d k (Complex.reCLM.contDiff.comp hψ)
  let Mim := realBallSmoothSMulL d k (Complex.imCLM.contDiff.comp hψ)
  let w := complexBallSmoothSMulL d k hψ u
  obtain ⟨hw_re, hw_im⟩ := complexBallSmoothSMulL_re_im_aux d k Mre Mim u
  have hvsub : Wkp.value k w.re = Wkp.value k (Mre u.re) - Wkp.value k (Mim u.im) := by
    rw [show w.re = Mre u.re - Mim u.im from hw_re, ← Wkp.valueL_apply, map_sub,
      Wkp.valueL_apply, Wkp.valueL_apply]
  have hvadd : Wkp.value k w.im = Wkp.value k (Mim u.re) + Wkp.value k (Mre u.im) := by
    rw [show w.im = Mim u.re + Mre u.im from hw_im, Wkp.value_add]
  rw [ballL2ComplexEquivLp_def]
  filter_upwards [coeFn_complexLpEquivComplexification_symm μ (complexBallValueL d k w),
    coeFn_complexLpEquivComplexification_symm μ (complexBallValueL d k u),
    Lp.coeFn_sub (Wkp.value k (Mre u.re)) (Wkp.value k (Mim u.im)),
    Lp.coeFn_add (Wkp.value k (Mim u.re)) (Wkp.value k (Mre u.im)),
    realBallSmoothSMulL_value_ae d k (Complex.reCLM.contDiff.comp hψ) u.re,
    realBallSmoothSMulL_value_ae d k (Complex.imCLM.contDiff.comp hψ) u.im,
    realBallSmoothSMulL_value_ae d k (Complex.imCLM.contDiff.comp hψ) u.re,
    realBallSmoothSMulL_value_ae d k (Complex.reCLM.contDiff.comp hψ) u.im]
    with x hzw hzu hsub hadd hrr hii hir hri
  rw [hzw, hzu, complexBallValueL_re, complexBallValueL_im, complexBallValueL_re,
    complexBallValueL_im, hvsub, hvadd, hsub, hadd, Pi.sub_apply, Pi.add_apply,
    hrr, hii, hir, hri]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  exact complex_mul_pair_eq (ψ x) _ _

private lemma norm_wkpFirstOrderL_zero {d : ℕ}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 1) :
    ‖Wkp.firstOrderL (mu := volume) (Omega := unitBallOpens d) (p := 2) 0 u‖ = ‖u‖ := by
  rw [Wkp.firstOrderL_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (Wkp.firstOrder 0 u)]
  have hv : Wkp.lowerOrder 0 u = W1p.value (Wkp.firstOrder 0 u) :=
    (Wkp.value_zero _).symm.trans ((Wkp.value_succ 0 u).symm.trans (Wkp.value_firstOrder 0 u).symm)
  have hg : Wkp.iteratedGradient 0 u = W1p.gradient (Wkp.firstOrder 0 u) := Lp.ext <| by
    filter_upwards [(Wkp.hasWeakFDerivOn_value u).ae_eq
      ((W1p.hasWeakFDerivOn (Wkp.firstOrder 0 u)).congr_ae (by
        filter_upwards with _; rw [Wkp.value_firstOrder 0 u]))] with x hx
    exact innerSL_inj.mp hx
  rw [hv, hg]

private def wkpOneEquivW1p (d : ℕ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 1 ≃ₗᵢ[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 where
  toFun := Wkp.firstOrderL 0
  invFun := fun u : W1p volume (unitBallOpens d) 2 ↦
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 1)
  map_add' := (Wkp.firstOrderL 0).map_add; map_smul' := (Wkp.firstOrderL 0).map_smul
  left_inv u := Wkp.ext 1 <|
    (Wkp.value_one ((Wkp.firstOrderL (mu := volume) (Omega := unitBallOpens d) (p := 2) 0 u :
      W1p volume (unitBallOpens d) 2))).trans <|
      (congrArg W1p.value (Wkp.firstOrderL_apply 0 u)).trans (Wkp.value_firstOrder 0 u)
  right_inv u := W1p.ext_value <|
    (congrArg W1p.value (Wkp.firstOrderL_apply 0
      (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 1))).trans <|
      (Wkp.value_firstOrder 0 (u : Wkp volume (unitBallOpens d) 2 1)).trans (Wkp.value_one u)
  norm_map' := norm_wkpFirstOrderL_zero

private lemma firstOrder_zero_wkpOneEquivW1p_symm {d : ℕ}
    (x : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    Wkp.firstOrder 0 ((wkpOneEquivW1p d).symm x) = x := by
  have h := (wkpOneEquivW1p d).apply_symm_apply x
  change Wkp.firstOrderL 0 ((wkpOneEquivW1p d).symm x) = x at h
  rwa [Wkp.firstOrderL_apply] at h

/-- Canonical `ℂ`-linear isometric equivalence between `ComplexBallWkp d 1` and
`ComplexBallW12 d`. -/
def complexBallWkpOneEquivW12 (d : ℕ) : ComplexBallWkp d 1 ≃ₗᵢ[ℂ] ComplexBallW12 d where
  toFun := complexBallFirstOrderL d 0
  invFun z := ComplexBallWkp.ofPair ((wkpOneEquivW1p d).symm z.re) ((wkpOneEquivW1p d).symm z.im)
  map_add' := (complexBallFirstOrderL d 0).map_add
  map_smul' := (complexBallFirstOrderL d 0).map_smul
  left_inv u := by
    apply ComplexBallWkp.ext_re_im
    · change (wkpOneEquivW1p d).symm (complexBallFirstOrderL d 0 u).re = u.re
      rw [complexBallFirstOrderL_re, ← Wkp.firstOrderL_apply]
      exact (wkpOneEquivW1p d).symm_apply_apply u.re
    · change (wkpOneEquivW1p d).symm (complexBallFirstOrderL d 0 u).im = u.im
      rw [complexBallFirstOrderL_im, ← Wkp.firstOrderL_apply]
      exact (wkpOneEquivW1p d).symm_apply_apply u.im
  right_inv z := by
    apply ComplexBallW12.ext_re_im
    · rw [complexBallFirstOrderL_re, ComplexBallWkp.re_ofPair]
      exact firstOrder_zero_wkpOneEquivW1p_symm z.re
    · rw [complexBallFirstOrderL_im, ComplexBallWkp.im_ofPair]
      exact firstOrder_zero_wkpOneEquivW1p_symm z.im
  norm_map' u := by
    change ‖complexBallFirstOrderL d 0 u‖ = ‖u‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hre : ‖(complexBallFirstOrderL d 0 u).re‖ = ‖u.re‖ := by
      rw [complexBallFirstOrderL_re, ← Wkp.firstOrderL_apply]; exact (wkpOneEquivW1p d).norm_map _
    have him : ‖(complexBallFirstOrderL d 0 u).im‖ = ‖u.im‖ := by
      rw [complexBallFirstOrderL_im, ← Wkp.firstOrderL_apply]; exact (wkpOneEquivW1p d).norm_map _
    rw [ComplexBallW12.norm_sq_eq, hre, him, ComplexBallWkp.norm_sq_eq]

theorem complexBallWkpOneEquivW12_apply {d : ℕ} (u : ComplexBallWkp d 1) :
    complexBallWkpOneEquivW12 d u = complexBallFirstOrderL d 0 u := by
      rw [complexBallWkpOneEquivW12]; rfl
theorem firstOrder_complexBallWkpOneEquivW12_symm_re {d : ℕ} (z : ComplexBallW12 d) :
    Wkp.firstOrder 0 ((complexBallWkpOneEquivW12 d).symm z).re = z.re :=
  firstOrder_zero_wkpOneEquivW1p_symm z.re
theorem firstOrder_complexBallWkpOneEquivW12_symm_im {d : ℕ} (z : ComplexBallW12 d) :
    Wkp.firstOrder 0 ((complexBallWkpOneEquivW12 d).symm z).im = z.im :=
  firstOrder_zero_wkpOneEquivW1p_symm z.im
theorem value_complexBallWkpOneEquivW12_symm_re {d : ℕ} (z : ComplexBallW12 d) :
    Wkp.value 1 ((complexBallWkpOneEquivW12 d).symm z).re = W1p.value z.re := by
      rw [Wkp.value_one]; rfl
theorem value_complexBallWkpOneEquivW12_symm_im {d : ℕ} (z : ComplexBallW12 d) :
    Wkp.value 1 ((complexBallWkpOneEquivW12 d).symm z).im = W1p.value z.im := by
      rw [Wkp.value_one]; rfl

section W120InclSec

private def rawW1p0SubtypeL (d : ℕ) :
    W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 :=
  { toFun := fun v ↦ v.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_subtype_val }

private def rawW120InclL (d : ℕ) :
    WithLp 2 (Complexification
      (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) →L[ℂ]
    WithLp 2 (Complexification
      (W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2)) :=
  complexifyCLM (rawW1p0SubtypeL d)

/-- Canonical isometric `ℂ`-linear inclusion
`ComplexBallW120 d →L[ℂ] ComplexBallW12 d` of zero-trace ball Sobolev functions. -/
def complexBallW120InclL (d : ℕ) : ComplexBallW120 d →L[ℂ] ComplexBallW12 d :=
  (ComplexBallW12.ofComplexL d).comp ((rawW120InclL d).comp (ComplexBallW120.toComplexL d))

@[simp] theorem complexBallW120InclL_re {d : ℕ} (v : ComplexBallW120 d) :
    (complexBallW120InclL d v).re = (v.re : W1p volume (unitBallOpens d) 2) := by
  change (complexifyCLM (rawW1p0SubtypeL d) v.toComplex).ofLp.re = _
  rw [complexifyCLM_apply_re]; rfl

@[simp] theorem complexBallW120InclL_im {d : ℕ} (v : ComplexBallW120 d) :
    (complexBallW120InclL d v).im = (v.im : W1p volume (unitBallOpens d) 2) := by
  change (complexifyCLM (rawW1p0SubtypeL d) v.toComplex).ofLp.im = _
  rw [complexifyCLM_apply_im]; rfl

theorem complexBallW120InclL_apply (d : ℕ) (v : ComplexBallW120 d) :
    complexBallW120InclL d v = ComplexBallW12.ofPair (v.re : W1p volume (unitBallOpens d) 2)
      (v.im : W1p volume (unitBallOpens d) 2) :=
  ComplexBallW12.ext_re_im (complexBallW120InclL_re v) (complexBallW120InclL_im v)

theorem norm_complexBallW120InclL (d : ℕ) (v : ComplexBallW120 d) :
    ‖complexBallW120InclL d v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [ComplexBallW12.norm_sq_eq, complexBallW120InclL_re, complexBallW120InclL_im]
  exact (ComplexBallW120.norm_sq_eq v).symm

end W120InclSec

private def ballSplitEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin d ↦ x i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.fst p.snd.ofLp)
  map_add' _ _ := WithLp.ofLp_injective 2 (by ext <;> simp)
  map_smul' _ _ := WithLp.ofLp_injective 2 (by ext <;> simp)
  left_inv x := WithLp.ofLp_injective 2 (by ext i; refine Fin.cases ?_ ?_ i <;> simp)
  right_inv _ := WithLp.ofLp_injective 2 (by ext <;> simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

private def splitBallOpens (d : ℕ) : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  ⟨ball 0 1, isOpen_ball⟩

private lemma splitBallOpens_eq_preimage (d : ℕ) :
    (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      (ballSplitEquiv d).toAffineIsometryEquiv.symm ⁻¹'
        (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  ext y; change y ∈ ball (0 : WithLp 2 _) 1 ↔ (ballSplitEquiv d).symm y ∈ ball (0 : _) 1
  simp only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

private lemma measurePreserving_ballSplitEquiv_surface (d : ℕ) :
    MeasurePreserving (ballSplitEquiv d) (sphereSurfaceMeasure d)
      ((Measure.euclideanHausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))).restrict
        (frontier (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))))) := by
  have hmp_all : MeasurePreserving (ballSplitEquiv d)
      (Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) := by
    refine ⟨(ballSplitEquiv d).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (ballSplitEquiv d).continuous.measurable hs, finrank_euclideanSpace_fin]
    have hpre : ballSplitEquiv d ⁻¹' s = (ballSplitEquiv d).symm '' s := by
      ext x; exact ⟨fun hx ↦ ⟨_, hx, (ballSplitEquiv d).symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
        rw [← hyx, Set.mem_preimage, (ballSplitEquiv d).apply_symm_apply]; exact hy⟩
    rw [hpre]; exact (ballSplitEquiv d).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (ballSplitEquiv d) ⁻¹'
      frontier (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    ext x; change (ballSplitEquiv d x) ∈ frontier (ball (0 : WithLp 2 _) 1) ↔
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    rw [frontier_ball (0 : WithLp 2 _) one_ne_zero, mem_sphere_zero_iff_norm,
      mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  rw [sphereSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private lemma isLipschitz_splitBall (d : ℕ) :
    (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))).IsLipschitzDomainWith 1 :=
  TauCeti.isLipschitzDomainWith_ball 0 zero_lt_one (L := 1) zero_lt_one

private def ballTraceRealL (d : ℕ) : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
    (unitBallOpens d) 2 →L[ℝ] Lp ℝ 2 (sphereSurfaceMeasure d) :=
  let e := (ballSplitEquiv d).toAffineIsometryEquiv
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (ballSplitEquiv d)
    (measurePreserving_ballSplitEquiv_surface d)).toContinuousLinearMap.comp
    ((W1p.frontierTrace (Ω := splitBallOpens d) (p := 2) (by simp)
      (isLipschitz_splitBall d) isBounded_ball).comp
      (W1p.compAffineIsometryEquivL (p := 2) e.symm (splitBallOpens_eq_preimage d)))

private lemma ballTraceRealL_ae_eq_of_continuousOn (d : ℕ)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ContinuousOn f (closure (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hu : (W1p.value u : _ → ℝ) =ᵐ[volume.restrict (unitBallOpens d : Set _)] f) :
    (ballTraceRealL d u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[sphereSurfaceMeasure d] f := by
  let e := (ballSplitEquiv d).toAffineIsometryEquiv
  let hmp := measurePreserving_ballSplitEquiv_surface d
  let u' := W1p.compAffineIsometryEquivL (p := 2) e.symm (splitBallOpens_eq_preimage d) u
  have him : (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      (ballSplitEquiv d).toHomeomorph '' (unitBallOpens d : Set _) := by
    rw [splitBallOpens_eq_preimage]; ext y
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hy⟩ ↦ by rw [← hy]; exact (e.symm_apply_apply x).symm ▸ hx⟩
  have hcl : MapsTo e.symm
      (closure (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))))
      (closure (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := fun y hy ↦ by
    rw [him, ← (ballSplitEquiv d).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ closure (unitBallOpens d : Set _); rwa [e.symm_apply_apply x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (splitBallOpens d : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))))
      (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    have h1 := e.symm.measurePreserving.restrict_preimage (unitBallOpens d).isOpen.measurableSet
    rwa [(splitBallOpens_eq_preimage d).symm] at h1
  have hu' := (W1p.value_compAffineIsometryEquivL_ae e.symm (splitBallOpens_eq_preimage d) u).trans
    (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitBallOpens d) (p := 2) (by simp)
    (isLipschitz_splitBall d) isBounded_ball (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.frontierTrace (Ω := splitBallOpens d)
      (p := 2) (by simp) (isLipschitz_splitBall d) isBounded_ball u') hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (ballSplitEquiv d) hmp
    (W1p.frontierTrace (Ω := splitBallOpens d) (p := 2) (by simp)
      (isLipschitz_splitBall d) isBounded_ball u')) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply]
  change f (e.symm (e x)) = f x; rw [e.symm_apply_apply x]

private lemma mem_w1p0Submodule_iff_ballTraceRealL_eq_zero (d : ℕ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    u ∈ w1p0Submodule volume (unitBallOpens d) 2 ↔ ballTraceRealL d u = 0 := by
  let e := (ballSplitEquiv d).toAffineIsometryEquiv
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (ballSplitEquiv d)
    (measurePreserving_ballSplitEquiv_surface d)
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitBallOpens d) (p := 2) (by simp) (isLipschitz_splitBall d) isBounded_ball e
    (splitBallOpens_eq_preimage d) u]
  change _ ↔ backLI (W1p.frontierTrace (Ω := splitBallOpens d) (p := 2) (by simp)
    (isLipschitz_splitBall d) isBounded_ball
    (W1p.compAffineIsometryEquivL e.symm (splitBallOpens_eq_preimage d) u)) = 0
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ backLI.injective (by simpa using h)⟩

/-- Canonical `ℂ`-linear boundary trace `ComplexBallW12 d →L[ℂ] SphereHs d 0` on the unit ball
for `1 ≤ d`, landing in the $s = 0$ spherical Sobolev space
$H^0(S^d; \mathbb{C}) \simeq L^2(S^d)$. -/
def complexBallTraceL2 (d : ℕ) (_hd : 1 ≤ d) : ComplexBallW12 d →L[ℂ] SphereHs d 0 :=
  ((SphereHs.toL2Equiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (((sphereL2ComplexEquivFrontierLp d).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (((complexLpEquivComplexification
          (sphereSurfaceMeasure d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((complexifyCLM (ballTraceRealL d)).comp (ComplexBallW12.toComplexL d))))

private theorem complexBallTraceL2_apply_equiv (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d) :
    complexBallTraceL2 d hd u = (SphereHs.toL2Equiv d).symm ((sphereL2ComplexEquivFrontierLp d).symm
      ((complexLpEquivComplexification (sphereSurfaceMeasure d)).symm
        (complexifyCLM (ballTraceRealL d) u.toComplex))) := rfl

/-- Boundary trace evaluation for continuous representatives on the closed unit ball: if
`u.re =ᵐ fRe` and `u.im =ᵐ fIm` on `ball 0 1` with `fRe, fIm` continuous on
`closedBall 0 1`, then `sphereL2ComplexEquivLp d (SphereHs.toL2Equiv d (complexBallTraceL2 d hd u))`
agrees a.e. on `S^d` with `θ ↦ fRe θ + I * fIm θ`. -/
theorem complexBallTraceL2_ae_eq_of_continuousOn {d : ℕ} (hd : 1 ≤ d) (u : ComplexBallW12 d)
    {fRe fIm : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hfRe : ContinuousOn fRe (closedBall 0 1))
    (hfIm : ContinuousOn fIm (closedBall 0 1))
    (huRe : W1p.value u.re =ᵐ[volume.restrict (ball 0 1)] fRe)
    (huIm : W1p.value u.im =ᵐ[volume.restrict (ball 0 1)] fIm) :
    sphereL2ComplexEquivLp d (SphereHs.toL2Equiv d (complexBallTraceL2 d hd u))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere]
      fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (fRe θ : ℂ) + Complex.I * (fIm θ : ℂ) := by
  have hcl : closure (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))) = closedBall 0 1 := by
    rw [coe_unitBallOpens, closure_ball 0 one_ne_zero]
  set σ := sphereSurfaceMeasure d
  set zT := complexifyCLM (ballTraceRealL d) u.toComplex
  set gC : Lp ℂ 2 σ := (complexLpEquivComplexification σ).symm zT
  have hgRe : (zT.ofLp.re : _ → ℝ) =ᵐ[σ] fRe := by
    rw [complexifyCLM_apply_re]; exact ballTraceRealL_ae_eq_of_continuousOn d (hcl ▸ hfRe) huRe
  have hgIm : (zT.ofLp.im : _ → ℝ) =ᵐ[σ] fIm := by
    rw [complexifyCLM_apply_im]; exact ballTraceRealL_ae_eq_of_continuousOn d (hcl ▸ hfIm) huIm
  have hgC : (gC : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[σ]
      fun x ↦ (fRe x : ℂ) + Complex.I * (fIm x : ℂ) := by
    filter_upwards [coeFn_complexLpEquivComplexification_symm σ zT, hgRe, hgIm] with x h1 hr hi
    rw [h1, hr, hi]
  rw [show SphereHs.toL2Equiv d (complexBallTraceL2 d hd u) =
      (sphereL2ComplexEquivFrontierLp d).symm gC from by
    rw [complexBallTraceL2_apply_equiv, (SphereHs.toL2Equiv d).apply_symm_apply]]
  have hbr := coeFn_sphereL2ComplexEquivFrontierLp_comp_coe d
    ((sphereL2ComplexEquivFrontierLp d).symm gC)
  rw [(sphereL2ComplexEquivFrontierLp d).apply_symm_apply] at hbr
  exact hbr.symm.trans
    ((measurePreserving_coe_sphereSurfaceMeasure d).quasiMeasurePreserving.ae hgC)

private theorem complexBallTraceL2_eq_zero_iff (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d) :
    complexBallTraceL2 d hd u = 0 ↔ ballTraceRealL d u.re = 0 ∧ ballTraceRealL d u.im = 0 := by
  let z := complexifyCLM (ballTraceRealL d) u.toComplex
  have h3 : complexBallTraceL2 d hd u = 0 ↔ (sphereL2ComplexEquivFrontierLp d).symm
      ((complexLpEquivComplexification (sphereSurfaceMeasure d)).symm z) = 0 := by
    rw [complexBallTraceL2_apply_equiv]; exact (SphereHs.toL2Equiv d).symm.map_eq_zero_iff
  have hz : z = 0 ↔ z.ofLp.re = 0 ∧ z.ofLp.im = 0 :=
    ⟨fun h ↦ ⟨congrArg (fun w ↦ w.ofLp.re) h, congrArg (fun w ↦ w.ofLp.im) h⟩,
      fun ⟨hr, hi⟩ ↦ WithLp.ofLp_injective 2 (Complexification.ext hr hi)⟩
  rw [complexifyCLM_apply_re, complexifyCLM_apply_im] at hz
  exact h3.trans (((sphereL2ComplexEquivFrontierLp d).symm.map_eq_zero_iff).trans
    (((complexLpEquivComplexification (sphereSurfaceMeasure d)).symm.map_eq_zero_iff).trans hz))

/-- Kernel characterization of `complexBallTraceL2`: a `W^{1,2}(B(0, 1); \mathbb{C})` function has
vanishing spherical trace iff it lies in the range of `complexBallW120InclL d`. -/
theorem ker_complexBallTraceL2 (d : ℕ) (hd : 1 ≤ d) :
    LinearMap.ker (complexBallTraceL2 d hd).toLinearMap =
      LinearMap.range (complexBallW120InclL d).toLinearMap := by
  ext u; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  rw [complexBallTraceL2_eq_zero_iff d hd u]
  have htr := mem_w1p0Submodule_iff_ballTraceRealL_eq_zero d
  constructor
  · rintro ⟨hr, hi⟩
    let w : ComplexBallW120 d :=
      ComplexBallW120.ofPair ⟨u.re, (htr _).mpr hr⟩ ⟨u.im, (htr _).mpr hi⟩
    exact ⟨w, ComplexBallW12.ext_re_im (complexBallW120InclL_re w) (complexBallW120InclL_im w)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(congrArg _ (complexBallW120InclL_re v)).trans ((htr v.re.1).mp v.re.2),
      (congrArg _ (complexBallW120InclL_im v)).trans ((htr v.im.1).mp v.im.2)⟩
end Operators
end PaperLib.SphereSobolev
end
end
